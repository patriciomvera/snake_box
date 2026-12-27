import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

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
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s28295 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 10551960965571011592206) (lf 6715317487938654404632) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 12885540928) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 17181081620) (lf 1876069) (lf 1876069))) (node (node (lf 40133852274697) (lf 83568521404440) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318524510375) (lf 83568521494552) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854107422429315212) (lf 98961684234292) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906717924) (lf 127556637229126) (lf 15906717924) (lf 15906717924))) (node (node (lf 44531361898505) (lf 15033983072) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802102669491) (lf 85767544750108) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038389123694614) (lf 1044925283906158628) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 208914994790492) (lf 1153051258119880742) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 100615582834835) (lf 702640709391581200) (lf 100615582834835) (lf 100615582834835)) (node (lf 855787295240175770) (lf 12885426216) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1663131) (lf 8707745983091911983112) (lf 1663131) (lf 1663131)) (node (lf 3260711) (lf 7969930296323065118788) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 783709901133512728) (lf 1466531) (lf 1466531)) (node (lf 57730333745223) (lf 14362001492) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 8560226081394077073430) (lf 15906676901) (lf 15906676901))) (node (node (lf 5033287691) (lf 107212853329948) (lf 5033287691) (lf 5033287691)) (node (lf 106114751783057) (lf 10469310492) (lf 106114751783057) (lf 106114751783057)) (node (lf 5436465229) (lf 918834384776822838) (lf 5436465229) (lf 5436465229)) (node (lf 202317522370640) (lf 135254426697816) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 936828446616682632) (lf 864791188510081078) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772813337) (lf 98966650126366) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571222) (lf 7969669054559328321544) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195139) (lf 140750777352262) (lf 3195139) (lf 3195139))) (node (node (lf 7896026202252887867526) (lf 8264852992934283558928) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228243487) (lf 1008905279020367912) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 8707908112678497615880) (lf 6510338135) (lf 6510338135)) (node (lf 3408193) (lf 8707836089169320017990) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 3441021) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 10201235480) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 7896026214343152943150) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 134151559610406) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787525) (lf 107212987596830) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987412501) (lf 117658213859356) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085556881) (lf 963882476215320652) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852433461) (lf 7969741127546529169444) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004497941) (lf 13086916680) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543129) (lf 8264925058224903012382) (lf 4362543129) (lf 4362543129)) (node (lf 53332287332377) (lf 792723703497785352) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178765) (lf 140753327489132) (lf 3178765) (lf 3178765))) (node (node (lf 84122774184073) (lf 9664315408) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926223028280) (lf 963882476215304232) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348696) (lf 9002839847275296391180) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375433) (lf 1153051260938453072) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4765048839) (lf 1008885487811190800) (lf 4765048839) (lf 4765048839)) (node (lf 57727112224777) (lf 810731501447970840) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939107644646129676) (lf 95663149400110) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638249700) (lf 118759604551736) (lf 15638249700) (lf 15638249700))) (node (node (lf 87420906365067) (lf 1335368) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702859460757) (lf 819740898920677404) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 1441819) (lf 64327135043605) (lf 64327135043605)) (node (lf 1112522164304265398) (lf 9076843009546522525732) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 810731505810817156) (lf 117653516222531) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516147) (lf 7896071241543333707806) (lf 516147) (lf 516147)) (node (lf 761939) (lf 891809492369981448) (lf 761939) (lf 761939)) (node (lf 3440925) (lf 9002983986652628320312) (lf 3440925) (lf 3440925))) (node (node (lf 237595) (lf 8264961079325340647440) (lf 237595) (lf 237595)) (node (lf 680003) (lf 105565196386356) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 134149948997646) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (node (lf 855771350710796430) (lf 711652306692849688) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 126458200121538) (lf 13690830920) (lf 126458200121538) (lf 126458200121538)) (node (lf 7852630117) (lf 11812388886) (lf 7852630117) (lf 7852630117))) (node (node (lf 79791760605869319544422404) (lf 85766403588124) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318524477583) (lf 8265105198911463276568) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028331806735) (lf 98961684283444) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 17181491270) (lf 1957999) (lf 1957999))) (node (node (lf 1225023080250834952) (lf 95668451000366) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 135802102669463) (lf 8265105201110486532124) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881991) (lf 1062963868517138459) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711431637323710524) (lf 891820490170613828) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 118208171548823) (lf 702640711539064848) (lf 118208171548823) (lf 118208171548823)) (node (lf 532541) (lf 688168) (lf 532541) (lf 532541)) (node (lf 6510321741) (lf 7969885227341442498568) (lf 6510321741) (lf 6510321741)) (node (lf 3309867) (lf 8560262135479863541828) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 83567715876888) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874309) (lf 7084360467899201519662) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 101166076067876) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476787339) (lf 1008892084880957468) (lf 11476787339) (lf 11476787339)) (node (lf 105564995960976) (lf 918820090991149084) (lf 105564995960976) (lf 105564995960976)) (node (lf 44535523123217) (lf 100061195911222) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679251) (lf 135255500439656) (lf 7852679251) (lf 7852679251))) (node (node (lf 1543675923) (lf 105557948653632) (lf 1543675923) (lf 1543675923)) (node (lf 4362543159) (lf 112160789856286) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 11812274184) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 1071971072335528016) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 819734300642836496) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581247) (lf 100060793061416) (lf 1581247) (lf 1581247)) (node (lf 6376054815) (lf 1153051256106614792) (lf 6376054815) (lf 6376054815)) (node (lf 3522881) (lf 9003056051943247773766) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531652258) (lf 6715398552731947221016) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13758980235) (lf 864786791201767470) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 13288996934) (lf 16577781959) (lf 16577781959))) (node (node (lf 918813498284261508) (lf 1597480) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593337364) (lf 7084333436405832597532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329734800) (lf 8265105227498765598796) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443654324) (lf 1153012775078117412) (lf 16443654324) (lf 16443654324))) (node (node (lf 46731190509573) (lf 112161125417036) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115288719513) (lf 810734799580200990) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288969) (lf 8707601867903835865096) (lf 6510288969) (lf 6510288969)) (node (lf 3457297) (lf 7674728341350577111096) (lf 3457297) (lf 3457297))) (node (node (lf 119307280507017) (lf 783705504831881232) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115557171377) (lf 123151745450024) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025179345) (lf 1153049057351761932) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375437) (lf 9076843038133824847960) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355786375) (lf 10200834072) (lf 13355786375) (lf 13355786375)) (node (lf 3154468875) (lf 819738699897421848) (lf 3154468875) (lf 3154468875)) (node (lf 114912724082829) (lf 1008901980485746734) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040960235) (lf 135252279214136) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938927759) (lf 13691543628) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002839869819446395028) (lf 7527136358968959959068) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974708232082422267924) (lf 13154607172) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986815065) (lf 1098975077242667046) (lf 7986815065) (lf 7986815065))) (node (node (lf 30238247673875) (lf 1008923970718318659) (lf 30238247673875) (lf 30238247673875)) (node (lf 417819) (lf 918821190637289502) (lf 417819) (lf 417819)) (node (lf 778315) (lf 1098975075229401096) (lf 778315) (lf 778315)) (node (lf 3359007) (lf 9003056044246666379320) (lf 3359007) (lf 3359007))) (node (node (lf 1269907) (lf 918813493921644560) (lf 1269907) (lf 1269907)) (node (lf 1728707) (lf 12080283700) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 882802293517877262) (lf 1876163) (lf 1876163)) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 1204359) (lf 1204359)) (node (lf 8191210140077751713934) (lf 6715326495137909162008) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035945575395639430) (lf 15033172040) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 118757322850326) (lf 7852564517) (lf 7852564517))) (node (node (lf 84122371432581) (lf 810733699330375708) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403384971407) (lf 6641539521041959993372) (lf 131403384971407) (lf 131403384971407)) (node (lf 100948774286038799349235726) (lf 8265105214304626065460) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911023) (lf 130855843250256) (lf 16040911023) (lf 16040911023))) (node (node (lf 97316511015049) (lf 98961281417251) (lf 97316511015049) (lf 97316511015049)) (node (lf 7010591510958326464662) (lf 819741997224230942) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 78074452492296) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753999085790) (lf 1062957276011003972) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 100615985488019) (lf 86871082516496) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559221) (lf 864786790262095912) (lf 12953559221) (lf 12953559221)) (node (lf 761941) (lf 7969930263337716285448) (lf 761941) (lf 761941)) (node (lf 3424565) (lf 8707908145663846449220) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3473785) (lf 2483200005) (lf 2483200005)) (node (lf 1026919682161262724) (lf 1008889885857480728) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259970569) (lf 810743596075876398) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 129753378816036) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 810734798842003486) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 95667980976156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436448841) (lf 918839882334961728) (lf 5436448841) (lf 5436448841)) (node (lf 16443662515) (lf 17181802604) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 963875879145463872) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542185) (lf 123155906297886) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106603545) (lf 114358336749576) (lf 48934106603545) (lf 48934106603545)) (node (lf 3449251) (lf 1071975470382039128) (lf 3449251) (lf 3449251))) (node (node (lf 48932092846103) (lf 79170474672144) (lf 48932092846103) (lf 48932092846103)) (node (lf 12819226783) (lf 105558753935400) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 127552744914956) (lf 15101321375) (lf 15101321375)) (node (lf 3260741) (lf 8560262142076933308496) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1543577607) (lf 9664225296) (lf 1543577607) (lf 1543577607)) (node (lf 31338833174565) (lf 783709903281045528) (lf 31338833174565) (lf 31338833174565)) (node (lf 42336231399437) (lf 918829986596061230) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274537) (lf 15839133804) (lf 7047274537) (lf 7047274537))) (node (node (lf 1171471) (lf 123151745310760) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 783712102706954268) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 10402988040) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 140749300858916) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516071190675) (lf 963882476215304259) (lf 99516071190675) (lf 99516071190675)) (node (lf 864792845495992472) (lf 7084369466302363254814) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622509721) (lf 6789149491433807593480) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162391) (lf 8560181064089500958776) (lf 3162391) (lf 3162391))) (node (node (lf 119309428007061) (lf 7084360451406527102992) (lf 119309428007061) (lf 119309428007061)) (node (lf 869299194305118384) (lf 105564793733166) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 141302345474265) (lf 11812323342) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490125) (lf 9076897081329353392216) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208417415) (lf 783709901133471768) (lf 11208417415) (lf 11208417415)) (node (lf 1053937981793255562) (lf 8264961083723387158552) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130306155323589) (lf 7896026217641687826484) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 118760409858116) (lf 16040943787) (lf 16040943787))) (node (node (lf 711647915559436422) (lf 688163) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339772698647) (lf 918820090991411228) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 14496784472) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852597305) (lf 9002839861568947552294) (lf 7852597305) (lf 7852597305))) (node (node (lf 30238650327059) (lf 83572547584016) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548459) (lf 963857187447881758) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 7674674271766769500168) (lf 1810643) (lf 1810643)) (node (lf 3522847) (lf 9003074058645175894072) (lf 3522847) (lf 3522847))) (node (node (lf 10478164998020038606860) (lf 8265060158517142978576) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926681115941660810297348) (lf 12214403126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 9003074035555431710734) (lf 1892547) (lf 1892547)) (lf 3539287)))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 417827) (lf 711652309645639704) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 123158993305676) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 8560027923010472411158) (lf 15638241477) (lf 15638241477))) (node (node (lf 83572078723204) (lf 107212853280796) (lf 83572078723204) (lf 83572078723204)) (node (lf 8781442908838841073806) (lf 7526983236581629083676) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644899552838074382) (lf 864791189650931766) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449944145) (lf 127557845188696) (lf 7449944145) (lf 7449944145))) (node (node (lf 114908697043081) (lf 107214463991860) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651826838) (lf 86866653413406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 8559955857719852957704) (lf 135804653068487) (lf 135804653068487)) (node (lf 135255903944894) (lf 936857585956028486) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 118209782210711) (lf 711647910793822224) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592311) (lf 819754091852234792) (lf 4362592311) (lf 4362592311)) (node (lf 761885) (lf 8560262102494514708488) (lf 761885) (lf 761885)) (node (lf 3359035) (lf 8560226107782356140102) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 25841275035655) (lf 105563317338136) (lf 25841275035655) (lf 25841275035655)) (node (lf 57730333745161) (lf 819750794525327406) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 108862791794726) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 918821190502735902) (lf 86321394720907) (lf 86321394720907)) (node (lf 12282388627) (lf 10469572636) (lf 12282388627) (lf 12282388627)) (node (lf 5436448785) (lf 963875879145553984) (lf 5436448785) (lf 5436448785)) (node (lf 958579) (lf 17181868148) (lf 958579) (lf 958579))) (node (node (lf 1220629) (lf 112163272884296) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 7527055295275178770462) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 134149546344456) (lf 5973401673) (lf 5973401673)) (node (lf 3383707) (lf 1099005864239333480) (lf 3383707) (lf 3383707))) (node (node (lf 48932092846089) (lf 100065222246416) (lf 48932092846089) (lf 48932092846089)) (node (lf 1441187619047702584) (lf 5637734440) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 828759097855115276) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 8707908152260916215888) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617368583) (lf 918813493921603600) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999399) (lf 6715425574329711493144) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114947140) (lf 918829986730311726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047028777) (lf 2097328) (lf 7047028777) (lf 7047028777))) (node (node (lf 25840603750411) (lf 13087719478) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973625493) (lf 810733700068573212) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610195) (lf 1044920334828765192) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577781975) (lf 8560262117887677497380) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516071190661) (lf 5637783619) (lf 99516071190661) (lf 99516071190661)) (node (lf 516157) (lf 864777994706092062) (lf 516157) (lf 516157)) (node (lf 14564376728) (lf 9002758780282980319240) (lf 14564376728) (lf 14564376728)) (node (lf 3424537) (lf 8781587028970692018232) (lf 3424537) (lf 3424537))) (node (node (lf 972878684850667668) (lf 810727103401459728) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1153027620096901296) (lf 11677630510) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1153045214564942040) (lf 114358739402766) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490127) (lf 1153052362329145452) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13745036271623) (lf 107212584845336) (lf 13745036271623) (lf 13745036271623)) (node (lf 11142328850567594852390) (lf 8265006119719660945432) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854109071898132676) (lf 864790089736650804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742797) (lf 135253084520516) (lf 7315742797) (lf 7315742797))) (node (node (lf 783713206178758790) (lf 14362001443) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104703966975552176150) (lf 1008892084880998428) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103366625961301253300994070) (lf 16510050422) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1693418338862694456) (lf 8707908129171172032550) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 47832447049751) (lf 684626313432203280) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564827) (lf 8265105202209998159902) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 7305793433487435923464) (lf 1827019) (lf 1827019)) (node (lf 3326245) (lf 8560181070686570725444) (lf 3326245) (lf 3326245))) (node (node (lf 990895282651873420) (lf 702645107438092312) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 112163408068740) (lf 117659958689846) (lf 112163408068740) (lf 112163408068740)) (node (lf 1925283) (lf 101165002326036) (lf 1925283) (lf 1925283)) (lf 3440987))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960982613777399830) (lf 702645109585575960) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 47834058006599) (lf 12885590080) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852597349) (lf 7969930269934786052116) (lf 7852597349) (lf 7852597349))) (node (node (lf 40134926016521) (lf 963853888912908312) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318524510351) (lf 963853888912998424) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898083468) (lf 918833285265195060) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307833233612) (lf 129755660517446) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 44531361882121) (lf 819750800632234030) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015777091751) (lf 963856087936253980) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 1044926383417786406) (lf 119311441748167) (lf 119311441748167)) (node (lf 208914994790460) (lf 936849889374634040) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 118207768879251) (lf 85771570872336) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548349) (lf 589864) (lf 1548349) (lf 1548349)) (node (lf 999920077649821850) (lf 9076680864566774104072) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3309863) (lf 8560226106682844512324) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3506545) (lf 872488965) (lf 872488965)) (node (lf 10773348921001831055364) (lf 810731499300388888) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 48933166964745) (lf 15033172052) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 8707908120375079010326) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 85767544659996) (lf 9597722763) (lf 9597722763)) (node (lf 12886352046) (lf 810733698323644444) (lf 12886352046) (lf 12886352046)) (node (lf 44535523155985) (lf 918834385179476022) (lf 44535523155985) (lf 44535523155985)) (node (lf 202317522337872) (lf 17181638744) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 936845489248256140) (lf 918834384642531382) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3825655861) (lf 100066161770526) (lf 3825655861) (lf 3825655861)) (node (lf 9076770979996205891734) (lf 8559964864919107715080) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3219847) (lf 972891880533196880) (lf 3219847) (lf 3219847))) (node (node (lf 7896026205551489900678) (lf 9664004112) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953575607) (lf 864791188308672552) (lf 12953575607) (lf 12953575607)) (node (lf 6510338127) (lf 9003056017858387312648) (lf 6510338127) (lf 6510338127)) (node (lf 3440961) (lf 9002983994349209714758) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 3473789) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360903) (lf 117657945423896) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302231115) (lf 8264961095818015064110) (lf 5302231115) (lf 5302231115)) (node (lf 16577847527) (lf 135251071254566) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479126669) (lf 963857187447791646) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339638464533) (lf 123155772080156) (lf 31339638464533) (lf 31339638464533)) (node (lf 15034097868) (lf 1008918473160114252) (lf 15034097868) (lf 15034097868)) (node (lf 7852433461) (lf 8560036937906308562980) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190542357) (lf 117653516124227) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825541145) (lf 7084360459103108497438) (lf 3825541145) (lf 3825541145)) (node (lf 5973385289) (lf 6789140484234552836104) (lf 5973385289) (lf 5973385289)) (node (lf 3244303) (lf 140753461706862) (lf 3244303) (lf 3244303))) (node (node (lf 101715094462613) (lf 9664364560) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926223011896) (lf 5637783592) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401457348688) (lf 1153022669072302092) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408201) (lf 1153055658985029712) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9597689991) (lf 1008913528579162128) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999369) (lf 7896017195049270280216) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114897932) (lf 963865983540903982) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638249700) (lf 127555697705016) (lf 15638249700) (lf 15638249700))) (node (node (lf 96216999387275) (lf 589891) (lf 96216999387275) (lf 96216999387275)) (node (lf 6936804533563976614036) (lf 819740899323330588) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 1441947) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913385) (lf 1153049058962374692) (lf 7986913385) (lf 7986913385))) (node (node (lf 810733704834072708) (lf 117660831105108) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516139) (lf 918821190503039006) (lf 516139) (lf 516139)) (node (lf 761931) (lf 936845488643768328) (lf 761931) (lf 761931)) (node (lf 3473693) (lf 9076770962947600744504) (lf 3473693) (lf 3473693))) (node (node (lf 253979) (lf 7527136352371890192400) (lf 253979) (lf 253979)) (node (lf 1614019) (lf 12080185396) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 135249460641806) (lf 1892581) (lf 1892581)) (lf 3473749)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 999886538786652302) (lf 86871619387416) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117661100425350) (lf 639048) (lf 117661100425350) (lf 117661100425350)) (node (lf 7315693637) (lf 101165136543766) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760605869320014209030) (lf 107212853018652) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 131403519221927) (lf 711654505716105244) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197556295) (lf 963869282075787316) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449927727) (lf 118761215164496) (lf 7449927727) (lf 7449927727))) (node (node (lf 79724190736521) (lf 963865988708352046) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968418983) (lf 10603528222) (lf 135801968418983) (lf 135801968418983)) (node (lf 122610110881943) (lf 1099005862830047336) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249001711) (lf 936856486444400708) (lf 17249001711) (lf 17249001711))) (node (node (lf 100615582834823) (lf 7526974222785304559632) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094074909) (lf 14362001448) (lf 4094074909) (lf 4094074909)) (node (lf 794717) (lf 8560181037701221892104) (lf 794717) (lf 794717)) (node (lf 3359023) (lf 8707836088069808390212) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (node (lf 98967120789636) (lf 83568118530072) (lf 98967120789636) (lf 98967120789636)) (node (lf 44535120437257) (lf 810743595270570030) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 114360215797796) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 10940039198) (lf 13624270987) (lf 13624270987)) (node (lf 12886352016) (lf 85767141785628) (lf 12886352016) (lf 12886352016)) (node (lf 6510223439) (lf 1008906378532208694) (lf 6510223439) (lf 6510223439)) (node (lf 7718199347) (lf 17181769832) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570224147) (lf 107215269199936) (lf 5570224147) (lf 5570224147)) (node (lf 31339772715033) (lf 10603839518) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287348821) (lf 101164197019656) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326211) (lf 140751448440912) (lf 3326211) (lf 3326211))) (node (node (lf 48929945346069) (lf 79169669365776) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819292335) (lf 105557948629032) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 78074720927756) (lf 6375989279) (lf 6375989279)) (node (lf 3547567) (lf 1153049061244076102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7231862348606289805445) (lf 711647910458277904) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035923583015338118) (lf 7084333434206809341976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053954476615417994) (lf 864786791604420654) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781927) (lf 13960085584) (lf 16577781927) (lf 16577781927))) (node (node (lf 918820095555379338) (lf 107214061027368) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 101716973740197) (lf 783712101901647900) (lf 101716973740197) (lf 101716973740197)) (node (lf 15034097808) (lf 117653516222542) (lf 15034097808) (lf 15034097808)) (node (lf 134706416615604) (lf 828759099465728036) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801187861) (lf 112155421147203) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288703129) (lf 810734799982854174) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510288921) (lf 9002749773083725561864) (lf 6510288921) (lf 6510288921)) (node (lf 3522833) (lf 8560172056890246201400) (lf 3522833) (lf 3522833))) (node (node (lf 119309428007063) (lf 783705505637187600) (lf 119309428007063) (lf 119309428007063)) (node (lf 141300197728441) (lf 1008923970718318632) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345490649) (lf 81373390077966) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391821) (lf 1153049062452035672) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10134610055) (lf 10939990040) (lf 10134610055) (lf 10134610055)) (node (lf 7181033515) (lf 7527091320773662916632) (lf 7181033515) (lf 7181033515)) (node (lf 130305886871749) (lf 7084369478396991160372) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 17181376568) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911371) (lf 13691805772) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857884217955877012) (lf 864776895597117468) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400518164) (lf 13288824902) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986815033) (lf 7231952430489609371686) (lf 7986815033) (lf 7986815033))) (node (node (lf 30238650343447) (lf 5756068777307456864272) (lf 30238650343447) (lf 30238650343447)) (node (lf 11584834534455200006170) (lf 918821191039942686) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 680011) (lf 140749300629512) (lf 680011) (lf 680011)) (node (lf 3408159) (lf 9076843020541638803512) (lf 3408159) (lf 3408159))) (node (node (lf 1269899) (lf 79170072281104) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 117659824472116) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1044931880103510030) (lf 1876131) (lf 1876131)) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3260771) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 7084261376612771282968) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 13690847308) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 127553416003606) (lf 6778560549) (lf 6778560549))) (node (node (lf 684626317392527492) (lf 819740898585133084) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131403384938639) (lf 6715326497336932417564) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364581849158054887438) (lf 864791188845625398) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 131407344877742) (lf 134154378182736) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114908697059465) (lf 98961281540148) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651925158) (lf 864777994169024542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 81372987424776) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753999085758) (lf 1071964475265761348) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 118208171532435) (lf 6420178585559972954128) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559197) (lf 918829986595848232) (lf 12953559197) (lf 12953559197)) (node (lf 6241820701) (lf 8560226073697495678984) (lf 6241820701) (lf 6241820701)) (node (lf 3522869) (lf 1153049061109858372) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682161262724) (lf 95667712540696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333810761) (lf 7896017207143898185774) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 135250937036836) (lf 7449927719) (lf 7449927719))) (node (node (lf 15944059559947) (lf 864777994370547742) (lf 15944059559947) (lf 15944059559947)) (node (lf 12282405043) (lf 98966515908636) (lf 12282405043) (lf 12282405043)) (node (lf 44535388905489) (lf 918839882737614912) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880275) (lf 135255903092846) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 1008911876090257472) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 6715398556030482104350) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348809) (lf 118756383326216) (lf 53332287348809) (lf 53332287348809)) (node (lf 3482023) (lf 1098997068146311256) (lf 3482023) (lf 3482023))) (node (node (lf 31337759285257) (lf 1008885487810969616) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 963875879145439272) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 129751768203276) (lf 1827031) (lf 1827031)) (node (lf 3293509) (lf 8707836094666878156880) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617319431) (lf 13087408144) (lf 2617319431) (lf 2617319431)) (node (lf 22542605918217) (lf 783709903683698712) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162629) (lf 95662746697774) (lf 59928820162629) (lf 59928820162629)) (node (lf 860261) (lf 15973351534) (lf 860261) (lf 860261))) (node (node (lf 25840603766799) (lf 12080930868) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322573461) (lf 7895990175650529263644) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 738675560167014408) (lf 16309215443) (lf 16309215443)) (node (lf 13798700558169410289718) (lf 8560118002699601379364) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99516339626131) (lf 1008918473160097859) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717040857240) (lf 7527091324072197799966) (lf 101717040857240) (lf 101717040857240)) (node (lf 15034163414) (lf 7969741112153366380552) (lf 15034163414) (lf 15034163414)) (node (lf 3211543) (lf 9002902921859335503928) (lf 3211543) (lf 3211543))) (node (node (lf 119309428007049) (lf 810727102596153360) (lf 119309428007049) (lf 119309428007049)) (node (lf 1153027620231151800) (lf 11677532206) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345474257) (lf 101164599672846) (lf 141302345474257) (lf 141302345474257)) (node (lf 3359055) (lf 9003074085033454960744) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355901063) (lf 819738699561877528) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 864774696171208728) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 8264961099116549947444) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772246187) (lf 127556503011396) (lf 15772246187) (lf 15772246187))) (node (node (lf 783705509597364358) (lf 1335380) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424633159703) (lf 85767142047772) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 15570526312) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852466233) (lf 1153022670817132582) (lf 7852466233) (lf 7852466233))) (node (node (lf 47830836371475) (lf 6420151563962208682000) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548443) (lf 1008893184392675358) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 8560117987306438590472) (lf 1810635) (lf 1810635)) (node (lf 3178789) (lf 9076897063737167347768) (lf 3178789) (lf 3178789))) (node (node (lf 846763051944411276) (lf 79170474983440) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681115943859833552900) (lf 112162400469046) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 1153051256509267982) (lf 1892515) (lf 1892515)) (lf 3211609)))) (node (node (node (node (lf 1597579) (lf 3375473) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 7895918115857467949080) (lf 1351843) (lf 1351843)) (node (lf 48933703852103) (lf 688206) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 8560036930209727168534) (lf 15638241445) (lf 15638241445))) (node (node (lf 83572548509830) (lf 918820090991370268) (lf 83572548509830) (lf 83572548509830)) (node (lf 8781505959783715651726) (lf 711654508266242076) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 8265006136212335362102) (lf 1712209) (lf 1712209)) (node (lf 7315726417) (lf 129756868477016) (lf 7315726417) (lf 7315726417))) (node (node (lf 114910844559501) (lf 963869282075697204) (lf 114910844559501) (lf 114910844559501)) (node (lf 9076653868811560468630) (lf 86867056066590) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 82472499068936) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248821441) (lf 972886382975057990) (lf 17248821441) (lf 17248821441))) (node (node (lf 6715326495144419672198) (lf 7526983229984559317008) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592303) (lf 864790088797028392) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 8707836055084459556872) (lf 15101305037) (lf 15101305037)) (node (lf 3391803) (lf 8707800060372300988486) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (node (lf 56628003282983) (lf 10201137176) (lf 56628003282983) (lf 56628003282983)) (node (lf 99135754527527676485877828) (lf 7527091332868290822190) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 114360350015526) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787531) (lf 918821190502998046) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308953267) (lf 112160655638556) (lf 16308953267) (lf 16308953267)) (node (lf 6510223433) (lf 963875879145603136) (lf 6510223433) (lf 6510223433)) (node (lf 958565) (lf 17181884534) (lf 958565) (lf 958565))) (node (node (lf 15944596496403) (lf 5235081283) (lf 15944596496403) (lf 15944596496403)) (node (lf 3825639449) (lf 783713201815928862) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 135249057988616) (lf 5973401625) (lf 5973401625)) (node (lf 3178761) (lf 140753059053672) (lf 3178761) (lf 3178761))) (node (node (lf 10330573028832560988180) (lf 105562780467216) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047702584) (lf 117653516124200) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 53332555800657) (lf 1044931879969292300) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260743) (lf 9003056057440805912656) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764852231) (lf 79170072240144) (lf 4764852231) (lf 4764852231)) (node (lf 57727112241161) (lf 7084360455804573614104) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344237589254090412032012) (lf 918829987132964910) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047028777) (lf 107764488110136) (lf 7047028777) (lf 7047028777))) (node (node (lf 43432789794827) (lf 12886237248) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702591025317) (lf 810733700471226396) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 10403102742) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 1153040262869221412) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626117) (lf 117653516173379) (lf 99516339626117) (lf 99516339626117)) (node (lf 499763) (lf 7527136360068471586846) (lf 499763) (lf 499763)) (node (lf 123159866687640) (lf 1153012773199069192) (lf 123159866687640) (lf 123159866687640)) (node (lf 3490073) (lf 9002947957855609290808) (lf 3490073) (lf 3490073))) (node (node (lf 7969822186296669536392) (lf 8264952072126085890064) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 565315) (lf 117659421818926) (lf 565315) (lf 565315)) (node (lf 1153045214564942032) (lf 118756785979406) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3539279) (lf 1153055660864077932) (lf 3539279) (lf 3539279)))) (node (node (node (lf 22541129293831) (lf 918817891968114712) (lf 22541129293831) (lf 22541129293831)) (node (lf 11142328842320922066958) (lf 83568521445400) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8117504253868195217548) (lf 864790090139303988) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693645) (lf 17181474884) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187857) (lf 15033172003) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 918820091125661724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 2097307) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872483031964266987576) (lf 9003056034351061729318) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 84023517438318590189256710) (lf 684626313834856464) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466539) (lf 11677319208) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 7674728314962298044424) (lf 1826971) (lf 1826971)) (node (lf 3162407) (lf 8707755023276515573828) (lf 3162407) (lf 3162407))) (node (node (lf 8117414155484147122316) (lf 85772107743256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026932878448541828) (lf 123157516910646) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990851) (lf 118757188632596) (lf 1990851) (lf 1990851)) (lf 3473755))))) (node (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399822) (lf 702645109988229144) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 98531217785703672605851654) (lf 117660629778496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 8707908119275567382548) (lf 7047258181) (lf 7047258181))) (node (node (lf 40134926082057) (lf 1008889885857701912) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403519221931) (lf 963853888913047576) (lf 131403519221931) (lf 131403519221931)) (node (lf 61028331806791) (lf 918833285667848244) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906717900) (lf 134153707094086) (lf 15906717900) (lf 15906717900))) (node (node (lf 1225023080250851340) (lf 864786790262095907) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 101717107859607) (lf 963856087936303132) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415315) (lf 1044936279022436408) (lf 135804250415315) (lf 135804250415315)) (node (lf 208914994659388) (lf 1044936280431722552) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 87421443301511) (lf 6641530507245635469328) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362575925) (lf 13690830888) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 1153029265873731592) (lf 1810525) (lf 1810525)) (node (lf 3326247) (lf 8707800059272789360708) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414891845003001860) (lf 819738698689347608) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259986953) (lf 123159664394326) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 91270471270436) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 107212853379100) (lf 11476770955) (lf 11476770955)) (node (lf 11879694480) (lf 864776894657396764) (lf 11879694480) (lf 11879694480)) (node (lf 53331750412361) (lf 7896125297933001785398) (lf 53331750412361) (lf 53331750412361)) (node (lf 202317388120144) (lf 129757942218856) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 936845489248256136) (lf 100060793061411) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 35737953558569) (lf 105563719991326) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002144061472918) (lf 90169080578056) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227907) (lf 1044949474571255888) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551422750854) (lf 783705503087001616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575599) (lf 100060390408232) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 9076842994153359736840) (lf 6510338079) (lf 6510338079)) (node (lf 3473729) (lf 1153040265150922822) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 123155503644696) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 864786790799114286) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 12349472824) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093893) (lf 1008893184392585246) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864341) (lf 6641611578635998052380) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159329734800) (lf 963882476215369804) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443654372) (lf 8707610890496253411364) (lf 16443654372) (lf 16443654372))) (node (node (lf 46732801155093) (lf 117660831105096) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288719541) (lf 810734799177547806) (lf 106115288719541) (lf 106115288719541)) (node (lf 48933972287513) (lf 7969732104954111623176) (lf 48933972287513) (lf 48933972287513)) (node (lf 3408145) (lf 140753864360052) (lf 3408145) (lf 3408145))) (node (node (lf 119307280507029) (lf 117657408552976) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115691389105) (lf 117653516173352) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457315920) (lf 1153040261258608652) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457353) (lf 8707908156658962727000) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10134560903) (lf 702645109250031640) (lf 10134560903) (lf 10134560903)) (node (lf 10920940896786378440712) (lf 8264952076524132401176) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 114912724082885) (lf 1008901980485697582) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908966) (lf 129754720993336) (lf 1908966) (lf 1908966))) (node (node (lf 87420906365063) (lf 1597512) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857885867424759972) (lf 7896026204447548293148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 12349300792) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913369) (lf 828759099599945766) (lf 7986913369) (lf 7986913369))) (node (node (lf 810733705035423876) (lf 123151745450051) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 516123) (lf 86866653675550) (lf 516123) (lf 516123)) (node (lf 761883) (lf 972874285662797832) (lf 761883) (lf 761883)) (node (lf 3490077) (lf 8707908139066776682552) (lf 3490077) (lf 3490077))) (node (node (lf 1286299) (lf 864770298527350800) (lf 1286299) (lf 1286299)) (node (lf 1630403) (lf 112162266251316) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 17181032462) (lf 1925349) (lf 1925349)) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 999903581552459926) (lf 6420178589958019465240) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 126457193447558) (lf 688200) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315693605) (lf 108861718052886) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605869320014209028) (lf 10940022812) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 131403519221903) (lf 86871887822876) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028197523471) (lf 963869282075836468) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449731119) (lf 127557308317776) (lf 7449731119) (lf 7449731119))) (node (node (lf 97316511015053) (lf 864790088998453300) (lf 97316511015053) (lf 97316511015053)) (node (lf 135801968418967) (lf 783713199668396062) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415303) (lf 140753058881640) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248936159) (lf 972885283463430212) (lf 17248936159) (lf 17248936159))) (node (node (lf 118207768879239) (lf 702640711941718032) (lf 118207768879239) (lf 118207768879239)) (node (lf 499765) (lf 15033172008) (lf 499765) (lf 499765)) (node (lf 6510321693) (lf 8707754990291166740488) (lf 6510321693) (lf 6510321693)) (node (lf 3522863) (lf 9002983993249698086980) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 125356406513826) (lf 83568521183256) (lf 125356406513826) (lf 125356406513826)) (node (lf 57730333745221) (lf 7527082325669036064814) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 118758262374436) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 10603749406) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 85767544438812) (lf 1466419) (lf 1466419)) (node (lf 53331750412305) (lf 1008906378532257846) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 134156257230956) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 105558351306816) (lf 10134659219) (lf 10134659219)) (node (lf 3825655849) (lf 10603888670) (lf 3825655849) (lf 3825655849)) (node (lf 48934106603593) (lf 107761266884616) (lf 48934106603593) (lf 48934106603593)) (node (lf 3350935) (lf 1044953872617767000) (lf 3350935) (lf 3350935))) (node (node (lf 31337759301641) (lf 918813493921382416) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819292319) (lf 918839882200645672) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 11812306956) (lf 15101321431) (lf 15101321431)) (node (lf 3178821) (lf 1153051260267364422) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 9663963152) (lf 1105927) (lf 1105927)) (node (lf 1035927981061849222) (lf 783709902878392344) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 7896071250339426730030) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 14496956504) (lf 15503777959) (lf 15503777959))) (node (node (lf 918820095354028164) (lf 4832387112) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101716973740181) (lf 7527055294175667142684) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159329734800) (lf 1008923970718318670) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443539636) (lf 1044931881579905060) (lf 16443539636) (lf 16443539636))) (node (node (lf 83418980840614172431630340) (lf 112163272900684) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 864792845495992472) (lf 7896017198347805163550) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973286937) (lf 1153011673687425032) (lf 5973286937) (lf 5973286937)) (node (lf 3195157) (lf 9002893914660080746552) (lf 3195157) (lf 3195157))) (node (node (lf 101715094446217) (lf 8264925050528321617936) (lf 101715094446217) (lf 101715094446217)) (node (lf 141300197728433) (lf 98967723868206) (lf 141300197728433) (lf 141300197728433)) (node (lf 141302345490641) (lf 82472901722126) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440973) (lf 9003074076237361938520) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11208351879) (lf 10201096216) (lf 11208351879) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 819738700300075032) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 112713566560397) (lf 7527091336166825705524) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 108864805060676) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911367) (lf 1335374) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424645268) (lf 864776895999770652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 13959913552) (lf 1761367) (lf 1761367)) (node (lf 7986683961) (lf 8560118003799113007142) (lf 7986683961) (lf 7986683961))) (node (node (lf 47830836387863) (lf 5829855753602429288464) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564861) (lf 7896125284738862252062) (lf 1564861) (lf 1564861)) (node (lf 12765570287955020955674) (lf 7231952413996934955016) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3440927) (lf 1153049060304551992) (lf 3440927) (lf 3440927))) (node (node (lf 1286173) (lf 79170474934288) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 123157382692916) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1098975075632054286) (lf 1925351) (lf 1925351)) (lf 3473751)))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 7526983234382605828120) (lf 319523) (lf 319523)) (node (lf 48933166964805) (lf 13690896460) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 135249997512726) (lf 15906709733) (lf 15906709733))) (node (node (lf 684626317392527492) (lf 864776894858919964) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7010555477762724118670) (lf 7084261378811794538524) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929465358) (lf 7527136373262611120182) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976937) (lf 135253889826896) (lf 7449976937) (lf 7449976937))) (node (node (lf 114910844559503) (lf 98966985932852) (lf 114910844559503) (lf 114910844559503)) (node (lf 9076653869361651925142) (lf 86866250760222) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 7305577260705321746440) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753998954686) (lf 1098986073030033476) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 100615985488007) (lf 6641539514444890226704) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058205) (lf 95662746484776) (lf 12685058205) (lf 12685058205)) (node (lf 761933) (lf 8707800026287440527368) (lf 761933) (lf 761933)) (node (lf 3359031) (lf 1153051260133146692) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 8264952088618760306734) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 11812519974) (lf 7986798663) (lf 7986798663))) (node (node (lf 42333143965709) (lf 86866250981406) (lf 42333143965709) (lf 42333143965709)) (node (lf 12148170899) (lf 100066027552796) (lf 12148170899) (lf 12148170899)) (node (lf 6510223437) (lf 7896125303430559924288) (lf 6510223437) (lf 6510223437)) (node (lf 16577880243) (lf 17181818990) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 1008913531800387648) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 7084333437505344225310) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 127552476479496) (lf 6510288983) (lf 6510288983)) (node (lf 3514795) (lf 1062977067220303976) (lf 3514795) (lf 3514795))) (node (node (lf 48929945329673) (lf 95667175669776) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564831) (lf 1008911876090232872) (lf 1564831) (lf 1564831)) (node (lf 14967038111) (lf 134149814779916) (lf 14967038111) (lf 14967038111)) (node (lf 3342661) (lf 9002983999846767853648) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764803079) (lf 79169669586960) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241189) (lf 7895990173451506008088) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 95663149350958) (lf 44535388872717) (lf 44535388872717)) (node (lf 860233) (lf 16376004724) (lf 860233) (lf 860233))) (node (node (lf 43432789811215) (lf 12080144436) (lf 43432789811215) (lf 43432789811215)) (node (lf 103916265447589) (lf 7084360458003596869660) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 747682759421771784) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 8707691955289546227748) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321931657349) (lf 1008918479804039244) (lf 86321931657349) (lf 86321931657349)) (node (lf 105565532897432) (lf 819741998834958366) (lf 105565532897432) (lf 105565532897432)) (node (lf 123159866687640) (lf 8560036922513145774088) (lf 123159866687640) (lf 123159866687640)) (node (lf 3277079) (lf 8560226100085774745656) (lf 3277079) (lf 3277079))) (node (node (lf 828746454143238280) (lf 7527082309176361648144) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231151792) (lf 112161863598126) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345441489) (lf 107761669537806) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408207) (lf 1153051262549065832) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13356032135) (lf 864774695835664408) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 7527136356769936703512) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 864790089333997620) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 129755526299716) (lf 1941613) (lf 1941613))) (node (node (lf 783713206245908618) (lf 688195) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93694038668630720082395158) (lf 85767544700956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 15838961772) (lf 65426780905495) (lf 65426780905495)) (node (lf 7047159865) (lf 8560262118987189125158) (lf 7047159865) (lf 7047159865))) (node (node (lf 30238650327047) (lf 6715299469142098378768) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564851) (lf 963857187447930910) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 8707691939896383438856) (lf 1810587) (lf 1810587)) (node (lf 3195173) (lf 7674737355146901635140) (lf 3195173) (lf 3195173))) (node (node (lf 990878240020267148) (lf 1008885487811330064) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840311429) (lf 12214452278) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990891) (lf 1153055654555844622) (lf 1990891) (lf 1990891)) (lf 3359067)))) (node (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 8264852997332330070040) (lf 1368227) (lf 1368227)) (node (lf 57729796874311) (lf 14362001486) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 7674728322658879438870) (lf 16443613413) (lf 16443613413))) (node (node (lf 83572548509828) (lf 918841536836894748) (lf 83572548509828) (lf 83572548509828)) (node (lf 8781505959783715618958) (lf 711654508668895260) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523156041) (lf 100061195862070) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657385143260479568) (lf 130856380121176) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 114910844559497) (lf 1008905279020490804) (lf 114910844559497) (lf 114910844559497)) (node (lf 1515577) (lf 1008893184392364062) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 7231799291609604079624) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248813248) (lf 1044943977013116998) (lf 17248813248) (lf 17248813248))) (node (node (lf 7895918115861830975622) (lf 711647911196475408) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592287) (lf 98960878764072) (lf 4362592287) (lf 4362592287)) (node (lf 15101304989) (lf 9002983960264349253640) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 1153035867104346182) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 112160387203096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99135164195684672269221896) (lf 819750794927980590) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 118758396592166) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093899) (lf 86866653634590) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 10469621788) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436416017) (lf 5637783624) (lf 5436416017) (lf 5436416017)) (node (lf 958549) (lf 792724804888477732) (lf 958549) (lf 958549))) (node (node (lf 29139004465171) (lf 13086867528) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953443865) (lf 783713202218582046) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287332425) (lf 17180983304) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211529) (lf 1071986465498316908) (lf 3211529) (lf 3211529))) (node (node (lf 10330573028832560988168) (lf 9664266256) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187619047702584) (lf 123151745351720) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 1062946278478807052) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293511) (lf 1153049061915164752) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617434119) (lf 79170474893328) (lf 2617434119) (lf 2617434119)) (node (lf 31338833158153) (lf 7527082313574408159256) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827885064449117683724) (lf 7896125293534955274286) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638249700) (lf 108863999754296) (lf 15638249700) (lf 15638249700))) (node (node (lf 43433863667727) (lf 12885450816) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025301) (lf 7896017197248293535772) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610133) (lf 11007123492) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577650871) (lf 8707908128071660404772) (lf 16577650871) (lf 16577650871))) (node (node (lf 702645114753925252) (lf 117660831105102) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 499755) (lf 864777995108745246) (lf 499755) (lf 499755)) (node (lf 15034163352) (lf 828759097586679816) (lf 15034163352) (lf 15034163352)) (node (lf 3375389) (lf 8560262128882793775160) (lf 3375389) (lf 3375389))) (node (node (lf 972878684850667656) (lf 7527091316375616405520) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 581699) (lf 123156980039726) (lf 581699) (lf 581699)) (node (lf 1153045214564909264) (lf 127552879132686) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3375445))) (node (node (node (lf 40133315338247) (lf 83568118489112) (lf 40133315338247) (lf 40133315338247)) (node (lf 11142328850567594852366) (lf 918817892102406168) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707800064226900869260) (lf 8265006135112823734324) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893005) (lf 114362497499206) (lf 893005) (lf 893005))) (node (node (lf 9346855575561) (lf 15033720928) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957927) (lf 918820091528314908) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511405016791359471638) (lf 747687708499165220) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1693418338057388088) (lf 9076843010646034153510) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 84023517546404981246148614) (lf 7895891089861657165840) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466523) (lf 12080021544) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 7969876220142187741192) (lf 1728715) (lf 1728715)) (node (lf 3211559) (lf 9002902928456405270596) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 6420169582758764707864) (lf 1302559) (lf 1302559)) (node (lf 125357547602052) (lf 12885491776) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990819) (lf 127553281785876) (lf 1990819) (lf 1990819)) (lf 3490139))))) (node (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 8264843990133075312664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 98531217821732469624815622) (lf 123158187999296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 91269531746326) (lf 7047258149) (lf 7047258149))) (node (node (lf 79791760605864921497911300) (lf 711654507528044572) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015240155303) (lf 1008889885857841176) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523106831) (lf 7896125296833490157620) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906668748) (lf 135253218738246) (lf 15906668748) (lf 15906668748))) (node (node (lf 1225023080250851336) (lf 918829986596020270) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135802102669479) (lf 1008892084881096732) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 1098987168514752539) (lf 119311441748119) (lf 119311441748119)) (node (lf 208914457788476) (lf 140749837828152) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 100615985504407) (lf 7084252365015470014480) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362575901) (lf 639016) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 7674737322161552801800) (lf 6510321749) (lf 6510321749)) (node (lf 3457321) (lf 1153035866970128452) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483101701) (lf 3277175) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 864774695634141208) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933703852101) (lf 6715425586424339398702) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 11812503588) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 963856087936163868) (lf 13624254603) (lf 13624254603)) (node (lf 105564995960976) (lf 85766739132444) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436465225) (lf 8265060179407863906358) (lf 5436465225) (lf 5436465225)) (node (lf 7986913395) (lf 134155988795496) (lf 7986913395) (lf 7986913395))) (node (node (lf 936845489248239752) (lf 100061195821110) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 35737953558553) (lf 10603790366) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 91268592222216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 1062963873080770640) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 810727101253877776) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 918834384642424872) (lf 12953575583) (lf 12953575583)) (node (lf 6376054863) (lf 1153049057083326472) (lf 6376054863) (lf 6376054863)) (node (lf 3506497) (lf 8707908146763358076998) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (node (lf 819750800901554310) (lf 6641611576436974796824) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15772262603) (lf 7527136368864564609070) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 13154779204) (lf 16040911015) (lf 16040911015))) (node (node (lf 702640716170477700) (lf 1335336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64324987297813) (lf 6715398554930970476572) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027423888) (lf 1008918473160163404) (lf 14027423888) (lf 14027423888)) (node (lf 134706416615604) (lf 9002758795676143108132) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 29139004465157) (lf 123158389325896) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107974297) (lf 7527082316872943042590) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973385241) (lf 8560027915313891016712) (lf 5973385241) (lf 5973385241)) (node (lf 3440913) (lf 7305793459875714990136) (lf 3440913) (lf 3440913))) (node (node (lf 101715094462601) (lf 123154966773776) (lf 101715094462601) (lf 101715094462601)) (node (lf 141300197744817) (lf 117653516222504) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401323098192) (lf 8707908114877520871436) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244363) (lf 9003056061838852423768) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208302727) (lf 711652308504789016) (lf 11208302727) (lf 11208302727)) (node (lf 10920940896786378424328) (lf 7084369463003828371480) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 130306155323595) (lf 963865983540953134) (lf 130306155323595) (lf 130306155323595)) (node (lf 1908964) (lf 134152767569976) (lf 1908964) (lf 1908964))) (node (node (lf 96216999387271) (lf 13690830883) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424759956) (lf 864776895194464284) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 13153894427) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913337) (lf 1044931881714122790) (lf 7986913337) (lf 7986913337))) (node (node (lf 1237015) (lf 123158389325908) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 86867056328734) (lf 417835) (lf 417835)) (node (lf 778323) (lf 1044931879700856840) (lf 778323) (lf 778323)) (node (lf 3522845) (lf 8781695115361749106744) (lf 3522845) (lf 3522845))) (node (node (lf 1302683) (lf 8265006115321614434320) (lf 1302683) (lf 1302683)) (node (lf 1663171) (lf 12080234548) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 828759097989333006) (lf 1990885) (lf 1990885)) (lf 3359063)))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 999903581552459918) (lf 6641539518842936737816) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1035945575395639430) (lf 14362001480) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 114359276273686) (lf 7852564549) (lf 7852564549))) (node (node (lf 84122371432583) (lf 13087506460) (lf 84122371432583) (lf 84122371432583)) (node (lf 131403384971431) (lf 6420178592157042720796) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465414) (lf 1008905279020630068) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943791) (lf 129756331606096) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697059469) (lf 918833285130903604) (lf 114908697059469) (lf 114908697059469)) (node (lf 135801968320663) (lf 810734797835272222) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 76974940848136) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248936127) (lf 1044942877501489220) (lf 17248936127) (lf 17248936127))) (node (node (lf 118209782161559) (lf 711647908646338576) (lf 118209782161559) (lf 118209782161559)) (node (lf 499741) (lf 819750793317302312) (lf 499741) (lf 499741)) (node (lf 6241820749) (lf 1153030365385375752) (lf 6241820749) (lf 6241820749)) (node (lf 3277107) (lf 1153040265016705092) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 125355399856260) (lf 963853888912687128) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166948361) (lf 810743595673223214) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 127554355527716) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 13087522846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 1008892084880736284) (lf 3691421747) (lf 3691421747)) (node (lf 5436465169) (lf 105558351347776) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 135255768875116) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 105558753960000) (lf 12013707411) (lf 12013707411)) (node (lf 3825655833) (lf 117658348077086) (lf 3825655833) (lf 3825655833)) (node (lf 5973401685) (lf 108860778528776) (lf 5973401685) (lf 5973401685)) (node (lf 3416479) (lf 1062968271127281752) (lf 3416479) (lf 3416479))) (node (node (lf 48929945346057) (lf 79170072018960) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564855) (lf 105558351282216) (lf 1564855) (lf 1564855)) (node (lf 1843423) (lf 114358605185036) (lf 1843423) (lf 1843423)) (node (lf 3195205) (lf 1153055658313941062) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006706695) (lf 10939924496) (lf 1006706695) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 7527055291976643887128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710789) (lf 8265006131814288850990) (lf 59928551710789) (lf 59928551710789)) (node (lf 860263) (lf 15570698344) (lf 860263) (lf 860263))) (node (node (lf 918820095555379332) (lf 112155286634531) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134702591025331) (lf 783712102304301084) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 1008923970718318676) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1098975077108449316) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657363) (lf 112155823800387) (lf 86321931657363) (lf 86321931657363)) (node (lf 105565532897460) (lf 8264952079822667284510) (lf 105565532897460) (lf 105565532897460)) (node (lf 103971162662587912732344344) (lf 792724803009429512) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3277077) (lf 7674737348549831868472) (lf 3277077) (lf 3277077))) (node (node (lf 119307280490633) (lf 6715425569931664982032) (lf 119307280490633) (lf 119307280490633)) (node (lf 141300197695665) (lf 100067235512366) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709890961617) (lf 91268994875406) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457357) (lf 1153051261475323992) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355835527) (lf 13087473688) (lf 13355835527) (lf 13355835527)) (node (lf 11745452171) (lf 819738700702728216) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301381) (lf 819754093865517108) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943819) (lf 114362363281476) (lf 16040943819) (lf 16040943819))) (node (node (lf 6420178585566483398790) (lf 1597518) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 7896071240443822080028) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 14496235547) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852597337) (lf 8707691956389057855526) (lf 7852597337) (lf 7852597337))) (node (node (lf 47832447000599) (lf 684626310882066448) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548467) (lf 86867056377886) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 7305739390291907379208) (lf 1827037) (lf 1827037)) (node (lf 3473695) (lf 8781713129760258621496) (lf 3473695) (lf 3473695))) (node (node (lf 10478164998020038606868) (lf 918813494055895056) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 97926681079912863791333380) (lf 105565330604086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 1153049057485979662) (lf 1990887) (lf 1990887)) (lf 3490135)))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 711652309242986520) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 117661435084876) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 17181098006) (lf 16443580645) (lf 16443580645))) (node (node (lf 79174032212100) (lf 85766739353628) (lf 79174032212100) (lf 79174032212100)) (node (lf 8781505959783715651750) (lf 711654507863588892) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929432590) (lf 864791189248278582) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976913) (lf 17181573200) (lf 7449976913) (lf 7449976913))) (node (node (lf 97316510998665) (lf 98961684193332) (lf 97316510998665) (lf 97316510998665)) (node (lf 9076626847213796245654) (lf 918821190502776862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 7674512142180183867400) (lf 135804116164759) (lf 135804116164759)) (node (lf 140753462083774) (lf 140750643134532) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 118208171532423) (lf 7084261372214724771856) (lf 118208171532423) (lf 118208171532423)) (node (lf 105565801316508) (lf 1008901980485435432) (lf 105565801316508) (lf 105565801316508)) (node (lf 6241755165) (lf 1153035862943596552) (lf 6241755165) (lf 6241755165)) (node (lf 3522871) (lf 7969930297422576746566) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 30239724216359) (lf 100065759117336) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874249) (lf 7084369475098456277038) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 101166210285606) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887797105876965343236) (lf 107212987498526) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16308936883) (lf 105563585773596) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395921) (lf 105558754050112) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 135256305746036) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 112155286896707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638497305) (lf 783713201413275678) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287348761) (lf 129751499767816) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 1071984266475061352) (lf 3547567) (lf 3547567))) (node (node (lf 48932092846101) (lf 98965710602256) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581121) (lf 5235081256) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 135249326424076) (lf 1826975) (lf 1826975)) (node (lf 3162439) (lf 1153040265822011472) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543626759) (lf 107212047974416) (lf 1543626759) (lf 1543626759)) (node (lf 31338833174537) (lf 8264925054926368129048) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551661581) (lf 963865983540854830) (lf 59928551661581) (lf 59928551661581)) (node (lf 860201) (lf 16510222454) (lf 860201) (lf 860201))) (node (node (lf 43433863553039) (lf 12215148598) (lf 43433863553039) (lf 43433863553039)) (node (lf 103916265447573) (lf 810733699665920028) (lf 103916265447573) (lf 103916265447573)) (node (lf 1089988771729391762) (lf 828747552714588168) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880247) (lf 1153022670682914852) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339658901) (lf 5637783587) (lf 99516339658901) (lf 99516339658901)) (node (lf 105565532881048) (lf 7896026205547059920926) (lf 105565532881048) (lf 105565532881048)) (node (lf 123159866687640) (lf 8707610875103090622472) (lf 123159866687640) (lf 123159866687640)) (node (lf 3293463) (lf 8707800052675719594040) (lf 3293463) (lf 3293463))) (node (node (lf 972861642219094152) (lf 810727102998806544) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1153027620231119024) (lf 11677581358) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1013431976714764496) (lf 108861181181966) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457359) (lf 9076897090125446414440) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1122313) (lf 83567716098072) (lf 1122313) (lf 1122313)) (node (lf 11142112669538808283150) (lf 864774696573861912) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886822541) (lf 7527136372163099492404) (lf 130305886822541) (lf 130305886822541)) (node (lf 893035) (lf 134153572876356) (lf 893035) (lf 893035))) (node (node (lf 783713206245908614) (lf 1597524) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93696104730989123407855638) (lf 963856087936204828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 16375832692) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693418338862825528) (lf 9002983976757023670310) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 47830836371463) (lf 7084234350616960499728) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564843) (lf 1008893184392724510) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 1153022668803866632) (lf 1827027) (lf 1827027)) (node (lf 3309861) (lf 7969885260326791331908) (lf 3309861) (lf 3309861))) (node (node (lf 990895282651873428) (lf 5829873772398985314328) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125358017388738) (lf 12214501430) (lf 125358017388738) (lf 125358017388738)) (node (lf 1925315) (lf 82473304375316) (lf 1925315) (lf 1925315)) (lf 3391835)))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 10200875032) (lf 1400995) (lf 1400995)) (node (lf 44535120453641) (lf 15033172046) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 8560172038198548529174) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 85767142006812) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 7895918118056491204636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 963870381587365942) (lf 53331750412365) (lf 53331750412365)) (node (lf 202317522370664) (lf 134154915053656) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 792713258540826760) (lf 1008913530995081268) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 35737953558581) (lf 95668115193886) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191327264458147414166) (lf 7674521149379438624776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162371) (lf 1098987172541661254) (lf 3162371) (lf 3162371))) (node (node (lf 7896026205551489900690) (lf 711647911599128592) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4228309023) (lf 98961684070440) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 1153040260990173192) (lf 14832738461) (lf 14832738461)) (node (lf 3375425) (lf 8560262136579375169606) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 10201186328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485861384) (lf 819750795330633774) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 127554489745446) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321394720901) (lf 86867056287774) (lf 86321394720901) (lf 86321394720901)) (node (lf 1482805) (lf 10469670940) (lf 1482805) (lf 1482805)) (node (lf 6510223377) (lf 112155823816780) (lf 6510223377) (lf 6510223377)) (node (lf 958517) (lf 6789149506826970382372) (lf 958517) (lf 958517))) (node (node (lf 15944596496389) (lf 5637734467) (lf 15944596496389) (lf 15944596496389)) (node (lf 4362543145) (lf 7895990176750040891422) (lf 4362543145) (lf 4362543145)) (node (lf 6510288981) (lf 6125057697579801018376) (lf 6510288981) (lf 6510288981)) (node (lf 3293449) (lf 1099008063262589036) (lf 3293449) (lf 3293449))) (node (node (lf 10330573028832560971784) (lf 112159850332176) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 175926223028284) (lf 112155823800360) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 1098975075497836556) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3342663) (lf 9003074071839315427408) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764917767) (lf 963877532305375248) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999397) (lf 810731501045317656) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114947084) (lf 8265060175009817395246) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638249700) (lf 114361557975096) (lf 15638249700) (lf 15638249700))) (node (node (lf 81605370723237347941498886) (lf 589859) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915996881045) (lf 8264952078723155656732) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327672045637) (lf 11141341222) (lf 64327672045637) (lf 64327672045637)) (node (lf 135805189939383) (lf 9003056033251550101540) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 810733705035423890) (lf 123151745400899) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 499739) (lf 864777995511398430) (lf 499739) (lf 499739)) (node (lf 778333) (lf 882802293115224072) (lf 778333) (lf 778333)) (node (lf 3391773) (lf 8707836081472738623544) (lf 3391773) (lf 3391773))) (node (node (lf 972878684850651272) (lf 819734302253563920) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 614467) (lf 100067638165556) (lf 614467) (lf 614467)) (node (lf 1153045214430691536) (lf 130851414065166) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3391829))) (node (node (node (lf 22541666230281) (lf 83568118751256) (lf 22541666230281) (lf 22541666230281)) (node (lf 11142328850567594819598) (lf 8265060162915189489688) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854109071898132620) (lf 98961281581108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307833233612) (lf 118760544075846) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 44531361898509) (lf 15033172035) (lf 44531361898509) (lf 44531361898509)) (node (lf 101717107957911) (lf 7896125283639350624284) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215052822) (lf 828752501791981604) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1693417238545760312) (lf 1153049059096592422) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 87421443301523) (lf 8264825971336519286800) (lf 87421443301523) (lf 87421443301523)) (node (lf 1400987) (lf 12214255656) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 8560172030501967134728) (lf 1728667) (lf 1728667)) (node (lf 3227943) (lf 1153030369411907652) (lf 3227943) (lf 3227943))) (node (node (lf 10551816850382935736334) (lf 6641530511643681980440) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1026932878448541828) (lf 112163071557696) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8929278100447367282850) (lf 135249863294996) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p28295 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfba357c6af0b050b0e161860700620892842c3b51c11033e2db83b50e2d032e0658007019d314e1d68c529c9339242e050838b661b7438a508183c60e7c0b58202a0f7078c1d080dd040941be1cd8b589fdf170c724c3bf1c7b202c40687a69c13079c10644638b5e382222ec45d0ac6118a71cc5950cfa3fba704c71b07521c5a703c5a903c605b41008dd789f60f663f5876c82cb07842e084dd03dd057e0af800902c90f5e10d803b0c4a0b6c118409d87b20db41eb409b813a001404d4dcd80ca026a391c04707f11c8600187230e41336e337844a882301cc2084759905e1d62208c3e50a361924208440b87661c6207bc61907ed01ee028805300aa013c026807b1bae38347248e390512087483e8e8101ee192c74386eb1cba0c1412340f7a0fa3a0410e9081049e397418786eb1d0d01f6303822280f703ec0288053009e01341f2807b19b637347038e090512193407b841120a216d41d6820c80f701ec03c807d01f6014c027804d20f6102c326906f210238f4841907d210a377271ec64d210241bc1448e3d210b376c37a8dd2a1030874840506f87ca41ba83dd0611c6938f610e864d0512377471e907aa107414432683e501ee06642085081860a093271ece3d049941fe1d78712a0fb0874320824a85770aec1c0507b87ca18fc207507985660c4a83bc04702c141c609681a09c7b063c514440b809a102c8388e3c88170f942055071809a41c471f83e520f210443249076a0f301348388e3f0a3641de3748e428e9b20e43a650758c4e01241fd47b390021eca839c8390ee9102e287840aa0e318fc834506f8a1e103a3bcc12f07011cb63968778815f07ac057506d850e0a041c0506b87ca102a834c3e50819419e322864d052d41861f290608e6f1dc42e18737101d416e2d285ab183d1da682d8768a0cb1244399876ea0c7093c323864b0e314186326840ca0bf192c126505d843a093a3e9c7d320b72124401505982660e0282bc3e50821415682285c2a0a70f943268410a08307948205051843a1934127504f87260f5281fc1e5207d413642487d28f6305343d8874f90321d3a825c6ad0d891e4e39b8792a09320e43d750478c9a09323f3c8490fcd1f5e3af88048e671ccc3eb50459fda2012821c7e7109220ea3f7c80d0fdd1fae39887eaa083167c81fc39303f140f63d988010eed1fce3d788390fe540ee35f838d0e0940e63348680a06f18f432e5035a06a1bbc3788e60a06b398c3798e988ccf398c74c86ed1d51199633285e30ccd40ce7338e9f0dea3a9a818c7351089207e399881ea05f3fb480ec38b203940b61a58764a0570c6c80cc37b053d3ffe06281f891c3087c11083808e1f11242c142ad8e1e13042ea85cd0b36126c38d82ad1ffe2ff480c88e0a053195c35150278dca1b8c74c502584aa38ca811c063012e001c078502180d603c239cc7390f2a0bda80fc399200540762cc86bf0e09133e1cc84cea0371af45dc5019870e16645f8839906520eec3d0872f107a1c1435e8c0ca02f1e843afc83f0ebd2b867fd83ba91c32ff47ff88e115c20e24194839907761e94399881f0f461cc4416849b154e195c80b86bd15e9405e37b86a3200f1b3c344871891c3405c0d388e106a20d047308547181923861c481e5202a0e540fc81f7017a03140a988e10042401c076820ea02f0e2451d81e5202a40640fa8469018a160c8039017026a083280cc1e5029e055480bd007041a083c0c280eb11c2008280ac3e707d2160a809c52f09a2139a807c4d109f53ffe5fe8fff0712401e4de8b271816403c8035011903a1a92807cb2701aa302a806c3bd20173fec383500981aa3faa803c5ab1fd540161ce86bf20070ef47fd8704a00307842cc81ee9fff079c107820d0332314c51d8c0f068214ec7268e61051a0c2438c4ffd866a1afc1dd87038e063fee7f687a09ff30e540ab81f69bbf07e40fa839502c126661cd83991871140611b8e34899f0abc17b42ad855a302a245c5990e090ab64de89990d121a3438c8c450d9e0e246ef81e7041a083c0b3806b01e602ac0548583099e145c62b85a71ff230e41cc8329077e1e7c39c87950fce1fd417b8501055a0da4157848b070230ac2b683950b322b2a7fcc1e7041a0c246298a4d068214ec7304ddf9fea2cda4ccc99917a5314e0f38187041926664cc82a91ca526664de870b13322ff25b2c6170cb926661cd899916b30e241df499981ae1e943998749103e04142e386a1016219d44cc86e90dc633c474f8ddb01ea083403580f3000e006c05584811393188c1fe49998552395a3bdc8370ef51c3e2608b5913d60ed41d9870f133203d44e480dd1bbd2d665ac83b507661c3c07a8c53166e2d9406b8ddf8d1a377a629c3b71fea314c0698ff7855237427fac0d50b5632be1c48fea96b31c6c1da83b30e1e32bc5ac8c4501aa1a346ef80f581ea003c07b47a98e6e1ea23c6c7370f19206e13e881b0f1721243c54ff3825a00827f8c1e7041d3fbe3508707103b20747f6c83f10793fae0f1839d077e08147f4c79f1fcf21243b44fe58ac612523b2c39107a11cd639a87648e8b1d7c41f87449fc712ac7f0c5a30b850f0e2fa85ed03ce08340c481870dc107de0f281f687830f0c1ac83c09fbf07842c6838703dd3f760f185a5073a080a2e3c68d0d4517162e3855f0b89) (ReplayFast.packedGroup 6 0x854120440787ba101a11ec215047900ce21680328f2f1eac3cb47718f561dc23b3c7ab0ecd1d2e3d5874a8f1320343c447d9901a202a3e8c80d0fb11e7640687d08eb720343ad472b8f3a1caa394c8010e511ef640087bc8eaf20043ab47cf90421f3a3e2c8210f891e1e41087868e9320843a44791905e1e42393c83f0e4d0dae41f836a8f9720fc3e5478f90921e3a3cac8490f290ac640c82b08ff320644134445904a111238fc8370e3d178640b85e08fef20542f047f5902617822b6c7ff0ad91f1e3fc856c8f371fec2b6478f8fea15b23c4c7fd0ad91c9e3fb856c888b1f1c222436b8f360daa158c78f056109b63c4826c80071c9c00147258e4a000a38fc71f00051ca639480028e571cac00150ed8c3a43b28aec5f50d01456e3228408891b016c24651018b3a42f2306c06122010bb61f282ec8467086c11942238c1a088a857c3e9215d3dce0308f7299b70f9c66d507b8b5641ea161c25f05851c8e1f1872281ef0f8c07b413783d204da138c21f04e1092e10e824a84930874124444b87ce112a0f9c1e503e507d60f281f483f707940fd4231843608c2116c21b045908be10d822e848f087412343f987c60fe215ec2210579135e1f484d68457086c115420b83ce082a108c1e7042108260f3820889170e3c24543fb87c60fea1fbc3e307ed0c3e038830e8cdb087c336507d80da41f2841c3af2105414603a9050a0eb0f8c83a515986f60ddc189515786a60e441aa5155804217c41254dcd822237328a9c17f00414546070802085a70b4c1c0514f82720762875c11121f500ce01990eaa29b01a48a5c64520d10c661f2850d0631444e30f91128f0b1e743c242fd85fa0e02207c03d081d45261e68380a0bf001c079430f843a0c3c82f5147843a0c1c3258248849b0874126824b05fa41b2343c59f0d0d443610e910ca1bb192486e47df907e1f7a875c3db0c0a43aa8a2d017077144ee1ee913a826b1abc2c1813509ad450e03a9052907304c42c143f187b60fc211fc215047d19b63368838a2830c141aa513f81fa021a127c071043a0c3c1275047843a411a89ec025036a022289dc4f1080d411e1829046a27301bc82b510d8c964432899c129035605f2887c1cd2265146628c910ea26f18fc206c3e500d2103289ac1cf226700e404c51318c324412897c5af0bb51e66424879906d518c61e782a8811718f4045448d8c621234202512d8bea1a4a895c1cf00720252894c21d208d0ff61f183fca24f197c892c5e50d25448e1bd82948117022c370512184e60a9288fc63d16c944761b882948ea320dc3a8511387c6010c889511b85060e0288cc2d7059a0e0288bc3c905554456094817ca0fb0a2483e50f1a1e21ef2889c47707f5444623a846d0b05443e289858290730a0c0548270902320e440885e0811b18fc86d408b8bce197a000c08b00020232886c3070499442e1ed802907e144263348692a0e3070c838510587c64412292c5250cfd42a630a91028f5f42a43d75107842a18dc179823ea20b011c1fe51038c82197a880c2150c7208fa87fc21d049943f61da85b70e2943ee0e9809aa1f30ed487bc5b71c1127260028015139143d682487b8a1e71b843218462a1e320043c150ef88ee0322285c50b0a0e160a876c6810a4b17d436245238a4615dc292506180ea4182875c4db07e143a6311909ea1cf0f8c4e4473f90021cfa207c1c900ca026218cc64900d2103a18bc31706ea0c62872c03702164302161c21305851dfe3bf8743904a1d0a871c009000a066a870c005033910261f284088eab20643aa42ed80de1032174c2ed06de0ba2823c075208d437e0c485b50a4143762868408a1b7186432e50d987122f8286bc56f1bf30ebc38a41a3834637e40da8e60834706cc0dc8dfa833f068c008819ea1ab435486b8e2f04ba398a86bc26104c638a286acd351a56097c69250d39a2634e41638d24a1a3086c020822aa19f0e742d28e488d9b0d0c19f8a5a8d931b342f386c88d0f005c05e8dde8d0b1a1c2f286848467189c119420f86e60db42d8820e86030c041c050cd8b5e175a865c3ab06214326096819c9eb33d547ac86951ead330e25784bf0972330a863c61f2071088e109802d044543160968160a187028c07750c18146032285fc8e107021ad415e4f299e4e3ca434a8f24849f192c12750598e3617721ffc3e30b360ffa2efc3a907a9083682c820c8bbb177c2b785dc83f307940fc50bd8b62175a85dc0a301e11ede02a87b6a173004c2ff4fd182063a4a7b9c639080b0f742024f639ee61bc43778f629ee73dcc37a8fd0a16f0f740308406a16b0acc1c04f5d8dce1b947ae50b3808e0572858c77b0e7542be09a850709ad42b635f86bd13b142ae04387758eea42a641c873c8f6f0f7420280870f6e20dc39d50a78022005c07850a5895612fc4d750a389c6428642087e1905e1f8284fc3e3007a0ff284ec6e31ca9426e30e86808d631ac43624c93865e0d04649509980061dcc41b871ea07b084c81e8226a12f0e6c1de483d870e0ef2416c8410df21cc6398882c8e5f20f4397882b0cae1bfa84ac58b0e01424e37f882b0e5e20f438043ef87b60fba848c8370f6d423e7138e4f04aa38d2846c213044525f6032809492db25f44ba817912d9422e31d865ca11333e467886e919e5421e1ed86050852)) (q (ReplayFast.packedGroup 6 0x1884340447188e20fda203c055080d4b860f481e502b94b7e30f847107f54b6e96d8222a5bb33ac20b8cf2a5b71ddc39f8000a5b3175426152d78b4a4aca96ac4ed05de445602881a92229455610e9154a5a70e741de52d182da080216dc2db04594b3e2c5900ca59b19bc2c152cb8326065c01052c987c60f9c23c52c7875a16d40cc8e088d9717bc2f186caa58b0eb40c38208a58716d40c4820aa583124495fc7330fd94af62da81891c114aee1d6819504114ae606a84ad040a4ade3b485c48e971d2c40752b58afa15e429052b3840a4ac63b485c0a55f3e0c6c984191f314ab62c886c30e12428435852ab8a0a160a358c4d10a62139a14ec6b105c50a6614e837705314a361ca928ca55313443c747e58fca1c1a949c6dd25254a9e1d98716a54b47d493752a39fda4812950c59d1ff14a7e06181f4a53b16b42a885d6a5370ea438d92968493192c12452998b1640ea164c6c3059127ae25589eaa48f16741c981f707521c6c2d7924707a54a5e1c8834b07a54a560368246a0a710448298312a4d349a44205293831e0c52948c5af0bb14a3e1d282a107a14a360ab81f2a517188411751f784fa47dc24a52278272489a93bc3a524ed4a262ca8706a50f04c4942c6b309ad47e62ce91f9225d4a0e416848aa25f1c6c897527f816249fa940c071048d49fe09c81f2a4fb161c29f85bca4f7030c82052798a8e1be293bc2a1205949d629f84e6a4e70eec1b082c8a4e3110c22f526f8a5e1af437c526d89a214bc27d526b8b5e1c62934c7e109cd090e12190caa4cf0244093518987464622932c8472409491635f9244a4c70bbc11b832d1dda490c7b352618fb220ca92fc065012d4976260859b0bad496e19883baa4b30acc17352578e66125292ac61f07f91f963c48844899f1b4426747938f261f92929c2af24a31b0c917524f8b221be48fa8704a49b1c1c925c79d08b149262218458a48f07442ec5245855e48be1c6922ea487191c12452418b3a07da91fc0f51bd948f625085c6a47716543825239871219f47fe523784a63b9a91ac7670fc948ce3d48834a46316ac06e8206a45f0b243c888410e0948b632b86a4a45712e433e90110e0148a60ab82e6a44f1adc17352258b5a15442ec522388861252910d03308fd487e26385dca43b12e471c4c818d7a1afc640521b908a1f642de52198b2240ea90bc6bd0e01485616e86c8a42716c462951fb876247ea908c5350b89483e3248408a41b05040f7520b9fda40ea904c3a90e360f52903c5910d7a1c12902c6bd091544b687986432259480e1d483d2a4031f8427151ff85420e941ea51fd8b3a45928fdc0e9103147e638d83a90b3a0e4c0fc811b07a919063208248a3ef1e343ed51f58e6221028f9c64908191e763ce8844a3e321048f7c7310dfd47b622585828ecb0e8c1a28764a3d7011411551e98e6612428f3c61b045947962ce903ea3c716740fc51e180e641aa8efc3a306920f4a8eec7490edd476e0e090c8a3b300ec1174ff380d63fca8ebc639047904be09782bca0bb01b482e51d5804e1cf403dd07300f90006044807b00013dce25784b91ee5474e2d78714a3a301bc8a5516b89c245aa8e7c7330f352036036880ca39b0afc11251cb8bde44b28cfc025085e467a8e4c041045d3dce1f790f51ee5471e2da8ff0a37b189c8de51c58fd213da8e1c04307f119c63388270a38300a4044513f8046013c89f51bf8a1e414a118c2db046146f602483fca377119423785098a12140c2c151b9808e439a8dbc2d9046146d630983eea36718fc17651b185660c528d7c633047946b608a80f2849b46ac8d2824c8c9b193412551ab85aa08aa3a0c71f016f1d0405b497d839225f28d4c03b012d0bc602e82f1047d469e2b78520a34b178c11751a3830604da8d0c065038e02623dac5770bad1cb63da872d0449467e26d83f0a33b186c117519b807608aa8ccd073064608928cbc069012d465601e8096a327018c049519182ae0e542cf81f6a31f0a34079518d8c5e096c11e518b8e7a41cc846448380a6096c89e447d88fa15cc241505d8526191c82e5151825a4544864480d8526203289dc05f227546261a483d0a30f17048c2c7271009460e15982e2a303192c125517f8ce245f60528270a2f70e9c1ea51798c2a422a843c5ed0d05114e2299086a2ef0ebc1c0517586e207e28b9c2ff034145c63229056a2df0ed48b6c5b71fe111560178454a2d7183c1f8516982de101a3a1c36d0635037e3a180dea2cf019c04c5165872607da8b1c3a704112ede2438bb6a2c30ad409b515f80ce025a878c9d7066a2792765c2b9026d205640a8ecaa137167c0fa47438e861c92831d0f5080d40d62db820aa06715e42eb502b80ce204a7ffc5b104153d76034906a9bbf11240574849875640aa41fc79f077920de3168404905f3dcc413d0f10c19115622a9086904b187c1fd48218172008240cc5b11fe1205e2ce81f48eff037c3bf823c902b3b3412c8ebc90270a2c406c64704951d3e3a7800282cb16340b24135a02a04d2405c1e51bbd2006334909a8fff087483147fda06a40ca3fdc6e31eb901f6109807c83df07840f741ff83c607fa102c1e304091eae2cf8ffe844f084c1134225842608920f8c1e103e10fce1ed83f2899f0c7c267420783c6081a101c1e3040508060f182008483) (ReplayFast.packedGroup 6 0x49963b39264a7a7195435153d189ae160a9e7d3cf04ba095c71253cf9a4e094469253cda79a096412b8d34a79b38fc1318d269d3b3a6c74e86951d313cc611b8f3085a30b441c053cb897a041a9e4cef31ab6097476453c784be38929e2c4d725994f0e3a48106a78300240d053bf85360a5432393bd80ce43fa798c32d1c6d3cbe7988f2d0d2a3cba807c531201d4eee1249051048e01c429153b99a9a09546d343678952041a17ac399064e0ef213bc27706ce0bd29dbc71d1cb10c4e1458312a76b0e2438253b38dba1c629d8c6910815332625c8cc8a75f195437f53ada6de0fc29d5c5a91fd54d961d783470566061c97083150c964d9214bc3b30d220a5c9d4c64b26553cae07d8f2aa74f195c72753a5876a1ffe2db87fea747034c7f553a1870e0fc29cfc6890d9e4caa9cecb9701a62c729cdc1cb1c114e661ce93308d4b19543525397a0c2148a22ec4b307da11729cac5710afa12029c9c33f07814e461109356a71f1c1c9c6d03120c5454e0c29152a6a30e249a883bea717018c04b538981f64cda9c3d36f200145b61da80d122d9497e0ef925f03b14e161d08204a70316641c7938103dd4d7e076935ea7071c7487e524f8d7a151c927531f81a60e8498f5365a5c2061c9b2824aa70340c4245537fa6fa4a32861d0c3000a43029becff101464d0a9bdc07104954de62db8c52a6ef3fc40549342a6eb1b14173537382a6056c010537186820ca4538536fa02e0efa9b6cfe9077d4dae1df93699fd20812518c33f068228c298dc71d26354d9e2249342a6cb01b481a47ff8ffe01b48b651258bc644929b1c4af020d4d861bd837105c94d7e0758020a6bb0544010535b983e0354598535985ca0b9c022822e8eb71d6c3d35357856a00829aac3b322d94c9e7f68708a4f31af493c46db8db64c9a359c1530041144e20585830c921acc28986e0a6a701048ce4b7381a245b45b953518f424d3e7f692c0a69b01b487f534b83f207dc01f90c0a693405c1e04dad820636b29a3c2b707014d162f385e30dc12dce5b98c6501aa2d025b9c0d301ae2dca9a1ce091fe201ac0795341802e068299fc06320694cf633e8eb0a67734a471a933980ce091a795c4c919863caa99bc71d266b0aac72c5333815209c2998c0d50b560812997d0fd227a033a996c2cb07014cae2db83b50e314ca634885fea64f1b5c2ff5325867e2e82991c4a324e14c863d483bca63f16a4102531d873a081298dc2a91cb14c663d483bea62f0eb41c0531582f24c4e2d48202a02319f425c9011251319f49445311867a0f02987c157072a07ea97dc39503ed3dce25e8f7285f7105c17d414d80620532319c0590c654b3e1c492cea573168c95c52db805a4b6a93ac58724e91a1e0038686a2d7168497d46118c2245aa202c05508094a4e1d79292a55b0e3495652d18b524b42914c395245148361c5920c8003008c00044838872120a8c7c115231d45ce0999172a1df010c87742b184320ac2136c21704d911161ef8444a0c70e3c83151d780c2475a8edc06523b546fe03991bea1bb0f9486e4ffd874e20627b1c3891ff93d867b186e30dd61ba47b047ab83ca1eaa8dac623236908ce0248232a61b0e9c95e530b8b1212d42e15227871e16643af8fed03de489c24553098b22050c1c781ee9bf316bc6fc43f18b2e0fc2983c71d019d4c162d0858d0b814c0e1a083c09baf375c10151dd840a4774083474f813e00ac3a753018b5205b410152fb8a56403a97cc4430b1e15b2970c187075a0c42960c389240d418e2cc81f08e77167c0fc43f1816a07c217dc0290c0a18b417d80890e7a1cec824909107e214bc20342fb8c5a00a430285470a76418c1f842f985f60d8417c528b8b4e134496084f8829b1374163814ca31b014c8c651b5808e0fea292c61d0a4945ae163822488e3187c238510d800a41a285ccce919e21054675472d8c2600d439650898c3e427a396d16b058e1cb282ac035236a11342924d05802a42e20bec7730ea205f2680c4870f6d33fe30283ee99fb41543834cd980824a2a16dc2db19e9335e66b8cfd19fd335e66b92fb19b133ce81b871899ab011c9704cd399aa334c66c4cdf8dba0c6a66eccdd19a10b6e8448d051a0218843328cf304b6098c66f8ce5221a0b6c67c86e319ed34066808d04a1133414002928b1a0134168448cd09a0733941318cf29a03199466eccdd04c233ca67fcd0504c233fa67ec26325f1335666a8d0304a6340266ac25b04c233f2669ccd504aa334a97dc25f04c6334a97cccd904ba34028bcc18f03b142a60e08092a11345e484490a919bd42268448ce504a24c028bcd08919ca33cc12f9300a1134bec0e992f922f244348549088a5f3019c8bcd17925f24c0697f8cdca2f318548bc903706f215ec38c52ff80764a2a97dd2fb0b0200f42ba803719c64bf423d8684a5fb047404d52fba5f60262973c1e903d64b9a97dc0672516199466e92f999be0954679513d8c861a4a3d7c7af227908c63128230a5ef047426347758eea0b0a97ac62307ed101620c8404a15700dc04b508da1564232979c28d01e91dfe12980868c6709d431984890efd4bc62a88408a5df001407c52ed8b320e3c38352eb9fd20ef2326c0750c994ba607386928e9f1d3c0a652e78bd217ac01052dda5ba33a2956c14525594b9631e8718a5c7))) (q (q (ReplayFast.packedGroup 6 0x3c9a04f458bf617c43704935802200140b146a58b5205e410345ff89621a92180c6c91e0e3d1213fd02f0a020ea413f839307aa24d49ad827f072603ec0f2893507520c042ff8de4a0ff43448f581f28bff03d49798283214e42fc389430184fe0e4c1d483d501f609fc0f2893507260ea42ff90b1060224d49ad8de486034bcc141830120fd42c61d4827f07260f5407d82a486170c2c83645df8726177a795d18d2162120a783c6bf28b117fe13f8393240503bea2280ef0bfd29c6035819c92ab0c341c0493584fe43f406785b7076a190c8ab917b22de24d462992bd0dc21ad44aa839519360d3c783493584fe455c8bd83b50b6e382487e893514620c24783495583ca50b249ad15704fe45ec2db80cf0d1224d41da93e303ca29c47838351072a23843598f2a926b2554a298934861b0c3499a515781f6455aa05c00728154d8e0e38e089a0b001c00280f081df341400d80eea66b04cc3a2427f84fe40be07d93348e8b1ad415e427fa8521d1407d8ac31cb2455c5988c1f04fe0d245fd902f0ed6349a13fcb8d0a0209fa8abd43505491d1607d8745076e4cd23a2cc0722ae14045f68b8d148a01fc5618b31183e507c3a29362a2af0ea42db8e0921fa518c3ff943522ae0272a31c3a90b6e382487e80fb054a02741ea91578612455aa30c247267201c40ea54558b3e0554a2a545f87120c7c90c8ffb212d51763328eaaa8b70d3c7354b0782822c1aa2cc6bd191d09fe13f8e6aa8af4b8414492c4a8ab03140fa545387124872a28c3890e0d513e6b28d6708423582a26c6c91d714d9e2bc9366a2f70e4c8bd544b8cfa3062a18c333269248321c5c38b2861512619a83c0a88f394472986951c9d511600c801301dd1a2e345864f0d45510e368852f0df150ce00b801101e50fc61c783f09937326ca198c7c99370cd41918c9aa8831b0c2c88145245d4eb61c393aca87f1d7ca114b07828a2c1aa1ec38d251150eea119031243150e615c8314a7d316649f45437a86a3962968c0d525a150d6067828d22dd4ece1d793b2a8670ca46395371875a4dc2a00d4010ec150c681787a1285f0cd41de5001871e4002a16c381280f0a44a03542b819e43f48acc3c322790d8e140915884ff0ce45f6427b84fe0d8c13d54298a022fb2a13c6170cbe17bc36354258cea11f29f4d3e9203940063af8fed20020b1424542c982960b22a0fc599283d508e1c58593029607ba928c59902964942a10c3990779507e9068a4487e30fc48189288a62b0e7c98a541d8492490c38c541b84c23db29f4c8450e6a4832994d3e91cc50106020803f05c51a3e3479328a783416c9e080c8a83300140ae511b85ce0114172505b801e001406447478036003406345018a02416c8b78747260e0a349db4747a0b614048b780d1076216dc704911b063a0d2c3a347ffa2de0ec4a0c83d48e8f059c60f8a450ffe12bc08387470eb206f42a38c22a8330a34067511ba2364e228e4c3952391446e280905b0762079c1c883d128360acc88d916ea7ab503401d82e2a0b74e2482d834527aa29145c6834328314f561c8905b068a0acc5989293184a16a48e48ac327aa489ca0682e30ed600ec0ea81670402035460f51c982ae4724946505ba0b64e22a09c6572826481a82dd41b06961ffc82d541b97f62e341969419971a195c7318c230d7a399ca0bc6170d8a17bc32f54158d0a3ac26adc2591ab5504e2a391dd8d7a47c282dcb3117f6416c60f80d5095e4772a08c5f50bda1b82a07c5b30e3150361718625045d4fd60ca81910041373e14d80710529349e1cf9330972f00fc02082e885370a6c14a8b738c8e43fa280d3f501f614041a293368a0303ec98d83a901f64fd41528b9716e614045ee4b7396e6373a692cd351a4e09546924dcf81f62f7407a8bfb1b9e08dc5c6540b800a03caa04c5b72685501e05486708fff291403f8b8c8a030e9c5fd8b8d0ffe1402a02c547199d500e26a85828edb1db4a00c75903751ace1ca81e50b3e46443d586870d664bea4aac1e5202a167c4aa51c98c4a472417153ff9076481a312c2e30c4a0b9a9fec6851ca14fee1ca815b05d201040f9531785664c5a9acc2e50c424d629fcc54507da138c2b58458a7ef00e40ae53f5a71203ec1d48391054a0f429f9c5a7209a1f9c24a856b09f54f5609c93d518454fc67fd83bea7df3fec24553eb874e3fc29e6c14327a94dc62da81990421355636884d10a5e05e427d4d5184be3b9a69fcd511a7e097c6aa5295a52a460418a52e5a79a34ac71b825b1cc548de2db90148c7718ec9724ecd8da213446ebc5a91bad3af62c993ea9a83350476692371acd35066a0825b04c23af28eec39f23b929c69b88a7117694fb62c9838727d7050c0f753e984aa38da9f3c06300ce0a529f2c18b048528c65188bb5068629e26a0cd4104aa353a358c1430d6129c6196834314e10fc61c783f0a73b0e3c800538f8e924d8e06a9362a677105c6c3529585660c425cbc23506960d1499c8247252a01c43ff8b97267637449ce80d300fe287299fc065267d310e1c78599271d2e5e5cb8c4314ae2d0403f816b1a354f8e704806b1fe14f8604993dd007207ca9efce351ba209d472953dd806e024a9edd0a10e0133ce8458cf2a7734ee46ad4d039a0633429ecc65f211618f438953d78cca37729eac38f2002) (ReplayFast.packedGroup 6 0x174c6749014a9db1cd4a75c139273953a64318967a876259aa73c3e31cdd39de2e885cb202925361c79288923f0e441ea486390c6140448f49478be217a432f493d895612d44a649399272127c49e49418ebe3fb49ce84e1091521e64a086bd10f225042f485fb07c6122c4228735273a1b1473b8e9e90f314a4621893910f20e3c2fb85e90cfe19f4a678cf5128e53942e88eb0a9cb16bc80a4879a9ce251443c94e4a9cf169c49e48798aa221e49e68940a593175467d94e898874b2462194e7116e079ca7494e4a9cf16ac49e4c439886166ca72c947284b168c49e52c9a84a126c96494e729d253944a354e98b92173c80a54e7893653944a385d519f553962cc85c1296220143af939d09c22502964d2c9284b16641f18c430b36251ca1285c0a5934b244a385d529c54b2624d94b10d7a2502621c3e707c64b2423d86750162310aa71c3e31cf50bf618182fca10f178c8434141828a05045564aa3973e2a8c0a18a22a9c3019c88754df809e040421b8086a2d31dec8489169047d423602a80272119182e2d885d887df182c1f754dda9ba3a64745841d1cfd13be2778e0d09e63a1a277c4f109de385273bc4dd09b639da84cc12921315376a6e8e8d084239f2a6ec43308363a02a6dc7d90b8153662d784ca977b195c32a8bbc855b0ab42ec51b7871e2b84976510b83a60262854c065215142de08e917680b7016c243883687df00bc1f741b380aa00940d9808899272ee43618b9c808b01148db4a73839e4bf2390c6050862442a0b4c1690e4129a66498a69065229ca413c827216d535e0118103010d0fbe22b83eea38310c48e054d58a1e47828d4c0672351534e66d8582a9a3057494b8162a99f12d433e8cfca99b0e4c0f94e259a4a098412d8e24a803050ca008ebca99712fc06994c6a9930e742d28feea98f16942c5941e8db70eac36d54c581aa12b4a14542186525082a5ec143273a1f5ca5e503d8b620e9c70446138c2640f21bcc37d06f20c42a61d4c3298a3e9420f8fb6a98b108c21a8f9ca987367c6cb841b1b1d4f269e4825704a235327c3cf871f3a3dfc2138fa49f0f3e1c7c784131f6d3e1e200841b1f0d5306061847c8eff009c3bf50b78c7242da7c3cf87082a3e72714ce291c6e094c69554bfa6de3f7aa5ec52b260952ee6af84151ac152e6a4c90aaa96f52dc6a48d7504a2355aa5bd4b704ba095c76254b79daa094c777503da07a0fca4f4c4bb097e27a2a0cc011283152d62a585c4a96705ac1cf8ef4a96316642de904509155096402875f1fda418c97680b12849113e41693b486bf14fc35e859509a2168493e8803100a1f7c7f684e30e0a1c041af844f0f1d52be1d885b722de38240bf935ea95b207c4044833877a38f42e247ef8fde20ca31fc63f081152ae3328e8ca9530bdc1ad83baa94f12ac4c6542f870a50baa52c5a10a6a1702934d2190d8649a26aac5a91aa90bee02a82fa8d0f079434346a5873e1a92308c0310c21462e018918aa3ab096c8ea50558c3a41523f2c3890fc9498e1399262a2a301ac8a84cfd8b1633f2829c07320a5405e80b906e9afb35f42148d98a93f527c4a2852b1281528e0c08136a943003c00280cca93f14cc29e8962a34705448d148a58d7a22929adc0d326b552761ce9300907b0e7441e538581a64e129b0d1b526c1526e0399056a933003c00280c69b5736ac2e15497886e26aaa4ac30f0a3935be6b684171add3d467a584191ea12f1e5e38bb90a562eea5e3c53d0a662f1aa42cf771afa52146cc54938b8a524671e83c0a91f005c00480c8a91b34a4727825b1c693e062188f80a62f079c98b548ba6e607daa44d2271009521e1c381f09eef3ddc7c484191f3d521620b8d889eef10942188f76a34713548d1548396220f02a40d07507ee1c8c31182e8a8ff185c30d82e4a8f751ec1fc547d8a6a14fc5ba547b872a056c02181f2a8f34d1c36242b7856a0adc9e854778b3e11e2a3ac38925a551ce05a8a8ca8e3030401051a3856a468a958c5a5256208029aec39d077d4ca69948e28a6834cac1da84111c114cb601f935c9f2f4b0462d4d119f2e3ec42128d9096234d0419f83291621343e6888d0f265a36ba769c54b1da54cb607e8d308c67027c12a86329a1f03fc0808d0ea2ef01a48d44dab8ed2080a688cdd91b56040c6884ef58b4a4ac41014ed9873a4da236dc6db0e313b4e29a853f15093b0e01d938a9d830b549964d53856645da6a3c5a10b810b660eb82d903b9350e5128329144d34fe6a38d531a8609541308d3e9aa7351c13182591a7d350e6a1825b1d7d351e6a38d5304a2097469f4d539dda094c6b94d479da63b0c12b8d469a8b3b646a2825504c2354a6a2cd4504b63b0276cced91b32094c77a546f8a223822a36c6230d8936b60b68e109abb392c6d68d289a9f35747728ee704c6353a6aed46d1ace09646ae546d84b6095c782546b8a6a14fc65d5469a0ae17bc26b5467872a07949abc8e126ae0e02a32cffb0781518e2f785e30d8951662a5853f14314fc61c493f127691cee061873aa8a74b041c48ae0a88b12dc594542d8a7e28b2a14c5a5073a507e2e1876904094dd61ca81e50bea4ccc9a3535b87424b5a9a0cb13065a2d4299ac571026d4ace2d2839d25654bce17386ad240718949ba51578fb2171285fc54b0df942c62d084f6a05f)) (q (ReplayFast.packedGroup 6 0x17ec69f8cd306920d2c15e886287cf0f941d487171e8a0ea438943e391ca17a42f8866107c649ec44586591c9d0f8e08788790985043e087889907c60f9c3a3951b10f2240442b8e8b0b66527a1f3d27b29f90f8e08785f70bd20f9c1f194f51132043c2cf8c42913317c42f4866129e5149e2a585c087d30e4c8c4410f928e17dc2f48683021e17ec47583e91f72149c3628fbe8a4f1bc47ab83cf1e4d0fa62fb85e90d060fa2087c8790a4d0326006801b021e032243cc3e508c5218e1e283c90542540a3d8c41d086e35e2386c59109a2051493446639dca095478245df9b0a22646c743f381d221e21f2c09507e624041f2885707e624041f2849b0bbe218c1f383e31289177e1f98901127a0f921f9c3e509361ec42ef809507e622722efc59b29ed149e49e890087cb0f944a04481873a2d621f2c3e50a4e0f9c1f185df0b3e120423c951b018653622efc8eb1d610f9629383e50cc61c342ef85d10e39177e80a8cf511d6079491b83e707c611e42ea890125ba177c4954899882e369a2efc899299222da293c5f70bd21a021f2c3e511410fa64758fc087cb17dc2f483e707c6177c1f2868128ed0f963d883930752198c1f2800d07d2006c2ae85530b6633b406481f3038a0744293870b07a533b61c985f70be21a4c2d9866307ca0fa48ff928f0e164a7a2efc7b10bbe546c26145df8bee17c434987b1072607941d48663003e17ec2d9870d0bbe0a8414284c90702155c8c891df0579177e38685de9117025444548a1812a22843318ced0cc614a4344858b0b4616f4404881f2052222a676cced12014b762f885e907ca0f8c32e92dcaa2f14fc2e247478bee17a41f187470d0211f24a2c59f2a2d24e61c983d08cc7198c49c89452a3653f24a2c2c51202198c2d9870d128a14d47514939858a24043318939058a130c2f885e91d1619747468e970dd21c2c74a552d873a0e1c1df552b81d245baa94c3892511549e1c48e489fd352747f492d2a9e753cc1f283e31cde39f420b8e8caa0717dc00d8271070153262c68387299146162c58389299136b61f195031cf5310e2948c431131215e25f84bb10ad258e25a89e892bb10946bd45bfa30a16fa42fc85f0a6e36b242fc95d10be258c06a85411bb554969f988030b79548e3e788088fa71f4c2de55219c7a0ef2a8fc49f0b855436629950ca46f079c91b520ba4162012a8ec3b50b6e006c9a14f458b663d128e3c3e507d214a48e38ed2aa3707942cf9014aa330ebc2db8e0921fa0c2404e5321868a0f4a3b4c7692969498693086fea46b164c36090129ea3508c91a84e69adf35bc7a88d72a45f0cd435f8389207648bc42383612641545e061847aa4e31284938551589923a3a125c5f10bd20054006928f0496197c1178d3eaa27167c06181faaa2348cc37f51dda3ba4b02a83c3912a0d543e349932aaa1b17c42fd86e12a170ed495e529f8396149a7a3c59f253d35be6b7842508623d1a31bc6bd2005090631b8240a0070e248015509871a2b8490c49198d7a2462a83c2b3068a0b9a17ac38905e95416159834507460c42a81c3e51d12251c20b8eaaaa031f5c2e254ff8cae42fa48cc6bf12310b9617581d105c953f604a8898a9f712fc2e154f9a79e38a2a7bc5f70bd20f9c1f194f58d0211e2a78cfed243153461d494d08f6307943d854e98fa2208aa72c71b2521538e2778e10a78716b428f51c78b66147a885c3a7238d198e33193c30842442c1f189471ce54f0e88583e507c639b2885c663082a10b41f289471d0142e62ce85d8a0030ec495e466387ca39fc2f885e90cc60f8c74c84171ce13dde7d184191f1939de78684191e35396e7bb8423087210bc7bc4e47882a10846bf4613806a184a6d5c42d1b1533de7388e7f083234ca4bec5a5073e36aa4b3c5e90bf61b12475c67d11d5250604a888e914b4f0c404487987623fc2431c4ab11410fce25088a0858b0b1404a83f311321ec62ce94e487e707942f485fb114a1b1467b42c587ca0f8c162409587ca0f8c43c8095058b0b141f990b919d6104c67643f387e60f9c1f487b110c6172c2e8858290c70f944a394dc8f630f9c1f485cd0ba6160a1f9c2c507ca3a24a78841519da3a8a162d4e307ca0f8c73d8e6d19d2106c73b8e70812b21e41f283e329ea251c04a8e6d1ce610942108d2d1ce20b142e288051fda122c1f981d30de2396a1f9c015001a0262162c09507c60f94736887929ea251c73984251a5a39bc4b38863023a391a04ac87929ea251c00a94f70832105420b8e8d1d3234d48858e63012a02c408c906322561d7c3b38dfd100a211c2e2848b058a218a04ac87929ee105ca7a8947082a3a6420c8d352216398c00a800d1b6200bca7c94fb225625f404a8dfd1c26069c09483f3100a1714a7443f3928240043d883f2a9f721e4a7a894729ee105c20c8d351d1a047472743f39fda2504245860f07e553e62fb85e9089a115c33f8ea4a2170054006910aa9ef21e44a383e5002a00347408431085a34bc73f94f722163972a7bc5e90bf61b141f289471d021bc474254f590f2251ca79c3e507c653cc736841d1ce553ce20984291d0153c61f283e31cf6104c744533b88624ceaa65c21704320daa964c3a12995492e2cc924b25d933b69648ced1cee3a5aa77c2a10ec9539e3469028a9c7539ca7183e30b9a) (ReplayFast.packedGroup 6 0xefc8a293f0a7eb1b8487e53efa7de4fd41ce839911ae484c45553f5a8a623ca9f7c33f118d451635b87a1228a0ba27fdc6cf1ff5113e2c886bd0a5e113a802c58b07120cd480253d98b164e449e7d045294906760ce836128814ed61579440858f0b1c44c53918b164ed29c2d3ef07793b360bc8ecca6e7168c2e0536f8a7e36b29abcfed25314cb62d2854b25c3162c2e0476d8a761db2919c547280148862a08daca22f08740b3816b062e235a7fdc3bd24661bf276cc5a5270923a633e88e887731afc1dc4e3d9d9e3ba41298d6899ef17cc2f5821d0436197c84748c1918233da712c59b244134967128d251c7e094c7174e35aa561a4c067419da4323fec0ce476d8b5205b43b64e2981ae3762484c2751211389e71e83c099a31afc1558e54922b3b641e040938126231a0d8c1b11a65234e005801d0b3e202a1dcc6bd1229024e9af80fb0016004c7138e2911564d5c1dc809310d601fc66888d311b64cb41ab48d387460f2447043b9868e0d2446988db073a0e141dc879f1fce4cc44764e2981f6087400580130442086c71a8e2925c2024a71ac3ad03ce03ec88b88e09c4f03ec10e8e350436389c005801304a6025c694535f81f6002c009821b043a025c9e7535781f6087400580130436025c714532d876e4d5c07d800b0026024c9965357843a086c03b807f279e38a41a3886aa65b0aac69452f58942488a7b8c93d22dd27ae25d89ea9ebf4bd47af86e51ee14bd637386ed1f994bae33e89be92f312fc2558978a5bb12ac25a8a7c820f041c3a585c29af3391c6bc4ecd8a5e3b32965d2eb0405477e007800523bd4b16159834705cd4a7e2c88726a52316c468052698806125a92dc16d0a6e3bd291bc3b101d208228ffc58f27f107fe0b381fea3bf16c44a080e50415475629b85c0a38f197c69f519f81c200328aac3930b3a478c8aa81f6a33316846d64e3d9c7a17028aad03d1fc23ff2805c38920160efa8a9c547068250028a8c5af0e360ea438a514582721d7c9ce475b837e1d6c1de50e1aa461162842c5b110320034704476d873a1db41014fe986820e247f450159fce41ea75ec3870682451475e4ff38b3a4a427a8c59302963d427f0c0a3007e00327dfcff11eaf0db40fc4f45a37a4bfc23e4f2786ae3912450c1a911413c16037906a9dcb3a546f181011a753ad6a63835919f936b62c385c08e9f4e743a790629aa30e249038ffb05e9353626885a109f134062cd84c10bb533b66a986e0801b00347f946db801a1b6a621c00d295d2e6e006948a954700349c84a73801a4d5a513c00d28cd259e006932c928f00349b94945801a4fd24a0c00d22a51a3e006868e8d670034359493d801a4d7a495c00d2595246600691508043003401049018c5e014c12e8027120208fc48c832f0111246630391990e792406029860704ba009c3be878320e61cfc112833b011123de83485ed089523be8ea877e91d73a0474286f11cb9239675286971d192366089938a9197040468047af8f5e467a464c1cb25ea156423784650a1523064608d2f082a34b2460c42f084639b245bd25508fe0fe2457c59124d10c5601e83f8848f460418a82469143009c0288088913b47cc28f48998cfa2f92447c03921891dfe029877e9117045c87d4879895a3f82437c39d070e16349b781f090c712fc7f7485f8752503a171c37b06e20b8a42bc00d017651c2410c00d017e2082429c853144e0cd4511485386760d045cd414182822a8a40ac00921c11d1e1c38e488e27200c40787950f5252a2362c4f51cfd19761c2925a8bf70e1ca1045f781d24b122f8c7e10f9917a625f949287cb162ca9343c586825244a5a42cd900a0b1625f85c4833b0e1419983bc83370e24867410f8b6a0fca078c5af0e21003600682c5120100362dc80f1001a1c746d640f1a84a003449585b90be217a432e83e50e3a3ad475583890d321a5467e40ef875e1c5a064c07f020d00561d18014812b0d1483c401f9c863acc13a8de2803721143ec94b4801b0254006888e802b0d148d8400d81de21e400680c90b3e546c480801f002a006c91b85b310de03c42ab819d10be22ba064c00d10f21324087400d81920794077810f0bee17c42f4801f002a003400d811d0542046c117865f04e24554a668161119234fc1e29118819321e448080c90e2649ec47585e90bf61b142fb868101de21bc756819b0eca2462064c71324f60e4c0f2810f07ca17dc00f85fb00360e9c49c952b0b6e4cac8b78271210a03241c08309299a0b3415e4713821e21e438992370b3e1332389c8791202162c087849b0e26200c4028fe71fda214c45788f7240e0d6499888ee8e27170ca8b85a51181066e2c5801f002a066c8e388d9296622ba331d3b904a6098477f43e784c6097c6a6424b902a198c1288d5081df092c0878879075225041c980ef07a225044b385f10bd2197c006822f0992167c0fb87fd14e6435446440ef84961c4c07785f107ca005400d834921fe0f9c1e780f105311c4e1f2932b0b6e5432077c5f10bd2197c006822f04960f942fb801f002a17ec00d82a522aa5474077908f27be232a32cd03b0a6a486a1f1c6bf2961092e1f18659079e0f34087811d0496232232cc015003e003400d83e305424554087811b023a17a411783e507521c5c9ec856f0cb240fc4454659803e)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee0008e790cca3aa4377872d1d4244d46ff4035800239e401a86651d52095403d405b9cae000473c86651d52095402d8e95023a03f43be807c81fb00d403d407da242475a02dce57000239e401a86651d5209543028f731356045c0888db71bc6115487a805a803f390c759801f235d01362ea802781f6132a000c001004e44c475440459026395a013c00123723adc37894f71cd2013469d80271c86011421294fc808b011400091b920363ada013c00123723adc01381d100bd009e00091b91d6e009c02fc6ef1d41009e013804d1a7600040238cf90e460ff42f1805f084a10dc7438e952376415a02fc001008e49547578723009a34ec029862f008a33e4514822700be11cc232846f026236dca4882231d0e1dcc8b4812d1c29009e0268d3b008a00040238011004e3a1c037907700be1c8c0ae82d71d2a3b9439d949680bf011c83b872302ba0b5c239846f03f1009e00880530c5e009c022800123723adc30184251452017c74a807d1bc601ac70a91690ee6473483b407d80fa26ac07e8db708e6131a03ec0fb2119017e31780270205013610980450002011ca7091a1221e07347218e15009a018c034809b1bc63a1c72b83dd25fa045c74a8db7083a016c243809f005a28a43dc8169105d0116000807d1cd20114719826104aa34eca708e42808b189c02240018cca3aa40008e6900be01f612f94f680bf000473486651d5253cc02f8e87000239a43328ea91bfe43a469d91bd084a06cc3ba8e3280bf017ca7b4075a9aa385202fc0011cd21994754805f29ea34ea02fc05f000239a43328ea920c2390c03e890080bf0004734805f1cae19947548dff0c5a18bc3158e871c863acc8de91bf228640ac1458e331c2a13b469d9051058601440d4812905de05f2000ce570cca3aa4000862d0c663a1a000d4f71cae0854721805f046234ec03a88131d6619947548261000236dc88994b080eb199475482611bfe01d40388e871c2a1094450873d20e627244774231807a00c60e991668003395c10a8e431bfe00c475b90e91a7608c43068000846319947548dff047a10dc3a98e9520e611c2018ce57042a390c02f86651d5237fc30887730ea200c4118823d884a3a1c823912922864b5470a40319bfe18443bb873f042608547218e57006234ec000c8a100023aec70a81a7079e450210ac6651d5237fc10a91bd1c66095424180311a76014c3038007000a010c6db86311d6e18443b987770ef61cfc11e877f227e09cc07d80f31bc518c630380431b6e08548de8e330cca3aa412a8483006234ec029805f1bfe33e430694d711423a544648e148c1b1cf4839822321da3aba303c215237a38cc3328ea904aa120c0188d3b00a6395c6ff90e71d6e18443b987770ef61cfc11e877f04e603ec31841038206232c6f140319bfe00c402f8e57007a43a487581d3081e026444588cd1d6e378c70a804d1b6e184404f9098890746f4719805f1cae1994754807d046334ec01e823080fb19947548255046a395c0298425086e3a1c74a807d000e0014021914b1b6e11c43b9877b047a09cc8d6801e88e3088c238407da5be3abc3328ea904aa37fc018807d0ee61dec11e827309061a5475944838c8a1a4c2f283fc8463074c04c92fd00d23a5420e8e86844f1a6c74a405f8cca3aa4750860d1cd208c43328ea91d42017c69d8dff0c0e09841138e432316120a113c6651d52017c69d8261044e3a1c3068e691bfe3a840da8439208e075c51447858d323a52319c62f0c56390c75980751025183633294af1d51089e75086651d5252a43328ea91bfe3a8402f8d3b044e08c671980490462540a113c055036a10e4012860704c2462c044405f9d42395c3328ea91bfe543471986072a3618cc74386f51cd23aeca9083cf0f721eec3df90730eaa1e1402f8e15038e45041aa8e4305de0954306405f8062017c278913305de0d3c15f8226aa431994754862d007a44ec8d08e14aa3b3a5402d8de28c6754343198e32aa2f418472146338cca3aa472b803d2a2e3a540348097081a03ec088811720c219146f18db71c8618cc759551b807a395c3328ea9084210cc7438e952a2f01a408e8096aa1b19947548ea129520f5ca81c6ef1d6d53f68308e86a9ef46f471948cb883e232a877c00507f923be3088eb68207395c0818db701460434877869b1d5d040ea7b8d3b086e040c47754f79cae018c08891948c6318c475d54f5a1d253ce3788eb6a9b34534759447188e23abaa5fc473238552c634a8eaea95f1bd475054a98dea39a2a4fc00520d5524e053846919b520b62c586bf105a40ea7abc20b041215bc7ab54918b0614242e48554a917002400281a0a8ef486454e4bc58b4616845e2536d87124db26a6c52b1a993b361cf8ecca46b052c91a4e478846391a99dc429267542a601c90a8812b0e8c04a405b883a016a9e0d02f27812e6e1ca8b9a856f0df415b42c9871e0b229a0c5b72681467e38e9082a1ef43dc8cf916ea6330e6c2af8563092a47dc3ed835d263151c6a9085c0a02b4054401546785720604865544182f2385a71ac5f90be638d2812d0251c854da61c3839d0b4a53241df80ff26d150962d28ed9097e1cdaa07c387297d50062d78716a7f3135c8f653ef83960d52479c4ab299122369f7888d10d64f344795385870e4e128a2c599070e) (ReplayFast.packedGroup 6 0x3dfa0cec335033911cea3b8a9088e30f7c1f0872688ab0e3c67e44538a82486445788450ace1f64910440b86520cbc1918a5a880b0e2480f43ef847e45d405743d7829e08fa1e6c5b1043e38221e3c2bf0d7e1b2473343b9a6121504a804303822e0bf613780ae85e30dd480c410b82164f72005c00b21ed0b760058fe085b7002c8ef42d780164212161c00b1ee109360059154847f002c410423d8016215a006c00b001908d600586da8463002c621422780162e6a111c00b12cd08860058946843f002c4a2421d8016250210dc00b0d1d085600586b28367002c49e417d801624aa0b4c00b12310086005802082bb017488341319d9e3ba412a8f3881fb07cc0fa836d012715bc704400b918e002c67b406d8e3a3d02027c59d25390076088916e80270e5439d400b8be617ac10e821b003a002c463866100e9002e00e85f90be6013c00982a10d2617ac08e81110d02002c10e8fc11fb237cc78084891211002e02785eb0bf21a0408b811d11d211f400583fc803b17e402780130bd60f3c1e683c700da1a044638093023a045c00e88e0812717ac2f9821d0436471a00ec58105b611fc47440198cae3be46d082531db9004e46d80fd10d6007407e8131111a0e24455839d077e1e7c3d08fe71fda5274049821d0016087c0098019251205742d5907b2102080c102816702d203441d9829f144e1c2c1ab911682d30874110890312160ebc66f415d809e252406188d2820712ac34680dd263250a200ec01d2a56013a06fc599286100762fc85f30d26033c07e871d009e002c00e888d22de167406f40fd820603f4081813191fa22ac8c284ab11d9040e02785f90bd617f444692a10d8e1a041dc810311d23ab2081c5eb001613041fe94c081fb013c38e8e3481bf043440540938b3a16bc027800b003a176c08d880a81134f247798ed704a635da03ec2511dfd01ee7b68ef304aa3b5a03ac66327723b2412d8ee280db15d4470405f8b1621e202dc0d5195d01662c5921b2431015619f863680a70ecca0040519082211c3c887a924e5013e155804f079a0f244278e6b26be231a027c3a9109e024c4708cfb079e235c672832d118d013638e8eb0808b0cd48014035a2525252013c12900ae1c7a00fc057013e037a000c0011cf21994754801f082e10a42188e871d2a34ec0138e5720c242dc81240278cca3aa40008e79003e10c469d84291d2a105c74380271c6642dc72b4027806a39a400f80011cf2199475484291d2a105c7438027086234ec034842d1d42395c830811d1c8644ac6ff82c30ee61dec1788074806b199475480011cf2007c2188d3b08523a542168ea103a64bf472b402981e6001c0b040278cca3aa43179516803f199475480011cf2007c69d8029004e412467f844d0e4241cc3028657006a3a5434c84531d663abc33488010d063adc31086c1044a38ca01ac01f1a76009c3328ea9000239e4014904919fe11340228ea10dde3adc2928eaf07de00d472b4045803e34ec01386651d52000473c8029209233fc22692d91d7500d6263811b1b6d009e00f8d3b0cca3aa40008e7919f21df43dc8e57004e098c12d82610ca239a47218e3320c23a1c202804d1d66011401a800f000a490c8d5867105f9013667c848d090a378c74a8289022a01b482f824c804f395c3be873d003e34ec0008e790cca3aa430280271d420bec37786f51d0e3adc7348ebb0c660f3c02691c10f5e069c0d78dff1c2a0b7482383511c860bbc11f404d80a6014472190471c29009e39e80011cf2007c69d80291d76009c0d3808900a6014402a8e431c2a46fc74340358cca3aa4139828b231a390a013c73d000239e400f8d3b00521994754864f006a3a1c0268eb30d323a542ea855b0a1e38540288027010d01360008e79003e34ec01486651d5247446f1804f29be021c0268e94806b1ee439e80011cf2007c69d802900aa1014203808709da12bc2ad85d51d29007e72b86651d52007c721902b006a3a8437a8e691d760f3c38e85af0e32102c1819338806b000473c86651d52007c721902b1d66016c34a8eaf00b238cc03391351bfe1cb475b803500fa39a201ac05b006a3a1c0e990eb25fa378c5db8e9480b7007c72186651d52016c719825f1cae39a48158eb300be3a840e992fd0f09017e00f8e430cca3aa402d8e3304be39a4a708dff1cae40ac75980351d0e18b40008e7900661eb4848913b091a38546f181c71b99016e00f8e431cae01668d486651d5240ac08e87851d6500d6a8b801f8cca3aa400f8e33007600d412c8e6907ae3adc02c8e8700d202640e9805e80b3000473c801f1c66199475480351cae4bfc75780591b6e0fbc3d690910076096473491a11c2a18bc89d8ea121f643ac08e951c80b3007c71986651d5200d412c8e6907ae3adc72b888b00bd00d600f8e33006a4bfc7574035803e38cc01d86651d52000473c869b1cae3a5485b811d25fa236474389ab012e378c01a904907de36dc82d9499232208aa01ac0610efa1ee48eb80d7106d007e3328ea900b63a1c00f8eaf0d2a536200fc6651d52095472b805b1d0e01a403d8675003e3a8437a8e691d760f3c5d583c107121c0a00fc6651d52095472b805b1d0e01a401a807b1d6e1df411a91351bfe01f473490eb1bc60164400801e80fb199475480011cf20b0c3bb87b320a9)) (q (ReplayFast.packedGroup 6 0xf742cb81e103c6225445992a11026243436186c91a0d165e2548591087610f449889290a5a165c45990f902ce17c43194597895210f421d8931125214b42f54541887610f44988541112a0784254859302860f6c494852d07c213943ee83df0be21e3a2a0c597095210f421d8931125214b41ed83e107ba150445990f902ce164427287dd0fce13e42f8c5a71259165e2ce84a9087604e40a292fb12191506254843d0876123449844a9895210ec49744f787c20f741ef85a7091e4afc27b44b387c20f743bf44a9a2a21b3c25488a30b320ea40f084b32536245c49f843d12c20f841ee86c90a721afc2a088bf0b521dfa2a0c43d12c224fc29c85af07ba204c9098fa3124e4e6c1918f52896712a4451871b0b5e10f42ac85d90bba166c24d873f129d12a621e846f8e36491c2ac8ff288c3130485e443d88de1b1c230843d117e11bc2a888810d8e0f748a8871b21061444286892702d6383221ec43d08de14a43274461a07a14448a8443d895210f444b84a7113d10f636391f908c212a424d843d0d8e21642cd912e88c312a4363846f0a5212cc2ce91e522ca02c409c8461096224fa230c3db07c20f7c2c784e50fc61f3c33e8460896712a444b849d113d12a623785290952150445188970ab61f8c3e284b28a8310f4363846f0a520f6c1f083df0b3a47948b280b10272150442e858f08b617c42724541a3f21b1a259c3db07ba1dca254c46f0a520f6c1ee84a90fc61f1425985410ee624da2a0c6c7087a11bc29483db07ba49ec3b98854896712a43f187c508de14a41ed83dd0ee6225a254c46f0a5212a42ad88a2895310f436384a9129e49ec42e44a98d8e16748b2813908de14a41ed83e10b22139221ec46f0aa214a42a084a9096610f44a7877710f510f625984a90d8e11bc2a8852907b60f7c2fe8881087a1f0c3e5859711464794058859508b5165e1ed83df016a165c22d45fd88de14a42c785fd0fc6156a2fec4b309521b1c23785510a520f6c1ef87c50f9e10f422d80b1016a479443244b389521504363846f0aa214a41ed83df126e21dc49f858f0bfa156c44b87e30d664792254c54109521c8449b44a98a8212cc254894a8a8311bc2a08551127e1954440808101f6026c3328d348a8311bc294864f0a8211bc2a8852910ca225c3018777887a1f0c396c7df0ab70f6c1f0855a8c07150444b84a9113d1506363859b22ca04e4126846f0aa214a41ed83e10b2213943f187c50eee180c396843d03c61502301c591116a078c301893a8eef12f447146c78d8e10ec49484a712591b1e21d892d08761b1c459846f12520ed440990f90a2243f432a88208d8f10ec23785290aa221d449485ad0b560f741ef87b90f823f9c8269081091e248434493b28c070f841ee83df0c0511be237843b125219543638543125d11be2d6846f0e3642e2396c8670a9a10f2237c3db08de1134396871b1d4639ec07b83f91d5600f421c8d3c8e5b1cb4237873f112d1cb6396846e8e43128c49d446f8e3616b41ed8ea31cf617642ee846f07ee1c8c4a786231c02137475c46c787b60f743bb46b38f9e02c422d467183c2227a319c3e107ba19c221dc43b0c661acc1e087a11fda0e24903894e887710ec31986b306820cd443d92a1121d10ee31986b3113610eca9685fb078222ec4918341242621ea21dc6330d661b1c42c877b097a19541ed83dd0f4a1f1421d8543129d1b1e319877b0d661b1c45d916f23f603444a5890707ba0f7c32a84a70d1a171ca7484928d8f18cc359889b0b321c82319c6c70ef6153443685af0b361b1c29485d709821dec29c85430c660ed495e89608c67217445f863312b120862d783db07ba17547ba87e51f31204e8b791d126811f9631d90da8f8f17cc45f47bf8b4e24ea3bdc7bf0a521dea3dfc6b3126e1eee2d782ad8b360ab42eb47b987b60f7432a84a708751ece0bc931507b213e23d7c04321cd18ce25486328f5b102483585e3000a0fea319c39d0c651e6e28f864905d91e161ed83e124321b0c851463381aa18ca3bfc471238910f61ed83dd010210f23bdc5f3127d1dde7388e99011a39fa359c72d0d651dd622c85f109c51ace1ed83df0d651dce32a843a8ea30ed416b472d89621cb239fc3db07be17e2396c4a112751c86390867d0712252c1ce81e307c20f7c2d587890f4e0efa390c1e307c20f7c3f285ab1276252c1ed83df0962492a38fc38909421a3471c46b387121654359470385ba07da36dc6c11ea11b1e2f988f48d6719f4926468f91ea4f34436468385660d1c94946818652514a338c4710fd213e2331d0a30e1117f62cc83db07c217f2330c7dd09c519463ef84e48bfb1af42fe93088c9f16641ed83e1240a18de35e90a28c670f741ef85ab20ca0812318cff3113d12362d481e307c20f7c298929f091918b62d580d5122918ae33e8950891b1fa424646278b2a19f48054621873a0e241028fe7068220fa308c6bd27e118362cd90cc8c0f1e3c9ff46058dba148a301c5ab01aa47a43cd45fda4021d822a0c5410b5621fa2fcc67d249517ce1ed83e10d7a164485192c08bd716a42a0c5910a81156e35e859109c515061ed83e107be1af4274d2010f8d12361f083dd02da13e2244c3912169121e274856109d508460d98210890b3db46d382571dfd120e2418f9308323eaa241c431084a) (ReplayFast.packedGroup 6 0x220448b833b078d0f762f9878512190f6e1ed83dd0272011c0ad86c9093a1af47c6850f1ef912764408927122e0cec92244598b1611643e388b288b3212c1ed83df24f622ec24e867d08b21f343f0855b117d0b163b982c511590b368ab8844858b162c166903b108a1f6416242cdaa160ed42d9858b07b60f7c16693e3097e220448b8215129e52d433e90e0859b156c3ef82cc89534df482044a3a07620ec3c785ab12bd123626a819302a645821b4c48d087622a41b488870b4a17c222dc5a50c9d0da644f8369087612ac4544369887622a42e28803209a45bc0688369113d10f61c4942086d30f741ef85a309210d9625585bc85ef10ec1f083dd087a116c45485a10946221c2db90f918a6059c44984f909ca1fc41b283690f2e1b4417b832d1111128e22d84a9112a0ea40f184a3087622a42d0843d07c20f7c272816702f2224c1a484b30f1e1b3c41d91b120762242272c45b094610ec45485a10c6512a622d843b1152168427287211126128c1d7839d07c20f7477a85c109fa059c401831d0fce42c436784a889cb116c443843b08b622a42d083e107ba0f7c87c916f113e059c06884f90fda1ccc2558490895346c419a88908947116c246c43b0b1622a222dc43d0c62123422d84a309ca23742d083e107ba4b8427e8803100a1f9c7f690b10dce4e42251c45b087612a44b2445b8abe139421d83db07be533405884e910c2254c2a084a308b5150621d872d12c913a62af94cd09ca1594274885906be127c42d44e989ca13a42a084ad129515062d083e107be165c2a088ba8b2f45942b783dd07be13dc1d38ff102ce0344945894a89d3168427494cc8acb168405883db07c20f741ef885d129e12dc22d87c90fce1e3c27c81e302ce17aa251c4a312bd157e0ab843b0abe055427283db07c20f7c2d0918707f2339a2afc67112c915060f185be89d312dc1ed83df0162165a272c43b0b1616544a9418b8302062c11f448d887a150424685850abe15942c58ff909d1123639f814f02aa04e41ed83e10eee13943ee87e7091a055c21d86510ce319c448e465182ae053c0aa813907ba35340b386510ef71b1c7ab4777917e1b1c8b7473f91ea1cfc3b9c43b11fd1cfe2d083e107ba1234946873f0fd213e40b380fd0ce222c239fc3db07c21f7c27186c311a9123605f80b9091a22b2396c7cd0fc2156a2a0c43d0b5210ec2a08ff90b0a17c447f45418b52078c32784e988762594274891c841307e41b686c704123efc0c2854104391b1e07280e1004119461f088bf115e22c2318c6310879193e0f186508c63193c2d086c70b3e1cb445f919128aa245c1c6873f125e18c481f473f8b160f841ef918706ca3922396c64f2322162c3c288d48d8f1b1c327472187c20f743d946c783c61684328c3df07c2162c8c3464f8876193c32888c503c62594274919112391946327843b2322194448e46b3876206cc10446718b221e12328c43b07c20f7487c816709f21fa4a7889648c9f10ec2d3895e89d30f6c1f083df0b221b0c2744631817a123610e90f8887b123421d88850b1610f224cc3350bd110f621d888507ba0f8421e86cf21621fac40385a10b7a12ac43f443d89da10f4439863102ce067c1da84988c6310ec44285a107c20f7432784f902f218c221ec43b110a16841d78499087a17c4433464f87c20f7c3f4872703c618c687c8866893310ec44285a107c20f741ef84f90c661fb40f1873310ce16dc9958ff10d12034424c887e8c07039495d45f187c20f7c0f1918689fb0e242f8448d891a168427683e107be162c27e91868bfb162c9e7903a8be30f841ef947106ca461a2f5c4f7117d165e2e0952308b51236246843b12c915062bc83ee89fb10ec2aa8cee89ef0e9c0499164893b10ec462849f1179124e09c8f46891b123421d83e107ba12744548493110d127621d84f7093a231227bc59109da10ec1f083df0f0a155c27b8cef0b42461a27bc43b123a0e5421d83dd07be140443090f90e7645bc4af816712a60344250928a893b168424e8dac895310ec2f98932893b1cb440244938b4236b440187e709f210f60b390f8887710ec21e8493093a229c2f584fc893b12a424e843b087a118c8a886890d9e13dc2a085970bd7491c2ac45978876118c344849d0952454436784f70926227a2a0c4930a8218c2254c4930a8212a429484fd0a5a3fcc44b44fd8926150421e8ff3114d124e254843d09fa250c2a184fd0b2e12a42c983db07c219442494597887612a421e81430296220c94d891a8927165c27e843d0876118c344849d0faa256c1ee83df092616ac068916f1185165e27e843d0876118c34481e1093a12a41f083dd07be4a7c3ea848f12b513f627e85970b5212a42c981e10bd610ea2cbc52f095113f62548597116a14bc27e45978952127421d852d0b2e13f621d8ffd01a212a41ee849d07be40f40b3928b0b260f6c1f091510d9e13f43f487df09ca050c0a5887f2536244a2cbc46322a21a2436784f71179150638d843a893b10ec24d849d0b0a44ba24ec43b0e3610f424e894309361774294843b22a244bc367859d112e07843df84b2893b126c21d912f0b3a166c2a0849b0bba14a421d849d0b2e169c2f5d1510d9e12ca2cbc59b0962252a24ec43d12a212744ad454183c2226c24e8670887710ec2a088750952))) (q (q (ReplayFast.packedGroup 6 0x1140828741138a118c94d8689071e4874643943b1989065e0228105032e1d021b3cac1020a01149238740856f1b246fa4197874e16c4231915922a1012632a9010808b04143a08197138a01143df8c04808b484c602877f242608c415b83bb286e0e248b780d1076616bc1df87a50e92307402282ad08ce0d9a022c389077e1e843af9063016216648058675242617549cd804508fa01248a244678b5e0ab40418b8a877707b43b9839908cd0ade1c4823124260adca2a8ae507320ca441783ba856f484c36b8aff194a4a841cc82b68daf484c36b877f87322fe236bc38924261b5c572928906522b8236bd2a10fc62faa233c599275a4fc435e8cc4808b1fc48018045065231c215bc6d70b22165466242a988ce0ada0cbc2a9020a1d0460289c5032e03d439f8ff6832f27142d7877f106e16642cd838924260ed48b786b3077e402c3d28675103e4df49a180ab08fe126c5ed8c1d032e303a41bcad320de20be3d08fed25822c12410c329212d1f8e91c8c16855304143a092a10d921fc41548e54820b1f8c1db81048fe31afc35e8c8c8fc730943f881050fc627123f8d31b0e3a50da3f1cb2f097e46123b9c77315c91b5e0228c868d670e6c36b4631a8aa08c22f8c49d208104162f88c05020a309230cc6c91ca904163f889c5097e1acc3a089c50fc641048c880b1020a169430c41058b162cbc2e1880510123fb43a4863101aa0412359c741138a1acc25f87e290371ca43d946b38b3e4104a2a9165017a053c10e86b28feb482c43c47c98b4632e22f8c7c9180a1fd42f88c249023195c19c86fe8be327142f88b2e8ff338dc3208e628e7f1cfc59f80d716e11fde1318d5a8feb27141d387f50a0232442db937d20822c24a1d8cce8feb0e9c2db937d20821fc660e85a315820e3c22c8c208c3753e430d92e48fdb305c05a8ac08e6f169439b8ed88f9327143e487e389921f8a30dc61b19e51f8e34287c71d1d1f763a287cd8bde17d4a8747c9897e33223e3c67d182d1f0e04d8d3e8e831d0452147c1873a189a3dfc389165e0e741df879f1fce4cc460e47418e820e241a083c10f731e847f6920718411dfe3bf8ac08f1312bc81446178ff21e222a0c39d0c2d05962a083fc804f0594013401f82ca007a3a7c1650e9d1c960b2872480070594001472b82ca1caa3d9c1650fed1e5e0b288108bc305942f0478982ca1fd2394c1650e511dde1ce839b167d1a8606b868d0d411d0652187410eed1e1604093ca8eff0fc460b477795824f34610477387e23292350c67d097238e4350835d06b2206a3a0c5f308de301239fc0d301aa318a292cfc10a4a3f0a399d1c30e46205a396c5d51ce11c861ca855a8d1f166490645f38d1e17cc25989c48d1f1a3c521470394c60cc451746e78a7a2a1236bc39918811a3e4e284bf078a17cc60246718b462c0a2f9c5f31849193e3648e9e8be717cc3278a428ca3168c541464f938a193c1c9916f21f212fc76985571d161324820859f0e05193e4e284bf15820ee461046498a960cec4164633a68e33b2318d03b191518ae1c694ce8c33168c5b8461787322d5a30ad36910dd17ce61289c5165e17cc52146139da6155c72645f38b4a162c25f85c317163074404807f271d17c69648bda8bd7152c96b45c78b16482c99645bf8566515a2cbc5470d7a47c4902456d9dda18ec32f86150c2e186430d8eef1de23bac75f867d0d7e1af430940458d7e01122b2c3352a11157e94385828ab716748f181f7007e0f361d683cd014620622a0c00909ad13f62ab8ea289d30d04a384459a40e41149b743e187363fba1efc39105660d14a4443c78ebe3fb41e343dd874212ac06e94c6878f05941c78599273a07c4944812900561d0217bc655094e171a13bc7950f160e6411b8276832f19542e341658ee6065c1e38773032e05941da82f687b719242744197832e1dcc2c681e107c20f7c8c384590ee6168c49685f312b105961ee816507b61dca1eec19702ca1dcc2c681e107c20f7c1ee918688b313f40cb87730b1a07841f083df0a82461c2d085a308b24c344ad44598ee6065c2c683e107be07842a08459230d150627e81650ee6150498683da8a830f1c3b944fd8d1e065a238c6dd002905963b985a5032e16340f083e107be0e3c2b6878908e21d9c42288050916059447a42f7a57a0bda274d057082201bc81a44e5870e05e42d492ca89470ebc36b871888b7079c2c1443b855e0c8c928419788b610ec4b285910d7a065c29789690a8e22144548529094624741b4919110c2254c46886572455128e21d845b12ca16440cb852f12d2151c442950b118a078c1f083df094512ce38e827e842b0e9c2da82152215127605e80c500410bde2a582f680170ed4005445b91ea14fc0cb44598b4a0f762d188bc87b714fc45f43c78a6a0f1a104cf470186167ca2a814f04110f1e29f8960863f0c7c202436982ae468c946823f031a023c0eb40fd81fa4b0c0aa814f0d8d0bde29f8880858b410416e916481fb062495e92c301fa0dd41b680e503ee4cd411f419786d20bdc0cb421585ba38220cbc43b032e25a42c582c512620ea422d88c30b6e4f8c4b0855b0d7a1e143f0891b108208543159094858b17cc4b041978ee6116c3b982c508b22144a8590f90332065c0c9916f047e1b1c2c583db299a07cc1ca835107ba) (ReplayFast.packedGroup 6 0xbbe2d2858b0b86203c3d49475067e288215dc56304f20aec08188d28577158c1e282bb0ac609e41ce85a50b12170c4018fe70406059c2c485c3101e1ea4a1782ef148d10f6094801e85df16242e1880f0f520bbc36e83af110e46c2177c5c3101e1ea421e8a488577158c13c8589285203742d285c3101e1ea49c98a2a84f3158c15d8279078a285213cc563057609e41e28a0c84f3158c2d982bb09da185c9d986350d120bbc1e285890b86203c3d48809103e200c826878b0736285c221923d091e0f849c9865506ba209c13c46178c2e18d62d183c5142d185e2c483c50b86203c3d4843d1421158e15d8563188e312459a85a50b12170c401904d0b66292c7f39081186e4ecc3448443091e152c36e88070e62202440f84ed0d12292c48280010c6a2e441a186570dfe1a74353867b0cf2185c36945638576236c2b18cb116b61da483d45638b660aec2b193b30b1223a42e18809103e200c7f3868911de41ec46e86a28ac70aec47488db11da32c45ad8c9502d641ec06e868d12fa1dbc2b1925691db0aec47485890b86200c7f388db11da23a42c485c310063f9c8408b5d0d1a202440f88ef8d46195c58948ed96a241ec64b48e98b4616945ae48db94ea29dc50985890742228215dc8db057623a42c58c590b46170c4028fed1f2d23a646d82bb078a29f42c585a307120f8246dc2bb11da28cc5eb85890b46547c401880f209a1ea446d88e891db0aec1cd88e3147e16242d1951f101e1ea483748e985ea2f3a471c3891067152c1a08832857730042c585a30576311c2e18809103e539c5d642bb8b160aea470cdc108ae3d3246dc5b527664dc434488da8577168c2dc871d019e547c34482ba91bb195c5d742bb900641348b682ba8fc7195c931477b82fa382223dd2c1208a11ea246c5b5091a1dec05f80b90d8e05f4105477b8b6a12340ad877b02fa1b1c3f148db81a20aea0adc39502b607ca46bd1ff188923561948a4891a70f1453e447988f2278a3f1cff106ee1f8c7df48c38b664ecc36e88c291a33d847e341b7836e0f3c72548cd871e169422c48cb87464c82326c64d228e0c1429148c989561cba463c2611da123161f38da68577168c91141c387460aea025c1c70386012c38148c385260c5a45fd03b212a1af45a548bd81ae2c6245dd045253122d636e80948c0b063c30248b393f2481451648b18a9650b228fc5710ade147a456c5b3276522ae83a936091530e9c98692c706a60f42453c2631ac5229683091f3062d1d2e81d8c8480fb4ca403e8259278d01f671782511c7d01ee03d807d04b2097c7644485890a1d2c6bb825b1de501f603e8ee2836f3a3472f82591c75068e0d18d131a5606dc699477983d21de2451c439085a35ea43bc8771d55228606e8856842316d40c48210913f48843eb9308913740547f1489789963eda44ac56726dd224e9608b6e91234e4c5c7488d87320e6c61e488b8aba3a2a444d219208a3f8a443c31d07810b36902853f0599221636e831691071714440c53f160121fe1c2900890f716342c38aec90ef105c74445218a4214740c6914a8f3706242da879b21bd21d6a61803d1f0d21ce1ab8e6a90df4b1c1a8884f1cd521b60f4940290d700f402381d690cf011c0b148658b4a168c4ce4861873a50ba202c329080921762d192f490af1694a0f466f8cde02ac225484f90ae102e205884e8e8312dc3a048578816215a375c6eb1d19216e2d28b6890b316e48cf485786820cd452c48558b461162428c80d0fd9213e533833b18d5212e35f86bd18f520fe1978ba2906f15c48d3482f8aba3a8a3fbc99f2582265a3f6c2b306351d2e3fb84848bbf22942e244e78d7a139a229d2af267625747ba4211876208420a2c14508a504262e2874b0211120e24185de80530584a1980288fc715cc05747bf901e1ea4a174703831a1c0a3bfc18d0a3e01a40eb47738a9614fc54047418a7e32fa0d9c5b507623fc4704819303651cfe25684b719610926921824910bd1cbe2c585a30d1a16f4a5690288ad314fc2b44703830600822b4c4b50b121af433e90951082210c42287e10f9e1f642de85690ace117c93f92748daf0ce432b91ee89fb0ce4397447b8b46127c93e4479893e2792190c3212769119e19682370cae1fe20b0c011000a05821ddced3280a2a221b3c34126924fb2173c5430d821bfa15bc3410e050ad632a951085533b4c27e4197895a1712082c53f1841031e40787a92891011615b8045032e0d9c08283bb018e1fc4364871b1d710a762f3915c818f0e943a0839106964a5c14e80b1018e1adc9c6848a818f166c0f68b97018e005c0f5826f08924d1c26b82a9056a11e48de82e902724e748188466856b166c2e68582855319d466c92ed05d253b4422429d85521adc876848b108a1cd49ce8139056a175423e91bd0c460a7215ac1df27aa0acc15a847a85530aa423388450e6a4e7409c925905d20b9c8de82b508f6175423e447b83b2077c03281a48553166c33a935925da211439a82a9273a04e417491bd25c619ac23d42a98b361734154460b807a077a15bc741008a04140cb82b70b3616c41d2871b286a182c9cd809c856f065c1b381ed020a1d0402289c50e364a6ca1a87f10d92032c3f68dbe832f011408281970e82271438d929b01ea1cfc3f882b688cf481461043bb86ce)) (q (ReplayFast.packedGroup 6 0x32844648ba680c3162c01488db0082237444588070e621d644028fed0ebe200c3f387950a6e168407d848f17e652cc45c8a99071e4e7438292ed0da20cbc09f86b90d760be427f90bf037a18e4030842504b6021c39e86770f2d2376652854b29662db42db83f318ba3304255872f178120b65a989dd0b164ac406a8ca08f7b1b44416474b876a079c1c994cd07021a2e138917f0f79123e0b7816d16a505163458b5a80830514247869d005201040ad80450a6e16e43a545df80fe177a0add0f90c0645bc0c8823f02b61b1a42dc58b28a11d2e38e885a8083123c0a281e522de0e4c34e82b3068a122405487b30082056a34ec0290b72155c46d854b0b161b2474f87f1111620147f686bd0e95123e46e88db0d3a123c5ad838908b22daa247c8db0d3a00a446e848f0b16496c1ac839d08b232ca247c48f1969237646d8b2911b6237447388ed0a6e00a42dc8557099227a474548ed8a6e0d140a2839511b600a42dc928f0b16155c3538e6106862e4a473c0290b72152c2ab87c70d0a3a6a46ec02911b6239c2c5888b100a3fb446e925b06b21c1c2fe889891cf2db42e38c8691bb17f45a341458b1600a446d8145182e16845ff854b0682389a1efc2b3068a489a0a2c58b0052236c1ef814515760acc1a283912912222a0a2c58b0052236c1ef888b100a1d7c0a243df8b162bfc660854b27d2168c2e083df190d22fe1cf86d11bad22861378020911716848ea4679873619e242dc9630992155c7db48598b6e0ed49bb4833a80e1ef240ac5e520950aa62dc82a88f7b5044995478b86861e2a3d9c21f21f11e2e40387311012207c32b9029200e42fa261c26f09850cae0b7832a8f0b005404a881500e24324a0644fb82de1b4427d46a78742496a014c27d005228f234ec5a310b5043e25d85c480531a9c0148963078900a6014810f04fa1a9c34e86e3078a1cfc3b2c5a50cf11b8e1cc839d16a51a9e177827d17fd1a7617788588d17162ca598c948ca70e1c55d462b895620ca177c27d05de28f2195c07f065606f2177c02905de043c2dc89630992152c44542ef84fa2ca413e82ef137e258ca5a88090e92304c06a80c917090bbe13e82ef0956304a177c02904fa2ca42d2862b0a9617144018fe705dd18ae2a585c5100a3fb42c582a10eca40ec5f242ef965242045f94145828a2aea13ec2ef04fa258a203c3990c4d0bbe177827d84fa16d41f9802884fb09f42038a0a8b130fb47c544b7896a0bbe2dc86850cfa545213ec40704fa4b742c485a50b8620147f682ef147109f696e85a50b12170c4028fed11ba0e4c13e44078c56101c25b94b51012207c33e922d161518ae20385a50b1212dc2e18809103e20147f6862b0b4a162425b85c310063f9c840867d0d4e03545fa462b896e162436e88ad0d121a1433e869d1d5e1b8c3804407880e258c20388ec8ac74bac74744c3875642d2203c407096a0f12203c40709862c92293c0e301ce0082261c5890b4a149c26188051fda162417744c38986101c2d288031fce42045f74549a7262c2a261c40710b1117e01b809888ab214c19b86cc880f101c22a80290a9251642dc83a5054224e41c981e50b1212d433e85630b46110c2de88050f96117c05894cd223209bc11080e70986048a2a4c40708aa0e4ca2c8589096a19f42b185a30a9216f22b1c56916dd15264028fed117d115601484070726162422a854911a652ca2a4c56917ed115615087650d0a115444c8e5088ab1694315440780520a842038803100a3f9c7f69299129a2a3455985a521021d9455a44078a9612d42e2427d8ad2290213cc5490b7900a646d8bd50b1600a20a2d20d17c900a646d8a3d04f2236c0a2827d12c616e426485630b6a0e9c0f3840727d64df49a192c7299a02a401491191cbe0cbc5f9440792c613b460989bf01ae168c2e18809103e1d244028fed100641344738abb0d1a1e14351868b08aa122c08384970ca6101c33b86b90f7a1eca2b1c0f516d238a44cd427d828a236c1d0896310ae1cdc06e89ee828b236c5ea858b11b628f413c88db0ac60514450854b0956168c88580d10d1a1cbc2e088030f162efc22c835d06b209f2450c73f0a961cbc58b414596d232fc0a293cd1906123457d45638742158c96e88a114f9158e1d085630a964cb4a598ef5100a32840b38fed0dba005494c8c8291b712d446d48eda5d625c4a5a88051fda425435e89c291c719f491648278a96209a46dc8d311b519ce339844a8dd71bac72f46478c8e4dea46ec94d13f5236e2dc84c30b72222a339c67307011c362d1870c91a7152c447c5490a7e29ea443d46f1d45209e29f8a528ed30f5408a910a8e7f12ec5b144798e7e11e213bc32504ed13961cf84e48e1b1624a8f46a7897e1a9a326c64d27750b7e25f89ea85a30b7c16846d38a564662244c3a3091114c6298870c8217018c08546a78b4a3ad231ac39d259517ae0e0888e8283069c0a0448f8a960d041ce858b0cf509e62f582790c6a2da42478a7d068216941e087a70fb24dbc65f467b871251c213cc5eb091e09e42dc863518b229f42a5834107364b3c1c4871d21fa1a6c7fd46798712162c274c54b09d118d625582788c2f16341c394708bd712d413c456381ba17aa247c279095612d465842ef8cfa514215dc58d0b122b3213cc56304f20aec177839d11c5) (ReplayFast.packedGroup 6 0x2144769874683770e6c44781bb1203514c60d4025a2de03842db83b527c600944fd88fd82b608842db83b527c643e4a458aa322de0e549ba813f240506ee1db83410375223e1c3858d0736168c274888f0e8d14f629a853f1609043e29e810e90a316842d18c1c8ca316843284199876a4dc445686dd03322142105cff9251a02fc05c820a8c2323f430889b491fb184447e48ff88b22f6247ecbd700be23d640787a927262dea477c6d1089d23b6255868d0da254921f0c4ab07c1239e25583c491bb14d402248d5a8164302308c8d50b160e6c30889c291ab0e6c1c483bf0f4e1f642c5805f0c22306a419c5a1070e16341cd85351c911d1e2c68746827f079c8b9813f07010bfe1d381e705fe0c241e58381280e4caa12bc3a1246108665f682190542095c93d8b8d17ba2b0c60f85990d1a40ec421881f2052129c60843d9a212178c81c42198432301a1aec181287108665f682591066235438e835d21062cc41c283bf0f461cc43cf8fe707b2080c5c68c250d7e195c10c48d5873a2cc2436c203040a036e06d8057078d20ce64d871d28b5096e2c8860684ab09546a58edf04b63b1a3cbc8a310d91d0e1b7874284bf002400281a484af097c419801d21f254ac342944b22de2e3412b91e720fa52da12bc25711ba4dec2f1822c84bf20cc12f879684c304548b7425fa1f20ed40f383cf079245bc87e80cf280e255212cc5b707e60a8a12ac25904aa09846ac42599df6094c6d1425191aa096412f82511df1096676e82591d8923567b28ed504aa3bba12bc8d504ae09641318d5684af3be412b8da091bb2374473825d04be3682473cd7504c23d9246eced51dba098c6a448338f2e512c34282a1106623748f38e3091bb512c34288dc90672e341098b3118322f74419812b183d23765de8ea491472374451840691bb109c21984351afd23567b28d7504b63bba467cdfb1bee06bc68948b99b2634442108d8690db35f46c84853800e4bba419cb3117ba037460f481b825a42ca123c24706211db60d3876c8ff3154c0ec422380e20772105c21d0ae215bc704820b06ea03943638223026d1f6e9ea81d48f970a64834479390da08f232fc6df063502561a282b328fe197c881863d01291e3615181228e730f3c3fc435b86b61ce23b8c16b065e48ca3b6c53b07751d3e25392688d5348d43c982c88947472c251460fa6da08121ecc5a90b5633321aec33526490c961a0876c851f0e04147831a84f7448c18d42779aaa0f64352426b88863192134c73d03a908ee1928277106508e61a3874e840f05540fa412b8d1a1284221867d0b2a078c2d583a125ea47dc3ea87db06ba09a413587cb1fda1c9c3b8878d24e2492491d820704f600bc30786a9025608e411d881a90671e7c84b482d8e3a1dea3e0c3890f6f1654806479d811e00823ccc2b323911e5ea25868500991dee2db83b528551d3e1598ff902ae0e5497990d68c8f0ebc83c91b10c8e1c620ffc0d103fe075a3a5c335212d1cf60a881590041139619484e484331bfc27986f6842f085c10c87988e570e44374c35301391b8e4fb817914011b361c789fa8d770e341c789fe89cf1344273460789a2181a35cc5a72582410c93646398652400a317c66f265518262d392a888bb165435e845d0f3a1c022f0c7170e2a472c321913d0dc21414966455b8b6a1dea27fcd0523250cae195840889670e5497d8153047e07e2247d2050e9d11be00090271d3e1ba475344079f063ec42178d9286573c1414c42f9a90a396c6bc42998c8a418414c42f590a60ce436641bb94da0ca453b416f91aa292a03cc0791489051633e941480f328f403c86850e364cf209dc71b22a216bc23181e50b3a479423790b9225e524c95540b3833e510203cca39016629fc03c88470f5241bc52b84b312fe1204a958a1c816702cc51e413382521d3a059ca3901661f0409983892512211c3d4906f27262882099c38923f64a2442387a927262822059ca3d0f8202cc4b883892512211c3d488450e6a4e844fd8a0b0782156c19a8395146902ce2038a36810f0e748054079aa5229e2030d3f31005010646d802500c216e401485f30082162c4458807101e1d643d480790a6e0bd44f1832b175901e664a9311174d018601480250082018403c916f21f240bca45800d2782533203cc5b9005200942f988db00822fcc2c5888b100e1d6429b807913160cac554407991b6010401285b9005217cc5f9832f0a6e162c44588070eb205bc0de88051fda122c97686090ebe4e7409d906300561cc44018795010e0cac0598079119e1cac33b86d10d7242fc2f0862f05f1021e4d686d129fd01862dc8029004a17cc02088db010e162c29b85a129660182043c48f0a6e20b2030c48f16a62dac368832f201e1fbc93c40258d3a010446d8029004a021c0998061076a16dc87c916f2a564f8c817948b144e04fe419827080c3162c0304133994a32d46a88cc4810f009402088db005216e42c5854b0aae23745f9816f1c22067c817948b0b6e45bc1f9800b0d8e04cc3a540618a6e16840a283890dc613a2012c58b01f6010446d802911ba14dc03085b707e645bc87c80d102ce021c19788db008214dc043858b1116201c398875910061f9c3ca85a1037a06ec01286d105f213fc85f8639084a096c3db8b9309561a349f940879876))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16cc5058991097e152c2e2878b16151f4e29f8c1a8fa31f5c0994799871e11623bbc53f13850f961d085a507c91d96093812300c6026234ec53f1659065e3d087a71fda1f643fb8197112518462c68587153917ce97593fc8257037409545538a7e2bb206cc58d0742169477a92d70b82015c06c83c7100912a683d84ab256d12962dc871d05463962247c4ab16b90f7e0308bcc82eb0e7c2d2858b0b823bd496b880502ea1d7c1e3809f20c504fe159839502ae4a340c587da80c304fc030801d163e0f7c2d2848f15620e3c47f448f82e22dea1efc13f00c22f644da84bf07be0b3455843df872246442b48bd48267015c09981ee80c30074030813e87a3027c1e3406180c216945e8838911fd018630883d1151e2cf403082cc87a30e540ab9513167a15a459c42798e7a077a0b8c34b07220ea41e88ff902ae53343cc856f28c2045c30d413f979a007409f84a504f212a441389fd0b1a007450685a5027e0e442e0880502e20f7c52441718b1a007450685a50b8220147f6875f10e20e7c77a92d702e205d424744a9872249ec5298569149d129613c8041095249ec2a585a50b16170440294b307221292254d27b151e4f3459e427991ea09e41c88b1f1466152c2c5932d29662014252cbcf05660d149138ab084f328cc2a58b1f0b4a16e42c594b30b822f3c4018fe704f217cc98083590b4a23fa13cc1e5091222b48bf9040827f00742dc871d027e09e45068a530b4a0f861c4845884f309e459e83890682354422c94531666420c2d08776827f312c35e813e84f30e743b2413f904e292c6258b9111d236b41a1865724c1035e2558ace80c312ac59d40258b16066a00ec0d7027e43e40128061003a30a49868c3326f2309c36881670a6a30bc2d184ab0b1616f440187e724da30c2072c4a5108900760dd83a7205a03940c2834b261a16e48b7801d01c21cf42a981de827f009403080d7179a227c5e840d780c2035c13c813f00c2009406b8279148e30a493d8ac5279a30c213cc8f51466004c55893cd17b104fe46d8c2c81af01845e680d700c204fc4b984bf0fa227f41668a52827f01041c8813f0fa216e42f98ab1297a2f6209fc215136a12fc55883b917b1035e030802517a1018609f83e100c245bc068950b17ce12ac2d1858b17ca12a45f5406187c2035c09f950b21f245bc104816701a24de4559858d17ce1a342558beb17be2f8c29a86d100c209e21f0c13f22de03441f080290b161a7452f865114c6297496e84a98d1a217429a87d287c304fc06b890722de034451a927b07c1035e09f89b7095204fc01287dd17c24c349bc90f9008a059c2d084bf156616342e18be717be200c34685350da2035a3eec5b7076a12a409f802503ce314c87c817f17c20e4c45883810fba0af2254c13f146a12a409f8ab3279a2fa2254c13f146a16dc1da813f0d3a12a4483c13f004a2f82482c24b2336353a42ac3a71271022604491e7090904fe1da85b7027e215495e916f21f24f8c070821d0e7a02440dd834b03be23f62dc855287b70f6c8b8932a916345bc2db83b52666501c1e1932a90ab04fc42a889f876a21be152902c90b30b3460d4855827e00942db83b526fe2adc411c38f18062154600413f804a04fc42c408b8b6e0ed4045886f2655184e2dc8612827f04fc51f84ab11a61cbc50f413fa2de038487c85b703ce208c44f8391027e0acc1a28489043e446c323881504e104fe8b780e1076a16dc9f190f9291604fc0058aa32819227e411890522de03841da85b727c623f2411c48d22de03441f0c3e1116212ac2d1889f11a61cbc5c443e18a962af42d1868d0956129441183e0920b2adc48285a3113e300a482d3cd196d13ee26884fa920727ec52088ef897e0b3242cc6110fa22164448897090b321644bc88ee90b345bc06884bf11a6177e2ef885891df27ec1668a4091cf4f344f948b1a79a306a448c983279a270a437c63b224d216645884bf0b8a20147f68aa1240a2e223e8c3910b6e0ed40f3916f05de43e49f18859286612240d040d781ae4fca308c5b9263509a68ce94f881cb0e9c816834b22c60384072811104d112963ec87d11fca16f21f0caa1095640a2177c2ef042b167c8b2821503f109e62d184a504f105be9028a6e804b00945e683b70b7220b401283e10d3a05bc52e43e190de16dc0128611076e079c2dc889111ce3d1c2cf90f90e3a0f8409680cf21fa190c8e593c50d25239e47389fe912300945f343e1876e16e438e83e090df009415d839b14be3af46444713990a11ee19488ee87c30edc43742bb8b460e1c2c683e082df1c7c52f40258c2200940b7889108f6082c9b282bb159a2b1c1cc83292a1643e45698acf02ce168429a86d1093e1c4c2de447b82de01045278a5308f62942448c16f0b1a23d49b2950b1206203c3d485fb1121240ea528c5d0e1a318a47ac041146513a63328d6e82df05bc1db81bb8b7220b20b7c01302de27f41c481bb15a6168422c8ad083770e242c58199158e0e6427485a3159d05be0b78ed311ea06ea0b7c199076e16e438e90fd0d9e2f649e6853f0d7a05bc9414851a39619bc9e841bb8b1a170498285a318c5009630883b70b7220b4428802903760092447c4ab160121461db85b90e3a43f4367801303760e244fd8341249e2afa0ddc3b70b721c741cd81bb2106) (ReplayFast.packedGroup 6 0x2e042e08b89269e201210dc04d0b7206dc9c182110daa08a410d930685c342942e28453100a3fb435342d385c20b4a108d1a30421076e0ac81db1d860ba2224c8a71e49091629f8c02836f0ec4026834b205a16fc0269277261a0ec40228391069640b40f385b7046245bc87c828d05060a240b3932b0d9e18cc9a2863d036e412c9fd41b7809a4a5c1a585b905be091455084cb036d09162c6804d02b216842e18803100a0e3c3f38fed0e0a45ac35b82e9171200ec30d42438652397a0fdc2450fd905be2d18b2a81c73f8c5b7404d82de038c020858b03f6529440787a9141601342408a38809b038c020858b02de07eca5288031fce282c98a8a37068a01341ca81e505661f9c01482bf002a16e46a9826f012a15542ab92f30d9e22ac110824302ce476c039916b0a6629ea026c0e300821a142dc8a3d0cfa013407180410b1605bc0fd94a5100a282c4018fe7262a28dc1598391068a1b320fdc0410052290a071c8d303f616e441740bb84de038c22480bb015d07ee46981fa8b6b192c291455d8766086c14293468aab0acc1c8878483f707ec15f80150b721c74150887c84c712ac55e42278d221b6442f4201a14e29c20fdc7d711a616e40b78887057e00541558391079e07ec0f2859f25f607e411380b10aba155c0228e610402025430980650aa908062dc85570162067c1008e1104c6209c438426384ba098c71693531d31157615581fb02de0afc00a85b3111621743c581e5057e00541d9882700ee186c14082d10cca43520fdc5b903f617142dd88051fda16d41a1855c911722b414588b48abb1574730488791a6221a3c5c58b0f162642443c5b910fb15747264871932205b44b64827897e0422100c5a10b1642942e088031fce209c5859315040205b4512485d82de42942e288031fce2c2c2d2882710ba08141cf8b7e90bb03545c342018b4a25f45d480d50401089e2cf8687044d209e4b789a92102263a17cd48505f2396c7238daa8fef107c7cf47d78b72132c16f8e968ee73cec4638d6a8e5f162c5508b89178a0e3c0f887d71b591b9e1bd837122351b8e03890fe8aab16e42aa84cb05be3a3472f8e8b1a62098c5e34533a90a14cc37346cda44e27ea14dc8a105351a9e5d592c11771184e159839120da5412244c5b90976225a154c3b103ce184c067416f891205bc27682a88c2743f414886910c65158e44785c4891316e438e90f902de13b415f80150762079c2b1916f01d603b4141839114e61224a4545df8d9e4a0a2b1c16f09da184a0b7c2bf002a54ac022816f0ac603441c882ef11a607ec2e288051fda16d42ef889083f707ec4bc45b5920616d2149c29327524d322ddc8d30b8a20147f6875f11662e249848aa08b6b25ec36692068ac7442c0b7453780e60f6a252c26f1bbd05be0b782bf2a5600520b7c16f0b7225e438e84cb1d2d05be15f8015008a16e438e816e83f712ac25f88e7131905be2da83b121fa152c443401587be092425281fb02de007429b85630b760e841a282b3072213b4769858b1dea059ca82801525e650648c045bb8d4e0d7a2b1c537072213b42dc927b0b160d7c2ab8ed30552025434283a11dea059c00a870b1d3914de1a282b3072216842768ed30ac6200c4028fe70fbe282c1d0931f0406162c4bd816709ce005409c92f282df14dc0fd84a5072209241ef801d0b760d7c1d0858b09da3b4c0b78ef502f229bc2b48a6a86bf285425a835f143116ee0fd84a504920f7c00e927b0d4e0e840b74561a62a05e47f38803242252942b085bb117d05be2768ed30ac6162c77a88050dc605e47f6816e8d4f49ec2d089f7071e116450c453783f609241ef801d141614dc7f388030ac716842768ed325c114de98a8ed912e913ee1c888ca83f7092425283df003a158c02085370722162c44588050fbe13ec1598345244e0acc5968a8d09ce07942cf813903f6354a27dc5a10a6e162c44588030fce2cb427d8b2283f707ec90185f522f9129612483df003a1a9c2528a39148214ac01246a7894a158e2c586a6894b282c2c5888b101e1ea413ed06f1649092600e83df04922cbc2c5889b18390926124827d0ac6169425a930b100a20247f6881f129a238c550427d894a092400e85630e5e113413e834b075216cc341902d283a1a1433e84b51d1e047430d8b0a8e5f2a341f889908ac71294124844d04fa0d2c39784b7889a12da238c6570ad9119e0928123011e08f2124c4a508e209241ef856306961cbc341858b11360d2c55e88cd1952119c5e14737a5462012397d1a302ae4a3405c80bf047e1c0c04781d48ac70f7c12484710ac60f7c2c5872f119a509444d89f28e5f50944c145639ff246442c286850b72258c26487370ac511c625282490e5e0f7c014927b01f61fdc06e87730b160e8477a816708e2209ca598a0510fa0362413c92501b22b8a3fbc3a10b164b5c44d87728e5f1cbc1ef478b92e252cc4dc472f8b1650941ee89c0849312941ef801d04921cba39cc0910f39092639c834b0d062d4c58b82491e611ce68c883a90d064a5c816878b16aa2c6432b832d046e1ce23eeca8d11de2cb23c5c5a3151a1e64596472f894a0f7c00e878b0b161cbc50b868d09563f8c404881f20522822397c7dd28b24f345b784ab0e5e2c6a3eec02924f627dc2a58a9b09561cbc545478b8752)) (q (ReplayFast.packedGroup 6 0x48a435b93d8820b0afc01282490a6a0afc026858b004a01841d080ed0492168427685b90b823bd440281670fbe04cc09c815709ce2afa04ac0950b0e15845fb40ed857e009412484ed003a03b4a3e81ed0b42065a076c2bf004a01841d0858d049213b408292d701ba03b41f28c0081db07b415f8025049213b408280ed100a1d7c03083a10b1a3bd40b3804d0b7253ac099c34b0ff102561d084ed020a4d6c77a81791371015e3af8fe703c6081410b8132806f26ec2c594fa804b013402b8095027e05bc1db8025006e520c02681571e8e1e9c3ec81b706d214a42e284b50e7d06de2c5947d1a8e2cba012c04d00ae0e540f285b90766009429481b7076e1c7404a8ff906d208e42b78715254e4d142ae8e58836f00942948057009a025493b836928d50096012816e82eb4b045fb416f809a015c0ab8395012a49dc7a38c030ad22ffa09fc347027d041629a810480af00dc02b8b2d006e05bc01b87991519015e2d281c3009a015c4c18abf24ee0f8455b40578386162c0ba8057073a0e3c2d282bf009a069c3e988cd11e24db47f18fdd0fa2081202bc39d071e16940f185c125663bd440280570ebe532c1e881f082eb070c02681750eee49dc1224175871e16940e1858b009a1704402875f1fda07bc38281390d6e05d493b81b682eb21344dd81752a0e26e20cbc58b0b8241140cb41c381f60252084ca8d071e05bc22c41078a7e2afa076d3050da62afa04ac0950eee042204ac1090386041c04a858b01da0e7c10887d281db14fc5fb4095809a03b404a41078386162c0848107044e076c1cf825c844f51ac341804c8387089c084c107012a04240e189bb009a055c8c894cd20b642aa0e1c1090b16070c2d285c1100a260c7f692051385070e01b8991021302541148109009a055c03b94cd0162209a084c1090b4a162c2e088051fda200c7f3804d012a08a411a81070386300211ac157072a0acc1a393d481db0d2c1c880ec845304242d2858b0b8220147f68107012a06dc114858b0b4a17044018fe71a4e2af425f8858845301341a583910b4a162c2e088051fda01340768bf7240a2ad210dc6bd15d906de6019205156d0426083809500ee06dc0268157006e2c948c894cd0162511408441b7806e1f72076c2b301da4f520cbcb2d240a2a32083c1070eee065a083c1b7032e041c2c5839d042201348c291910e8106de1138197804a01340838157072a0edc04a8037036e0edc0cb41b7863a2c4415993d4820f041c3bb8107071206dc1ce8615077e1e7c7f39399110106de11381078712041c2c590cf006e263c19f83c10f4e2194a6d4107804a0edc01b8107008a013410d86831621041e2d08025076e025401b858b0b8220144078fed0f520f0418e8b1110b64e4433a86b7097e013415993e500ee00dc0848107016203440db84a50e7a0ba401d91bd00424e54a5141b7a8e62ca204ac04d012a0d1c1a5831d006e06dc294822902ae3fe48c881d70b0a059c34e823503b611e44be42358b4a0e2431a4229845206dc0268095068e0d2c18e858b046a076c1cf89bb04bb084460042358b161694294838928ea18d43d081670ebe075c09c8fdf130653144404229836e089e01b869c836f089c0268095068e0d2c18e81b6844f013404a834b063a00dc0cb8b24843700dc0cb4211895a035442b41db8a7e32620dbc58b0b4a170440188051fce3fb40db8c011376070e95c8d2706b2481c64c41b78b4a0e7433d4197832e0f020c3d1290b6a43fa0a8c151118a35da0a8c15128363b5a0a8c25d07ce3b8a076c2b327ca061c39e4095809a076c0ef815702b205440ee8037036e0e4404a8211076603b42d98227031a43fc30d40ed834a03b40388268812b0254026868305664f940c3873d230646f496281db0386518c82b82f9170616e416f84cb0892397a0edc1db006e01342dc821b2322055c946905b291e07540d285110002199426689630dd5086e0db83a5009a40b40ed821111fa16cc113861b21fe1994140818d21aa075468182d08423429455082cd1711076e02682b327ca0eac0db8391205a061c39e81c385660e4431283ab25e6480c83c83630bea070c145857b046906de2dc9336830f07ac26140eda1aa4b9403881a521fe00248d240eba46e06140bf83f30af217dc07483b101220874181829a806f54ac8b785b9036e4e0c02680ed030e16dc1d8936301d606240cc82110db200dc01e803b23e61e6c9de81db0d6e447c2c5904b0c3a4e5426282ab04961c7443a822881d706dc076933f009a03ac39e85b9270616dc1d8936304364d148ec82e905c61ab4149421ba6f201320c3c1c921f103b60db804d0b7203b41ca950b22de1c7415440eda2de03b42dc81b70762079c98382911d8219940db85b9260e0134155871d2706086c0c381a70ee640045c485b90e3a01149a2852b2072367c2448fcf0e5e4b6c76d40ed809a086c076916e84532e942028baa81db03ac0768278830f0acc0c3834727ca40d40ef80eb0e79086e02693790b7206dc9c1804d22de03b4075873d0b6e0ec49cd821b05d20b8c356822905271b841558296845345bc14985b9270616dc1d8939b0a521b642868b65209634fc31184cb05c1086e2dc81b7270616dc1d8821b268a33cc2dc81b7043601142d0804d22de0a4c2db83b1273614a438e84850b16) (ReplayFast.packedGroup 6 0x2f9a0abc0c7017626444e185a5073a055c3bb8dac82af00943df89b6818f0094063810f8b162f8460088891805038e3619219214213aa063c0c70e760dc41c18f47029e5154061810f0b4a0e742c580e301a24daa071c0e309363fba087c0c71e8e04e405d80250b1648bc59040e39bbe1e7409040c7818e208c55b80c7818e043c0714147804a4dbc5f4413f89562f9a087c39d0b4a034430740e381c6043c2d280c701a232ba087c0bb004a043c54840c7804a04fc063858d17c230047f188050ebe066a063c13f0176031c4c38a9515d603541558dd0827f031c0a380e3004a04fa071c58d01c5051e01281470b4a260c559887f1579051e05d8a8c827f18541ce8b5911e61e844f9943f13ad04f645d85c2825f1c3459540e38176065c40787a901761522063c0c7180614fc0638c03018e21ec01280bb025e16942e088050ebe05c407141338cca3a62071cab7018f055c06380e3026605d41c3858d073a169447984810f3e1e84a64940f1fce1d7c24d8147027a3f7410281f1016204fc3c6416f8cca092a09fc0fb04e6255c00f41338266009429f88f3191104ce1c3858d073a169430b8ef50b820c740b388050ebe453c0f740e3818e041c0c440c7827e02ec0b786110266031c0ba80e2832f3f8c595416f804a14fc5a5413f817604fc05d816e826702ec0998a9a827f18440128b49027e3f8a0b8d42317c1055e294815710f6009405d812f0b4a1704402875f02e2065c0cdd4231805065e0128be082e3055c55b412f90f62d0c097875f100a23a424785bc82af14a40ab8171073a16940c483350c2d06261ce819b0b0e2d643d387d90ac506161d7831a82e3055c05d852902df043c06385c502ea12ec5b3410f81762a74063810f152d055e2948157073a16943a3819682af02ec0128b4b027e043c5a2413f901e1ea41e0833f161d04be54a942316bd04160b181e91071035e25f8156817704bc05d950b01ae01142d085b9020a162c4b18658825f04bc0128be881af02ec87c817f22de1b1c0aa83b50b6e4f8c11f94cd01ae06ea097c5b9017604149bc950b027e22c40c2804521f2059c8b780d1076a16dc0f3802526fa05bc1c994cd070204bc18687cc82df05c40b741858b7204fc05d90f902fe45bc3638155076a16dc9f1823f299a20b20b8c52b0b4200742c3817118020e244468e4882e314ac2d084ad00b105be2d0801d0b0e05c44da818502de517c4ef4185a8be277209fc5870b7202ec08290f902ce45bca8580252a5608c402281550b4214ac364813f07261a14264896320fe16f471588030fce45ac367932b051a21540e58e031f660b1c7da413f8b724e0c367916b0fd6201c3694105a1f205fc1da85b727c6542c0f382090b3e18c49b3849d0b0640fc942938281d704e445740d787e648dc074856f0af206140bf823f07de081c01040bb81ae02ec01280eb18062fa498685fd008903ae06b80bb01d604142c68c1b10f2203c3d493931711041606b802515b60cd41e093570f4103ae012858b13b204cc4f940d7820a035c09f817501d504fe06b813f003a05d6a11875f100a14fc0db413f81ae04140c480bb22de161c09f817528461d7c40288790fa606de44a86da82eb0e1c2c3802517ce168c29f88630bd20e6418e88c317bd04fe1c38189027e508c3b0875f0f221e8419a83bd06c20b2209fc587004a275c2d1853f0b82203c3d4942102ea273a06bc105261a009409f8ad50176261c2c385530d82035a09fc0bb0b0e04fc0cb84bf066a0f043d387d910f2220a0cbc025156505d61e0831d118504fe0128985131a04ce0638fe2820b02ec08280450e6e1b4a082c0bb0a7a04cc02240ed8d8204fa075c025261a2f8206bcaeb10f2201c3988811170102eea8580bb01ae03b4610950b2a5603ac08240edaa56035c05d950b01da332c63382bb197503b606b858d017645bc87c816701a254ac00e950b26f205d40768c4a82eb54ac4198bd881af02eca95801d2a1617f458240bbaa560074a1d916f01a254ac00e950b0176035a0b8c5a113c605bc4f24105803a05c49bc85350b4205d40828ca882eb127c1f14171a6f233146518535020905be295849f088616f4401904d0fce12549cf916a82af12ac4eb4133826616840128059156504fe1919442826712fca5340eb8a6a04cc9bc80eb003a04145fb4133a1f245bc070821d012205fc9bc80eb003a052c29f83a70b6e4f8c11e916f003a079c01286c3243222bc42085670fc20164243849b07d6049c23e829d0cda0f6415e9149019d041619187bc81cb0c8c92940bb81762af456092190d1a12ac29580e481d703ac91b80e9054206140bf823d023d035e05d8ad101ae2b4c295805881db03b42d087c881db51ac60280ed196e23b464c40ed81da48d43f0880706ca325a076c2af06461aa205dc5a10ce1025659685691651018605d846701ce08f49338020804b0afc01282490b4213b400e8061012a51f42c585c1101e1ea413e82bf004a00740768095151a013408281711615041615f8025003a01340768095151a464425b8b28812b0afc01282490b1614d404a8105057e009403083a101da09242d0804d0b823bd440281791fda04cc09f817517dd04ce55f92c1156d025615f8025049213b42c588dd057e013401280610492041404a8347056603b49ad89831376))) (q (q (ReplayFast.packedGroup 6 0x41e85081c28053005401b8029020e04fc4e64029806e00a41da821510de081a10ac02922de08548c888d52519085600a8029006e4de46398c9b18fa1b442278c8e827f00542804029802a308c01b813f02ea00a40cb4207802a2fb20cbc015180d05d61cd9350827f04fc00a850113423b344f0413f802a31cc7668b4e81af0db49a5403789da00dc055801517ba035c1cd813e81af005401b82bf03ca4de487c83b502fe035c9c48239072605d4458944b0d0a0e043a286d11d5d05d600a8ca70d4232aa06bc01526f2279c4f086d104720c8c06b92a513e902ae87c817f076a45bc2ce85b103ca4d0c0558583250a1f3426b403782ea00dc19a86bf032e2cf45b381710a720ad20cbc3350d7e1594960852f073621041038b3682eb05d401b839d0b520e342b293a317b105d60ba803713260e6c2b2899e82eb00dc1ce86bf066a15944f685390caa1bfc39889cb0f4605c209fc015076e1c7413f8103866a54244fa4037806e04ec5e8803702762c9401b813b020504f633e8bfe8207040c06982bf10961b24153923e820700dc09d89ba806f005401b8c4f1682078c2d48c6909a248642c8813f10761e3c09c91650b3e09ac62f4037802a1afc01b810316ee486429788410e62204458e4103802a09fc38e80d3027a040c2cf91650272308c09fc4d10a5e22ba09ec01504fe00a438e4103802a0afc38e86c907261afca2580d70d0a20ec4208df11fce1f849a590c30d4a1614a668cad0272404a06cc52f0385035e00a903b243216546634037802a1afc4fa92190a5e00dc42040c78b524e8a01bc731102226ca014c2a507d1009600a827f13cd00761b68e088037155c6fd4015804a005401480c7003654ac590401b8052006c01b90d9047a00741ce862b17cd031e01b8029003a08f406b83c4803b00a400d8be0802b00a406c8037002a00740818215018e0f12081c02907be036401b80150206169433c4103806e040c52f40d980520f7c00e801b006e00545a18a5b0a9612a463c40c986e2377a02fc6d124da1fbc076404187661b7414788ac805300a400d85b90c921b3c9c1858b0052152c94c88450fb217042d1833b108e1ea42e3801b07822d72014c0410052162c124805f092648ba02fc037003628e2020d299108e1ea4a249299108a1f6401b801b12ee017c53b401b804a006c09f8041006e00a400d823d004a49ec12e401b808200a406c927b2a5600dc00d80c909564fa414840c9895628140ba8a808037006c02080d92a5604f2020c0c9004a065c12280410472035c12ecab307722fa2064c197048a097425f802516422f9c99680d510121d240648b7c84bb00944db4245806e08f60128a34847345bc2cf82c521f1065e0cb82630489065e11e80370bfa01140cb858b047200dc80e88450fb23f8c51f4245847a09e4122423d84ba091425f813d827a169411e413d8b1604f2122c03712e1036612281a700820054134927b04fa00741ef80d915220f7456c40d98b1603ec2a582931692244406c429391362324587427d84fa162c122804104d249ec2a5833b25321afc42088450e621f6437f93730caa2bca148c5c7153509f69f4824484d30914134801d04c609a4122801d04f301042fe804502124fa44c1426984d20f7c12281a7002a162c4db8b210a964d6a134c24504bb0974131c4bf003509762c5854b253221143ec932d26e6267200dc01b25310916122801d006e00942dc825d032e155c3648ed30d7e3a7a12ec245003a092601b89fb28762902122c23d048a00dc1ee8a3e848b00dc519423d806e282a11cc58b12d61fd4502423581ba034c4eb4229870a0cc484b4227a1a247ac0fa41819eba41ac0abc06f023d016695f8496809b06047654029806e01040148a43008200dc0268227006e013402c85a5008217f4a67838302ae1aea113c5fd14b9055e2b48a6080b300dc02c804100520d7c50d4059aa5600dc0208029042a290c02081570052194402c852b1481016602c8a40842b005400e8a0e80af015c3d042118e161482103c731275d07c67f6952881c7164407141db8b4e1d3a0e1c59109cd06ee2c89252836f0e9c3b440eb801e03aa0cdc5930d61065e1c982ee831314a44514171870a1d2a0abd2dd00f1051e1c9928e82130e4c10a410787be30d200ac2bf002901060d3804081d7005c1f74051870a014205dc113277d02567af8eae806f009401b8be90b1640ec42287d91fc6306a01bc53f006e02542d280bb05be016205dc0950b4a00dc01289b7028e1164401880506b23f9c7f69331031100de05d80eb0a7e00dc93d83930d8248642b488410dae2e12075c0bb006e49ec1c980250ad22f9205dc095017650ec04a85a5020e098c02c40bb8b4a00943cc8ab2812b02ec0128b21006e04241c98157132212fc34e80eb0129055e01b80bb02120e4c93d8094821302ec08440eb80b2167c2b380eb03ed04be8f5919b03bd043e12f81d481cb052c07240c789562d2201bc037004a043a01bc037200a00941c485a508b22fa201bc037017600945948b21253221143ec812e806f031c0ab80bb164a16940128be1117600da0abc0bb02ae05c40cb819a82e30094401880f1fce1ea40cd839d273205c20cdc02516421a7424c41978b4a065c3cf8fe727324dbc60d41978b4a21840a3418997ce486460d4171a85e) (ReplayFast.packedGroup 6 0x34084824d07161a1401f848d04320e843648f3e807f00fc1268048807f0034126810907161a1407d84c919863a3a006c3a7001a011401480a9007e43e48179408807f00fc054800d008a00a48b790f900d60a0c10681a0807f02a41d3839310aa00fc04940e98a5e0cc2049c1f9012615bc9f1403f82d200fc0748153058503a6074816981520034022802922ca13dc2cf93c081d300340228029007e431487c40a9a1f245bc0068045005206440ca85f100f2093405494cd21ca155c0d1834507b102a60ca800d008a00a40c885f100f209341c983d901520882006c3a7072600341ed816903f215bc9f58e09022a215417f917a801b45bc00680e9017e02e4363868b041900361d3839303e607e42b793eb1c1203840068155291505a61d3824d0726180c1ed81f303f215bc62993eb1c1203840b482210072086409343db817e02e43d9409383e607e4838809287b3155c3b683a10c9d08361d3839303ca08341d383930ade1de48b24361827e0d82054c0a9262d0d7e1c4900c806710b401987f306bd0f4674c84f11d0107ee1d586df03f50f162c78774877b1b3c8a84015802a2c1a10cc015043101e600a8078877300545de43a1802a3c1a1c5c01528950e1600a8a3086d3005447d4365802a29121b1c01517b90d8600a89e686bf00542a74359802a333a198c015150d0c7e00a8c24861b00545324303802a323a180c01518f90bee00a8a0685ef00545fd42ef802a307a170c01518310b7e00a8c2285a300545e542cd802a2e82164c01517190b1e00a8bb4858b005456142bd802a2be215dc01515bd0ad600a8bc8855f005455742a9802a3042153c86b07f10a762ac85dc853716747fc8036852f1b247c642938db24ec2148caa1016a2e12147c3b323a509fe2d384d10a5a100c27c427d8886473c97a42798b3a4bea06dc0db0405097662c91fb16d1022e2cd846080a3005412e833501160144584901d04d2211c5bc87a91079014612e808b00a247ec90986b3071609e2028c3350d7e09f480e88470f5220f45ba83350296014213eca9f073a09e619a9509160908c627786c50001022e045871d002a0864118408b84ba022c80e883b1082211c3ca87e10f5248d40b88279242647ec87c8167099e30fa13cc335203a211c3d4883d1659022e12e86bf066a09f48fd86c90116130413c408b85b647ec909808a84f72afc23d8ab481170f6c35f833501160d3c7ad8f531ed21a6c20e89991ec509e613d839b04f109f613e86bf08e62a74420852f0e622044545427d866a0e7413e839d0d7e0cd429c86550dfe20ac41a8fed0f52486432e8aac84fb514c57a427b95962b3429c865523e254a213cc1711ec61e9433e881f15f60bdc5784269aa5620b212ec01504ba2b74648859904d22d3490991fb18e21acc19487f1200509a61ce93511919097600a8bed1566166412e91fb2426022c1a782690d7a11ec6138b9907360cfc801426998de32246188b9f0d1a1f8a12ecb2117d209161ce935080af0e742cc8387107a18d402b879e81af00a402292c301ae4af2064c01517da4864611403780520114a858029008a00dc2a880c9048a0d3c33286c90ff90916456914d0c0903260148045006e03242a885ad04d2097415680f5076609e4425827b07121b243fe831d07821e847f686bf048a0f043cf8fe727322f9a13cc037005201142a885ad0192097407a83b3055a1b2413c827ba36618ec86d88c084f300a4022855104f109a60148045006e154406485ad0d9242b413482ad01ea0ecc13d91b30c76436c13e8543138509f67bb8d9c84f742b436489c30a8619547e342698d0a4bac75641839c9a1bbc72740c98cca00a402280370aa20974a2a8183019206340ee8269069d09e669c8ea708723a7a134c029008a00dc2a8825d28aa060c064818d03ba1b242ce83af0dba148c155826920c209ea135cd391d4e3a7c7958e4084bb00dc014825d008909a6113864d1caa350411c425d8b3a0972131c26311a23d847b486ed1fad098e35b87fb1ec23f243798f6a84bb131c94e40c98b3e127401080c903f1096e0c78884849300545f69509184506263cb81890492101c2158f88849310dc7c0423d802a2cc211cc6bd0d7e2e7a0c1c14f0306075a11acf39046a3cca0ddcc55185606ec61c42359e2a35a417d8f1e806f08d49c4801513b61afc0148045233e27844f3803713e2165418f4235a71200544ed89cd13ce27d41cd85648463005418040ab802a09fa014c01500524a842808049802a271a014c0ab0276012411880290c6208d411c823d164109169038b4a847b16a402d8be6847308d44db4231846a2f82024c235015600a43428899009208e439986c9047a2c84909823102aa205c05882450e2631b2122c59528a2210c3e793231912117463f423d873a08f473a8ead09be402a11ec39d0c4e321211cc89913aa274ca94881d0bfd012686c89d118ee012463a4235846a04ec05542358d92334210ac5a903c6096a081c4031f5d02ae10380151e0e00541c68b8d184614bc27e9206806f005438e827f0c6226841ce8102804b1c740124029806e00a405592a1179902ae014813b005213b40558029254200dc10a82350712031c59041078a5e041c960423580524a8401b8be0842b00a49508037132a0a9c36490ad01ea08d46f641c38a5e)) (q (ReplayFast.packedGroup 6 0x112c99585e5049e0c2481b8d4f192608d20dbcc0b055201641cd81b7070e0efc3d0875f27da30320dbc2a9032a016496381a70e3e088c578419597e20e24154805910421e847f692071819064e9038af482ab0b6c2d8859d07ae05543638fbe819f247c374408b9ffa40f48fd871b22a2022c3bd8511258e416408a872b036d022e38d91fb01161dec130829c811747eca8c819a80b347ec5ec81930116033c948868523f6024c02c8079001a40f40ca81e90376076c62e41bb8942110c0dd41e995a6076e8a885470a223f3a0ddc5f907da2f4a0cad1fb17ad064e8fd80cf2522022c049805900f213b49568195032630ba0cad1fb019e4a44045809300b201e49568ffd01a200342d384d109da16440ca846303361a2427d827d03c22b120cdc463225a45420cacc2d0327118c8a884fb2259033e38d808b819e47ec62580cf011647ec6338c610326316c22184a10b4e45bc068952910764134248820d18a9064e04580590445022e067805923f616c40f392c703260ed487c8195187e31840cd8c5b0b361304045850b0a223154223932b094e1954349863b1d19066e1c48399064e165433e900c832b47ec0678c4a832747ec52940cf832a033c02c819323f6315c1118c5d07da29542a290f902ce16c41da93e30ab2066c56986bd0b3a12cc39982968327033c02c91fb258e064c5248a4d0a860ca496086bd0caa47c20c9d2c7019e43e40b3805923f6066c0c98acb158e151432a832723b9064e2d891fb076a4b1c8b780e10ab643e40c9881327c61674246823f109e0d440fa8139008e00e427481ba83370e1c8a94195819e01648fd819514a214c40fc92c10d7a30bc42087210fc2066c5674195819e43e40b381db0d1206520edc0cf21f2059c8b780d10b4e13b40ed916f01a201648fd822303d1076e13f92bf03b507a662892f503e21f520cad32b0d9e1ae2067d1fb032a31249638c4d0b4e033c2c2859b0b3a311c564844303c20e3c30340cf832a16c41d68e0903224b1c8fd8c4d1892128c26b881901c201640f38583045a311c225866f0cd6033c11085d503d108b696382238ab2022a0cad0f923f606549488c470cfa016452580cf21fa4cbc2f28669044631141fb85450b11088e2889410832b06548fd8c3700b2292c2d883b518924f8c19782210ba212cc56485970caa3112110d1fb0d7a016452585910116311c33e84a10e02210442187e10f9e235a0cad1fb186e30a402c91fb0642292a02cd1fb00b231548fd877b0e36065402c9213188a11ec61c41e98cfa164426881e91076485a0f4c5a70942110c684878e832b0164a8591fb18ad0166a85921323f6065402c81e90b361304897820d0442313462083990d01088620181f9989211ec61e41e9a3f607f412e840318b901660ca90f902ce45bc068950b23f607f40f49291019e097462e8c5b0d12129c2d3805904fd07a60ca91fb21f2542c29b92130e3607a42538c49187a318c23d8c6083d3484c8fd81e9189a317462084c101160ca40e58f4e83d3484c8fd81e9098239f20f4cc3b188e11ec62d4195832a12c422690f902fe45bc070873923f6542c29b83b5242616c433e877b03d207e4106cc67080631820fccf9b0baa06820f4c3b5210e442499583c3268a19fa0d0cd8d1f4210e42178fa70fca3dea0cad1fb2a1612c433e83ed24261dec38d8195189a312435e854309a2110c1e241958cfa163ca9488430f9e492461e847b18c50516927835b1051040e162805b151a079c1da8103207a1c6c23191511ffa190ca038abf028a1af4559929b09f60e444fd8ab520ba1ffc1c0863307a62a842a38ab1059e144411b8ef6828b0b1402d8a8d02062afc8a886cf071a05140ca930d249e27ea0cacac1028a0b1408191510d9e2afc2c8926f23ea40ea0a2c05b151a0b1419d832313f6484c55a4103956e040c4fd834107821e847f692c1157d040e02d8a8d076a0b1495e8ac1242609ea02dcab900b60b1438d8ab70caa2afc2a192c10d7a210439886ff067e2a8202dc1a113f60b1408185510b5a05144c1819500b505161628d01157e2aec342867d1572150c7e74103858a2b0408189830b5e34040a28aba820716a402dc103156e016c55e4103834227ec162810315764a6c3428ab30cfa1afc3648fda820706844fd82c5157a2ae42cd85af22a24a6c2ec8ab30aa2437435f86c902062b020d0c2c503422adc2318689157219542a681f3130612f40f48831103e4f4a0f4c2c522a21b3c0f486fc83e72ae432a82c50e3616bc6808abb0d0a19f43328fd483d30d0c55041a186820e74a298abe832b16ac55e41099cce509c7314089a77a088c87f407b88c60a14145871b0b5e0e948e981950212166c2ec866500f60d240d081d3268a08b4669407b8b5e1c6c2cd85d90cca0e948e983d306de01ec18881c90111042607d819508c60a14146828b0e3604ec1d291d3019604242638665225e15d40d083d306de01ec18881c91a1d01ee9a2822d00f504260ca8463050a0a2c38d85af074a474c82c85d90aea04240d0c3c906920e0435a90f2832b16bc38d80fb0aa241642ec859b098d042697b808881930b24084820705be032442087310cae0ce417382a8821304fc084416983d2519c185835c82a70cb417b410986c60a8402440a9827e0122049c67d17a900fe33e8b28801b) (ReplayFast.packedGroup 6 0xaf40768ad72536280a076c14515ee03b4501853115e903b615e838d01662a5c0a28af724262fc457a920723ea03b2059c14515ee016c57382bd02ee2fc498a876b0b5e3fb4059817325360ab456b943d15e102ce02d8ae7057a07f40a28af702ee2fc438d80b282ef016c57382bd0e3605dc56b86bf289905de02d8ae7057a1c6c27d414580b62b9c15e814503d22fc20a2c2bd03262bd42a88a030a5205dc54b805b15ce0e7c0b583bd065e1af40a286f88327016c57381f3057a16b4156817700b62b9c15e84630d122bc433e89890972165438d8a9703c62bcc26385ab01aa3edc292827d09b22bd20bbc2bd0b5a016c573903d22a214441569059098e022c15e405b80b605dc1cc839d17e24b1c54b405b95ee016c501834107821e847f683890325016e15e805b04ee2a5c9098bf108f62bd20bbd35115e9016e0c8805b152d05ce2a88af51d9a2bda015cfe7157230240b9802b137905ce0098be3018f4864606409f873a0e241df809f01f6237c1ce879f0f423f9c60585ab10d9027e1ce8389137a0efc3cf8fe700574e6460540038b3216a41ce81e307124eac31383bf03de402c9f8879f0f4219dc7f382170ebe080c831817702e6027c0158003078e1ca439280c701aa09b4222836b0e4e1aac16082b084ef16a41c489891fd6035457942718b361304897426b874e16c40f3859b0e361ffc2f042378b5a093c01a422b876649aa10fc68d0f1107c60b181d6834308dc2384033834e374c6ed8dd51bba07340198dca819f15440eb40ad815a0e0205dc2990819018613d828304fe0a5c6c440538e3600ee1d282a1013a0f541b780cf00c200ec332891f039a0dc482781090e4624d40f6848302062f8c606843b17e100ee150809d074a0f541b780cf00c20dc448f91fb021209cc01d8dcf0396071c07381ed0cca014c24186c91c0216bc2ec8571017600d4a468c9304d502ee068825f03e208ac3b940539b9e039c0f691fb046619946e783f907ee097c2f185ad269a014c8478b8280a701d4364868502b6068411c8fd308423f3201dc2a1013a0e941ea836f019e01841b88109007602ec33281d70aa20cac029848307ee4d148e94053854219941d28109123e413c130865717722e74553843b174900ee150809d074a0f541b780cf00c2247c8fd8109007617742a881d30656049409380d12386014c332905d0372423c0f8cbb9162a2e9413b8bba80c3130468080610bba15dc0e581d1026d07b68339068819f0e9415080cf02130a84084871b1cb104260f694ef02120d240f8821e83db53bc10382a1074a0c7449c81ed06720abc80e88410fc21b741689235056909a679a86971e6d0926294909283e30d949f4820683db07c41a4915106ca53bc0f8831d049245441d0848b108a1cd40f685970d1e0c0a0f6c1ed2702195c0a04249a2a2092201dc22b21a200ec093424983e20d2418e94ef043f040c93d8079040e0b241c6827083e30a8404e871b021353bc0f882c90cae1afc19c810883e30a8404e871b29de081a0adc67d1709037e6da8fd121a502d60a1830280db02d4081403389b600ca012c02500bf017c0cb806d058a017c16f826906ca405c9f6406d80da0b141cd815b0712040c17b820b0026037c1c582e1064e1eda0adc06d02b6040a06fc1f105f501b602f952b00da0d941b18197040e0e6c10f406daa1601b402f952b06c6065c103839b01be08241b2821f8666092206fc207032e014408180df06c901b602f838b0d0a0864036405f859245bc87c85b7074e017c0ddc30f101a1c6202fc05f043e0864332890480bf06ec10f821921f2059c8b783cb05fe22a418f820705ee0bbc2d3805f05bd06ee10f82192a3206ec374421f858a0e9c2db952b001a087c9d282f702a6040c11b838f0cae15b41a5836504e3504c16f421f872245bc07090f92a5616dc10f9317068a09c437388150c8d0b16a95836285873d641618f6f0d363d9a161cf5905861a647b242c38d2e3d6214bc283083a3662141c27b04fe10cc20d8d8a84ff10dc21a87f684f722e4688843908463e62130c5d51d550976892908a849f15c43da424d868220fa11fc2eb05660d520ffc4c10c1906e611f845326761ec20dacaa5279a2ec20d5c1b91c2106a646781ab035206d470841ab9a6606ac68d40558b2201520f7c389270d02c61ce948703de02c409c81ff024108fe229823f0856104c6c5423f9afe107c7bc423ba1ba456c078423587725172106c665041908b6028884a844715cc8194221906e4a72106c71d07723aaa0fcc6090cc107d695081f1802601e20f4c71b2105076e1ca91e304f245bc16e90f8837754ac3bd41b7836e52ec6b241b79cee10bc2118f08832b513c0ca8f1b08723c720cac423084a3cb20bfd0f902fe45bc1da81e7032a2144995419583ce0f0c94291ec83230aa40458bfd03220aa42d883b527c643e40ca8a3b02fe055411f8816832b06540c882a900b20e6c04581b714d2280c53d86bd270906de1548389032a016487c816722de0344a85839b037616440db86bd0c72327a0ddcc9d04762ee20dbc39b08f61af42c89003067e2e920cac1910552484c963822300f10646154916f01c216c41da93e3102643e48fd81e7034e065496381910946087c0db859d0e4208fc11687330ab2135c36481f52202160c01c82610cde)))) (q (q (q (ReplayFast.packedGroup 6 0x27e332832303de09347cc4003873a0e241df80030f3e1e8447c809f1839021e064815305be0b842c8805f0cfa021c11e40c982a6017c1b4819705c208f409580c882eb1914a4d412b859204ac17741678386481a0a9c175039a065c16f817b030e0864081821b06960b2433a8273029a0ea4903883b1082210c7f387e1103e059c09c80d9063e1a0c2d9815305ee50740d041678592195c02f823d05de1a3412b86a302ce126c0ea8219022e3d14048847d21ce0ba210dd3cd06c907360c3817b029a0b7c2c887071086207c16486570d3e1a341774175830e05d416f4187830e017c11e418782f6053407d818726ba0da414e8102838f07540eb831d0491061e064819682f7004c10c414d871e040a09bd4f90c824352094caed02ee14a4576859109a219f4576821b27b6138a069c637258102ae02e80ab038e074c01d846329ca45342b893c28077017405581d30076166ca72403b815601740698129069243cc231871b0076472a094c0ab22a20172069c05d01561c6c0e9921f0155017605581c703a6073402e8fff026e061c9c5405d8cca034c0e381d3039a0c740d3824d1bfa3a647098129049a01dc1988b5f16364e4c3d287a31c9e1e1c39882a304ce0994139805d029a0c240bd414d80ba04a43a987570e9a1e0c0a686f705e60902198c4dd09b63a9c8748e7281a71994069835b06620c52069c35b007a0c74069435b8cca00cc0e98f5d067100ce332831d006600f418a833101a7457c8de82ab211e2e1c5c0862d134500ce0e981c701560cdc332833900d2452c830840d0bc600cc0488113023a1f2c9ef822f068500ce0e98665067210348308069229613b40fe831d204645dc019829301a50ce619c8e811d320b3c739435986b20c341938e8a86b339c41608e6e86a30aa474643459d4639ec1938eaa81a70a8c9ef908f01a626921a1d08f16f50ce619c82fb064e39b219cce7f05a239c219bc5ad049e227411040b58ae602d2198c0ab03a607fa106cf0d05f63c220c3c1cd03a6071c05581370b6238241d8940b1ffd04de2d88e0906ea3ffc04881130d8e093c09b413187a2384a055c0ab06920832055c1d301560124106834b043204c436483a11e660c841848358826302ac024820d069608648cd808f0592071c0e981870cca1b241d08130815702ac07d8331066e02ac1a7433781f60d82055c34b01560cce36483a11ca902ae1e780aa86630edc024813f069d00ae21f802a865b10bc015432b886200aa193c42d0055020e041802a8647129c01543218a8600aa18dc4bd00550c46215802a861b10a4015430b886a00aa184c53900550c0e296802a8603109401542ff884600aa17dc42100550be620f802a85cf107401542db883200aa168c41700550b3e20a802a859b104c01542c7887200aa162c43700550b06219802a857b196c01541f3a0ce07ca110c55104410aee006938882d74c3c0b542b5834e11520aac14f02a901461db80508563071440d42af81f60a6a156c0fb006d022e045805e80b3016402f42938b660a4a0dbc333064e2e620cac02b036e03dc0ca42a9884e00aa14ec0db05dd0a662a2802a820334d474681011bb908c611894e2852f19cc2c140d381a622f458640d381a603545ca42838d0a056c1488db28103020401542699e5209a479486990d363cf213fc02b0caa3aaa0d1c1df034601e213ec02b0a3a40dc17c427b918200aa13bc57f0afa146428a831a84db5374015426b8012004404c424d8caa00aa063c0c71c9d06260c4802a848700ac3328188846b12c4015421f9ca2393c34d8e4a840700ac43b8e7a83e7450c89c829483df100c01541b9873a1d6a016c02d06860cfc1968a66805b09346a1401f825200b400f4085810a00aa030c0610055064e0dc802a83230be4015417787da00aa0b5d03f006d034609f820706720b2202dc54d0057016c01540c79c961a64729405b818e064c02d817703e5031e154871b018e126c15484630d121d8c40f80d120522ee2068c19324ca016a063c2a922a21b3c06381f30ec21cc40f785dd0ab207a42888bf1065e385c93c816b16cd031e063875d055240f438d915101a2080c28881910bb9080e38d81ef053a06460c884c681a3118c34491510d9e1c6c7fe80d1207a059c2d8859b055a09c489785290a22126c02293f318fe0e4427d826a83e707bc51d40c78ece211c06341ef83e64a6c0f786c919023ae20f9c23503df1c6c1544193805604ec154417fa24203220b9c343282500ae0158bfc81b71e7c3d0809f9fce036a015c02b17a6027c1c4819107360efc3cf8fe7164e41ec605409f813e0e6c1c483bf0f4a207c9a889ed197a087c5dc409f97a600ae0b98b27013e12043cf87a11fda54a401540db8b560e7406d931c82e70aa48fd89bd0552302c257817300b60ec42d883f1181205fc51d92130f762fc4a1b85d52736090a0bfc17300b64c0c3d0875f02ef4c246064173855247ec1db829b1476076c5f1819d1819052e33a869511c905168b780e10b620fcca85859d041205fa036c06d182903b6835800f00224fe205ac5790bb102ce059833d066e0c02059c2c706660b3200ac01505f60c340a58330802b005405a82ba80b7051402d8ae7057a02cc54b903d1ffa01ac0768ad7072205cc0d3871b08c6482414e84fb205e463a0b9c05b15ce) (ReplayFast.packedGroup 6 0x21c127822302521ce439e804c82530d1c15980af05fa0ddc1b893d503824a52069c0790066034c1a381dd031e52048f0827a81a701e40198347010e1544a4082b300ea1994151816701630eac8a19053219501760e2818b102d013e7dc83111b4100ee186832b1b2900ce01d8079009e00cc04385510a52095c02e813d0162040c094825701a62cb42728bf681a716540bb84d101a504a62a08b8b00aa3082058c0790066013c01d805d011604f202ec1d103a6021c2a881cb0a5201d402e80b102f22bbc0948ae882f302c40a680750b3206840fd8179038e2ec20fdcc951966355435e93270fd105e603a8599057a071c64c81790d0a199471141c789a205dc35e86628343166403a8bb319761af415e81c681630c741ce91b7073a02c43e08afc81630e742c8835e80bb07440e980870aa2072c294831d04ae2cb402e80b1153e11ec54940b18b261af412681c680bb095c03a8b61152a2c4c5a8814d0b320af436886bd0df647d4384403b809e00ec0434033809e021c019803b83ea00ea025d15b241e1c6201dc075069d00ce01d804f00f2012c0198685010e16b403a824f00ba0a8c3328243045a0a4c391877f20d100ce043929d0b0a0c7412b8075027a00fc081838907821e7c3d08fe70ebe00cc058404b80ea021c08a811b023a00ec0278665069e0a8c2d680790342174c1d9804b0516084401a404b8766199403c81fb0afa15fc26982fd04220a1438591191d82075c025946d08dd08462bf857d0e32144c28b82a7067107ee10882f1053e0dc41bf826f052d06863328685244a15c401a81a11a4a056c75841a1a37a07ea01ac5ad225200d49e1403b809e021c03c8075007604741518685045e46f43d6834f0cca08dc0ad8cdd1a4a0a2c14082631d46068417f8e8884c717341d9871922320c3c0eb42378cca08b2117c03b0d0a047403a834f0cca053c0ad83392286478416c8d24845b09346d08fc505fe3e9a05bd06b1e0a02da01dc07504ae00ec11683f9048508b6003800504be075c39e834e834b178c0c6d057227202da0accda91f5a0b6c7ca414f829e366c6c083271b41053e0a78f8b058e3e420a7c32b065a3f12056c0ad0b0502260a78816809f013c044811d025f199418a8f5d042903b610b8f90812b093402880750d0a08b4364813d1fa502260448079009e03b4043866504ae02540c985d50b9201d4151812f050e0a2c38b412f810e199412b8095032617541268485021f1a140ad8fd481db021c0448665009e450c08785c90b9e41ac20480050bde178c2f69087045e03b469f815b19e9043e027949f009e043c8a18665010e41ac7828409001e04842f180cd045e07d469f86cb04723ae2087c04f0112021c2e585d120d63c14204800f024217bc2f680cd03ca03b204ac3f90e46043a044c07903ba013c12b81a3025a0694039825f01124d141fd81b28113077412b81a3025a069403986650366098c0d1404f810e01e403a855105460564027811d03ba15440d1818d0e46199409785ad05261a14364808920d218a469f827d0a2e0252027c0750546021c2a8804f046e19941324237810e15441118111022e024417e8703066d056603a80790546021c2a891a302b2044408b811d0e72088c17e4159a34601d415180870aa216b40ee81a3031a056439e852704de08dc08d82fd0afa02d401a821107660a7a11bc0750546021c2a881a303ba063439e826f03d6468c0ac85270b5a177411b83b3053e0b4c385861b012b1a140ad809484c746d4131426583ba068c0c4812d10cd097603a82a284b3300c51c80c91809002e023800a84af01d412c413d80ea04f20bdc17b1a6109261ab86651ae5090669982fb1a5d070e69a81c31a6507ee73d8ea3065a34f207cc1fb01f108f68e18315024d03761a285d306b2037210ac215047a39cc1668e80847b0c341738e6c84370e1410d871d10e5086e0548087276d08661a382b30fb60db41234217864e0b3c7d342159cfa39bc1688e8c841b026c0d94205841a0b441938f1a83c70db488e40b381663c9a09fc13f0559075672e8e5f05f234aa0e6cda7064e36120e1c3271a5906ce3328166835f199419c41a19b3e369c17d8d8e832f00a402241878baa369a0a9c0a702a505ee746832b1cdd059e0b38d2d1a6a0b4469741718672011c305416782ce39cc16d8e8082cf0c041958e6c82a711a42254149814642ec0d980f2825700f41fd85e30819037673983511d31024e7ae8f050249022e04987a11fda022a049c2e1012626fc1db83c106820ca403c8bf3055e484c329935d1651024e06e809317a90376a958b29073a0374a298c1481bb0cfc5c24093812601e406e8b2926f20ed495e8bf3182e11ec60a40dd81ba1e7c7f3907b182503761cd809305c205c45f281f50ca60efa049c34128ca022e1c49207182901d60a9812b0116024c15080870cae05245948c1301ba1c6c231825d224a37bc0888853101a08bc03a4149810e04ec33e81530cae021c0a692891086207c0a44153810e1c6c095815b2829052623186890d3d050e6d18fbb05f23ea2095c271010d03260a18166816f52840904093810e1c6c04382a104e2024ca0a40a19a5639840d78e0a804f16a42cc839d03c60e249028167042a1344297883b108a05240698fe7042e1cd4989820520c602840138451016d)) (q (ReplayFast.packedGroup 6 0x38241ca909b025a41dc9f18371041e03cc2d893e303da083200ec0030982030c39d82091e8e049c1b6868700720b5a005c00b004a16c42ce80d702aa205c0fb80bf0172087400e40258016003409f8049000654ac012820b01fa338416482e105de0b7c1038363063e134411485a70f524be2005c00b00ca017c054406583b6002a026c00d0555002e03c800b009a03ec032807e809b0aec005c00b00f2003406980030166434405f952b0006003402683cd00ee0d340668e4481a70034069404da1a202fca95800d0b3a0f34026834d1a56033609b81b70815002e066800b00f2003434292eb06ae0ad473240d3855617ca066c0cd0016019403c807f801a0aac3428d291ca201fc0ad40cd8016015615d80488017017c03c800d00aa4b1c1a6800a80ab000c40b859d0b623efc07091e306da0b5c01c8047030206ca026c10b041e3ffc2f581f680170ed42d890f922de06ec00682b50b3a1a140018227102e002c02a86c9009a05bc11c40b786ae00ba032c0b700ca42a49ee8816816f16c47ff8e0900c60db49f04025801a0092058c4750f25029620685e323b1027e00181268117022c04f8fa7059a3ee204fc30d05a23e6a045cf911ef60b9c7c240898112085c07682fb1ef502267c58fc505a23e82043c08705fe0cb47bf40879b1e0b3c6c2408585b63e9203ac519241d01762ea805981e20a3c892405581162ffa00bc2150baa0ce2009c017027616bc001805509821cec0618f47002649741c18127027214a40e78077180a0adc59781b91485005e0a2801680ab1f1c34280031ca1005e0ed813b180a0adc02c83890f72425a001c0170006016c126813280a308fc1ab404d91c23ab201fcd2d061a34d2019cd1905ce3452017c033005e0c441868d7280673d246b8832b1ea900be6b682c51e95005e03a8017054500861888e72803f38841888e1e802f19940018017010a0af40108017057a199400f80751d1a0c8c600401f8cca005c15e8003010a09cc29481a701f60cf4010802f00660f0469a8e8d0f46044408b826b1e8a4fdc19187591bba36c47178dfd037a084c00f40338006069c03a80131e8e09240b09134805f000c00b833d0cca0af404282730a5203ec01083c11a6a3a343d287a30222045c18a83230f0e1d646ee8db11ce6099c0df81bd005e084c21e4021810e04740c34017810e19941268261002e09340104017849a01d45d88033002e0c8c5d7403380ea06d400140178cca021c00b84c10baa043a00bc0170006069c03a8f5506ae004ca3d80331759008633280211d1900ce0bb8f828043095c1918b19048a2f0a00bc00306820c7400b81a700ea0a8c01682b517660eac15986dd062622b200bc0170006095c03a802100662a540a680c9165900ce01080170712000c12b8033165a05cc54540338042000c12b8367165900860018fe9002e01d40a6800300422bb40b98aa48043005c03a814d000613b40d38258802f005c010800300ea00cc7f48be08067005c00180751fd214c460140178042005c12b8003071200cc5878173165900ce00182570a622cb2010c257010e008459682790272041c00b40218042021c13c813900060c9401986bd01b216449ed403380ea300a010c01304ae00fc04382790272004c00183250279005e12b80751649000e04380170b36130401985af04ae000c94e807505460ecc0258b2b013e2cba001c087004200cc03a80170982000ca2a8f47018602240e781210a4e0a8a001c08700060c8c00b84c1049a52aa001c0870066005c2cd84c1253a01d407d8c01073a0e240018aab00aa2c02001d35d0f3e3f9c60e9315000500ce03a8a39071200cc07d8869009a040c9ae80db147d0136019839d010e07d451a83352a122902019c2571415008604381ff002f01d403c8033009a01740108665002e047408a82a3014a0144058813d019a418405b40cd8322209411640b7a41e456c8f08848816300148358191046621ac02381a3060a30145c083091a8902960c781d7014a0014023819120c241a48a586df109102960c781d707561c8c0c8906102c624d415c865f20d102566788ce9065a070a00bc6650042025408b81890086033400b80a5031e07c2052c0950042199408b81890086033405280612942043412e83ab22e2450c14f409580ea0a8c0438223004201d4058812101560e5c04a40b18cca00840888289051a062403080b110d60fec45681a4816319940c4823300c2008403a818f00a206345c09087027a006204ac3ab02420bf40b48738804319940108094815f386469182531c350256043859d03ca01d439981890322046c08a906123c60a8c1b7836d06e20a7c8a5915b001e16b413b94d28043021c0888117023a024404791e30112088c0108371015d01760268033010e01e403a855100ba047408d85d50b9e0a8c33280b7012a089c8f188170d0a0dbc0e880b102b205440ad409580f2013404a40b7810e19940bc405d80f2013401980b7010e017404ac665012902de03c8033009a034c04380b70cca064c0bcc733012b021c2a88094816f021c05b859d0aa2450c0bc81d103ee483c3a14179810e15448a1920f062d02de0438551016e034e0438551025d0136019808700f20acc1a380d3023a023c02685510392073c18a8219016204a63328214809b023c08e81170222) (ReplayFast.packedGroup 6 0x6e01480d101e6006a039c1c3031a0cac1638e70805301cc33280d301b2006e0d28119003600a47e5832b1f1d01ce0b3807301b619940d28119014f3aac0d88d3c80e704640d2827b016a054c2f685e501d2029c47b840900e64ad481b8119034a04820b3c665036615fc0d28119036a036c0b38509028906d60d281190006031a0d9c5830366069408c8665012906ce2c180db0cca093468641b1865639ea0d5c24d1a15069607491c2834734d474c82ff1d0102de17a80b683433a9474782e71d0506767858f0f05ce3c220cdc0930325066668f8d1d061a348a0c8cf1905a23c2a0c7cf2d1aca0c0478d418d831a070a063c0c71e1e3cb41968d668243070c0c682c7065604820c6ce99065a39ca0c5c241058e0c0473f40f781ee0fdc18a83f90bc6443403041878cca03c40c3803908020ce20c3c0ab01e200f487386650ff9060606480f102b105fe075809c82e30324263408f81561ff201cc03902fe03c403481ae807303c4055808f007207640b8851b226e093433341718cca02ac0788170811f03ec078808f012d05fe0bf80fb01e2023c0bc80ab1cb905fe33280fb01e2023c0bc8e810dea199407d80f1011e05e401e8f9f21ce1bc47d14179807a465a0bbcdc51b861bd46e4416f82b60a446de416b819207ac387416980060aaa0b1c0c50095057e062808e80f30c9c03c405d9bd60c9c6f4405580aa3cb2012c05d0049016602c8024809b0134012401380260092067c0cf004900d601a8024802f005c0124159a9ca00920abc1ff0049055619b8024816b02d4012415184e20092029c0530049051611d802480f701ec012413fa44a009209ec19b004904ee13c8024826f4164012412b851e0092090c72d004904768a88024823747f401241179bf2009208ad2f1004904469508024821f4a6c012410da25e0092085d1e5004904268668024820f48240124105902e0092080c3ff004903fe85e802481fb118c01240fb8b5a0092079c5c9004903c62a8802481db16c401240eb8e360092074c4c1004903962ee802481c3176c01240dd8bb2009206dc5d5004903662e9802481af174401240d38b9e0092068c5cd004903362ce80248193166c012408f804a023c92e8315035d023e89b802524ba024404780030192175c11e80dc8193000c46c914d20c21f2c05293df0685031e0638f0d06563592063c2c7064e357a03cc0250982000c8a6812b1e221a547894049800639640648025000601e42608665018e1c2c0008801213a199402440c9804a01e433284c10006087a062c5af004903061158024816300942d684c10006049c060812503260ff423b846d0bc6179413492e9016102fe01294d51c4902f6920802481170c6c11a89be80af015c04540b982760092059c645015b41a4001806902ad01260018e4e804b0b2433280250092000c9d340a98006024a013c003007a009a050c2c71e39009601293888117346c0d880a080ef04ec012c0fb0152009202bc077014206b40d54025804a0cca00ac05721060054045871d0996000c8c4836f2525015e8418015031e16b42a885d300ae02b405588a522f24f0c01c86830afa04140b594bf035d02b602b9083002a174c2a8818f03ba0d1c1a48665006e02b42a881d70b5a4f0c0c8857d10d60412056c551031e075c0ee83470692015c01b89350159015e2a885ad24ba063c05981d70e46015a059d083002a174c2a885ad031e02ac3418113012222948bc93c30afa135408280eb0e71015e0c780150cca154484185ad24ba000c2e981dd03ae06441a38057015a24d41138685029e35040ad40ada29622b202bc307272d00a6163832d1f25006e0e68d9e802b420c0c780570aa2022c014871d07460054001808f0212006c8c4401580ae154404580290e3a009400a408b86921c72044c24d020100a602b85510cca00a412d90610d060ee41d08142810f0c6c19190f0804b000c0bf4015874602ac49c80150092408ca5c80d10049015e302818f20c21b7418b834904421c72014c6830d91009e0218126801b012401389c5001a26ec01489710536040c1c489c3240e50ec42389b70f521a0c2fd89b8805300344dd8027138a0e241a089c3240e211c3d48d51033a4b4c4dc89b703322642006c027138a270c0068991009200a40f489b880531644024813b020605343b88971253603944db400d80920034963930d029a26e44b8832f077a493a013c0271376270c01489b7009204ec94d810312e20534064402780920edc0438089132216a47f489710536040c0138057067e268a044c087136e02241c4804903b6040c4b880c9138502260249213137211ec4e1408780520124044829b12e214c44e14029810e25c401480898206407442087e1246a270a043c33b0a761afc024813b22a2177c081408589a20c0c0fc405f9e420b4478b405580aa0aa41938f2480ab3c2c1608f0e80370dbc1234015a6f2086c9bc805f015200340af8015258e015400d402b89c200aa03fc1ef1f3d01960438f8f010a367a02ac76d01d20eea026c0890baa022a00ec0ad052d002e005805f003900966dc8f0301fe379a00ec0550017002c006801d004a464401b40258016167c01281f70f56478c05e8750804b002c00e800d072a009406283cd009a0d340168e44804b002c00e804d0d0e002c2d8801d06da))) (q (q (ReplayFast.packedGroup 6 0x4784001806100eb131c023c0c902b100d63328187008e0d2c01a8619006a03c40c14035808e0d2c03a8233069203c41e7813f0ae200d403b8d25047101de023834b079e513203ac07700f201d4067804701e20ce41a48181069648540c4800722520c744df8595010a04e48f58e3d134e49144d4408580f201d4067804701e2060490a8189000e0f3c34292eb1fb501de03c8075019e011c0788339069206041a592150312001c8948077019647ac12a828280f3011c1a5823900ea033c023834901e20ce4894834b23d6349203ac0f100e9011e07881dd008e01d619c851b0239011e07881dd03be04b402380eb01725342038c0ab03b1018e0c581a2809b031406e401380260112021c063029100766a2801d058e02ba01fc00f03be00f492f402182f6008401f4011802200141fe83f90bce11949e84033805e06b401f8d308053383470982e71c1d00766908d1d064e348a004c009018a0ebc00e850f082205d438c401d809a103c005c24d1d1a3a0417c8d348013013420780090a1e00a400485070a1e03c407d801d00d60134207800b07f2439c0b5817d00e2010c0199021011100ce035804d081e46f4085803305620ba2038c0d7021a4fba005c0090a1e03c400e806b009a103c29490e300164fbc1e78d5d0019002e02391bd07d601d400580338d9242b4038400b8d92002c01990d50472050406f8a22806700cc0408083145a038c511407583ce011c8de948105d20b8c1fa8085008700b40ea4009803a01ac026840f237a0fac02180090882160403a89c92372439c31181050ab2097c0e586c905c601e46ae82ab010b0e9c1c8947880f31adc022807916e634fc4d789b1130207842c9808480f3412c99540758ab20074026840f237a072c0e282e900ea0fe492a83fd017e178c04f807880eb01348de81c503960ba40218009081e001412f807508d6017403c8d3f25022dcc9aa828904d101e611c807080eb0fdc9a2862f22dd010e02680c901ae0fe41fb825f0bce178c9fa4009803a01340218009291622da021d0e704be079c07681348013072c02691bd038a0ba4021801d081e00242f3861f215e11fc1fc80c508b6097a004c23907fa0024002825f03ce03b42c1946900e309340a14043881e46f466b8d3f00e243fc2f785e3215e0ff42c180ed04bd0076035804d003a010c8e187af08da0ff42f390af012201e403a409f8dc634fa03cc3fd081e46f40f3837d06e64b9c0cf82e500e2072c69f807881230ff48de80f10a160df41b98cd525ce0bac03883530f8601e611c81aa80d70134207809f00860ff42f390af2386000c092806b25ce01d60629110809b535410a401f8332007c19582c51c3900860bd82c5004100a603a8029009a0be46d340759f7a3e741808d96809b0b9c0144027800e000c013804c80ab001c0018125024601a422f4027833a0b341868f1c8047001c00187648033199400c8091004603c400380550429006600380f10006066c003802724aa006202fc00302fd013e003802700474954011403b8006001c11e81250cca064c8e880fc8033006434d8007000609a46b3831105f23c3c78e915b000e000c092823d23a202c2011c0070006199410f40198032008c69b82f91d1d006600c8e828047006401186651d060c047524023803208dc06d8da8803300641f58665029e008c06d8da90656036c7ea40238cca006401d804e803301e4126807520c202a40568023237a0062011d0611df233d402f805d29aa43747118eaf05e605743be878120e61d5402c84ed01f6140c88a9111237a38146e38edd220a008c30085e3044a41a415f816080bf418477c80c919ea003c7e2830b1f72119402f8eaf0166478402284f31c4502ce67a84ed01f6160c28a8e2305e605743c08755222a1b9470291b91fa502b604680a9849a19947c8407980f239d2050c007098d01e61fc800520d2178c1fb4075849a36040468da080bf0324232807480b341ac02c840880bb03c408a906b00b3178c8774055800e02a2019c0331a2d0136003800303223c92014cfab058a363a007c00f02ae001c07b402586ae1fb41aa401d8192470a007c665003a001c0078188803b001c001801d1e45003e0af800e803b001c0018055061a3c3200dc0a1031d001e3328003003a013402c800701b602b4012400780b24184200804d003a03a400383f70036000c79a8dbb1e1e00a40638ee71e5a115c32281131eba00e402e8f370176012413a829918b50166074800707ee0ce406d801d00063cea026c0e90d090076074800707ee1a1400e8003009a02b402f404d8006036c0568204803b000c026801d0d2a036c78983271e5d01360018f4101b601340a780791e5d00967ea801d9e761a547a14007800e000c07486650d0a511a007c05b0091001e00380db001d001e00380d3001f02b401240078006449400380e701d2003c66d805900220ecc06285e7003602cc012811f27ce0dec1b8837f003a141426b40b3a0c2456c14a837f0a31001e332914b004a036c0038202804b06bc003c0c501d2000c1fc8007000a336c671914b004a160c06980b2804b03a41fc80090bce135c0598505004902ce074831500060652056c01b0165028605682ff014102b66b082fb1acd019667882fb19d500a6056801b805203cc0d2811901f6006c31f80d100c9) (ReplayFast.packedGroup 6 0x4c006853b02da00a40168019000a00ac0fe800f00720092016c323000900a60018013000a00340b6853b003a07f40cf8e170646003a006c01d0172003451c40259bb6036c6ec400f9c22036c707400d801a0012001c0050172007401585ab000632bc51c4003800a033400180250211000e01480b9000a00ac0018de501b6376c2a38c02800702e4019801d000a07f40168031001e00ec001806f004a0b7405c801d00ae148c36e835480670014191801d005616ac0fe80bd020a04ec1c186c91fd6212c7498de11d72036c51c80310146000c01e81a8802b00cc00a4029800a00ac2d586208033001484181170032004c36786890a7600a200acd3101b634ca003c24d1d56093474c80db006d001600a80070086001405c8a0480870054021814d160205cc55540438172001a00ac007000a306c9e68a3e800f001c0008c01049a00540178309026500561ce801517ea0ca44804007947e30040038c1a8083199401bc24d006e3a3201fc3871fd500367fa800c800f001c00640038006010a014c0290019005e0628016807b000c810403b8006052201cc003040100de18d800c806b02040064033800613fa018c0031a0900be0018044805b000c853402b81aa0032013c00110261994031400d80060032012c24d0cca0c8c75580db1d19008e062824d0cca0c24025807e804303ac00d401f800203fa00ec0030222001401b400f819a202a004c00301e9001e1a083c10f4a1e8c3e287590e62151c040831b049a06fc01586fe80071994027800700060024092819323a203f400e4009801e001c00490f90042007c02a80690632474401d80c110a5007e003804f04290076003804f001e002400f8021009200cc00e81930006049c09280a3016e0d54963805e8037199413f4019818a03ba00bc6af0c4605942c14011803a0ce2005c01702d2004400580190cca006a00bc0470017002c00880db0cca006400b400b8cca004400c800a802319940118011004a006404d8003042a422484f912504d1008e0088023004a01d2011c169005a00bc013803d0022199401d802300ce46f41254023807a09ac007803b004600c429389c90186078c9fb91bd00a100be0a8802d8022026a013c011013600643328026804b001c04d40118cca006401280110156000401f8338804b00140b480010035006600c80c900b2056200cc019014a199401a9061004a000c0038021001e01ac00e80fb0a0605ac6a780b706aa4b1c03040258032199401a906122ee009401c800121ba535418b802d005e036c2424039806a199400c917700e5009600c91770cca00d4012920f22b60074060804c804b00648bb8665006a00940008072804b00648bb8665006a0094a6a8072804b00641ab82d505960d548bb8665006a009404a8041009900961ab82cb06aa418486e81848033199401a906108020064029800121ba535402e806500721f0c1aa802505463502032c50329aa000407d90610006092c1aa8357258e05ac030c05500bf0bb403780f880bb014c02cd0dd0239014e01a8665003210040078053007300e404d4053806a199400c818901f6032409080dc804b00541d58024809b0a8c0634019a0c23d7490791e1003a003c00c8044803b00042ac4019803a351400c84f3064e0b1c6c14035811a46f48308d2500d200d201dc0990042025a01ac179007a008404c40298b5203549688e070ede15ac92b401183820042010c00f00031994000802101b600a402e80a68053008406d8001002f005c69e4021800203c40058059004100060e480008033351405784f31b4a3bf41298ee0802f3aac1808e888023004420080391eb900460088001003200a406880d9098e061c0228665026208c400b806500e211942af40298002055433280608003004407880db1eba04a40788f5d0032004406d81d3039e1994874908900523d743328005008a06848de82e9006a000438582c30296021c748403589ea23aa00cc15f0cca013c0788007000600440498016802300d400c805300be032401d804d03a603cc036909f268a46540338379002101b602986651eba080a026c05f0192013201dc12b0075017e01a8019098d00d60298035025d00ee01d801982be00640038665049a3ef201dc0530076017c0b880e480bf0324069812e8077014c06280dd0cca00ec38880ef06324d1484f82028077453401d405381e200e409f84010a3d00ee1019125213d00d606480c501c1001601a803b000a03ac152809c806b00141a48035027900ee02f80ab02a200ea002c005006a014c0cb811b03a2051a029c00500a6036c1d292970d9201b4332807703a6027475c90ad00f608e203bc00501b600d40a286c901b601dc7538e85060234f203bd0ad0472020c69e405380a601d6064810c80db0544029c05301161a1406584c71d1e36bc975806d0d7a093474994171d1901867ae826c800b01d40308035000a057c0cb80ab01d603f40ac810f20561994064815f01961a148cd807704a20a440bb407780fa056a03ac00502be0032030c005015605fa002c0350cca018403a8077021e02e407e811d02b204dc86393450192001c11980cb020200145b9800d1a8205ba03bc34900c205fa03ac0eb006a199419c8061013a0d241d48107027a0dc40f9406180c2000c1e7807501c90186332803503ba)) (q (ReplayFast.packedGroup 2 0x79c001c0030cca001c1908b2c800b016c33280068007006c00283230006069c01581fd00b600d400a80248013028402040038006001401585ab007e00441268001000a07f400980090766003c332818705260bb40314013800a00ac9eb4011804228e2007c023005d003633281630021000e081801d0006) (ReplayFast.packedGroup 1 0x2400280070006002c1da950b001a032423280170cca000404780268017000c064801f000b002c0028a1e800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28295 : (runProg 6 (evenMask 217) (s28295,get4 s28295 0) p28295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h24 h56 h60 h62 h64 h80 h84 h86 h100 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s28295 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z746 u16 16),Z4909,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1765,(R (R (R Z5456 u22 22) u86 86) u103 103),Z1765,Z1765⟩,⟨Z2522,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z159,(R Z4095 u106 106),Z159,Z159⟩,⟨Z1175,(R (R Z5029 u103 103) u106 106),Z1175,Z1175⟩,⟨Z1975,(R (R Z5610 u100 100) u106 106),Z1975,Z1975⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R Z7455 u16 16) u80 80),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z360,(R (R Z4352 u22 22) u86 86),Z360,Z360⟩,⟨Z1390,(R (R Z5165 u103 103) u106 106),Z1390,Z1390⟩,⟨Z2215,Z6378,Z2215,Z2215⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7626 u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z541,(R Z4752 u84 84),Z541,Z541⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5316 u22 22) u84 84) u86 86),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2326 109),Z6843,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3503,Z7741,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4938 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1826,(R (R (R Z5488 u22 22) u86 86) u106 106),Z1826,Z1826⟩,⟨(R u113 Z2555 113),Z7371,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4160 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1235,(R (R (R Z5073 u22 22) u84 84) u86 86),Z1235,Z1235⟩,⟨(R u56 Z2033 56),(R Z5672 u103 103),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7472 u16 16) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z401 u80 80),Z4471,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1416,(R (R Z5209 u22 22) u86 86),Z1416,Z1416⟩,⟨Z2238,Z6772,Z2238,Z2238⟩,⟨Z3319,(R (R Z7659 u24 24) u64 64),Z3319,Z3319⟩⟩,⟨⟨Z562,Z4779,Z562,Z562⟩,⟨(R u29 Z1567 29),(R Z5347 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),Z6869,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3615,Z7777,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z962,(R (R (R Z4959 u22 22) u86 86) u106 106),Z962,Z962⟩,⟨Z1871,Z5526,Z1871,Z1871⟩,⟨(R u113 Z2605 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z286,(R Z4228 u106 106),Z286,Z286⟩,⟨Z1317,(R (R Z5096 u22 22) u86 86),Z1317,Z1317⟩,⟨Z2071,(R Z5790 u103 103),Z2071,Z2071⟩,⟨(R u60 Z2962 60),Z7494,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z471,(R (R Z4564 u100 100) u106 106),Z471,Z471⟩,⟨(R u60 Z1432 60),Z5230,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2255,(R Z6794 u24 24),Z2255,Z2255⟩,⟨Z3372,(R (R Z7681 u24 24) u64 64),Z3372,Z3372⟩⟩,⟨⟨Z593,(R (R (R Z4805 u22 22) u86 86) u103 103),Z593,Z593⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5384 u84 84),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6989,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3652,(R Z7811 u64 64),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4031,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1005,(R Z4984 u106 106),Z1005,Z1005⟩,⟨Z1949,(R (R Z5559 u103 103) u106 106),Z1949,Z1949⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R Z7437 u16 16) u80 80),(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z328,(R (R (R Z4330 u22 22) u86 86) u100 100),Z328,Z328⟩,⟨Z1352,(R Z5128 u100 100),Z1352,Z1352⟩,⟨Z2156,(R (R (R Z6301 u16 16) u24 24) u80 80),Z2156,Z2156⟩,⟨(R Z3049 u124 124),Z7555,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4651 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1473 29),Z5262,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),(R Z6820 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3454,Z7715,Z3454,Z3454⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4844,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5432 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z7079 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z771 u80 80),(R Z4921 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z5464 u22 22) u86 86) u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2527 49),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z165,(R Z4127 u84 84),Z165,Z165⟩,⟨Z1180,Z5042,Z1180,Z1180⟩,⟨Z1987,(R (R Z5625 u103 103) u106 106),Z1987,Z1987⟩,⟨Z2787,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4390 u103 103),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1396,Z5178,Z1396,Z1396⟩,⟨Z2220,Z6609,Z2220,Z2220⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7643 u24 24),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z545,(R Z4758 u100 100),Z545,Z545⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R (R Z5320 u22 22) u84 84) u86 86) u106 106),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2331 45),Z6849,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3524,Z7748,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z929,(R (R Z4942 u84 84) u100 100),Z929,Z929⟩,⟨Z1830,Z5510,Z1830,Z1830⟩,⟨Z2574,(R (R Z7400 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z232 65),Z4171,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5079 u84 84),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2037,(R (R Z5680 u103 103) u106 106),Z2037,Z2037⟩,⟨(R u49 Z2901 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4515 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1420 60),(R (R Z5213 u22 22) u86 86),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2242,(R (R (R Z6781 u16 16) u24 24) u80 80),Z2242,Z2242⟩,⟨Z3325,(R Z7663 u24 24),Z3325,Z3325⟩⟩,⟨⟨Z567,(R Z4787 u84 84),Z567,Z567⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5355 u84 84) u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2395 45),(R Z6877 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3619,Z7784,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z984 u84 84),Z4967,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u109 Z1906 109),(R Z5534 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z296 u86 86),(R (R (R Z4256 u22 22) u84 84) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1330,Z5104,Z1330,Z1330⟩,⟨(R (R Z2080 u103 103) u120 120),Z5802,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z7500 u64 64),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z477,(R Z4590 u103 103),Z477,Z477⟩,⟨Z1445,(R Z5239 u103 103),Z1445,Z1445⟩,⟨(R u60 Z2259 60),Z6801,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3395,Z7689,Z3395,Z3395⟩⟩,⟨⟨Z600,(R Z4816 u100 100),Z600,Z600⟩,⟨Z1643,(R (R Z5398 u84 84) u106 106),Z1643,Z1643⟩,⟨Z2466,(R Z7026 u64 64),Z2466,Z2466⟩,⟨Z3671,Z7821,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4061 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1056 29),(R Z4992 u100 100),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1954,(R Z5567 u106 106),Z1954,Z1954⟩,⟨(R u113 Z2708 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z334,(R (R Z4334 u22 22) u86 86),Z334,Z334⟩,⟨Z1357,Z5139,Z1357,Z1357⟩,⟨Z2160,(R (R Z6310 u16 16) u80 80),Z2160,Z2160⟩,⟨(R u60 Z3060 60),(R Z7575 u24 24),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z515,Z4675,Z515,Z515⟩,⟨(R u29 Z1478 29),(R Z5277 u103 103),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2303 45),(R Z6826 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3460,Z7720,Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4859 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5436 u22 22) u86 86) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),(R Z7108 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z776,Z4925,Z776,Z776⟩,⟨(R Z1817 u103 103),(R (R (R Z5468 u22 22) u86 86) u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2531 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z178,Z4139,Z178,Z178⟩,⟨Z1190,Z5060,Z1190,Z1190⟩,⟨Z1999,Z5638,Z1999,Z1999⟩,⟨(R u127 Z2831 127),(R (R Z7464 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z385,(R Z4437 u103 103),Z385,Z385⟩,⟨Z1407,(R Z5196 u84 84),Z1407,Z1407⟩,⟨Z2225,(R (R Z6733 u16 16) u80 80),Z2225,Z2225⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7647 u24 24),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z550,(R (R Z4769 u22 22) u86 86),Z550,Z550⟩,⟨(R u93 Z1527 93),(R Z5329 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6856,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3566,Z7754,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z933 u84 84),(R Z4947 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1834,(R Z5514 u106 106),Z1834,Z1834⟩,⟨(R u49 Z2587 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,Z4203,Z247,Z247⟩,⟨Z1278,(R (R Z5088 u22 22) u86 86),Z1278,Z1278⟩,⟨(R u56 Z2042 56),(R Z5717 u103 103),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2928 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4531,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1424,(R (R Z5217 u22 22) u86 86),Z1424,Z1424⟩,⟨Z2246,(R (R Z6785 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3333,(R Z7669 u24 24),Z3333,Z3333⟩⟩,⟨⟨Z575,(R (R Z4792 u84 84) u106 106),Z575,Z575⟩,⟨(R u93 Z1593 93),(R (R Z5366 u84 84) u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3637,Z7797,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3991 u22 22) u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z991,(R Z4971 u103 103),Z991,Z991⟩,⟨Z1931,(R Z5542 u100 100),Z1931,Z1931⟩,⟨(R u60 Z2637 60),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z300,(R Z4295 u84 84),Z300,Z300⟩,⟨Z1341,(R Z5108 u106 106),Z1341,Z1341⟩,⟨(R u45 Z2084 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3009 60),(R (R Z7511 u24 24) u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z488,Z4599,Z488,Z488⟩,⟨(R Z1462 u124 124),Z5247,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2275,Z6807,Z2275,Z2275⟩,⟨Z3422,Z7699,Z3422,Z3422⟩⟩,⟨⟨Z607,Z4827,Z607,Z607⟩,⟨(R Z1653 u80 80),(R (R Z5420 u22 22) u86 86),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2473,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2473,Z2473⟩,⟨Z3677,Z7830,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4065,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1091 u86 86),Z4997,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1962,Z5592,Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z348 u103 103),(R (R (R Z4341 u22 22) u86 86) u106 106),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1368,(R Z5148 u100 100),Z1368,Z1368⟩,⟨Z2198,(R (R Z6322 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u60 Z3067 60),Z7585,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z524,(R (R Z4736 u22 22) u86 86),Z524,Z524⟩,⟨(R u93 Z1486 93),(R Z5286 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),Z6831,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3467,Z7724,Z3467,Z3467⟩⟩,⟨⟨(R Z695 u16 16),Z4871,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1736,(R (R (R Z5444 u22 22) u86 86) u100 100),Z1736,Z1736⟩,⟨(R u113 Z2513 113),Z7164,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4930 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1822,(R (R Z5476 u22 22) u86 86),Z1822,Z1822⟩,⟨(R u113 Z2551 113),Z7314,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4152 u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1197,Z5064,Z1197,Z1197⟩,⟨Z2003,(R Z5656 u106 106),Z2003,Z2003⟩,⟨(R u56 Z2846 56),(R (R Z7468 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z392,(R Z4444 u106 106),Z392,Z392⟩,⟨Z1411,(R (R Z5200 u84 84) u103 103),Z1411,Z1411⟩,⟨Z2232,Z6758,Z2232,Z2232⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7652 u24 24),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z557,(R Z4774 u100 100),Z557,Z557⟩,⟨(R u29 Z1554 29),(R Z5340 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6863,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3589,Z7770,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z942,(R (R Z4955 u22 22) u86 86),Z942,Z942⟩,⟨Z1838,(R Z5522 u100 100),Z1838,Z1838⟩,⟨(R u49 Z2591 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z275,Z4217,Z275,Z275⟩,⟨(R u93 Z1292 93),(R (R (R Z5092 u22 22) u86 86) u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2046 56),(R Z5726 u103 103),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z459,(R Z4556 u100 100),Z459,Z459⟩,⟨(R u60 Z1428 60),Z5226,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2250 60),(R (R Z6790 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3341,(R Z7675 u24 24),Z3341,Z3341⟩⟩,⟨⟨Z585,(R (R Z4801 u22 22) u86 86),Z585,Z585⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5375 u84 84) u100 100) u106 106),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2435,(R Z6971 u24 24),Z2435,Z2435⟩,⟨Z3644,Z7803,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4015,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z998,Z4979,Z998,Z998⟩,⟨Z1945,(R Z5551 u103 103),Z1945,Z1945⟩,⟨(R u56 Z2647 56),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z314,(R (R Z4324 u22 22) u86 86),Z314,Z314⟩,⟨Z1347,(R Z5119 u103 103),Z1347,Z1347⟩,⟨Z2139,Z6006,Z2139,Z2139⟩,⟨(R u127 Z3042 127),Z7546,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z499,(R (R Z4623 u103 103) u106 106),Z499,Z499⟩,⟨(R u29 Z1468 29),(R Z5258 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2292 u100 100) u106 106) u124 124),Z6815,(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R (R Z2292 u100 100) u106 106) u124 124)⟩,⟨Z3434,Z7708,Z3434,Z3434⟩⟩,⟨⟨(R Z614 u80 80),(R Z4831 u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1658 u80 80),(R (R (R Z5424 u22 22) u86 86) u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2484 u80 80),(R (R Z7074 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3686,(R Z7845 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z146,(R Z4084 u100 100),Z146,Z146⟩,⟨(R Z1170 u24 24),Z5007,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1971,(R Z5600 u103 103),Z1971,Z1971⟩,⟨(R u56 Z2737 56),(R (R Z7451 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4345 u22 22) u86 86),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1384,(R Z5152 u100 100),Z1384,Z1384⟩,⟨Z2211,(R (R Z6342 u16 16) u80 80),Z2211,Z2211⟩,⟨(R (R u60 Z3075 60) u64 64),Z7618,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z531,(R Z4743 u103 103),Z531,Z531⟩,⟨(R u93 Z1491 93),Z5298,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),Z6839,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3496,Z7735,Z3496,Z3496⟩⟩,⟨⟨(R Z721 u80 80),(R Z4905 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5448 u22 22) u86 86),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2517 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z747 u16 16),(R Z4911 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1770,(R (R (R Z5457 u22 22) u86 86) u106 106),Z1770,Z1770⟩,⟨(R u49 Z2524 49),Z7265,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z160,Z4099,Z160,Z160⟩,⟨Z1177,(R Z5030 u103 103),Z1177,Z1177⟩,⟨Z1976,(R Z5617 u103 103),Z1976,Z1976⟩,⟨(R (R Z2783 u86 86) u120 120),(R (R Z7456 u16 16) u80 80),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z366,Z4374,Z366,Z366⟩,⟨Z1391,(R Z5166 u103 103),Z1391,Z1391⟩,⟨Z2217,Z6426,Z2217,Z2217⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7635 u24 24),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z542,(R (R Z4753 u22 22) u86 86),Z542,Z542⟩,⟨Z1500,(R (R (R (R Z5317 u22 22) u84 84) u86 86) u100 100),Z1500,Z1500⟩,⟨(R (R u109 Z2328 109) u125 125),Z6846,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3505,Z7742,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z906 u22 22),(R Z4939 u84 84),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1827,(R (R (R Z5489 u22 22) u86 86) u106 106),Z1827,Z1827⟩,⟨(R u113 Z2556 113),Z7383,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4163 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1249 u84 84) u86 86) u120 120),(R Z5075 u84 84),(R (R (R Z1249 u84 84) u86 86) u120 120),(R (R (R Z1249 u84 84) u86 86) u120 120)⟩,⟨Z2034,(R Z5673 u106 106),Z2034,Z2034⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z403 u80 80),Z4479,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u60 Z1417 60),(R (R Z5210 u22 22) u86 86),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2239,Z6773,Z2239,Z2239⟩,⟨Z3320,(R Z7660 u24 24),Z3320,Z3320⟩⟩,⟨⟨Z563,(R (R (R Z4784 u22 22) u84 84) u86 86),Z563,Z563⟩,⟨(R u93 Z1580 93),(R Z5352 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2384 45),Z6871,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3616,Z7779,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z979,(R (R Z4960 u22 22) u86 86),Z979,Z979⟩,⟨(R u45 Z1873 45),Z5527,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2612 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z288,Z4231,Z288,Z288⟩,⟨Z1321,(R (R Z5097 u22 22) u86 86),Z1321,Z1321⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z5791 u103 103),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u62 Z2965 62),Z7495,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z472,(R Z4567 u100 100),Z472,Z472⟩,⟨(R u60 Z1433 60),Z5236,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 Z2256 60),Z6795,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3385,(R (R Z7684 u24 24) u64 64),Z3385,Z3385⟩⟩,⟨⟨Z594,(R (R (R Z4806 u22 22) u86 86) u106 106),Z594,Z594⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z5390 u84 84) u103 103) u106 106),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6991 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3653,(R Z7816 u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4032,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1009,Z4985,Z1009,Z1009⟩,⟨Z1950,(R Z5560 u103 103),Z1950,Z1950⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z7438 u16 16) u80 80),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z329,(R (R (R Z4331 u22 22) u86 86) u100 100),Z329,Z329⟩,⟨Z1354,(R Z5130 u103 103),Z1354,Z1354⟩,⟨Z2157,(R (R (R Z6302 u16 16) u24 24) u80 80),Z2157,Z2157⟩,⟨(R u60 Z3054 60),(R Z7556 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4652 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1474 29),(R Z5268 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),(R Z6821 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3455,Z7716,Z3455,Z3455⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4850,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5433 u22 22) u86 86) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z772 u80 80),(R (R Z4922 u22 22) u86 86),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R (R Z5465 u22 22) u86 86) u100 100) u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2528 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z166,(R Z4128 u84 84),Z166,Z166⟩,⟨Z1181,(R Z5057 u84 84),Z1181,Z1181⟩,⟨Z1989,(R Z5626 u103 103),Z1989,Z1989⟩,⟨(R u56 Z2794 56),(R (R Z7461 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z380,Z4398,Z380,Z380⟩,⟨Z1401,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1401,Z1401⟩,⟨Z2222,Z6662,Z2222,Z2222⟩,⟨(R u127 Z3242 127),(R Z7644 u24 24),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z546,Z4759,Z546,Z546⟩,⟨(R u29 Z1506 29),(R (R (R Z5321 u22 22) u84 84) u86 86),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6850,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3536,Z7749,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z930 u84 84) u86 86),(R (R Z4944 u84 84) u103 103),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1831,(R Z5511 u100 100),Z1831,Z1831⟩,⟨(R u49 Z2576 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4194 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1253 u84 84) u86 86) u120 120),(R (R Z5080 u84 84) u103 103),(R (R (R Z1253 u84 84) u86 86) u120 120),(R (R (R Z1253 u84 84) u86 86) u120 120)⟩,⟨(R u56 Z2038 56),(R Z5682 u103 103),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u49 Z2913 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4516 u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1421,(R (R (R Z5214 u22 22) u86 86) u103 103),Z1421,Z1421⟩,⟨Z2243,(R (R Z6782 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3327,(R (R Z7666 u24 24) u64 64),Z3327,Z3327⟩⟩,⟨⟨Z569,(R (R Z4789 u84 84) u100 100),Z569,Z569⟩,⟨(R u93 Z1590 93),(R (R Z5363 u84 84) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2397 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3620,(R Z7786 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z87,Z3983,Z87,Z87⟩,⟨(R Z985 u84 84),Z4968,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1920 u103 103),(R Z5535 u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2616 113),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4260 u84 84),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1335,(R Z5105 u100 100),Z1335,Z1335⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R Z5817 u103 103) u106 106),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7501 u24 24),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z478,(R Z4591 u103 103),Z478,Z478⟩,⟨Z1451,(R Z5240 u106 106),Z1451,Z1451⟩,⟨(R u60 Z2261 60),Z6803,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3399,Z7691,Z3399,Z3399⟩⟩,⟨⟨Z601,(R Z4819 u106 106),Z601,Z601⟩,⟨Z1645,(R Z5403 u84 84),Z1645,Z1645⟩,⟨Z2467,(R (R Z7038 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3672,(R Z7822 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4062 u22 22) u86 86),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1057 29),Z4993,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1956,Z5587,Z1956,Z1956⟩,⟨(R u113 Z2713 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z340,(R (R Z4336 u22 22) u86 86),Z340,Z340⟩,⟨Z1358,(R Z5140 u103 103),Z1358,Z1358⟩,⟨Z2162,(R (R Z6314 u16 16) u80 80),Z2162,Z2162⟩,⟨(R u60 Z3061 60),Z7578,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z518,Z4733,Z518,Z518⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5278 u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2306 45),(R (R Z6828 u24 24) u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3462,Z7721,Z3462,Z3462⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4860 u100 100) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1712,(R (R Z5437 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2510 113),(R Z7112 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3771,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4926,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1819,(R (R (R Z5473 u22 22) u86 86) u103 103),Z1819,Z1819⟩,⟨(R u49 Z2532 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4143,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1193,Z5061,Z1193,Z1193⟩,⟨Z2000,(R Z5653 u100 100),Z2000,Z2000⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7465 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z386,(R Z4439 u103 103),Z386,Z386⟩,⟨Z1408,(R Z5197 u84 84),Z1408,Z1408⟩,⟨Z2229,(R (R Z6749 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7648 u24 24),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z551,Z4770,Z551,Z551⟩,⟨(R u93 Z1529 93),(R Z5331 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2336 45),Z6857,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3570,(R Z7758 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z934 u86 86),(R (R Z4952 u22 22) u86 86),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1835,Z5515,Z1835,Z1835⟩,⟨(R u49 Z2588 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z249,Z4211,Z249,Z249⟩,⟨(R u93 Z1281 93),(R (R Z5089 u22 22) u86 86),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2043,(R Z5718 u106 106),Z2043,Z2043⟩,⟨(R u113 Z2933 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4535,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1425,Z5223,Z1425,Z1425⟩,⟨Z2247,(R (R Z6786 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3335,(R Z7670 u24 24),Z3335,Z3335⟩⟩,⟨⟨Z579,(R Z4794 u84 84),Z579,Z579⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5367 u84 84),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z6941 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3639,Z7798,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3992 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z992,(R Z4972 u106 106),Z992,Z992⟩,⟨Z1936,(R (R Z5543 u100 100) u103 103),Z1936,Z1936⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z308,(R (R Z4318 u22 22) u86 86),Z308,Z308⟩,⟨Z1343,Z5109,Z1343,Z1343⟩,⟨(R u109 Z2121 109),Z5974,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3025 u63 63),Z7516,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z491,Z4603,Z491,Z491⟩,⟨(R (R Z1463 u84 84) u124 124),Z5249,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z6811,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨Z3424,Z7702,Z3424,Z3424⟩⟩,⟨⟨Z611,(R Z4828 u100 100),Z611,Z611⟩,⟨(R Z1655 u80 80),(R (R (R Z5421 u22 22) u86 86) u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2475,(R (R Z7071 u16 16) u80 80),Z2475,Z2475⟩,⟨Z3680,Z7834,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4075,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,(R Z5002 u100 100),Z1148,Z1148⟩,⟨Z1963,Z5593,Z1963,Z1963⟩,⟨(R u113 Z2726 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z349 u103 103),(R (R (R Z4342 u22 22) u86 86) u106 106),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1380,(R (R Z5149 u100 100) u103 103),Z1380,Z1380⟩,⟨Z2199,(R (R Z6326 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u60 Z3068 60),(R Z7587 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z525,Z4737,Z525,Z525⟩,⟨(R u93 Z1487 93),(R Z5287 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),Z6833,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3488,Z7730,Z3488,Z3488⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4876 u103 103) u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1737,(R (R Z5445 u22 22) u86 86),Z1737,Z1737⟩,⟨(R u113 Z2514 113),(R Z7166 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4931,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1823,(R (R (R (R Z5481 u22 22) u86 86) u103 103) u106 106),Z1823,Z1823⟩,⟨(R u113 Z2552 113),Z7326,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4155,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1198,(R Z5065 u103 103),Z1198,Z1198⟩,⟨Z2030,Z5658,Z2030,Z2030⟩,⟨(R u56 Z2852 56),(R (R Z7469 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z395,Z4447,Z395,Z395⟩,⟨Z1412,(R (R Z5201 u84 84) u106 106),Z1412,Z1412⟩,⟨Z2235,(R (R Z6764 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u127 Z3300 127),(R Z7653 u24 24),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z559,Z4775,Z559,Z559⟩,⟨(R u29 Z1555 29),(R Z5341 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z6864,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3591,Z7771,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z943,(R (R (R Z4956 u22 22) u86 86) u100 100),Z943,Z943⟩,⟨Z1839,Z5523,Z1839,Z1839⟩,⟨(R u113 Z2602 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z277,Z4219,Z277,Z277⟩,⟨(R u93 Z1293 93),(R (R Z5093 u22 22) u86 86),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2047 56),(R Z5732 u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z460,(R (R Z4559 u100 100) u103 103),Z460,Z460⟩,⟨(R u60 Z1429 60),(R Z5227 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2252 60),(R (R Z6791 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3351,(R (R Z7677 u24 24) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4802 u22 22) u86 86),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5376 u84 84) u100 100),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2446,(R Z6976 u24 24),Z2446,Z2446⟩,⟨Z3647,Z7805,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4019 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z999,Z4980,Z999,Z999⟩,⟨Z1946,(R Z5552 u106 106),Z1946,Z1946⟩,⟨(R u60 Z2648 60),(R (R Z7434 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z315,(R (R Z4326 u22 22) u86 86),Z315,Z315⟩,⟨Z1348,(R Z5120 u106 106),Z1348,Z1348⟩,⟨Z2151,(R (R Z6234 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u127 Z3043 127),(R Z7551 u64 64),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z502,(R Z4627 u103 103),Z502,Z502⟩,⟨(R u29 Z1469 29),Z5259,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z6817 u64 64),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3437,Z7709,Z3437,Z3437⟩⟩,⟨⟨Z615,Z4833,Z615,Z615⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5425 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2485 u80 80),(R (R Z7075 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3688,(R Z7847 u64 64),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z147,Z4087,Z147,Z147⟩,⟨(R Z1171 u24 24),(R (R Z5014 u100 100) u106 106),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1972,(R Z5601 u106 106),Z1972,Z1972⟩,⟨(R u56 Z2746 56),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z353,(R (R Z4349 u22 22) u86 86),Z353,Z353⟩,⟨Z1385,(R Z5157 u103 103),Z1385,Z1385⟩,⟨Z2212,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2212,Z2212⟩,⟨(R u60 Z3076 60),Z7620,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z534,(R Z4744 u106 106),Z534,Z534⟩,⟨(R u93 Z1493 93),(R (R (R Z5313 u22 22) u84 84) u86 86),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),Z6840,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3498,Z7736,Z3498,Z3498⟩⟩,⟨⟨Z722,(R (R Z4906 u22 22) u86 86),Z722,Z722⟩,⟨(R Z1761 u100 100),(R (R Z5449 u22 22) u86 86),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2518 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z748 u16 16),(R Z4913 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1788,(R (R Z5458 u22 22) u86 86),Z1788,Z1788⟩,⟨(R u49 Z2525 49),Z7278,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z161,Z4103,Z161,Z161⟩,⟨Z1178,(R Z5036 u106 106),Z1178,Z1178⟩,⟨Z1983,(R Z5618 u106 106),Z1983,Z1983⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R Z7458 u16 16) u80 80),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4377,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1394,(R Z5172 u106 106),Z1394,Z1394⟩,⟨Z2218,Z6510,Z2218,Z2218⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7637 u24 24),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z543,Z4755,Z543,Z543⟩,⟨(R u29 Z1501 29),(R (R (R Z5318 u22 22) u84 84) u86 86),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,(R Z6847 u64 64),Z2329,Z2329⟩,⟨Z3506,Z7743,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z907,(R Z4940 u84 84),Z907,Z907⟩,⟨Z1828,(R (R Z5494 u22 22) u86 86),Z1828,Z1828⟩,⟨(R u113 Z2557 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4164 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1250 u84 84) u86 86) u120 120),(R Z5077 u84 84),(R (R (R Z1250 u84 84) u86 86) u120 120),(R (R (R Z1250 u84 84) u86 86) u120 120)⟩,⟨Z2035,Z5674,Z2035,Z2035⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7474 u16 16) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4481 u103 103),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1418,(R (R Z5211 u22 22) u86 86),Z1418,Z1418⟩,⟨Z2240,(R (R Z6779 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3321,(R Z7661 u24 24),Z3321,Z3321⟩⟩,⟨⟨Z564,(R Z4785 u84 84),Z564,Z564⟩,⟨(R u93 Z1581 93),(R (R Z5353 u84 84) u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),Z6872,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3617,(R Z7781 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,(R (R Z4961 u22 22) u86 86),Z980,Z980⟩,⟨Z1894,(R Z5532 u100 100),Z1894,Z1894⟩,⟨(R u113 Z2613 113),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z291,Z4235,Z291,Z291⟩,⟨Z1323,Z5102,Z1323,Z1323⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5796 u106 106),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7496,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z475,(R Z4568 u100 100),Z475,Z475⟩,⟨Z1440,(R Z5237 u100 100),Z1440,Z1440⟩,⟨Z2257,Z6799,Z2257,Z2257⟩,⟨Z3393,(R (R Z7686 u24 24) u64 64),Z3393,Z3393⟩⟩,⟨⟨Z595,(R (R Z4807 u22 22) u86 86),Z595,Z595⟩,⟨Z1637,(R (R Z5391 u84 84) u103 103),Z1637,Z1637⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7021 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3656,Z7818,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4051,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1014 u24 24),Z4986,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1951,(R Z5561 u103 103),Z1951,Z1951⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R Z7439 u16 16) u80 80),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z331,(R (R (R Z4332 u22 22) u86 86) u100 100),Z331,Z331⟩,⟨Z1355,Z5132,Z1355,Z1355⟩,⟨Z2158,(R (R Z6306 u16 16) u80 80),Z2158,Z2158⟩,⟨(R u60 Z3055 60),(R Z7567 u24 24),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4655 u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u29 Z1475 29),(R (R Z5269 u100 100) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2301 45),(R Z6822 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3456,Z7718,Z3456,Z3456⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4851 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5434 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z773 u80 80),Z4923,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R (R Z5466 u22 22) u86 86) u100 100) u106 106),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2529 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z167,(R (R Z4130 u22 22) u86 86),Z167,Z167⟩,⟨Z1184,(R (R Z5058 u22 22) u86 86),Z1184,Z1184⟩,⟨Z1996,(R Z5632 u106 106),Z1996,Z1996⟩,⟨(R u56 Z2797 56),(R (R Z7462 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z382,Z4427,Z382,Z382⟩,⟨Z1402,(R Z5194 u84 84),Z1402,Z1402⟩,⟨Z2223,(R Z6670 u64 64),Z2223,Z2223⟩,⟨(R u127 Z3245 127),(R Z7645 u24 24),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z547,(R Z4760 u103 103),Z547,Z547⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R Z5322 u22 22) u84 84) u86 86),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2333 45),Z6851,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3543,Z7751,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z931 u84 84) u86 86),(R (R Z4945 u84 84) u106 106),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1832,Z5512,Z1832,Z1832⟩,⟨(R u49 Z2578 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4195 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,(R (R Z5081 u84 84) u106 106),Z1254,Z1254⟩,⟨Z2039,(R Z5688 u106 106),Z2039,Z2039⟩,⟨(R u113 Z2921 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4523 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1422 60),(R (R (R Z5215 u22 22) u86 86) u106 106),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2244,(R (R Z6783 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3328,(R Z7667 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z573,(R Z4790 u84 84),Z573,Z573⟩,⟨(R u93 Z1591 93),(R Z5364 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3632,(R Z7790 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3989 u22 22) u86 86),Z88,Z88⟩,⟨(R Z986 u84 84),(R Z4969 u100 100),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1924,Z5536,Z1924,Z1924⟩,⟨(R u113 Z2617 113),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4275 u84 84) u100 100),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1336,Z5106,Z1336,Z1336⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5823 u103 103),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7506 u24 24),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z483,(R Z4592 u103 103),Z483,Z483⟩,⟨(R Z1460 u84 84),Z5241,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u60 Z2262 60),(R Z6805 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3413,Z7694,Z3413,Z3413⟩⟩,⟨⟨Z605,Z4821,Z605,Z605⟩,⟨Z1647,(R (R Z5418 u22 22) u86 86),Z1647,Z1647⟩,⟨Z2469,(R (R Z7053 u16 16) u80 80),Z2469,Z2469⟩,⟨Z3674,Z7824,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4063 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1065 u22 22),(R Z4994 u103 103),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1957,Z5589,Z1957,Z1957⟩,⟨(R u113 Z2714 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z343,(R (R (R Z4338 u22 22) u86 86) u103 103),Z343,Z343⟩,⟨Z1359,(R Z5141 u106 106),Z1359,Z1359⟩,⟨Z2189,(R (R Z6318 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u60 Z3062 60),Z7582,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z519,Z4734,Z519,Z519⟩,⟨(R u93 Z1484 93),Z5279,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6829,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3463,(R Z7722 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z671,(R (R Z4861 u100 100) u106 106),Z671,Z671⟩,⟨Z1723,(R (R Z5438 u22 22) u86 86),Z1723,Z1723⟩,⟨(R u113 Z2511 113),(R Z7115 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4928,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1820,(R (R (R Z5474 u22 22) u86 86) u106 106),Z1820,Z1820⟩,⟨(R u113 Z2549 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z189 u100 100),Z4147,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1195,Z5062,Z1195,Z1195⟩,⟨Z2001,Z5654,Z2001,Z2001⟩,⟨(R u56 Z2841 56),(R (R Z7466 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z389,(R Z4442 u106 106),Z389,Z389⟩,⟨Z1409,(R (R Z5198 u84 84) u100 100),Z1409,Z1409⟩,⟨Z2230,Z6755,Z2230,Z2230⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7649 u24 24),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z555,Z4771,Z555,Z555⟩,⟨(R u93 Z1532 93),(R (R Z5332 u84 84) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6858,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3572,(R Z7762 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,(R (R Z4953 u22 22) u86 86),Z936,Z936⟩,⟨Z1836,Z5516,Z1836,Z1836⟩,⟨(R u49 Z2589 49),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z262,(R Z4215 u100 100),Z262,Z262⟩,⟨(R u93 Z1286 93),(R (R Z5090 u22 22) u86 86),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2044 56),Z5719,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2934 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4536,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1426 60),Z5224,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2248 60),(R (R Z6787 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3337,(R Z7673 u24 24),Z3337,Z3337⟩⟩,⟨⟨Z580,(R (R Z4799 u22 22) u86 86),Z580,Z580⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5368 u84 84),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2421 109),(R (R Z6943 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3641,Z7800,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4011 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z993,Z4973,Z993,Z993⟩,⟨Z1937,(R (R Z5544 u100 100) u106 106),Z1937,Z1937⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z309,(R (R Z4319 u22 22) u86 86),Z309,Z309⟩,⟨Z1344,Z5116,Z1344,Z1344⟩,⟨(R u109 Z2122 109),Z5978,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z3037 127),Z7517,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z496,Z4604,Z496,Z496⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5250 u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R (R Z2290 u100 100) u106 106),Z6812,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨Z3427,Z7706,Z3427,Z3427⟩⟩,⟨⟨(R Z612 u80 80),Z4829,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1656 u80 80),(R (R Z5422 u22 22) u86 86),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2478,(R (R Z7072 u16 16) u80 80),Z2478,Z2478⟩,⟨Z3682,(R Z7836 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4079,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,Z5003,Z1167,Z1167⟩,⟨Z1968,(R Z5598 u100 100),Z1968,Z1968⟩,⟨Z2734,(R (R Z7448 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z350 u103 103),(R (R (R Z4343 u22 22) u86 86) u106 106),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1381,(R (R Z5150 u100 100) u106 106),Z1381,Z1381⟩,⟨Z2209,(R (R Z6330 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u60 Z3072 60),Z7612,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z529,Z4739,Z529,Z529⟩,⟨(R u93 Z1489 93),(R Z5292 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),Z6834,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3489,Z7733,Z3489,Z3489⟩⟩,⟨⟨(R Z719 u80 80),(R Z4884 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1757,(R (R (R Z5446 u22 22) u86 86) u103 103),Z1757,Z1757⟩,⟨(R u113 Z2515 113),(R Z7171 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4932,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1824,(R (R (R Z5482 u22 22) u86 86) u103 103),Z1824,Z1824⟩,⟨(R u113 Z2553 113),Z7354,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4156,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1199,(R Z5066 u106 106),Z1199,Z1199⟩,⟨Z2031,(R (R Z5665 u100 100) u106 106),Z2031,Z2031⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7470 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z398,Z4451,Z398,Z398⟩,⟨Z1413,(R Z5203 u84 84),Z1413,Z1413⟩,⟨Z2236,Z6769,Z2236,Z2236⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7654 u24 24),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z560,(R Z4776 u103 103),Z560,Z560⟩,⟨(R u29 Z1556 29),(R (R Z5342 u84 84) u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2359 109),Z6866,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3613,(R Z7775 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z959,(R (R Z4957 u22 22) u86 86),Z959,Z959⟩,⟨Z1840,(R Z5524 u103 103),Z1840,Z1840⟩,⟨(R u113 Z2603 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z282,(R Z4223 u103 103),Z282,Z282⟩,⟨Z1304,(R (R (R Z5094 u22 22) u86 86) u103 103),Z1304,Z1304⟩,⟨(R u56 Z2049 56),(R (R (R Z5761 u100 100) u103 103) u106 106),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7489 u24 24),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z465,(R (R Z4560 u100 100) u103 103),Z465,Z465⟩,⟨Z1430,(R Z5228 u106 106),Z1430,Z1430⟩,⟨Z2253,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2253,Z2253⟩,⟨Z3352,(R Z7678 u24 24),Z3352,Z3352⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4803 u22 22) u86 86) u100 100),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5377 u84 84) u100 100),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),(R Z6977 u24 24),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3649,(R Z7807 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4023 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1003,Z4982,Z1003,Z1003⟩,⟨Z1947,Z5553,Z1947,Z1947⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z7435 u16 16) u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z320,(R (R Z4327 u22 22) u86 86),Z320,Z320⟩,⟨Z1349,Z5121,Z1349,Z1349⟩,⟨Z2152,(R (R Z6294 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u127 Z3044 127),Z7552,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4628 u103 103),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u29 Z1470 29),(R Z5260 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R Z2294 u100 100) u106 106) u124 124),(R Z6818 u24 24),(R (R (R Z2294 u100 100) u106 106) u124 124),(R (R (R Z2294 u100 100) u106 106) u124 124)⟩,⟨Z3451,Z7712,Z3451,Z3451⟩⟩,⟨⟨(R Z616 u80 80),Z4840,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5426 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2486 u80 80),(R (R Z7076 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3707⟩⟩,⟨⟨⟨Z148,(R Z4089 u103 103),Z148,Z148⟩,⟨(R Z1172 u24 24),(R Z5021 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1973,Z5603,Z1973,Z1973⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z7453 u16 16) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z354,(R (R Z4350 u22 22) u86 86),Z354,Z354⟩,⟨Z1388,(R Z5158 u106 106),Z1388,Z1388⟩,⟨Z2213,Z6350,Z2213,Z2213⟩,⟨(R (R u60 Z3077 60) u64 64),Z7621,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z536,Z4745,Z536,Z536⟩,⟨(R u93 Z1494 93),(R (R (R Z5314 u22 22) u84 84) u86 86),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),Z6841,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3500,Z7738,Z3500,Z3500⟩⟩,⟨⟨Z724,Z4907,Z724,Z724⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z5454 u22 22) u86 86) u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2519 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z750,Z4916,Z750,Z750⟩,⟨Z1789,(R (R Z5459 u22 22) u86 86),Z1789,Z1789⟩,⟨(R u49 Z2526 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z164,Z4123,Z164,Z164⟩,⟨Z1179,(R Z5037 u106 106),Z1179,Z1179⟩,⟨Z1984,Z5619,Z1984,Z1984⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R Z7459 u16 16) u80 80),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4387,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1395,(R Z5173 u106 106),Z1395,Z1395⟩,⟨Z2219,Z6589,Z2219,Z2219⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7642 u24 24) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z544,Z4757,Z544,Z544⟩,⟨(R u29 Z1503 29),(R (R (R (R Z5319 u22 22) u84 84) u86 86) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2330 45),Z6848,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3512,(R Z7747 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3855,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z908 u22 22),(R Z4941 u84 84),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1829,Z5509,Z1829,Z1829⟩,⟨(R u113 Z2558 113),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4167,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1251 u86 86) u120 120),(R (R Z5078 u84 84) u100 100),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u56 Z2036 56),Z5675,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u49 Z2895 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4487 u106 106),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1419,(R (R (R Z5212 u22 22) u86 86) u100 100),Z1419,Z1419⟩,⟨Z2241,(R (R Z6780 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3323,(R Z7662 u24 24),Z3323,Z3323⟩⟩,⟨⟨Z565,(R Z4786 u84 84),Z565,Z565⟩,⟨(R u93 Z1582 93),(R Z5354 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2393 45),(R Z6873 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3618,Z7782,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z983 u84 84),Z4966,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u109 Z1905 109),Z5533,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4254 u22 22) u84 84) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1327,Z5103,Z1327,Z1327⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),(R Z5797 u106 106),(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7498,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z476,(R Z4572 u100 100),Z476,Z476⟩,⟨Z1442,Z5238,Z1442,Z1442⟩,⟨(R u60 Z2258 60),Z6800,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3394,Z7688,Z3394,Z3394⟩⟩,⟨⟨Z599,(R (R Z4808 u22 22) u86 86),Z599,Z599⟩,⟨Z1641,(R (R Z5397 u84 84) u106 106),Z1641,Z1641⟩,⟨(R (R Z2461 u16 16) u64 64),Z7022,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3665,Z7820,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4055,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1015 u24 24),Z4991,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1953,(R Z5566 u106 106),Z1953,Z1953⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R Z7441 u16 16) u80 80),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z332,(R (R Z4333 u22 22) u86 86),Z332,Z332⟩,⟨Z1356,(R Z5138 u100 100),Z1356,Z1356⟩,⟨Z2159,(R (R Z6309 u16 16) u80 80),Z2159,Z2159⟩,⟨(R u60 Z3056 60),(R Z7572 u24 24),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z512,(R Z4656 u106 106),Z512,Z512⟩,⟨(R u29 Z1477 29),(R (R Z5270 u100 100) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2302 45),(R Z6823 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3458,Z7719,Z3458,Z3458⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4854,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5435 u22 22) u86 86) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7107 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z774 u80 80),Z4924,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1815 u100 100),(R (R (R Z5467 u22 22) u86 86) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2530 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z172,(R (R Z4132 u22 22) u86 86),Z172,Z172⟩,⟨Z1187,Z5059,Z1187,Z1187⟩,⟨Z1998,(R Z5633 u106 106),Z1998,Z1998⟩,⟨(R u127 Z2828 127),(R (R Z7463 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z383,Z4435,Z383,Z383⟩,⟨Z1406,(R Z5195 u84 84),Z1406,Z1406⟩,⟨Z2224,(R (R Z6716 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u127 Z3246 127),(R Z7646 u24 24),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z548,(R Z4768 u84 84),Z548,Z548⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5328 u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2334 45),(R Z6855 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3559,(R Z7753 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z932 u84 84) u86 86),(R Z4946 u84 84),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1833,(R Z5513 u103 103),Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z244,(R (R Z4196 u22 22) u86 86),Z244,Z244⟩,⟨(R u29 Z1255 29),(R Z5083 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2040 56),(R (R Z5709 u100 100) u103 103),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u113 Z2927 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4527 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1423 60),(R (R Z5216 u22 22) u86 86),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2245 60),(R (R Z6784 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3331,(R Z7668 u24 24),Z3331,Z3331⟩⟩,⟨⟨Z574,(R (R Z4791 u84 84) u103 103),Z574,Z574⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5365 u84 84) u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6938 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3633,(R Z7795 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3990 u22 22) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z988,Z4970,Z988,Z988⟩,⟨Z1930,Z5537,Z1930,Z1930⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4277 u84 84),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1337,(R Z5107 u103 103),Z1337,Z1337⟩,⟨Z2083,(R Z5838 u106 106),Z2083,Z2083⟩,⟨Z2999,(R Z7509 u24 24),Z2999,Z2999⟩⟩,⟨⟨Z486,(R Z4595 u106 106),Z486,Z486⟩,⟨(R (R Z1461 u84 84) u124 124),Z5242,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2264,(R Z6806 u24 24),Z2264,Z2264⟩,⟨Z3417,Z7697,Z3417,Z3417⟩⟩,⟨⟨Z606,Z4826,Z606,Z606⟩,⟨Z1650,(R (R Z5419 u22 22) u86 86),Z1650,Z1650⟩,⟨Z2472,(R (R Z7069 u16 16) u80 80),Z2472,Z2472⟩,⟨Z3675,(R Z7826 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4064 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),(R Z4995 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1961,(R Z5591 u106 106),Z1961,Z1961⟩,⟨(R u113 Z2719 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z347,(R (R (R Z4340 u22 22) u86 86) u103 103),Z347,Z347⟩,⟨Z1360,Z5142,Z1360,Z1360⟩,⟨Z2197,(R (R Z6321 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u60 Z3066 60),Z7583,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z522,(R Z4735 u84 84),Z522,Z522⟩,⟨(R u93 Z1485 93),(R (R Z5285 u103 103) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),Z6830,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3464,Z7723,Z3464,Z3464⟩⟩,⟨⟨(R Z694 u16 16),(R Z4868 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1735,(R (R Z5443 u22 22) u86 86),Z1735,Z1735⟩,⟨(R u113 Z2512 113),(R Z7162 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4929 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1821,(R (R Z5475 u22 22) u86 86),Z1821,Z1821⟩,⟨(R u113 Z2550 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4151 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1196,(R Z5063 u100 100),Z1196,Z1196⟩,⟨Z2002,(R Z5655 u103 103),Z2002,Z2002⟩,⟨(R u56 Z2843 56),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z391,(R Z4443 u106 106),Z391,Z391⟩,⟨Z1410,(R Z5199 u84 84),Z1410,Z1410⟩,⟨Z2231,Z6756,Z2231,Z2231⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7651 u24 24) u64 64),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z556,Z4773,Z556,Z556⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z5335 u84 84),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u45 Z2338 45),(R Z6862 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3579,Z7769,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,(R (R Z4954 u22 22) u86 86),Z941,Z941⟩,⟨Z1837,Z5521,Z1837,Z1837⟩,⟨(R u49 Z2590 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4216 u100 100),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u93 Z1287 93),(R (R Z5091 u22 22) u86 86),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2045,(R (R Z5725 u103 103) u106 106),Z2045,Z2045⟩,⟨Z2946,(R (R Z7486 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z455,(R Z4555 u100 100),Z455,Z455⟩,⟨Z1427,(R Z5225 u100 100),Z1427,Z1427⟩,⟨Z2249,(R (R Z6788 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3339,(R Z7674 u24 24),Z3339,Z3339⟩⟩,⟨⟨Z581,(R (R Z4800 u22 22) u86 86),Z581,Z581⟩,⟨Z1606,(R (R (R Z5374 u84 84) u100 100) u103 103),Z1606,Z1606⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z6944 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3642,(R Z7802 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4012 u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z997,Z4974,Z997,Z997⟩,⟨Z1943,(R Z5545 u100 100),Z1943,Z1943⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z310,(R (R Z4322 u22 22) u86 86),Z310,Z310⟩,⟨Z1345,(R Z5117 u100 100),Z1345,Z1345⟩,⟨(R Z2133 u106 106),Z5986,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3038 127),(R Z7521 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z497,(R (R Z4621 u103 103) u106 106),Z497,Z497⟩,⟨(R (R Z1465 u84 84) u124 124),Z5252,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6813,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3428,Z7707,Z3428,Z3428⟩⟩,⟨⟨(R Z613 u80 80),(R Z4830 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1657 u80 80),(R (R (R Z5423 u22 22) u86 86) u103 103),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2483 u80 80),(R (R Z7073 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3684,Z7840,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z141,(R Z4083 u100 100),Z141,Z141⟩,⟨(R Z1169 u24 24),(R Z5004 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1969,Z5599,Z1969,Z1969⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7450 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R Z351 u103 103),(R (R (R Z4344 u22 22) u86 86) u106 106),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1383,(R Z5151 u100 100),Z1383,Z1383⟩,⟨Z2210,(R (R Z6338 u16 16) u80 80),Z2210,Z2210⟩,⟨(R (R u60 Z3074 60) u64 64),Z7615,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z530,Z4740,Z530,Z530⟩,⟨(R u93 Z1490 93),(R Z5293 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),(R Z6838 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3495,Z7734,Z3495,Z3495⟩⟩,⟨⟨(R Z720 u80 80),Z4904,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R (R Z5447 u22 22) u86 86) u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2516 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4937 u22 22) u84 84) u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1825,(R (R (R Z5483 u22 22) u86 86) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2554 113),Z7356,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4159 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1200,Z5067,Z1200,Z1200⟩,⟨Z2032,(R Z5666 u100 100),Z2032,Z2032⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7471 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z400 u80 80),Z4452,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1414,(R (R Z5208 u22 22) u86 86),Z1414,Z1414⟩,⟨Z2237,Z6771,Z2237,Z2237⟩,⟨Z3317,(R Z7657 u24 24),Z3317,Z3317⟩⟩,⟨⟨Z561,(R Z4777 u106 106),Z561,Z561⟩,⟨(R u29 Z1565 29),(R (R Z5345 u84 84) u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2364 109),(R Z6868 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3614,Z7776,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z960,(R (R (R Z4958 u22 22) u86 86) u103 103),Z960,Z960⟩,⟨Z1844,(R Z5525 u106 106),Z1844,Z1844⟩,⟨(R u113 Z2604 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z284,(R Z4227 u106 106),Z284,Z284⟩,⟨Z1307,(R (R (R Z5095 u22 22) u86 86) u106 106),Z1307,Z1307⟩,⟨(R u56 Z2050 56),(R (R Z5789 u103 103) u106 106),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7490,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z470,(R (R Z4563 u100 100) u106 106),Z470,Z470⟩,⟨(R u60 Z1431 60),Z5229,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2254 60),Z6793,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3357,(R Z7679 u24 24),Z3357,Z3357⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4804 u22 22) u86 86),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5383 u84 84) u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2457 u16 16),(R Z6979 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3651,Z7809,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4028,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1004,(R Z4983 u103 103),Z1004,Z1004⟩,⟨Z1948,Z5554,Z1948,Z1948⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7436 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z323,(R (R (R Z4329 u22 22) u86 86) u100 100),Z323,Z323⟩,⟨Z1350,Z5122,Z1350,Z1350⟩,⟨Z2153,(R (R Z6298 u16 16) u80 80),Z2153,Z2153⟩,⟨Z3045,Z7554,Z3045,Z3045⟩⟩,⟨⟨(R Z508 u106 106),(R Z4631 u103 103),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u29 Z1471 29),(R Z5261 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2297 45),(R Z6819 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3452,Z7713,Z3452,Z3452⟩⟩,⟨⟨(R Z617 u80 80),(R Z4841 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5431 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2487 u80 80),(R (R Z7078 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3708⟩⟩,⟨⟨⟨Z158,(R Z4091 u103 103),Z158,Z158⟩,⟨(R Z1173 u24 24),Z5024,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1974,(R (R Z5609 u100 100) u103 103),Z1974,Z1974⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7454 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z357,(R (R Z4351 u22 22) u86 86),Z357,Z357⟩,⟨Z1389,Z5159,Z1389,Z1389⟩,⟨Z2214,Z6358,Z2214,Z2214⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7622 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z539,Z4746,Z539,Z539⟩,⟨(R u93 Z1496 93),(R (R (R Z5315 u22 22) u84 84) u86 86),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),Z6842,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3501,(R Z7740 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R Z745 u16 16),Z4908,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1763 u106 106),(R (R Z5455 u22 22) u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2521 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28295 ok28295)
