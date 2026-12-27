import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s34922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 1098987172541661254) (lf 57349)) (node (lf 88859811120685952352403462) (lf 7822320290746845429784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047028807) (lf 1130511268676403222) (lf 7047028807) (lf 7047028807)) (node (lf 16040943787) (lf 96766552965134) (lf 16040943787) (lf 16040943787))) (node (node (lf 4899020807) (lf 918817891968114712) (lf 9003074066341757288518) (lf 4899020807)) (node (lf 11142328842320922066958) (lf 8265105201110486532124) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15034097868) (lf 1130537659237564472) (lf 15034097868) (lf 15034097868)) (node (lf 13724904574675183108148) (lf 792723704437309462) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 82814444134824463330082835) (lf 1008900885470511148) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424767508519) (lf 8265096202707324796972) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827037) (lf 738665108095631368) (lf 1827037) (lf 1827037)) (node (lf 9445881521099734106334) (lf 1044942872669356064) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101165338640520) (lf 963886881576763476) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564735) (lf 9371900862525073948744) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 1062963870396416008) (lf 1892515) (lf 1892515)) (node (lf 3326251) (lf 1098992669294493732) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1204363) (lf 3285391) (lf 140753864360052) (lf 1204363)) (node (lf 57727112224777) (lf 900805692213231644) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 138004279394336) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307833233612) (lf 7305793436785970806798) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1006739467) (lf 878300893853155356) (lf 1153056760375722092) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 963869282075574312) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327135043605) (lf 1130538759688732742) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086115580952630) (lf 8707745990788493377558) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 83418980840616371656237060) (lf 954862082686615587) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 135802102669479) (lf 9371846805035894243374) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820749) (lf 7305649318299359805448) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 17181573152) (lf 3326211) (lf 3326211))) (node (node (lf 12751913102) (lf 702645107438092312) (lf 12751913102) (lf 12751913102)) (node (lf 21475344416) (lf 137997836353544) (lf 21475344416) (lf 21475344416)) (node (lf 6778560549) (lf 1153056753664835592) (lf 6778560549) (lf 6778560549)) (node (lf 3277113) (lf 1044931881714122790) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630814725) (lf 3309943) (lf 8707908139066776682552) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 6715398554930970476572) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124504285601153092) (lf 1130537657895387172) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8523735143) (lf 17180131348) (lf 8523735143) (lf 8523735143))) (node (node (lf 42334217805837) (lf 1008895937198424092) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308936883) (lf 963886874261880872) (lf 16308936883) (lf 16308936883)) (node (lf 118211661586583) (lf 1130538762238869612) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249001657) (lf 1107975676205760544) (lf 17249001657) (lf 17249001657))) (node (node (lf 118207768879239) (lf 963870386754863158) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655849) (lf 7896107282434980642868) (lf 3825655849) (lf 3825655849)) (node (lf 778327) (lf 1153012773199069192) (lf 778327) (lf 778327)) (node (lf 3522833) (lf 8560036937906308562980) (lf 3522833) (lf 3522833))) (node (node (lf 303139) (lf 918817891967893528) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 1130494775330652172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 792723703766220812) (lf 7047274535) (lf 7047274535)) (node (lf 3260741) (lf 8560181054193896308774) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617434119) (lf 3506559) (lf 8707908145663846449220) (lf 2617434119)) (node (lf 103915728511117) (lf 7822239228152575868956) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132676) (lf 138001998282822) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986913395) (lf 114361557778452) (lf 7986913395) (lf 7986913395))) (node (node (lf 3154239499) (lf 116559171977256) (lf 3154239499) (lf 3154239499)) (node (lf 101716973740197) (lf 8264952087519248678956) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510256201) (lf 96766150213640) (lf 6510256201) (lf 6510256201)) (node (lf 25502318684) (lf 127555160834080) (lf 25502318684) (lf 25502318684))) (node (node (lf 3825410071) (lf 1008916280780783688) (lf 3825410071) (lf 3825410071)) (node (lf 1414164371210584090) (lf 8265042165009354391606) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1153045214564942032) (lf 1153022668803866632) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3490077) (lf 936849888569131044) (lf 3490077) (lf 3490077))) (node (node (lf 125905692565637) (lf 7527055291976643887128) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 137999715434516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 8560181039900245147660) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539279) (lf 1044936280431722552) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 286727) (lf 3195235) (lf 129756332163180) (lf 286727)) (node (lf 1035927981531652258) (lf 7896125281440327368728) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4899512329) (lf 1130534358420930582) (lf 4899512329) (lf 4899512329)) (node (lf 7315742765) (lf 1044913185855111182) (lf 7315742765) (lf 7315742765))) (node (node (lf 2751668233) (lf 963859940656201752) (lf 1153055658313941062) (lf 2751668233)) (node (lf 97318524510351) (lf 819749693805658152) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839151123) (lf 138002669535300) (lf 5839151123) (lf 5839151123)) (node (lf 16443547829) (lf 792724803948953622) (lf 16443547829) (lf 16443547829))) (node (node (lf 115460667523219) (lf 1144021519279570988) (lf 115460667523219) (lf 115460667523219)) (node (lf 93694038668630720082395158) (lf 9371954890327439704108) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827027) (lf 882780298318970888) (lf 1827027) (lf 1827027)) (node (lf 9408965512754617893054) (lf 140750642249760) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 221203) (lf 1144030864524427348) (lf 221203) (lf 221203)) (node (lf 4228309039) (lf 8265096220299510841420) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 8707908112678497615880) (lf 1990819) (lf 1990819)) (node (lf 3359023) (lf 9003056033251550101540) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3482023) (lf 8560172056890246201400) (lf 1597587)) (node (lf 10920940896786378440712) (lf 1008892084880736284) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1044945627757707400) (lf 135247849324571) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1067481769849749676) (lf 8707908115977032499214) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13624254603) (lf 900809546141335580) (lf 13624254603) (lf 13624254603)) (node (lf 11879694508) (lf 963870381587218472) (lf 11879694508) (lf 11879694508)) (node (lf 1098999269653364932) (lf 138004682899566) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783975) (lf 8707754997987748134934) (lf 17114783975) (lf 17114783975))) (node (node (lf 47832446984199) (lf 963877534721294388) (lf 47832446984199) (lf 47832446984199)) (node (lf 105015642742935) (lf 8265096203806836424750) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241755165) (lf 9002749773083725561864) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 1108015258624950304) (lf 3514795) (lf 3514795))) (node (node (lf 122058542596238) (lf 6715317487938654404632) (lf 122058542596238) (lf 122058542596238)) (node (lf 565315) (lf 1130504670667014152) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1044912086343385100) (lf 15638241445) (lf 15638241445)) (node (lf 3506491) (lf 140749300875302) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 1153055657374416952) (lf 11074117765)) (node (lf 59926403964941) (lf 7895990175650529263644) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939107644646129676) (lf 1130504672680280102) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139654017663206) (lf 96768163627028) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 112711552835723) (lf 1144000075715338268) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 1144031961552699432) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1130538762373087342) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443580601) (lf 882796790993436704) (lf 16443580601) (lf 16443580601))) (node (node (lf 12282159239) (lf 1008913531129298998) (lf 12282159239) (lf 12282159239)) (node (lf 3825541145) (lf 7896125296833490157620) (lf 3825541145) (lf 3825541145)) (node (lf 17114603743) (lf 114361021562888) (lf 17114603743) (lf 17114603743)) (node (lf 3277077) (lf 828759099465728036) (lf 3277077) (lf 3277077))) (node (node (lf 1351843) (lf 1143997876691861528) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 138002669076492) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 9076545758776975998988) (lf 7986798631) (lf 7986798631)) (node (lf 3211591) (lf 8707908129171172032550) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134560903) (lf 734172511369134104) (lf 1153051260133146692) (lf 10134560903)) (node (lf 130303739076749) (lf 7527172387765978988572) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 130853695766555) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 1044943972181000212) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 123158389325864) (lf 11745222791) (lf 11745222791)) (node (lf 134702859493557) (lf 7896026213243641315372) (lf 134702859493557) (lf 134702859493557)) (node (lf 1549291054145634376) (lf 1044909887320129544) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1720444884563640414) (lf 135251742343200) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 31337759285257) (lf 954875276826345539) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056381) (lf 8265060179407863906358) (lf 2056381) (lf 2056381)) (node (lf 942181) (lf 8707745983091911983112) (lf 942181) (lf 942181)) (node (lf 3260709) (lf 7305793448880598712356) (lf 3260709) (lf 3260709))) (node (node (lf 1026919682161262724) (lf 6715425574329711493144) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6912794631) (lf 138001863180308) (lf 6912794631) (lf 6912794631)) (node (lf 13282128667113555558440) (lf 140751448145932) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3277145) (lf 891820490170613828) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 1062977067220303976) (lf 1138821)) (node (lf 31338833174565) (lf 9371900836136794882072) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147973) (lf 137999715434528) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693613) (lf 792723703900438542) (lf 7315693613) (lf 7315693613))) (node (node (lf 110511187370117) (lf 1144003925751349272) (lf 140753327751276) (lf 110511187370117)) (node (lf 105015240155279) (lf 1008900880973791272) (lf 105015240155279) (lf 105015240155279)) (node (lf 16309215443) (lf 1130537660042870852) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 891809493309505558) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 1144009973803499566) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 8264952088618760306734) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056403) (lf 1062924286098145288) (lf 2056403) (lf 2056403)) (node (lf 3187075) (lf 1071965570347876384) (lf 3187075) (lf 3187075))) (node (node (lf 10478164982626875817996) (lf 1008923970718318659) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564855) (lf 9371954907919625748556) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 1153049057083326472) (lf 7852597349) (lf 7852597349)) (node (lf 3522863) (lf 1153051257985663012) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1409359877) (lf 3195253) (lf 8560181064089500958776) (lf 1409359877)) (node (lf 3154468875) (lf 6715389547731715719196) (lf 3154468875) (lf 3154468875)) (node (lf 630859) (lf 138000521789476) (lf 630859) (lf 630859)) (node (lf 7449960495) (lf 91262015504404) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155085) (lf 918841536836894748) (lf 1155085) (lf 1155085)) (node (lf 1450158) (lf 954873077803057192) (lf 1450158) (lf 1450158)) (node (lf 1098999269653364932) (lf 17181925584) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781943) (lf 9076861016248450646038) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044238889312262) (lf 1008913530995081268) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076653869361651925142) (lf 9371954891426951331886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 6789149491433807593480) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 1108019656671526944) (lf 3211529) (lf 3211529))) (node (node (lf 270365) (lf 7895909108658213191704) (lf 270365) (lf 270365)) (node (lf 1614019) (lf 1130531058946473992) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 96766418747404) (lf 16443547845) (lf 16443547845)) (node (lf 3408193) (lf 8707691956389057855526) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3441021) (lf 8781541999571487998020) (lf 1105927)) (node (lf 1351139264859291660) (lf 7379508363183486566428) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 112713566560397) (lf 1130531060959739942) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654017630382) (lf 13960085524) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 112711552966797) (lf 98966985670696) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987412501) (lf 7822203208151649861676) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108003719927611542) (lf 140754334695542) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135256306679992) (lf 1062940778772611104) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1253401) (lf 918844288233209928) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 8265096207105371308084) (lf 12416639129) (lf 12416639129)) (node (lf 2089183) (lf 1098975075229401096) (lf 2089183) (lf 2089183)) (node (lf 3277079) (lf 1044931881579905060) (lf 3277079) (lf 3277079))) (node (node (lf 1351717) (lf 7379472332187444281368) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 1130485979371716622) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257863) (lf 1044931879969292300) (lf 15638257863) (lf 15638257863)) (node (lf 3391821) (lf 9076861025044543668262) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208351879) (lf 774708756306296856) (lf 1153056757691367492) (lf 11208351879)) (node (lf 8707709976289488486540) (lf 9371846795140289593372) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1504262754990112838) (lf 17181311003) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 16577880243) (lf 140753326931988) (lf 16577880243) (lf 16577880243))) (node (node (lf 2214715401) (lf 810742501865848876) (lf 2214715401) (lf 2214715401)) (node (lf 1098981675520925874) (lf 7896107278036934131756) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1549291054011318296) (lf 675614713043927048) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 14093884494345342271550) (lf 114361557778464) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 2214797321) (lf 1008918473160097827) (lf 2214797321) (lf 2214797321)) (node (lf 1466539) (lf 8265105215404137693238) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 936857583271591944) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 1153029267752779812) (lf 3211559) (lf 3211559))) (node (node (lf 30239321546759) (lf 7896017195049270280216) (lf 30239321546759) (lf 30239321546759)) (node (lf 963880284776317062) (lf 138004547862548) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925227) (lf 9076861010750892507148) (lf 1925227) (lf 1925227)) (node (lf 3391835) (lf 1071964475265761348) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1071986465498316908) (lf 1138823)) (node (lf 57728185999399) (lf 774704900767809564) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147913) (lf 138001057775648) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693645) (lf 891809492772634638) (lf 7315693645) (lf 7315693645))) (node (node (lf 900803497552822404) (lf 107212853018652) (lf 9076861061328427384936) (lf 900803497552822404)) (node (lf 131403384971407) (lf 819754091852234792) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158341) (lf 1130531063107223622) (lf 64327135158341) (lf 64327135158341)) (node (lf 13798732086116386390102) (lf 140749300744214) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 46732801187861) (lf 878301994975412276) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091751) (lf 8264961095818015064110) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321749) (lf 6125057697579801018376) (lf 6510321749) (lf 6510321749)) (node (lf 3260675) (lf 129756331606048) (lf 3260675) (lf 3260675))) (node (node (lf 120958896808076) (lf 1144037459110920227) (lf 120958896808076) (lf 120958896808076)) (node (lf 2089151) (lf 9371954913417183887446) (lf 2089151) (lf 2089151)) (node (lf 7315693637) (lf 1153051256106614792) (lf 7315693637) (lf 7315693637)) (node (lf 3408183) (lf 828759099599945766) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3162487) (lf 1044949475108126776) (lf 2483134469)) (node (lf 11611234443) (lf 7895981168451274506268) (lf 11611234443) (lf 11611234443)) (node (lf 15772246155) (lf 138002669273124) (lf 15772246155) (lf 15772246155)) (node (lf 8523735087) (lf 13958905876) (lf 8523735087) (lf 8523735087))) (node (node (lf 3020005381) (lf 963859940924637212) (lf 3020005381) (lf 3020005381)) (node (lf 3557187603) (lf 954875276826345512) (lf 3557187603) (lf 3557187603)) (node (lf 5839052823) (lf 1130538761970434152) (lf 5839052823) (lf 5839052823)) (node (lf 17249001717) (lf 891802890870751264) (lf 17249001717) (lf 17249001717))) (node (node (lf 118207768879251) (lf 918834384642531382) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 7896026217641687826484) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 8560036922513145774088) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 6789149506826970382372) (lf 3260685) (lf 3260685))) (node (node (lf 6509830169) (lf 783709901133512728) (lf 6509830169) (lf 6509830169)) (node (lf 1613893) (lf 1130538755527983112) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1062926485121400844) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 8560172046994641551398) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 1062963874422947908) (lf 4764803079)) (node (lf 130304007577771) (lf 8264952078723155656732) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960662733) (lf 1130538757541249062) (lf 130306960662733) (lf 130306960662733)) (node (lf 24696963180) (lf 135251742343188) (lf 24696963180) (lf 24696963180))) (node (node (lf 918828892453707914) (lf 109955995164712) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64324987297813) (lf 7379508371979579588652) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167513) (lf 9076428662987640897544) (lf 5839167513) (lf 5839167513)) (node (lf 2056427) (lf 101166881374240) (lf 2056427) (lf 2056427))) (node (node (lf 18143619768329) (lf 963880282359513160) (lf 18143619768329) (lf 18143619768329)) (node (lf 516139) (lf 9371954894725486215220) (lf 516139) (lf 516139)) (node (lf 141302345474257) (lf 8560117987306438590472) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375389) (lf 1107982276363206692) (lf 3375389) (lf 3375389))) (node (node (lf 88255274414891845003001860) (lf 8264916047727113371672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167502018) (lf 138002669092878) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 7231952416195958210572) (lf 16040911015) (lf 16040911015)) (node (lf 3359055) (lf 1153056755678101542) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13356032135) (lf 819744752580083736) (lf 1107999870830952518) (lf 13356032135)) (node (lf 34637770711055) (lf 9371864809538799108124) (lf 34637770711055) (lf 34637770711055)) (node (lf 1504262754990080014) (lf 138002669436984) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 7852679253) (lf 114359275880470) (lf 7852679253) (lf 7852679253))) (node (node (lf 149535728975880) (lf 954857689941966892) (lf 149535728975880) (lf 149535728975880)) (node (lf 1499191) (lf 7896125292435443646508) (lf 1499191) (lf 1499191)) (node (lf 778315) (lf 7231799291609604079624) (lf 778315) (lf 778315)) (node (lf 141304358887647) (lf 1107986671322202144) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 101715094462601) (lf 1144026466477916236) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058221) (lf 8265060189303468556360) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 9002902895471056437256) (lf 1876131) (lf 1876131)) (node (lf 3457321) (lf 1153030367264423972) (lf 3457321) (lf 3457321))) (node (node (lf 88858040197222780681601030) (lf 7527091320773662916632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 17181925396) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 78067473219598) (lf 16040960235) (lf 16040960235)) (node (lf 3318163) (lf 114362498285638) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 1107994371796418630) (lf 155653)) (node (lf 100617059360903) (lf 7896107267041817853976) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899528713) (lf 1130512368188047382) (lf 4899528713) (lf 4899528713)) (node (lf 9224444023324234301610) (lf 882783596853854222) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1677795333) (lf 918841536568459288) (lf 9076861042636729712710) (lf 1677795333)) (node (lf 11142328850567594852366) (lf 9371909845535072895004) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15034097864) (lf 1130538758749208632) (lf 15034097864) (lf 15034097864)) (node (lf 16443662549) (lf 936838892513165334) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013723795) (lf 1008900880973979692) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 9371900847131911159852) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810643) (lf 747672307484590088) (lf 1810643) (lf 1810643)) (node (lf 9445881521099734106302) (lf 1062957271447273504) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 101165338640520) (lf 1008922875703066708) (lf 101165338640520) (lf 101165338640520)) (node (lf 516151) (lf 9371909869724328706120) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 1098992667415445512) (lf 1990891) (lf 1990891)) (node (lf 3375405) (lf 1107999868549251108) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335435) (lf 3375473) (lf 140753998577782) (lf 1335435)) (node (lf 57728185999369) (lf 918820090991149084) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044949476249747652) (lf 138004547862560) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130307833233580) (lf 8560172033800502018062) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 2885787659) (lf 819744752848519196) (lf 1153056760509939822) (lf 2885787659)) (node (lf 8781505959783715651726) (lf 1008905279020367912) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974726246480931749908) (lf 140754334302278) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783987) (lf 1153029266813255702) (lf 17114783987) (lf 17114783987))) (node (node (lf 1237015) (lf 954862087988478004) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 7896125293534955274286) (lf 135802102669463) (lf 135802102669463)) (node (lf 761941) (lf 936838891573641224) (lf 761941) (lf 761941)) (node (lf 3350935) (lf 1108013059601661984) (lf 3350935) (lf 3350935))) (node (node (lf 14899396750) (lf 6346382606463792283672) (lf 14899396750) (lf 14899396750)) (node (lf 175926021652512) (lf 1130493675550572552) (lf 175926021652512) (lf 175926021652512)) (node (lf 15906709733) (lf 8707502790911056789516) (lf 15906709733) (lf 15906709733)) (node (lf 3359035) (lf 1062946280223637542) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3342711) (lf 9076861034940148318264) (lf 9463472261)) (node (lf 1417261) (lf 7379481341585722294300) (lf 1417261) (lf 1417261)) (node (lf 12249052438445024641036) (lf 1130538757407031332) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8523735087) (lf 96768029392916) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017453136196747268) (lf 1008892084880957468) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12282388627) (lf 1008922871206674472) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164759) (lf 140753326931995) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577798329) (lf 140748494503968) (lf 16577798329) (lf 16577798329))) (node (node (lf 118209782161559) (lf 963877534855512118) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655833) (lf 8265042163909842763828) (lf 3825655833) (lf 3825655833)) (node (lf 8523604055) (lf 828759097586679816) (lf 8523604055) (lf 8523604055)) (node (lf 3391763) (lf 8707610890496253411364) (lf 3391763) (lf 3391763))) (node (node (lf 319523) (lf 954846689523728408) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 138000521592844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 936838891842076684) (lf 7449927751) (lf 7449927751)) (node (lf 3293509) (lf 8707755006783841157158) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764917767) (lf 3539327) (lf 1153049061109858372) (lf 4764917767)) (node (lf 130304812916909) (lf 7896026204447548293148) (lf 130304812916909) (lf 130304812916909)) (node (lf 8117504253868195217548) (lf 16846028976) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852679219) (lf 140749836845076) (lf 7852679219) (lf 7852679219))) (node (node (lf 122887) (lf 116561319460904) (lf 122887) (lf 122887)) (node (lf 134702591025331) (lf 9371756731943835041836) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510256153) (lf 828737101985120264) (lf 6510256153) (lf 6510256153)) (node (lf 25502253148) (lf 129754184122400) (lf 25502253148) (lf 25502253148))) (node (node (lf 18143619751945) (lf 1144024264971190339) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564861) (lf 9371846809433940754486) (lf 1564861) (lf 1564861)) (node (lf 140752589668560) (lf 7305793433487435923464) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522845) (lf 8560118002699601379364) (lf 3522845) (lf 3522845))) (node (node (lf 810742502000967812) (lf 7895990173451506008088) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 137999849668628) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 9076689873965052117004) (lf 1908841) (lf 1908841)) (node (lf 3424597) (lf 1098979475960266808) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548871) (lf 3228003) (lf 130855843790958) (lf 548871)) (node (lf 1035923583015338118) (lf 8265060162915189489688) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 1130537656955863062) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742797) (lf 1062927584633028622) (lf 7315742797) (lf 7315742797))) (node (node (lf 4899151881) (lf 1008889885857701912) (lf 1153056757825585222) (lf 4899151881)) (node (lf 105015240155303) (lf 900814488306286632) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430150867) (lf 1130531062973005892) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 8560036930209727168534) (lf 16443416757) (lf 16443416757))) (node (node (lf 15944596496403) (lf 918841538044854318) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407855654) (lf 6715425586424339398702) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827019) (lf 891787497707929608) (lf 1827019) (lf 1827019)) (node (lf 17249067233) (lf 114362497417248) (lf 17249067233) (lf 17249067233))) (node (node (lf 1286173) (lf 1144030862041055299) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 9371900864724097204300) (lf 8523341879) (lf 8523341879)) (node (lf 8929278100447367282850) (lf 8781695088973470040072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408175) (lf 9076843009546522525732) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 9002893914660080746552) (lf 7158066364012550996100)) (node (lf 10920940896786378424328) (lf 1144000075715117084) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1044949476249747592) (lf 138005219033120) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307430383788) (lf 9076861011850404134926) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 11476787339) (lf 900827138327379996) (lf 11476787339) (lf 11476787339)) (node (lf 11879694508) (lf 1008906378532012072) (lf 11879694508) (lf 11879694508)) (node (lf 120960574963908) (lf 138005085552756) (lf 120960574963908) (lf 120960574963908)) (node (lf 17114783959) (lf 1107999867609726998) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256632912558071889926) (lf 1008905279020367907) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135801968320663) (lf 9371900848231422787630) (lf 135801968320663) (lf 135801968320663)) (node (lf 761885) (lf 9076536749378697986056) (lf 761885) (lf 761885)) (node (lf 3547567) (lf 140753326932000) (lf 3547567) (lf 3547567))) (node (node (lf 2214830105) (lf 7379400274593406222360) (lf 2214830105) (lf 2214830105)) (node (lf 581699) (lf 1130511267736879112) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 1107962482066096140) (lf 16443613413) (lf 16443613413)) (node (lf 3522875) (lf 7231952430489609371686) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 936857587298123844) (lf 13221601413)) (node (lf 59926403915789) (lf 8264925057125391384604) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285601103884) (lf 1130511269750145062) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1144045712696983726) (lf 101166881374228) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95118293049477) (lf 1144021518205829148) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638579237) (lf 1144037459110920232) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568553951430) (lf 140754334629998) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248886969) (lf 891803990382395424) (lf 17248886969) (lf 17248886969))) (node (node (lf 14429642887) (lf 1144014371850010678) (lf 14429642887) (lf 14429642887)) (node (lf 11511025036863824265240) (lf 8265060178308352278580) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1843423) (lf 1044931879700856840) (lf 1843423) (lf 1843423)) (node (lf 3293461) (lf 882802294994272292) (lf 3293461) (lf 3293461))) (node (node (lf 1368227) (lf 6420241640352802766872) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 1130531059214909452) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 882802293383659532) (lf 6912794663) (lf 6912794663)) (node (lf 3260743) (lf 9003056034351061729318) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208302727) (lf 702645109250031640) (lf 9076870048736472842308) (lf 11208302727)) (node (lf 6936768500368374268044) (lf 7822320292945868685340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898083468) (lf 138004682637422) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662547) (lf 1062958370958917652) (lf 16443662547) (lf 16443662547))) (node (node (lf 95667109314694) (lf 139648916504616) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025317) (lf 8264961094718503436332) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549291054145634328) (lf 1062924286098046984) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1720444884563640382) (lf 17181311008) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1677893641) (lf 954875284275494988) (lf 1677893641) (lf 1677893641)) (node (lf 1564851) (lf 9371864823832450269238) (lf 1564851) (lf 1564851)) (node (lf 827427) (lf 8781532959386884407304) (lf 827427) (lf 827427)) (node (lf 3309861) (lf 936856485638996004) (lf 3309861) (lf 3309861))) (node (node (lf 8412526040113556504708) (lf 7379508360984463310872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 138001997414420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 8707908114877520871436) (lf 15638257865) (lf 15638257865)) (node (lf 3293529) (lf 114362364067908) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1099005864239333480) (lf 1204357)) (node (lf 22542605918217) (lf 8265105198911463276568) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 137999849668640) (lf 110514274869385) (lf 110514274869385)) (node (lf 893005) (lf 936838891976294414) (lf 893005) (lf 893005))) (node (node (lf 83572078723204) (lf 1143997876692082712) (lf 140753461969006) (lf 83572078723204)) (node (lf 131404458762415) (lf 1144008871808172072) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 1130538759554515012) (lf 14430134419) (lf 14430134419)) (node (lf 65428660084791) (lf 114361021677590) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 46731190542357) (lf 1144009971319988270) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 9371756733043346669614) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056395) (lf 1098953083653980168) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 1107994367903711264) (lf 3195139) (lf 3195139))) (node (node (lf 12617752716) (lf 1144031964036055126) (lf 12617752716) (lf 12617752716)) (node (lf 17114325175) (lf 8265105231896812109908) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 8781713103371979554824) (lf 7047258181) (lf 7047258181)) (node (lf 3391797) (lf 1153052357497307172) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3277173) (lf 8707755016679445807160) (lf 2483101701)) (node (lf 7181033515) (lf 7379472334386467536924) (lf 7181033515) (lf 7181033515)) (node (lf 876619) (lf 1130504672546062372) (lf 876619) (lf 876619)) (node (lf 8523735143) (lf 11811422228) (lf 8523735143) (lf 8523735143))) (node (node (lf 1946263563) (lf 954852741669879836) (lf 1946263563) (lf 1946263563)) (node (lf 1450156) (lf 963880277192015912) (lf 1450156) (lf 1450156)) (node (lf 134155184283844) (lf 1130533264412213352) (lf 134155184283844) (lf 134155184283844)) (node (lf 16577650871) (lf 747687700647411744) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777044238822162438) (lf 1144013272338382900) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076626847213796245654) (lf 7379517383576880857140) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804045) (lf 7231871349203642138632) (lf 14832804045) (lf 14832804045)) (node (lf 3260681) (lf 140753863868448) (lf 3260681) (lf 3260681))) (node (node (lf 6509830173) (lf 8264843990133075312664) (lf 6509830173) (lf 6509830173)) (node (lf 1630403) (lf 1130533257969762312) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 828739301008474124) (lf 16443547813) (lf 16443547813)) (node (lf 3440961) (lf 9002839861568947552294) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1006706695) (lf 3473789) (lf 9076689904751377694788) (lf 1006706695)) (node (lf 1351139264859242508) (lf 7527082315773431414812) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 121510062301381) (lf 1130533259983028262) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712696983726) (lf 127555160834068) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 774704907278172292) (lf 107214463729704) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339638464533) (lf 7895990184446622285868) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553853078) (lf 792710509358055432) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140753864818872) (lf 1071947978161569824) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 13745439023113) (lf 954873077803057187) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 9371900851529957670964) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 1107982274484158472) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 1062946280089419812) (lf 3326231) (lf 3326231))) (node (node (lf 29140078370853) (lf 7527046284777389129752) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 1130493675953225742) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 1062946278478807052) (lf 15638257831) (lf 15638257831)) (node (lf 3457357) (lf 1153051258119880742) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355835527) (lf 783715955561054232) (lf 1044949476047650886) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 7822338307344378200092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1504253957554880526) (lf 17181925552) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 16309182643) (lf 747680004065984534) (lf 16309182643) (lf 16309182643))) (node (node (lf 2214699017) (lf 878300894926897196) (lf 2214699017) (lf 2214699017)) (node (lf 1098979476296319140) (lf 8265042159511796252716) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 778333) (lf 6051207670890045292552) (lf 778333) (lf 778333)) (node (lf 141304358953199) (lf 1044936275599491104) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3825475609) (lf 1008918477656555596) (lf 3825475609) (lf 3825475609)) (node (lf 2056371) (lf 9371909859828724056118) (lf 2056371) (lf 2056371)) (node (lf 1925349) (lf 8560181037701221892104) (lf 1925349) (lf 1925349)) (node (lf 3260711) (lf 936857585150640164) (lf 3260711) (lf 3260711))) (node (node (lf 56628540153895) (lf 8264952076524132401176) (lf 56628540153895) (lf 56628540153895)) (node (lf 1035937878814244998) (lf 138004682096660) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449976939) (lf 1153051256375050252) (lf 7449976939) (lf 7449976939)) (node (lf 3473755) (lf 1098986073030033476) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 1108015262517346412) (lf 1204359)) (node (lf 57727112241161) (lf 783712100156768284) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035269) (lf 138001863180320) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315497005) (lf 114361021612046) (lf 7315497005) (lf 7315497005))) (node (node (lf 109961364447366) (lf 774708756574732316) (lf 9076870070726705397868) (lf 109961364447366)) (node (lf 131403384938639) (lf 900818886352863272) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433477) (lf 1130533262130511942) (lf 7852433477) (lf 7852433477)) (node (lf 13798732086116386390070) (lf 7305739397988488773654) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 83418980732527781374738436) (lf 900818892459933748) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015777091735) (lf 9371765740242601426990) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321741) (lf 792723703497785352) (lf 6510321741) (lf 6510321741)) (node (lf 3285391) (lf 130855843250208) (lf 3285391) (lf 3285391))) (node (node (lf 120958896808076) (lf 1144037461594194016) (lf 120958896808076) (lf 120958896808076)) (node (lf 175926021652512) (lf 1130480481410842632) (lf 175926021652512) (lf 175926021652512)) (node (lf 7315693605) (lf 1153052355618258952) (lf 7315693605) (lf 7315693605)) (node (lf 3424567) (lf 882802295128490022) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3211639) (lf 1062963873617641528) (lf 4630618117)) (node (lf 15772000427) (lf 8264916049926136627228) (lf 15772000427) (lf 15772000427)) (node (lf 1053954476615417994) (lf 1130531060825522212) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 909359) (lf 127550328406036) (lf 909359) (lf 909359))) (node (node (lf 3020136461) (lf 963856087936163868) (lf 3020136461) (lf 3020136461)) (node (lf 7717969971) (lf 963882476215304232) (lf 7717969971) (lf 7717969971)) (node (lf 7986667543) (lf 140754334580840) (lf 7986667543) (lf 7986667543)) (node (lf 16577896681) (lf 114360215437344) (lf 16577896681) (lf 16577896681))) (node (node (lf 10268893319) (lf 918841538581725238) (lf 10268893319) (lf 10268893319)) (node (lf 3825655861) (lf 8264961099116549947444) (lf 3825655861) (lf 3825655861)) (node (lf 6510338135) (lf 8707610875103090622472) (lf 6510338135) (lf 6510338135)) (node (lf 3408145) (lf 7231871364596804927524) (lf 3408145) (lf 3408145))) (node (node (lf 6509830169) (lf 810731499300388888) (lf 6509830169) (lf 6509830169)) (node (lf 55531042086981) (lf 140754333794312) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449944167) (lf 1098955282677235724) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 8707745999584586399782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543626759) (lf 3383707) (lf 1098992671441977412) (lf 1543626759)) (node (lf 103915728511141) (lf 9371756723147742019612) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301325) (lf 140754334040102) (lf 121510062301325) (lf 121510062301325)) (node (lf 24696963176) (lf 17181310996) (lf 24696963176) (lf 24696963176))) (node (node (lf 7527046286980775231620) (lf 112161125400616) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11363446580124630417428) (lf 7527082324569524437036) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6510272585) (lf 8707502788712033533960) (lf 6510272585) (lf 6510272585)) (node (lf 7852630109) (lf 107763951239200) (lf 7852630109) (lf 7852630109))) (node (node (lf 2214797335) (lf 963880277192015939) (lf 2214797335) (lf 2214797335)) (node (lf 516123) (lf 7527172402059630149686) (lf 516123) (lf 516123)) (node (lf 1153045214564942032) (lf 8707691939896383438856) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391773) (lf 140749300858916) (lf 3391773) (lf 3391773))) (node (node (lf 88255274414894044026257412) (lf 9371720692151699734552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 1130531059349127182) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781959) (lf 1153022669072302092) (lf 16577781959) (lf 16577781959)) (node (lf 3408207) (lf 882806693846089784) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1122313) (lf 900809545872900120) (lf 140751448621126) (lf 1122313)) (node (lf 61026049777679) (lf 7896161312436369653788) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085556937) (lf 1130531062167699512) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852679221) (lf 1107967979624333334) (lf 7852679221) (lf 7852679221))) (node (node (lf 149535728959496) (lf 954870334929666092) (lf 149535728959496) (lf 149535728959496)) (node (lf 31339772796967) (lf 8265060173910305767468) (lf 31339772796967) (lf 31339772796967)) (node (lf 778267) (lf 8559964864919107715080) (lf 778267) (lf 778267)) (node (lf 141304358887615) (lf 140749836845088) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 101165338640520) (lf 1144026463994478659) (lf 101165338640520) (lf 101165338640520)) (node (lf 12685058205) (lf 9371864833728054919240) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 9076689871766028861448) (lf 1925351) (lf 1925351)) (node (lf 3162411) (lf 1044949473765949476) (lf 3162411) (lf 3162411))) (node (node (lf 88859811120685952419553314) (lf 7822239225953552613400) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4899528773) (lf 1130493676490096662) (lf 4899528773) (lf 4899528773)) (node (lf 15906726091) (lf 675618011578810382) (lf 15906726091) (lf 15906726091)) (node (lf 3375457) (lf 1044943977013116998) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548869) (lf 3539297) (lf 140750777352262) (lf 548869)) (node (lf 127005875364007) (lf 8265042148516679974936) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 1130531059885998102) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 891790796242812942) (lf 1941613) (lf 1941613))) (node (node (lf 4899020805) (lf 954852741401444376) (lf 1153051260267364422) (lf 4899020805)) (node (lf 11142328850567594819598) (lf 9371954881531346681884) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123159329734856) (lf 140754334187576) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662517) (lf 8560027923010472411158) (lf 16443662517) (lf 16443662517))) (node (node (lf 14161207443) (lf 1008913530458210348) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 8265105209906579554348) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810635) (lf 96766150311944) (lf 1810635) (lf 1810635)) (node (lf 9445881521099733975230) (lf 1098986069003108384) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12349284488) (lf 1008922871206674499) (lf 12349284488) (lf 12349284488)) (node (lf 516143) (lf 9371954905720602493000) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 1107999866670202888) (lf 1925315) (lf 1925315)) (node (lf 3391789) (lf 140751448342564) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597579) (lf 3408241) (lf 7305793459875714990136) (lf 1597579)) (node (lf 10920724715757726105608) (lf 954848888546983964) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 936859236700815496) (lf 138004682096672) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1067481769849749676) (lf 1153029266276384782) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9597722763) (lf 819740898585133084) (lf 1153056760912593012) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 900819985864507432) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134704470319301) (lf 138004280246376) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880279) (lf 936857584211116054) (lf 16577880279) (lf 16577880279))) (node (node (lf 47830433718291) (lf 954870335466537012) (lf 47830433718291) (lf 47830433718291)) (node (lf 100617327796375) (lf 8265060175009817395246) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820701) (lf 8560027915313891016712) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 140753058463776) (lf 3416479) (lf 3416479))) (node (node (lf 14899724438) (lf 6420169582758764707864) (lf 14899724438) (lf 14899724438)) (node (lf 21475295264) (lf 1130494775062216712) (lf 21475295264) (lf 21475295264)) (node (lf 16443580645) (lf 891789696731086860) (lf 16443580645) (lf 16443580645)) (node (lf 3391803) (lf 1071953479478394918) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 1153051259327840312) (lf 11074084997)) (node (lf 24741897609229) (lf 7527055294175667142684) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124496039062568972) (lf 140754334023716) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140203773485231) (lf 882795691481792532) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95118293049483) (lf 1008913529384468508) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308953267) (lf 1144030862041055272) (lf 16308953267) (lf 16308953267)) (node (lf 135804653068487) (lf 140754334613612) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248985321) (lf 96768163627040) (lf 17248985321) (lf 17248985321))) (node (node (lf 12282159251) (lf 1008906383028650038) (lf 12282159251) (lf 12282159251)) (node (lf 3825639465) (lf 9371846808334429126708) (lf 3825639465) (lf 3825639465)) (node (lf 1040479) (lf 882802293115224072) (lf 1040479) (lf 1040479)) (node (lf 3178773) (lf 9002758795676143108132) (lf 3178773) (lf 3178773))) (node (node (lf 352291) (lf 963853888912687128) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 1130504670935449612) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 1153011673955860492) (lf 7449927719) (lf 7449927719)) (node (lf 3342661) (lf 1153030367398641702) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 116561319460899) (lf 9003074065242245660740) (lf 4765048839)) (node (lf 130304007577741) (lf 8264961085922410414108) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 138004279984232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986896979) (lf 891820483057057812) (lf 7986896979) (lf 7986896979))) (node (node (lf 385039) (lf 117660831105064) (lf 385039) (lf 385039)) (node (lf 134702322573477) (lf 7527091331768779194412) (lf 134702322573477) (lf 134702322573477)) (node (lf 5704851481) (lf 891787497707831304) (lf 5704851481) (lf 5704851481)) (node (lf 208914994790492) (lf 130853695766560) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 31338296188949) (lf 1144024269602144328) (lf 31338296188949) (lf 31338296188949)) (node (lf 1548467) (lf 7822338321638029361206) (lf 1548467) (lf 1548467)) (node (lf 140752589652176) (lf 936856483759947784) (lf 140752589652176) (lf 140752589652176)) (node (lf 3178789) (lf 9002839860469435924516) (lf 3178789) (lf 3178789))) (node (node (lf 1026919682631049378) (lf 8264925054926368129048) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5839069255) (lf 16845766676) (lf 5839069255) (lf 5839069255)) (node (lf 7047274537) (lf 1153030365653811212) (lf 7047274537) (lf 7047274537)) (node (lf 3178841) (lf 1107986675215024184) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260771) (lf 135253890302070) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 9371864807339775852568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047028745) (lf 1130538756467507222) (lf 7047028745) (lf 7047028745)) (node (lf 59930564993069) (lf 1071934784021987342) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 4899282953) (lf 1008913529116033048) (lf 1062977069367787624) (lf 4899282953)) (node (lf 97318524477583) (lf 918828887084204072) (lf 97318524477583) (lf 97318524477583)) (node (lf 16309199059) (lf 1130533261996294212) (lf 16309199059) (lf 16309199059)) (node (lf 134705544077493) (lf 828759098526203926) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 29138736029715) (lf 954870335063883822) (lf 29138736029715) (lf 29138736029715)) (node (lf 93696104730989123407855638) (lf 7527082325669036064814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056415) (lf 114358336356360) (lf 2056415) (lf 2056415)) (node (lf 17249059040) (lf 1044943972181000224) (lf 17249059040) (lf 17249059040))) (node (node (lf 18143888187405) (lf 1144030866671910996) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523341871) (lf 8265105227498765598796) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 9003056017858387312648) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 1153049058962374692) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3539315) (lf 1153029269094957112) (lf 1089541)) (node (lf 1400875) (lf 6420241642551826022428) (lf 1400875) (lf 1400875)) (node (lf 1044949476249731208) (lf 17181925408) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1957999) (lf 1153056754067488782) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 918823944650850332) (lf 13624270987) (lf 13624270987)) (node (lf 11879694508) (lf 1144014369366392872) (lf 11879694508) (lf 11879694508)) (node (lf 134155184283858) (lf 138005219770486) (lf 134155184283858) (lf 134155184283858)) (node (lf 17114783927) (lf 140751448227862) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256777027746147745798) (lf 1008905283517022260) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 7010591510958326464662) (lf 8265105211006091182126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305045) (lf 1153011673687425032) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 1108016358136594464) (lf 3383707) (lf 3383707))) (node (node (lf 2214830105) (lf 7526974227183351070744) (lf 2214830105) (lf 2214830105)) (node (lf 614467) (lf 1130512367248523272) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 738667307118886924) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 936849888703348774) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 8560181070686570725444) (lf 13221798021)) (node (lf 1351104630041640972) (lf 9371729701549977747484) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724082885) (lf 1130512369261789222) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407344877742) (lf 107763951239188) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 112710479093893) (lf 94568939094056) (lf 112710479093893) (lf 112710479093893)) (node (lf 29140480991253) (lf 6641611587432091074604) (lf 29140480991253) (lf 29140480991253)) (node (lf 999917328870719638) (lf 1130538762775740532) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140753999134952) (lf 114360349671456) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 14429905047) (lf 1144014369366499382) (lf 14429905047) (lf 14429905047)) (node (lf 101717107974297) (lf 9371864822732938641460) (lf 101717107974297) (lf 101717107974297)) (node (lf 17114587351) (lf 1062946278210371592) (lf 17114587351) (lf 17114587351)) (node (lf 3326229) (lf 891809494249029668) (lf 3326229) (lf 3326229))) (node (node (lf 1400995) (lf 6641602569237720039448) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 1130533258238197772) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 891809492638416908) (lf 16040927463) (lf 16040927463)) (node (lf 3293511) (lf 9076843010646034153510) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 878287699444989976) (lf 1153052359644790852) (lf 13355786375)) (node (lf 8707709976289488486564) (lf 7896107269240841109532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449862215) (lf 138005085290612) (lf 7449862215) (lf 7449862215)) (node (lf 16443662515) (lf 1062977062656868372) (lf 16443662515) (lf 16443662515))) (node (node (lf 1006739465) (lf 139646432993320) (lf 1006739465) (lf 1006739465)) (node (lf 846777897163571364) (lf 7527172396562072010796) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1549285556453179416) (lf 1107960283042840584) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 1720444884563509310) (lf 882806686598234144) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 3825410069) (lf 963882476215304259) (lf 3825410069) (lf 3825410069)) (node (lf 1564843) (lf 8265096208204882935862) (lf 1564843) (lf 1564843)) (node (lf 942183) (lf 9076680864566774104072) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 8560172045895129923620) (lf 3326245) (lf 3326245))) (node (node (lf 1368103) (lf 7527082313574408159256) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 16846028820) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241481) (lf 9076842996352382992396) (lf 15638241481) (lf 15638241481)) (node (lf 3342681) (lf 1044942877501489220) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1108013063494090856) (lf 1335429)) (node (lf 57727112241189) (lf 9371909843336049639448) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 11811422235) (lf 128107132035271) (lf 128107132035271)) (node (lf 892973) (lf 1153011674090078222) (lf 892973) (lf 892973))) (node (node (lf 900803497552822404) (lf 1144021517937393688) (lf 140753864622196) (lf 900803497552822404)) (node (lf 131403519221903) (lf 900815587817930792) (lf 131403519221903) (lf 131403519221903)) (node (lf 8929188018558074372242) (lf 140754334285892) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975031351) (lf 1071953478404653078) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46732801155093) (lf 1144021519413788718) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957911) (lf 7822239238048180518958) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126021967398977738) (lf 1107960283042938888) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3219847) (lf 140750776483872) (lf 3219847) (lf 3219847))) (node (node (lf 14765236364) (lf 1144031961552699459) (lf 14765236364) (lf 14765236364)) (node (lf 1564847) (lf 9371909876321398472788) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 9003074032256896827400) (lf 7047258149) (lf 7047258149)) (node (lf 3424565) (lf 1153055656032239652) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3309941) (lf 9002902921859335503928) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 7527046286976412385308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772262603) (lf 1130511269615927332) (lf 15772262603) (lf 15772262603)) (node (lf 909415) (lf 101158828113940) (lf 909415) (lf 909415))) (node (node (lf 42334217674763) (lf 954848888547205148) (lf 42334217674763) (lf 42334217674763)) (node (lf 1466419) (lf 1008916274136809512) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1130534363923857512) (lf 1761367) (lf 1761367)) (node (lf 140204310192311) (lf 96768029392928) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10268893331) (lf 1144013269854871604) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651826838) (lf 7527091336166825705524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 7305658325498614562824) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 140753998102560) (lf 3293449) (lf 3293449))) (node (node (lf 6509830173) (lf 9371648634557661675544) (lf 6509830173) (lf 6509830173)) (node (lf 1663171) (lf 1130534357481406472) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 891789696731185164) (lf 15369543845) (lf 15369543845)) (node (lf 3473729) (lf 1153022670817132582) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1543577607) (lf 3506557) (lf 1153030369411907652) (lf 1543577607)) (node (lf 97318390292645) (lf 7822230220953321111580) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 1130534359494672422) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976937) (lf 129754184122388) (lf 7449976937) (lf 7449976937))) (node (node (lf 918820095354028164) (lf 100066497314856) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64325255864357) (lf 8264925065921484406828) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510272597) (lf 8559919828922833928200) (lf 6510272597) (lf 6510272597)) (node (lf 2089211) (lf 1107976775717404704) (lf 2089211) (lf 2089211))) (node (node (lf 31337759301653) (lf 954873085252239432) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717040857240) (lf 8265105214304626065460) (lf 101717040857240) (lf 101717040857240)) (node (lf 1585320401457348640) (lf 140749300629512) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3408153) (lf 1071953479344177188) (lf 3408153) (lf 3408153))) (node (node (lf 88255274414894044227608610) (lf 7822194189957278826520) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 117111747289221) (lf 1130504671069667342) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 1071953477733564428) (lf 16577847527) (lf 16577847527)) (node (lf 3490125) (lf 1153052357631524902) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208417415) (lf 810731499300347928) (lf 1062963874557165638) (lf 11208417415)) (node (lf 8707709976289488437388) (lf 7896125283639350624284) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1504262753647902734) (lf 1130511270958104632) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 9224480056519836713138) (lf 96767089836054) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224996691770441736) (lf 819749701120606252) (lf 1224996691770441736) (lf 1224996691770441736)) (node (lf 1098981675319574692) (lf 9371846803936382615596) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 761931) (lf 6124994647185017716744) (lf 761931) (lf 761931)) (node (lf 141304358953183) (lf 1062950674377408544) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 3825410057) (lf 1008918473160097859) (lf 3825410057) (lf 3825410057)) (node (lf 2056363) (lf 9371954895824997842998) (lf 2056363) (lf 2056363)) (node (lf 1990885) (lf 8707754990291166740488) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 8560181053094384680996) (lf 3309863) (lf 3309863))) (node (node (lf 30239724199943) (lf 9371756720948718764056) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466154191170060422) (lf 138005084798996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 1153052355886694412) (lf 7315742763) (lf 7315742763)) (node (lf 3490139) (lf 1107993272284790852) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335431) (lf 3391851) (lf 140753327489132) (lf 1335431)) (node (lf 31338833158153) (lf 810733698323644444) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455598217) (lf 138001997414432) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307900154029) (lf 1071953477867782158) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 109961364447364) (lf 878297595318222876) (lf 1153052362329145452) (lf 109961364447364)) (node (lf 7010555477762724118670) (lf 918833285130780712) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5704818709) (lf 1130534361642156102) (lf 5704818709) (lf 5704818709)) (node (lf 13798732086116386258998) (lf 1153022669743390742) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 83418980840616371656237074) (lf 918833290969448500) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 135802505339063) (lf 7896107279136445759534) (lf 135802505339063) (lf 135802505339063)) (node (lf 794717) (lf 6789140484234552836104) (lf 794717) (lf 794717)) (node (lf 3293443) (lf 134154378182688) (lf 3293443) (lf 3293443))) (node (node (lf 12819030159) (lf 1144037459110920259) (lf 12819030159) (lf 12819030159)) (node (lf 21475344440) (lf 137997836255240) (lf 21475344440) (lf 21475344440)) (node (lf 7852564549) (lf 9076897037348888281096) (lf 7852564549) (lf 7852564549)) (node (lf 3178809) (lf 891809494383247398) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 1107999869891428408) (lf 2483200005)) (node (lf 11745452171) (lf 9371720694350722990108) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 1130533259848810532) (lf 1679437) (lf 1679437)) (node (lf 8523735147) (lf 134148203479060) (lf 8523735147) (lf 8523735147))) (node (node (lf 5167620109) (lf 963877533110681628) (lf 5167620109) (lf 5167620109)) (node (lf 12282405043) (lf 1008918473160097832) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 1130534364192292972) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896633) (lf 1044925280483049504) (lf 16577896633) (lf 16577896633))) (node (node (lf 12282175639) (lf 954863187500105782) (lf 12282175639) (lf 12282175639)) (node (lf 31339772813353) (lf 9371765743541136310324) (lf 31339772813353) (lf 31339772813353)) (node (lf 794719) (lf 9002758780282980319240) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 7305658340891777351716) (lf 3457297) (lf 3457297))) (node (node (lf 794657) (lf 819738698689347608) (lf 794657) (lf 794657)) (node (lf 97926681115943860034904130) (lf 137998104690700) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986815079) (lf 1107962482066194444) (lf 7986815079) (lf 7986815079)) (node (lf 3178821) (lf 1153029267886997542) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617368583) (lf 3408255) (lf 1107999870696734788) (lf 2617368583)) (node (lf 97318390243469) (lf 7379517370382741323804) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 138001058758712) (lf 130306155323533) (lf 130306155323533)) (node (lf 24696946792) (lf 882806686598234132) (lf 24696946792) (lf 24696946792))) (node (node (lf 918828892453707908) (lf 112163272884264) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11363716797751741530148) (lf 7822230229749414133804) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6510272537) (lf 675614712372822024) (lf 6510272537) (lf 6510272537)) (node (lf 208914994790492) (lf 108863462883360) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 31337759301641) (lf 963880284506996808) (lf 31337759301641) (lf 31337759301641)) (node (lf 417835) (lf 7822320307239519846454) (lf 417835) (lf 417835)) (node (lf 123709958095056) (lf 9002839845076273135624) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440925) (lf 7231952429390097743908) (lf 3440925) (lf 3440925))) (node (node (lf 99517413499013) (lf 6641611576436974796824) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 137998775795732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 7305793435686459179020) (lf 16577781927) (lf 16577781927)) (node (lf 3457359) (lf 891813893100847160) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1677795335) (lf 900827138058944536) (lf 8707908146763358076998) (lf 1677795335)) (node (lf 11142112669538808283150) (lf 8265096193911231774748) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 123159329734856) (lf 1130533261190987832) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852564533) (lf 140747554947094) (lf 7852564533) (lf 7852564533))) (node (node (lf 1204243) (lf 963864889196724268) (lf 1204243) (lf 1204243)) (node (lf 34638441930791) (lf 9371864818334892130348) (lf 34638441930791) (lf 34638441930791)) (node (lf 614427) (lf 8707538817509052563464) (lf 614427) (lf 614427)) (node (lf 140204310388959) (lf 891820483057057824) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10268885128) (lf 1144026468625399884) (lf 10268885128) (lf 10268885128)) (node (lf 12684992669) (lf 7896161336625625464904) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 1153030365385375752) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 1062963872275464228) (lf 3244331) (lf 3244331))) (node (node (lf 88859811084653856798556166) (lf 8264961083723387158552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 138000521674774) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 738668406630514702) (lf 15906726059) (lf 15906726059)) (node (lf 3408225) (lf 1062958375522631750) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155655) (lf 3162467) (lf 127557308907624) (lf 155655)) (node (lf 819750800901554310) (lf 9371846792941266337816) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7047028805) (lf 1130533258909286422) (lf 7047028805) (lf 7047028805)) (node (lf 893035) (lf 114358739009550) (lf 893035) (lf 893035))) (node (node (lf 40134925950981) (lf 954870333587488792) (lf 9076870049835984470086) (lf 40134925950981)) (node (lf 97318524510375) (lf 810742494416699432) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839167571) (lf 1130512371275055172) (lf 5839167571) (lf 5839167571)) (node (lf 16443547861) (lf 1153011674626949142) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161436819) (lf 1144008874291871788) (lf 14161436819) (lf 14161436819)) (node (lf 65424633159703) (lf 9371909854331165917228) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 828737101985218568) (lf 2056413) (lf 2056413)) (node (lf 9445881521099197104318) (lf 1107993268392067104) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 237595) (lf 1008922877850550356) (lf 237595) (lf 237595)) (node (lf 1040447) (lf 7896161338824648720460) (lf 1040447) (lf 1040447)) (node (lf 1925283) (lf 140751448113160) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 8707908128071660404772) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3457393) (lf 936856486981173304) (lf 1335443)) (node (lf 10920940896786378440740) (lf 963856087935942684) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8560226109437932765320) (lf 138005084799008) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307833036972) (lf 8560181040999756775438) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 11476770955) (lf 878301993364799516) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 918834384642424872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206597) (lf 138004548681836) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880247) (lf 8560181045397803286550) (lf 16577880247) (lf 16577880247))) (node (node (lf 47832447000599) (lf 963869287243235380) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418967) (lf 9371864819434403758126) (lf 135801968418967) (lf 135801968418967)) (node (lf 761933) (lf 8707601867903835865096) (lf 761933) (lf 761933)) (node (lf 3482023) (lf 1071986461069115424) (lf 3482023) (lf 3482023))) (node (node (lf 14899724430) (lf 6641530511643681980440) (lf 14899724430) (lf 14899724430)) (node (lf 1597507) (lf 138000521560072) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 114358604693516) (lf 15638241477) (lf 15638241477)) (node (lf 3473723) (lf 1107982276497424422) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 1153052358839484472) (lf 13221568645)) (node (lf 59926403964965) (lf 7822203199355556839452) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124504285601153036) (lf 138000521805862) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 140203773452463) (lf 114360215437332) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112710479093899) (lf 1144003926019784732) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 1008923970718318632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122609976533143) (lf 1130537662861443182) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248985273) (lf 828753594659684384) (lf 17248985273) (lf 17248985273))) (node (node (lf 14429642899) (lf 1008906378532118582) (lf 14429642899) (lf 14429642899)) (node (lf 3825639449) (lf 7822338320538517733428) (lf 3825639449) (lf 3825639449)) (node (lf 15101321431) (lf 891809492369981448) (lf 15101321431) (lf 15101321431)) (node (lf 3195157) (lf 1153012775078117412) (lf 3195157) (lf 3195157))) (node (node (lf 417827) (lf 1008889885857480728) (lf 417827) (lf 417827)) (node (lf 117111747322053) (lf 1130512367516958732) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798663) (lf 7305658327697637818380) (lf 7986798663) (lf 7986798663)) (node (lf 3162439) (lf 1044949473900167206) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597689991) (lf 116559171977283) (lf 9076861041537218084932) (lf 9597689991)) (node (lf 103915460010125) (lf 9371765730346996776988) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 138004548419692) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13651122103080490516530) (lf 1044942872669356052) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 11745222795) (lf 123156241842216) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447589) (lf 7822239236948668891180) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510157849) (lf 114358336258056) (lf 6510157849) (lf 6510157849)) (node (lf 2089087) (lf 134152230699040) (lf 2089087) (lf 2089087))) (node (node (lf 2214797333) (lf 954875282128011340) (lf 2214797333) (lf 2214797333)) (node (lf 1548459) (lf 7896125297933001785398) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 8560172030501967134728) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 1153022670682914852) (lf 3195173) (lf 3195173))) (node (node (lf 1026915284114751620) (lf 9371729699350954491928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6912811079) (lf 138001057775636) (lf 6912811079) (lf 6912811079)) (node (lf 7047028777) (lf 1098992667683880972) (lf 7047028777) (lf 7047028777)) (node (lf 3211609) (lf 140749837828152) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 17181573296) (lf 1106053)) (node (lf 8486322024707295297670) (lf 8265096191712208519192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 140754333909014) (lf 114912455614661) (lf 114912455614661)) (node (lf 893029) (lf 1107963581577822222) (lf 893029) (lf 893029))) (node (node (lf 79791760605869319544422404) (lf 1143997876691820568) (lf 1108015264664830060) (lf 79791760605869319544422404)) (node (lf 131403519221927) (lf 954857684640038952) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916691) (lf 1130534361507938372) (lf 14295916691) (lf 14295916691)) (node (lf 1103514964915290292) (lf 882802294054748182) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 29139004465171) (lf 1008901980485607470) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104703966975552176150) (lf 7896017207143898185774) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728715) (lf 1044909887320227848) (lf 1728715) (lf 1728715)) (node (lf 3162371) (lf 1062958370958917664) (lf 3162371) (lf 3162371))) (node (node (lf 10478164982626875818004) (lf 1008923970718318627) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12819292335) (lf 9371909871923351961676) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 9076842994153359736840) (lf 7315726437) (lf 7315726437)) (node (lf 3506479) (lf 9076861023945032040484) (lf 3506479) (lf 3506479)))) (node (node (node (lf 872488965) (lf 3178869) (lf 936857586492817464) (lf 872488965)) (node (lf 3154485291) (lf 6641602571436743295004) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 1130494776941264932) (lf 1663051) (lf 1663051)) (node (lf 909419) (lf 82465519747092) (lf 909419) (lf 909419))) (node (node (lf 909820592747806859) (lf 918820090991370268) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11879694508) (lf 918844280247222312) (lf 11879694508) (lf 11879694508)) (node (lf 134154714497220) (lf 17181573147) (lf 134154714497220) (lf 134154714497220)) (node (lf 16577781975) (lf 8707908120375079010326) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546404981246148614) (lf 1008905279020490804) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 9371909855430677545006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305037) (lf 792724803009429512) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 140753461166112) (lf 3178761) (lf 3178761))) (node (node (lf 53328528777241) (lf 7822122132363240767512) (lf 53328528777241) (lf 53328528777241)) (node (lf 680003) (lf 138002669043720) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 747674506507845644) (lf 15906676901) (lf 15906676901)) (node (lf 3375425) (lf 8560118003799113007142) (lf 3375425) (lf 3375425)))) (node (node (node (lf 882795696314450053) (lf 3416479) (lf 8707755023276515573828) (lf 882795696314450053)) (node (lf 1351139264859291684) (lf 6715425576528734748700) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 114912724082829) (lf 138002669289510) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654017663150) (lf 108863462883348) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 112711552835717) (lf 95668450738216) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412517) (lf 6715398563727063498796) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951382) (lf 140754334679156) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753999134904) (lf 1044926379994693664) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 7896026202252887867526) (lf 1144021519950659638) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639157) (lf 7896161325630509187124) (lf 12416639157) (lf 12416639157)) (node (lf 1827031) (lf 1071953477465128968) (lf 1827031) (lf 1827031)) (node (lf 3162391) (lf 114361021792292) (lf 3162391) (lf 3162391))) (node (node (lf 1466531) (lf 6715389545532692463640) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 140754333827084) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 114361021595660) (lf 16577798375) (lf 16577798375)) (node (lf 3342663) (lf 1153049059096592422) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134610055) (lf 89620398538776) (lf 1153055658179723332) (lf 10134610055)) (node (lf 8707655931444491223180) (lf 8265042150715703230492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449665551) (lf 138005219508342) (lf 7449665551) (lf 7449665551)) (node (lf 16577880275) (lf 1108015258624950292) (lf 16577880275) (lf 16577880275))) (node (node (lf 2214715405) (lf 139651063988264) (lf 2214715405) (lf 2214715405)) (node (lf 9002857885867424759972) (lf 7822320301741961707564) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549291054145536024) (lf 140746615324680) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 1720444884026638398) (lf 891813885987192864) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 31338296188937) (lf 963882483530252364) (lf 31338296188937) (lf 31338296188937)) (node (lf 2056383) (lf 9371900852629469298742) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 1153029265873731592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 8707745998485074772004) (lf 3162407) (lf 3162407))) (node (node (lf 30239724216359) (lf 7822230218754297856024) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575462789314) (lf 138004279394324) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108541542600) (lf 1153049057351761932) (lf 128108541542600) (lf 128108541542600)) (node (lf 3359067) (lf 1062957276011003972) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3260777) (lf 140753059053672) (lf 1597573)) (node (lf 31338833174537) (lf 9371954879332323426328) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614601) (lf 16845766688) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315497005) (lf 882802293517877262) (lf 7315497005) (lf 7315497005))) (node (node (lf 109960357789828) (lf 89620666974236) (lf 8781713156148537688168) (lf 109960357789828)) (node (lf 96218744414351) (lf 1008901980485435432) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 138002669551686) (lf 1744981) (lf 1744981)) (node (lf 65427854778423) (lf 1107982275423682582) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 29139004465157) (lf 819754099167117364) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669491) (lf 7896026214343152943150) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 140746615422984) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 127557308317728) (lf 3227907) (lf 3227907))) (node (node (lf 14765490333) (lf 1144031966183538774) (lf 14765490333) (lf 14765490333)) (node (lf 17114325167) (lf 9371954912317672259668) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 9076861008551869251592) (lf 7852630117) (lf 7852630117)) (node (lf 3359031) (lf 1153056755543883812) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3342709) (lf 1153030368606601272) (lf 1409392645)) (node (lf 11745468587) (lf 7822194192156302082076) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 1130512369127571492) (lf 13758980235) (lf 13758980235)) (node (lf 1040495) (lf 107756703186964) (lf 1040495) (lf 1040495))) (node (node (lf 1946263557) (lf 954870333855924252) (lf 1946263557) (lf 1946263557)) (node (lf 3691421747) (lf 1144024264971190312) (lf 3691421747) (lf 3691421747)) (node (lf 7986667591) (lf 1130537662458789992) (lf 7986667591) (lf 7986667591)) (node (lf 9372058511608756486326) (lf 828752495148040224) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100615582834835) (lf 1144021519816441908) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 7822239241346715402292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 936839991085285384) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 792724804888477732) (lf 3326217) (lf 3326217))) (node (node (lf 270361) (lf 774702701744554008) (lf 270361) (lf 270361)) (node (lf 1728707) (lf 1130537656016338952) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 114358604791820) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506497) (lf 7305793449980110340134) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 1044949475913433156) (lf 2617319431)) (node (lf 97318390292621) (lf 7896017197248293535772) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 1130537658029604902) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317522370664) (lf 134152230699028) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 918828891447050372) (lf 109962102112296) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864341) (lf 9371729710346070769708) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167561) (lf 8707493781512778776584) (lf 5839167561) (lf 5839167561)) (node (lf 2056435) (lf 140748628738080) (lf 2056435) (lf 2056435))) (node (node (lf 1677910037) (lf 963880277192015907) (lf 1677910037) (lf 1677910037)) (node (lf 516147) (lf 9371909858729212428340) (lf 516147) (lf 516147)) (node (lf 141302345490641) (lf 7231952413996934955016) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424537) (lf 1098975077108449316) (lf 3424537) (lf 3424537))) (node (node (lf 88255274378863047984037892) (lf 7895981166252251250712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311429) (lf 1130512367651176462) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 140749300662284) (lf 16040911047) (lf 16040911047)) (node (lf 3539277) (lf 1153055656166457382) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13355901063) (lf 810737553325326360) (lf 1098992671576195142) (lf 13355901063)) (node (lf 1433647) (lf 8265060165114212745244) (lf 1433647) (lf 1433647)) (node (lf 1504262754990112782) (lf 1130512370469748792) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 2007157) (lf 891795194289324054) (lf 2007157) (lf 2007157))) (node (node (lf 149535728975884) (lf 918828892922937388) (lf 149535728975884) (lf 149535728975884)) (node (lf 1098981675520925860) (lf 7822338316140471222316) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 761883) (lf 792716006916276232) (lf 761883) (lf 761883)) (node (lf 141304358953151) (lf 1098979471933243424) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 84626873552489231146975240) (lf 1008918479804039244) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1126004373065187498) (lf 7822338331533634011208) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1876163) (lf 8781541966586139164680) (lf 1876163) (lf 1876163)) (node (lf 3326247) (lf 8707755005684329529380) (lf 3326247) (lf 3326247))) (node (node (lf 56628540203047) (lf 7379517368183718068248) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575395639430) (lf 138005219033108) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13355938164705535279146) (lf 1153056753933271052) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3539291) (lf 140750643134532) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597575) (lf 3457387) (lf 140753461706862) (lf 1597575)) (node (lf 57728185999397) (lf 819740897712603164) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 16846028832) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307497500845) (lf 1153022669206519822) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1138699) (lf 810737553593761820) (lf 9076897092324469669996) (lf 1138699)) (node (lf 8781505959783715651750) (lf 954862082686615592) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7852433429) (lf 1130537660177088582) (lf 7852433429) (lf 7852433429)) (node (lf 13798700558169410289718) (lf 7305793441184017317910) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 83418980840614172431630340) (lf 918841538447507508) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 8265042160611307880494) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321693) (lf 7231862342004387381256) (lf 6510321693) (lf 6510321693)) (node (lf 3318163) (lf 135253889826848) (lf 3318163) (lf 3318163))) (node (node (lf 14966513807) (lf 1144037463741677664) (lf 14966513807) (lf 14966513807)) (node (lf 175926021652512) (lf 1130485978969063432) (lf 175926021652512) (lf 175926021652512)) (node (lf 7852564517) (lf 1153055654153191432) (lf 7852564517) (lf 7852564517)) (node (lf 3211577) (lf 114361021808678) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630683653) (lf 3277175) (lf 140751448506424) (lf 4630683653)) (node (lf 15772016811) (lf 6641611578635998052380) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 1130534359360454692) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438324271) (lf 135247849324564) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5167751181) (lf 1008892084880695324) (lf 5167751181) (lf 5167751181)) (node (lf 12148170899) (lf 1144026463994478632) (lf 12148170899) (lf 12148170899)) (node (lf 135804116164807) (lf 1130537662727225452) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249001705) (lf 1062939679260966944) (lf 17249001705) (lf 17249001705))) (node (node (lf 14429659287) (lf 954870335600754742) (lf 14429659287) (lf 14429659287)) (node (lf 31339772813337) (lf 7822320306140008218676) (lf 31339772813337) (lf 31339772813337)) (node (lf 8523620447) (lf 9076545756577952743432) (lf 8523620447) (lf 8523620447)) (node (lf 3490065) (lf 936839992964333604) (lf 3490065) (lf 3490065))) (node (node (lf 1335331) (lf 900803493189976088) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 137998104789004) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274567) (lf 140746883858444) (lf 7047274567) (lf 7047274567)) (node (lf 3195205) (lf 936857585284857894) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764852231) (lf 3473791) (lf 140751448604740) (lf 4764852231)) (node (lf 130304007577765) (lf 7527091322972686172188) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 138001864065092) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990771) (lf 891813885987192852) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 116553870016547) (lf 1171471) (lf 1171471)) (node (lf 11363716797751741530132) (lf 7896017206044386557996) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 5839069209) (lf 74768938336264) (lf 5839069209) (lf 5839069209)) (node (lf 25502318700) (lf 13960085536) (lf 25502318700) (lf 25502318700))) (node (node (lf 1677910025) (lf 1008916274136809539) (lf 1677910025) (lf 1677910025)) (node (lf 352283) (lf 7896107283534492270646) (lf 352283) (lf 352283)) (node (lf 140752589668572) (lf 9076626821371245559816) (lf 140752589668572) (lf 140752589668572)) (node (lf 3473693) (lf 7305739405685070168100) (lf 3473693) (lf 3473693))) (node (node (lf 125906229502117) (lf 6715398552731947221016) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 16844587028) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 8560172032700990390284) (lf 15503777959) (lf 15503777959)) (node (lf 3490127) (lf 114361558761528) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2751537159) (lf 918823944382414872) (lf 9076843028238220197958) (lf 2751537159)) (node (lf 11142328850567594852390) (lf 9371900838335818137628) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14027423944) (lf 1130534360702631992) (lf 14027423944) (lf 14027423944)) (node (lf 7852433461) (lf 6125057705276382412822) (lf 7852433461) (lf 7852433461))) (node (node (lf 1543675923) (lf 1008900880973791267) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 7896161321232462676012) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765570287955020955674) (lf 1153003977105915912) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 140204310388927) (lf 114362363183136) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12349284502) (lf 963886879429279828) (lf 12349284502) (lf 12349284502)) (node (lf 103915929829532) (lf 8265096218100487585864) (lf 103915929829532) (lf 103915929829532)) (node (lf 1892547) (lf 1044949471886901256) (lf 1892547) (lf 1892547)) (node (lf 3309867) (lf 1071971071530221604) (lf 3309867) (lf 3309867))) (node (node (lf 88859811120682653817520134) (lf 9371765728147973521432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 1130504671606538262) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 747675606019473422) (lf 16040943819) (lf 16040943819)) (node (lf 3473761) (lf 1071965574777389126) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p34922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e005800122ed0ca61d984c90bb60fda0cfc397232501fe2d383d880fb16a42f7400980aa015c02c805300fa01fc07980091c0a39dc76e8ecb00a20a340e58c1d1bf617742ec8f11040e0ca40cf47098b2a075a0cfc19f027a1c244dc8643139137ee02884538396082a004c0f300aa015c0298051076600246fd8e731cea0a342ef83f722a2153c1c881a48103072c89e4009876603cc02b805300a2114c0048edf1d9a37fc2ef916b22a1002622980f300fe01f4040805700a601447018dff233e3b4c2eb800922de103c7644dff9c1237fc14a8ed29c130a3c1468e0c9c0738047628ee5053645e2229c0f300ae014c02884531dbe381c7668df9851a1d2e0e585df0415114e079807f00fa020402b805300a21d2c2298e031bf245e2701d17d1d9d37e60e585df051a382420a8e03232d114e3a583b308a603cc03f807d0102015c0288df9233e0024764840f07e2053409f89f6a33f01448bcd1510bbe0ecc8b5c14d07ed37e63a580f300fe01f4040805700a637e48b5513d863e08326fcc28d0bbe01446fc916e9c07467c1064df9881e380c8bc8df88e970ecc079807d0102015c0288ec50bbe0fdc8b784b5081e3b6c89e8e328e3f1c7c3a551b1894a129c28a51af8ba608328d6c1cb0ba6082a8d5c49707bd46a634f85690bd1469e2998466a32f0ecc20a85d107e91e7e8c2879e8e371c6c3f484ec800f001c00091970695469612182aea33f050c4df51938daa1c223d0c8210f41114e079805500ae014c02882f92326114c6fd8e731cea0a348a8519385f203cc02b805900a601447028edd1d9645fe146916d8396081a229c0f300fe01f4040805700a601441d9919f1d9a37fc7628c1322da03ac0cf8011015a0024764840f22de0fc42b884c107ba114c28a400980a245f476783b300123b4c2eb83f7099245fc2de8ed4a2db467c02b80f300a23b340298dff22fa3b3c762807f00fa020414a8ed322d700248b5840f23261954768400980a245f476785bb076645fc1fb85710af6176c76a916d087a10fc0048ed11d66468e12f8624a2ff01448be8ecf0b2612d4264917f1da94686207916ea33f0be402881cb228945fe8b6843d22fe17a28cec5530901466e1d881c9009a00aa8ccc48b0a29465e08f87470f3d4656208914ca327115423f5191a31a17a289bc007000244da3a3c8490e8d463e38f8834a31b461440a518b8b6a01341ee51898ff21f0a89ec49d000e000489e5137823e44dc27651878fce46164248766a30712d42765181867626ea8bfc8170e3612043f4855309dd45f620a914d8ba245ba3b6c49d140100262dd8593001200048a685e9017e206c0eb87238e461db23a6c7230e9945e624e9178a2f70a2c1438376a2f3002c00085930b7617a489883c2a27b13b489e87e7109202f43a3811aa2ef13b489c83c2a2eb20843f451738a2a0da40cd517187660fc28b7c3b307e5459e2eb85df053d435e1d9916685cb0b942d9866d0d1d1f7686b87dca2db16f4899516b9c063b6c1468ec8a2d31b5410785d90bba1c228b3c5df07e545962ee820ca2c7072c1074fff8caa3ffa8b0c47b0ab9457e29890b6a2bb0df48adc535032d456629984aaa2af0ecc1fb5155a28215528a9c3b30bbe0fda8a8c1cb0bbe083a8a7c48b096145362dd91328fb3216c3ec514b8f821d264108748a29314bc2315137a26e1d1a8a3c8490f7d45162ef820ca2871d6c3fe47278e4e1f723c2c84f0f09450686687fca27f1f0c3fc876aa27b002c00083bf227713b489cc7bf226f21243f350b98a6e42e289ac795108a1d7285fc56f217e1ef2381c6d50e0544ce00580010b260f042f491318f7e212440a512f8bf2188a42cc8590cb144b63ca884510a144ae2ea8648a25308dc14f51278afa160c32451258ae215cc32451238ec22152890c0b10c0a443288ac637222a447e32d885990b2216c411511d8112341288dc3d509654466879861510a61964413c727104d445e865884aa22b1514889c6370dd144461b882a6a21f07340e78376a21344241cf510d846e09c2885c0df034d442685d86eea17b18dc85e51078ede211c3de50e587064392882c72d073d440e3d8875b909e1d6a3bdc72d07391cfe3db80f70e531ca439f47118e221dec11a510181d2069a87fc105034943f63d88793909e1e4a87dc3b5076e145287cc0cf03ba09ca867d0cf0cb943de33b84aca1eb01dc1f950f38a5643c630a86e2a1df0af4862c23706f20dda426c1870a56063a396d0cd0f611c9630a86591046209439687250fb2213437184f3218943b61bd8196a1d70de4874c2b104e1439e0db81b11355439615b830ca1c714ac37050e1827a069286fc5b107bd43763b28651908e1dba327c64f0af6194286dc8630f730e74395c72b0f711e463958790900f1c44403856ea1b3435437750d79052217a86ac85f0f1b20a43c6478990b61e22869c48b0959434632c86e3219f2094866c84f1099432e42d8858a19302c413850c790b2217c396872710961f7437190c589ea11da861c37904d943062b78813217f211c40350bd870e151437783a12177216442d87aea173034485bc37d033142d61c290b3830e0e8405d87b703221d863948760a163061c05d8191215f03dc3ad884f0e7542b629e8554a157061c28f81b5031d42a631d865aa14f0d0c1d1c3830745) (ReplayFast.packedGroup 6 0x460c95b8f3f042e023c39a87f90eea1a840ff8f83217e1aec1fa8f81082216747b5525f85fe07fa8efd26125263d847b98ebb01e2497c7098f4f256e3cfc10b91dea52b0ec402592aea3bf0c942b391df25323cfa900d27d24e21a828efc059011e1cbc42392011c264ad405292be864b4a4c1928f61042e4ac479f43259e9e460c1929294a307015c02992b91e7d0c969618f73257a4a0404787350ff21dd48c18f830d423cfc95d83251b851a860e191de864b4b0c7b99281257a023c8c18f830e5e211c3a785d11e9e30e40e5820d235a0be41c786a11d060c9493982b2a3071cdc3d687ed0e6221243df86bb23063e02961d2c31e9d4b1670980ed1b854b0e94c8f3f257e499c2e5817500b2029495a9297a4be023a85fc30105fe4a5c7c145f38f7e127442487e709e10c762f990be862f0c5c18e9272a58303fc09752bf9b8603cc75d52bd8ba20ecc01a928ca57703b47a792b99c264ade14691aca56b070c39a87f90eea07f4959c27701d549c693887cca5633d3c8d6828d24cd4abe22f83dca55b12fc28a4259851209640558240a557050c0c152a98d46162a953c05924f94a9620885eea54712d41fb52918f5a210a404c849101215ba8c7c1cb041920e68c787c2905f20bc4238838a3931acc1fb51838ba2460c2088f6b075200d48e4518387660fd49489182a5433e043628f84a53f070c02b91df8b92477a312c5f90c494a76190820ca53717e43265299a3fa46b294bc4c91d054a567b092938d963e12948c49f1c8d4a3e11f8376a51b3dac20883f2a39f473c3df46a1897604c234ec6a10ada1a72945c03524b54a260e185c9060e07fa8fed1fd051a4a1e7bf846f1c254a160e185cb03fd4a0e2e98080a50305bc75d527f86a2271293cd2791f0549f61d585c7096e0faa93cc6bf1f0947f614791aca3a33aec8e891fd1a4601b42008f72a3fb03c42028e1300e63dca8e8c05123a2348c036806900d6019c7b98e831e7e47f470983ab1e9e49f410c8f6109720fac3e687f90eea49e293ed201108e204c2f451d19d763df40788e131e9e01bc32a8f7f1f0a0a548e89196a4f70e642a881a4a4f3070c1588f8504ee080418386c11f0548060e19200a4ef20642f452758f3a48fa939c26104ae0dda938c7f90ee949be13280d7087a117c7b58035078149b600780190b1e3df42c982651ed6117c06b526b8b1e17a2934c06f24cf384c0788eba8ca7175435b85830ca549968e08812a4c711bc7bf526182e23aea92fc0311c8d49760e185c10add496e1d4859d2393126c1e144d38766104c8e444d189a21424269525980f2435a92bc48b099d19a633485b10b15493624e83c2a497492c926812ea1bf0ec486f525580aa04bc001808e82b3056475d5253860e48fa928c033005e370a927c3ab07d604b4926d2330f95280e0af84b91405492e2e384bd07d5492690e8059248f2064922c08f24871fe439a43358bb601b41fa433386660dac19a5241808647e28d9c1c1236548fe0e19238a47b09dc327523b8386085c0fe91d3011d48e62e0806103fd48de1d983ee82ab070c07f815505fe07fc09792358ee648ce410875085ef01cc1f942f385ee0d9417952318a5a48be2a3855ca28b01e48a2522d827e153c267522b8a6a12b234cc56f0d322024424883aa453010c049801901ad489e0ba816b1c6948967998ec305b23902689ccdf1a260b646805223839201240f1462b8a5a1572313c62b0ae6189a910c527017e44f430d8251243f214c3c3c8290f0d48762df85e8a4373e1435c8f80a4331ae47c25217845e0a0a90ac5b503d5484e1258adca42318dc39252058a3a4812907c0a501a548361b1920b8a96069a904c52f23cd481e29891e6a40b18548685203871e0cb2900c76f01ca07f286cd0d9050547fe3d6881aa3fb16fc2e08fbe83af070401c824b03ad47ee05280eaa3f3029406b51f78c6e407a8fad10f06ee19c416351f38a1a0dda8f8d0092016195480350ffa1fe14528f7c5dd041d47b631d8e72a3d703ac11c80a504e515961d8852d0a5e0f822b1c5650a02158a3d5c3610f761eaa8f4c54f09951e6e422879a9c1306f470451e78a9615728f2c0a501a9478e24686749063212441851e1839a08e401551df860207fa8eec2770c99476e00e858aa3b30eac03283eaa3af1da4419c821106547560e585d90b15474e328872ea3a31be432747678ece473e4248730a39b194440951cb8f8e211c397485199020b4c5fa47e390a221143f151c9808e0f7a337c58b0dae19bc28a51c7838244fc0ed51c5870a0e7236ec51d0db9470e1d483c0a383211c3e351bf9d6a3b8410a8ec4a37b0c0455251bb8382075a8dcc069012946de0798dce8cd71b5c33551b582ce1274507466b8cd614528d9c2d30b2a00f40ec519f8b26101c2f4479d86961dbc423879ca32f06941cc83950c9d45e609f854f035103762a883990e0d036606c801101b943861c890e0a2ef14cc1e38462a2d70e141d0513d8c361b8a849c51d0a763b4e0de8ecb8aaa0e84225c80110061eda222c44509ea112a739c5270c264342704c1b7036226ca702c187093e063a701c637212502760e480450b660bac0f4409b813a003c04d471580d2026a389c00d0e2a1c4a6ffc5ff087537ee054844f01ad0ca603b832893731b5435187050a1219d23abc8450ead)) (q (ReplayFast.packedGroup 6 0xc946918f73080a001410d8f3f0396088c7b08f4f0bc610ac5018351040e0a2c14681a08993072c106820b062645ea107c1cb23fd00166918325081a348c2648f3f00ae391c6918005041e12d496a87370f5a1fb494c92d2899313241078005096a495469147358752164c92644c9800a12d469183251ee60eac2df805907d61f1c423872f25aa391a107c0051e9e348c7b091ef0992014402b805500a63cfc7418e130396177c146814d041d13267b091ef1a460c9400284b51c8e4b5439b87350f5a1fe43ba874f09923e0c35091a91e7e0be4950474f800a12d46918f6102ea391c96a872f108e1d3c74180ff025947be6918175064a001425a85e31ee610ac1d585bf00b20fac92387cd0f8e3dac3fc884710321cbc2f4926b011e16347be929524a146ae25b8ab2800b47bc7c180052356348c72392d11ee64af479f80571a4647bc7c18e47064a16f48d592d50e6e1eb496c52d180b249f48e592d4a3df391c8d580051a460c948f78f730bb601dc35e80811f023cfc2c885c124ff015c2f48f7b25a947be0b58031064a49242c892da800b348c1928e8300aa49fc79f80051f0612ec18392d6800b3a0c691815f2356015493f8f3f25c6023c928802d000a0c942e091ef102a21243df91d1064a3a0c96885db24fe3cfc2e08d2300aa057c9238f6b07620fda972d10307354b4619285e325a14b8e19285c10e6e1cd43d687f910361dd42f492530b223e0c96dc6bd1f0149fe691815f23560c942f1927f25a33dcc21584b915654a5e1d592d0a357348c1928f6102ea46ac79f85c100ae4b6c94b8f82a5b7348c02b83250b8205d47a786a10eee1dbc3d6884710361cbc935808f25b63df294bd1ef10321fe439a9296a48f00d4923919e800f30e424b800705ae46c47c052e18cd614540828494a5b7494413282b2a59f0a348fd51aba35649be03c9152a3df0c9496785e8a357348c7b08175064a178c7b9842b00b24b6c74191ab1f0647bc79f926f252d46ae02c83250b7e05d493e84b70f9a1f1c4ae87f9108e206439787e50bd2467c04784ed0b1a3dac01691aaa3df3dcc8f78f4ea5b7348c7b9817509724b6a8d4c5bd23514b7e0e1827b03f90f0e1d483c2a5bb070c0ff525f8386170492f42598bfa096296dc3250b7e0eac691805907d61f1c423872f011e000c9275287863e01d4936d26d040d49be0e183250b7e1cdc39a87ad0ff2206c3ba81fd04ee49ac7be863b1efe175494d51efa4da01d40e5832b23dd49b6146828f250d47467a78d23064a0064936926f23a14b5e2e081c303fe1ddc3d691a99036210c8d45255864a10340e59145257a0be496b8e830f5a057c39b875324a94b6640d85e90b224b4a96bc84310360c9417c83211f0616f48d452bd83964af293fc1cb228a0c847c184bb24fd4b56018816b011d4b4e7c086c71f094b4625c83eaa59f164490d52cd80ae4b340e58f3ea59b015c02a8f3f1d064af618f9144a53b01cc8ab52638b2248728ffc5dd253917ee2fd8514a1eb17e43104f7ba3fe1cda1f7d1cf011d0c96931832507f23dec2e883b321ea0fbc7bd86c91f021b0c7c18661257a172403084bb060e1a7c42187ad0ea6391c956c0ff02ae04ba262c4c525594b2e1fc916ea1eb43d474152c9876601dc26483f4a57b3dec93185d107660c941fc92bd1e7d4b1e0308154a58714cc25652bf8ba212fe1d984be87df498c7bd85d1064a0fe41d983ef097f01b41f943efa57e3cfc7b092631a46015c10b92c300ee3a0c1f78f830b9212ec0aa8e4687df4b0c00e800f1a463dec93185d107660c941fc8c3908123dac2d383df07ba14cc1f784bf098a1a9428a84350b150fbe93183b31ef60c941fc83eea523085c02b85c925214b0e931832507f245347bd52bf9ef6498c2e883b3064a0fe495ec07907e54ae62e685eea4c73dcc95c92bd1a46019c7098f7b24c63dcc19283f91ef60fec7b585a70bdd4af67b9840306494aee0b482d70f394ae67b9832507f2100c1fd8d231ed64a4e0238096a4c7173493151af8b3a1284340479d842e0c043ce86a08f47216c3d18360864b0c948d7806d1a4601cc93343ef8ba20fba8d7cf7b064a4a4c8d7529982d6127c2765269872a06828d7cf73075601447b091af00d201ac7418f3f05fe172c0b09298a35f3d847b980511a464ae479f91af24d23a0a8d7c4b9235d4ae669192b580e2499a930c5830c9946be1d591aea49712f4181924aa35f085c2e5926105fe4a12192c3251a463dec8d792b18766174420c83f2a543072c8a252918d42198493cc69f25221dda8fec6b3066546be7bd929323f912ce0e591ae895f12bc28184b28ad3127401f84ed0fce1fac42487f90f7e21041e185690d3d47f68fe8f72a403019490051fd9ec247f479f92790b96019425b8301254249f28fec1cb0ba6082c8fe8f4ea5431f343fc88410d3e198495052af8ea61eb43f6529989720fac3e588210ea204c2946c6b309a14a0672381671d751bfe0ad8eba823700ec07f849d031a046a37ec6ff0dfa069a938c3b107bd498693883eaa3bf14d40ca51838ae619322b5c03f093a03fc1e1812f0f7a159e423874e864b3dec19291df076617442b392811ec21b247c0859d2519159e8ef85d1064a16342b386c91f0216749528f6a8acf3d8475d91df257a17441d983250ad6159c0788e131e9e) (ReplayFast.packedGroup 6 0x1c1224ac6d50e0d08260e5820888770ed421d41eb839207aa0f4c1c903d107960e481e483cf07240f343db87620f6a1f0c3b107c1117e36c860287eb0ecc1fa42c7839e0b1a1fbc3b70929078e0e481e287bb0ec41ee43d987620f621f9c07522c90fc62ed92c887bf01d4941432580e24ada06ec6d501b909d603c915084b30ec48c541558762100494281ff0eee16343d683df0fda04c624b84f0800f115c1ee400584b2001c002813100d2055419285e30126011c211425982aa001438a8130840f122c2654155800e3dcc0aa80651e7e04c4002805f1c2601a43a881cb027a081a09cc1350055001e9408259000a04c403490d704b2001c22f8f60800f04c412c800500d20c9479f85c104320fdc37e8f3f04b20ecc002813100d20fc485f8325043209d409880051c8e09641d9806907e204e41f985710b02131c02384d307ba00ac21b80068dfb3cfc12c83b3000a04c403483f1217e0c9410c83f30ae212d41948f830d424b5c3bb84070f5a3dac3f6884309a61a7424b86e709d63e142b4c5530e19117e002813102f201a41928099008e010c7238f6b1b86127475d8407031a28048ef89aa87ef02540238f6b1c8e0c6e203913084eb3dac2038274862b05e438a4259800a096479f85df064a104c7b583f9076604c40348e47093a48643df88490fce486a12cc13106523e0c19285c103861bf400284131ed60ea41fc83b300d230e47239219226215a43e18219096a1fe47b08f4f07ee1dd42c085d71efe19547be86ff04020174709845f04b20c6c18a924706ed1bfe13b86fe83ff17040e191d103fd1bfe1588f4e8dfb0be437e92a11e7d1bf6723813106523e0c1fc800508263dac192859307520ecc034849d24321f0c3df87f91092203c3f384ed096a1a4c1fb925d0bae18bc7bf445f84ea0c94002813100d2127490c87bf10921f9c04984ed00261bf213ac3250b8204c400281791c8e3d8410c9130826300140988e8304ea016c37f8e12841701ac0e5828d041509d622f8005026201ac0aa874f0bbe4b2a137c26f06ce09d222fce8308be016c7098131000a1bfe0e5806b00c63dcc2ef87510415117e74186ff08bd1d461468f4e88bf04c400281cb02aa451417c806b0bbe083c7c18e8309760c94723881b1ed60cd6209916e82633a0c37f845f1d063cfc03083250b82070c19a8f83097604c43a8875310421eb43b9884304021f1c34e445f9d063cfc1838f83066b117c19a5239a4b644e4278523580da455a3d4c4ff06c21ea43fa51c980c2070c956923524711cd6203873490370ea42c984070ad50cd67418f3f00c205541928f610e9e086417f83f9247e1dcc410875102c204c41d9833500091d3e7418155076600141928f6102c21d3c79f81c30b82086417f92390eee1eb43f6881b233e17a47b5858d0826134c24b84ed066b12d425d83351f051d3e7a781cb02aa177c002806d04160a3c7bf914505f23a0c7b0816123923e0c25d874ea393072c0aa85df000a01b48e49144a48f0c9432a8f7d04c60aca8e4c3b32391486e95184eca43300fc39a51ff80da43be2eb916e82ab4a040aa4f81856243141594d23871e43ba3d4c8030f5121060a88092841f01ac10747e98f5a1dda3e3c2770dce190c3278f7e8edf086492f46fd896a053a32fc395034d194e29b819487830c4c1bb4287807602fc1e041559ee6055472382871f06117e3608f84850f0c9420084b724fa1f1c42387e509da127c969420d8a9a067a0aacf7302aa3cfc75d83251ec208642008e47050e3e04931849f102e20843f4820c850f0c942008219240248647c1420d837a13c20aacf73064a3d842008e470b7e0eac00281cb00d6055474180ff0972348c1f58f830f9617741064155800a01ac0e58f7302aa0c942008e470b7e30e48b28f4f1f0612dc93e87cd0f8e1fe442388410fca13b424b849f093a3e047b585b10762011c1f0865305f204dc34f802b0cbe0ac421b83b1039608141478287051a162c057845f0c05194e0028f4f00d6072c9368f7282ab3d8472383250b7e47fc79f82190ca63a0c25c81548ca70c942008f6123fe3cfc10c92011f06194c423881324c6486a329c00500d2070c19285bf07561dbc3e381ff03fa0fac17c8277096a053c010865301d6384a329c0df08de3dfc37e8652a3ff0c942008e470b7e0eac00281cb00d647fc7c185dd248e3a0c25c83eb0f9608364108751255a0be410652479c8e47fc7c1800500d64592898c03f233e44c439a51ff864a100425b927d0f8e211c3f284ed093a3dac002804700d6024a8f7c2190d4247468e685e8a3530044075516583960cac8b24d238756492a0acc7130f9100161928d23000a088c7b0815900b24b347b94159864a348c002821b1e7e072c1118f611e9e056495e80790bbe4514741820f04160be47c1828f1efe12ec0af874f82621d3c3a94a03a55e04ba3a7c7ad0c6e210c34e4159864a3dcc691800504363cfc0e582231ec23d3c0ac92871d0505666918159064a3dcc2df83ab1a4610143a784b507d61f2442487bf1406348c19280051ee616fc1d584050e9e12d41f587cb10421d4410d8f3f1e9e499c25a81cb051a081c17c813094070c94691800504363cfc007807123a24b123a7c3251a463dcc002821b1e7e072c1118f611e9e4a1c1928d23000a086c79f92b51d06))) (q (q (ReplayFast.packedGroup 6 0xefc03480b5252e38aa1dfd24721323ac41df8e6f02ae03fc94185cb0972206a923d2831cde17049238219042a410c7c7809d008a427c24f92af21064acc75892b782ae4ad693184b90e371c6c3e5415981fe028401b8158a56701a40bc8092a55f01b494ac097082e423a0acc3ab02b2498a923c5c1250602d47158e6f248e3e3c022831b20ce16d40f3825d2529491e2e0805d007a16549578709048617a44098651248e07f2957c5c123214a8e37e859523214a0e1fc928321321004203908320ce4a4e0369292a5070fe405a8e2b2506419c1fd908300da4a5e04b8043252b37c40778f28a5070fe405a8e2b0b4e4a9c95c806d213645a62379082a29746140ec474580da106404b43bfa106046e03692b0816b019c95180670e8a0fe49419043252a3f4405a809302f23ca47378eb1077e1f248a587c10e92046c6f891692132106484185cb24c5452e73787bb229642621dfd2832086019c05a809302f23ac47378f290e8a0fe48a38747077e046c6f840b5a52a3f443a280b5008a3e3c10a929921314a5694190430e8a0fe4033832504160a3484c85df22da164c84182f9063e3ac403183a91cde12e42b55283816a019c66092831f1e01148a5909904323f44105828d0ae245b40f381e9057a096c12a929187220dda8a5d2990e8b02d40338097005a01140218f8f1cde37c42d087452296410c941c21f042242641928fd0a2970c547588f29093a046c8a583c28e8b019c203909907f6423c8be90828e3f10f423f470f8e921da205ac0671cde4a5c84c83251fa24a9c833803f093a4a0c008804500863e3c6f885a12522026c0a880b520860b4c0ec87690e924a5409040b58b42127401f83a903860c547588f2901fe018408d87450e3e1d24387876b0f8246ec05a83c4a523019c1fc841907864a4484152a7808e107c04b5297a52e39bc033831b2547419c0238097083a423a941c0672506426404b92998842423a1dfc03f093a0efc1e1843d0b42490412e8f8ea52f16e42e0820b1fa14a0e84792832106019c20b8096a50716fc9415295831a3ca2948d2670f7945a68b4908ea50f0dec942c537032d45a6052804322d24a147c7825d2446035c069837b08b6065a942c067042a4a128b4c0670086025c052806707f2105c20e908320ce45a49339285a59e3f428b4c59322d14a0e18d8e6ea5030a54075526d8eca07623ccc5c1043607f2166c7310e5e461432881d9237607f496e82cd045e0e243a88799061911ae02b821b25a91196232850508d5499e2e580650ca24acc0fe5163853617648b1482d853620b2931c063252d497e3a987fca4bb0b142cd5255847e162a928c4bb0d3d493e345868907c149362bd8620814f18040538240a497173494d5249893a055c276524784ee0ab28d2c277234948fe1c98376a47745d43e55101a4fa12dc880521ba24e1ada3b7c0610edd17ce2f987baa433175c8ab52158a5a12aa8f7c39923c715440d351b38b2617a28c5c52f08c145a6409921ca2cb164c0ff5151a28e20548cf51458b3a0f0a898c363066d446e02385a707b944063e5917509dd439615f8108a1af01ac04b50bf8586042285ac6c9095920fe41f8f489f0b14cc7c1c4ab1eff143c2314f7d8a1615727b9c06b10793dae1a883329ec30f741ed85b109593d3e2a581a29e7f01b48b8482180da208275dc5d30bdd3a0e2a881a89c8f10dc0574e13986e1452006d233001937fe38e87748dff168c2f740a98152114437f4dc38b9a17bc3859124987301a404b485b8722482a427c70b0ac521262988194908f1524385852f0ac1211628484ac907f3d4410c8f36907b0a3c416c5d908a520a62ef83f4904317441fa415580ca05522b5c1570ad5207e28f8e04903b43ec970481b80c6493a408c0572475203e2029248850f0ea4143480d8b8247ba3cec0570f39046e0b3811a9017072c8b44803836242d2003c3b1000d200603880968ff3010c04947f780ce024a3fac40124c51fce18092908fe3015c95d4669876219a2384c1c10e111fbe299911a831f061c0c741d5838207520edc1c103b507660e081d88323061c0c843bd87520ef21dfc3a9077d0f161d483c48fdb0cec8724201838608020fcc1c303f10fae1d583ea83fb070c0fe41fb838607ea3f5c39522011eee20392188ec71eec3b147418f761d023bbc8030eed1f7e40188008fab200c3ef47ad90061f5238cc7ad0e311c863d687208e6f1eb439b471d8ff21c723e9c7f90fd51f363fc87cc8bef20a42fb47d190521f4a3bcc8290ef11cf6414873c8f2b21143ca47bf909e1efa3a9c84f0ea51d4642787508203213c08047c7909e1f423bec85b0ef91e5e42d87968f87208441f4743907a1d0a387c8470e1d199e41686668bef207c2fb47bf903a17da2b7c8110add1e9e407856e8f4b20342b74781901615ba27fc7f709fd1dfe3f984fe8efb1fbc27f47778fea13fa3a9c7f109fd0d863d383608ea31e941b042358efe08d23a1c77d04691c663c0823482031d0c080400d8e32003238bc71700191c3e387800c8e3b1c7400647218e4200323a7c5d7246d1c1e03292848e0b100c95342f787660bda380c1c92429166e36b91e283af166c0eb46ff876a37fa37ec21f236501fe1d8807e810301d404046758ba601f2301c6d70ce909060e6824089a71b5438044c78daa) (ReplayFast.packedGroup 6 0x1f0495d513b82da127401f913b078549de2d49261808a079a410c419104148f682182d50f3d41962d285a720c9458e0209043227e496a8a9c5cb03f9406e03891629be30024047400d801a37c48a982952035477615b8389045e473e3a8878b0505467e2a484c6a2d30a5415651538562406a8a2c07321dd0fbe01a817507de496a39ac03125aa473c39a50a189424512416c0711059426e9218819213317042f4508fa47a07f2841c5c1233d419e8ee81fc9fa315f49304f8f8b4e4a92133c5b504cd19b633682c69e5316d402692829d63114c691918e9cdf16d402683e09c5718041204df1a2d238aa6cbc035011d00b62dd85e8801b00346cb802d1be1159e17581e884cf013493840fd889a1452016c02d213200346cb840d203600346cb80fd00a638ac02b8fd100a24b3a07ed301005a426407e8f8f0b2a419c84d85bb04ce00346cb808f025b490c93b40fd84ce00346cb8e6f01fa38ac02992d5211e406a07ece6f009207248338f2921060ecc016909904ce00346cb80a500e600ac07e90a122a6023c39786510ace4ba425a8147025a3ac28a9c00d1b2e015402b8eb11fa2051c8a952e980e600346cb80eb22ae09dc2ef92e8a2d300348b48d96a11f0124921881925f9419e7949083001a365c01a906700663e3c2da908f25ff103c00352e98f323f42794d09b1e524ba297ed09b005a42642dd826704ba079c2c685e89e5300346cb92fd1e524bfc052800d1b2e016484d802d213216ec133817124c6023c758872f00de03ac9338fd1051a406a97fc00d1b2e016413387cf0e6e4bfc0b8808ea5ff00346cb92fd806239ba016c02d20354bee2d3841b000d4be60269294800f012c003504385aa410a979c07722994bae2d091c2a13f174497950438b3e0762016c00d1b2e00b46f8d2fb1be11c3e20d85ee88b710d422f428b857a0cc2016c00d1b2e0a2c016803325d63e3a145d3010e1e099c84d800d1b2e427c7e885c508b61cbc04783f90516420c2e882f70bde38ac2d4827b1f1e4bfc0fe445ba136171422d90430e1e099c32892e303fa3ac413b827b055a38ac12e826100de47aa84fc45b2086423c980870f04ce426c0068d970ba60c9471592f9011e1ccc3d0846f2106105495086750bde0be47c785a506960b5484f52f98ba60fe414586750bde420c7c7858d0b4a4a8484f82f905aa07643cfc79f06951c3e0068d9700ae014c7e883251c55116e133870f08b600b4025804920ce3e3c737849d252e37e612182b299831b24257470f801a365c97c84091981116e0068d970562116c14892fc88b70acc1309305211e116c0068d971cde00c4980826705620acc121825d04ae1c3c7c78eb107be3f4415380571bf24794047853107f21212982c00d1b2e39bc018908f2602099c15882b30486097412b8f8f0e1e3ac41ef8fd1054e065c02b8df923ca023c22b840920cd1c3e12e8f8f048600346cb80312602099c07f86c9213e167c24f82d923761c3c08f53038b8a07f2980c00d1b2e05c479452ff801a365c01987752486023c1fc828b25fe420a145c00d1b2e0a2c1ff804b20cd4bfe0068d970ba20bdc97ed1691c5537e60068d9700661cc48c291bb0b3e4bfa660c5a720cd099e84d800d1b2e3304133800f1bf2426497e8df100923e3c109821d1fa2406c82185d30992098415952ff8d92427a97ec00d1b2e4bee0798f28a5e7105417b50a1801a05ac6cb4df9801e00440068d97043608847e8901b1f1e01246f88df9210611bc715828d01d537e60068d971bf24bca133d09b04ce42846f852f987f200346cb840321064bde2e885eea5eb01d494a52eda5e213242b881e903ce0b8412a917b06ee0c648b650a1801a365c976908321424bce0768e2aa5e3096c17381e2a14300346cb8df92132406c1928fd1042e410c36590a09bf301cc0068d9704363f446fc901aa5db00346cb8cc108de38ac97690990436088c1108fd12086406c7c78071051a45b42298313063215c40f481e705ce4bbe12a8376a5db00346cb8cc120360c947e88213042e3e3c82185a903d2079c12d825505c20ddc94cc291056145a60788f28851700346cb83f907fe4a62133c00d1b2e099c7c782131fa2406c1109099064a087482183df213645a414581a0a2d30c948d68e2b00f245a2133c00d1b2e4bbc82182671fa2086c97652ef801a365c11192eda0364264975c25d25a1099e660826720354ba62378e2a84cf099c12e81e7244615c42b982e1099245ec00c820904820c641bb426785ce099a973c03f05a60762971c06105fe4b72970c5b303d14b2e02083fd259607628a5d14b10294b6e28084cea5b315c48b7510d86f2443296bc06902f20262969c04500d64a52968c5a903cd4b361a986d0a597461440a921ca59301042d092bb05a64b163e2872303b10036006901aa57712741e152af8d1612ba133c26703c54a6684790670b4e001a94bc5a1237644fc1e152958ba616a4941d18f08a607a469181e6877f16d40f440b586da09c2006c3bf1fa23dcc84d80b51c5600348b45247808e107404b412f8b6a079a006c3bf1fa201ac0068df100864a52006c3bf1fa24a8417c806b1cde02d471580a1006e423c20b8829012e026c25a8047008a05440a190671f1e3ac41d481c100b603fc006812e877f491c84c9299077d206e12e81e6877f)) (q (ReplayFast.packedGroup 6 0x266c19886a70db2348c7c0cf811612185480e43cd86720d4c1a783a51596285c5ba87b101121d6c86683cd287a2e5a1e6c3a50f62433435887af0f2e0e0c8698b99079a1a4425b84af0d9a3e3c20f8d7ca87b148ca1e86e30c2a2c22a1ec3790a4650b43718a850c262e44a1dc0d103354ede1378273046e0ac2358c6770d164edc37046a78d4e1ac42c55439817e09429dbc523172d0f36565812709b20c341878b97056a07bc2568b31095e14441ca83c7079e0f348628b9103ce2c249db82f506f62a12a06c3fd2819502601e94089d77108475d476d88121db29e3c057278d4f1620193c4a77700e49dd4735880e1cd2965c5a1259517ce20385f2a2cb101c8b25437871a4c5aa1ac535283150ce2c893cca803167ca00537387264dca9d5c1af275543662a290d8a5770dec1784df1805e37c2841c219210511ae206846a8e1f169c387529780824a5a0c4c03f257504060c48100846b071411a4719838a1c62388c1c50e211d0e0e28742a61b0e2c98652cf80e24b3aa03c06d280d4bae02092eaa2a701948a953b98b664ee2832c5a320c94d462919350a517102494550a1807e4282a18c77b0dbd04be026812ea237107c88d482980f220a2380c04d0e0150be2a5855ea76f14a41cf9103276d4f5e15e93d6a653433499490e2a85b148c089818ea61b150c986542b8a920e4c26354298a4a4e32a08c5292821509e1be9340a84b0e4415e813d069a1ab41985423a1961bbc37584fb060a1e8aa10c34107494d362a8839923260d4409e934d1d05507e1c3931ea83b15441cc84c6a837140428494198d1612b2a0bc13d282b0e441965321853e0a8c0529320a6230de498882eea82714ac0c85411817a0642954c6a925513a0e1cc8e82a81f01149b6540d806a164c40785bf0b26487401a88151026451c8e083c309b24f4a188c14d20350c3e1888357061d502e0198595101d502624f82d9023d1e6602b8798a80f105c9f55405808216841e1516584324592a01c5d70c91500616c81d8a7ff003c8b753fd84861c229fdc2ff03fd4fe622a8620a79f16849e752c58b42010496253cf80824f3a962d0a105b24b12833c5cb00ca194483353f7808216848dd51db803e476a9e7d1c3227e46ea973c41b279d49169738169248a1daa3b6c16b0ed94b9e2d092e6a7eb164c8e153f1881e4fc29f9d1550dc54fc622a825884d3012413451af809a4db241cc839235d09a62d7826903cd4fbe2d192f6a7db1754326536d84be4db22b3c5b30acd3e3e2e88f8ea7d7010c04b53e9863e45b29f3c52b0dc51d2e03c874aa7cb1e1c3da53e38bae4a6a9f0c6ab09954b560af84b925a94f262d68047083a4f229efc5d30dfd4f760a186b306614f6e0b482d313d54f6622590aca7af0d3c17853d58936238a8d9d243103246ca9e9c05907d54f461d883b308514f3e2d693c8a79b16f42f453cb83ba09aa9e4c45507b94f1602c821d27894f1e10b93c582ea023a9e1c57b0c514f061808a98a77f12dc96a53bba776075a9ded1c723854eee3b592431be14b0602a815325811c6e25b871b24f93ca62ef80791e514ee617581e4a76f03040c853b58b5a16ac25453b38a9e1acc0a684cea7630e0c18493af873e1e6e3cd87b2a75b1b642ff8514a757147c98a53a9828e052c01553a787620ed423053a5811203ea86cc22f01ca43629d1c3910a9e05340d253a1885a10942e89156a73f147c0d9938ca73b0e4409e81a0a737153c09f81a2a733153c09f81a4a1b30e3432190d8a72f0e440a481a0a72b14f49c9c51f03664e348a18554a7231d04402538f8a1e142c267538d817606427c3c48308c93d0e6938f8704363d0a152c6ab0a9a131a150c2a506da0a829c5c37b03254e26243877c8eef1ddc37153738d6a4dca9c3c5490e164e161cb8494a70714c487644478162111a9c0c78904f94dfe2ee8208a6fb08bc910537b8cfe0b7a9bcd3610ac614bc23f537780e245b29bac1ef04fd4dce0a18330a6e315242af536f8c5a39ca863c637218d4db62d781e68f230a0c3c88476a6d7149c37153698c2a3d6c80e85af03c94d9e31c86eaa6cb08bc12846e58c36149c37253638c2a4d6a9b0c5490e16157a89ec52722791f5e39587d6a6bf1b04268535d8862111a9adc38726b318dc42cc54510b14d5e2a49192a6ab0e749a9c7af21964cd2901c20324051e9e38e87a6a66b151499a53518cfe1b829a7c34507394d3641683328eef1ddc42a534b8ef61b829a4c39d268f1cb437153458a1e119a9a1c6e308831eb422053418a62065a896d12d0dc14cfe2ec8208a67b212c3ec8476a67715242ae5339891e042299bc2131f414cd631b86eea66709ac2d781e8a66314ac997c6050dc54cb6413865aa657122c26653298cee0bc2993c1ef06154c962188476a6473df4233532180e200aa98fc63910b1431e86386ee90b32164377521b8baa486a98ec54b21c10d8615b81ef06c21e3413f531b8bb648da98cc545262710c498953178c861bba98ac111031d44b689682dea6271bbc3ee8476a6230dc4136530f8fba11e2986c6950dd94c2e2a3855ea60b4c1422153098a5a157a983d12525711e463c887e08eab1d540bb53058fa21d7a980c6910dd91eb63d688548eab1d6c3aa52fd8a620662974c07722e14b5602b84030b96023c8e583eaa54b12742789175007e) (q (ReplayFast.packedGroup 6 0x29dca1c8a7ca74b0d4c19c83a50f6243343da873d06f21814371852b0a4e145c0cd83992749513e1cb93a5289e0de40cd53a581624e94068944ea74b1c0c9d28abca8f3519c4cc83790c0a0ce41d287b1219a1b8c29585170f6a1cf41a983971dd609940cd944fa89e26caa3bc481201d51be1578eeaa8cf0acc775522989023c8247fc2e106ed0f2619c835307920acc1d287b10eb64334a338eeb0d8e1b04365922911fe3b8a914c3a50f624334914837b0be251b40448537074a1ed439e946ea8eb18b4a39c5510732464a47fc6150c1e181c7738ee91dc2240c47f8a3b0cc216f4a16868110661e92a38c6151dc551be07d80b1033551b65618a9121e3148c8785229a6d62bec55e8615288202243718d4d14ee145c914837b0335519e1a9870313b2185480e86e30d8e148c2f88a0e87930d3c1a98339074a1ec43da875b219a1cf41e482b128ce51a4771946b1dd61b1c3658ee71dc21b6c32a8ee50df6513c0c8818f016205ac0ab826f1a0a39d40ee92b2a8d70ac44e389e513fa07bc77586cb1d8a3b8499f86551dc951a61bc943b8a6e50eaa33c3a50f6a1de439e87b1219a1c0ca328abd16d22c9404481ef044a074413780b101f551961d294638f62517e866936a8e074dac50543c98daa0e5c9b5945b0e06517c1e4544fa89e28a2a2fc237072e0de436a90c505c209cc0589413274a28a21e4c237072e0de41a986d5136614ac1e48190a8bb191c2c5545b846e0e5c1bc83530daa282c55e808901f60f2605883c8a8731a2c2f84703846e0de406883c9a18a0b841394227879a089c1e49439162218148b587b5104e1c0aa2bc0bf26b950e63029457169650e43568b3b07060e843d890cd0dc61b7c29186770be22d42a1cd45716965174570944114b214dc1cb860528b61b8c36f94390a4619dc2d18b510c460f1c32284a90a12464aa2ed4571696181449689310c3a187c954945b0dc61b7ca1c85170a4619dc2f58b510b160f1c24684a8a8b7214c413819f8aa2067aa1cc6df0cee1b429a6c61b28710f26a2d934d162245ac3d890cd26d62d2c3da88270eb624b449890b914b214ac0c790e30cee517c36986d10de651741e492a928c308ec22d545d8cee5172a2fcb110bc642a29a6d34d28b72b8430a82b31dc54d369a687b1219a515c5a5934d0f6a209c3d8875b046e50f44968931217229642958191031e438c058867728b64aa41e4945d895e127c5a8545b872e1b442f1865b0c5a464c280850b08d2106c23354598cee17c29a6c3a507420e0c59d86ad15464d341a489f2a8af184c9b5885310ae209c39583a107062cec2a886ad033d089e11383cca8a70e0c882492b8e560e7a34dd0e30cee12ba113c339074a1ec43da90cd104e4dac5a582270c0a1b8c36f85170a4619dc5a883c70952142434d8b110e0718ec32c469b872e067c36085e50929067e0cf85e58c5a1962113c339074a1ec4866936b16961ed441387850e061b1c360822715c2185437185170a462d441e384a90a12143c23480b126ca1964588862d033d089e19c83a50f6243349b58b4b0f6a1de43ad87af0f12514c58883850bca0d4485c8aa305622cec52c81ef0a56064437180b104de0744112822701da195414245e5a8a61c0c36586c10d8e0d54497892b05f22a8c1588ee31dce3b84774860f0c0e1794330869b0f861e92a29c7030d961b0419c83a50f6a1cf4a29835115460e5c2a8819f0c8e4e643f59197034e463c8ab813502f2039c14a91bf233610a2a29c39728a551561be80d104e1514e4f98aa3289f022407c8f8181be478a381c7031f022b82381c70313330ac4775470386720e943d787b1219a4dac5a587b5104e1d6c1cb8703289e2662381c5e30d86196c3168702a89f145c29b85330dc229647028b50933308dca1e892d126242e452c81870a56064487180b10cee1b3435592a916aa0f242a08998a87b191422d4999895e11a45a8842f27111ac6356941c879b2d64a1e83cd289e1c3435889990c4e2c2429b9441150950f6a1e83cca8a344f4910885706b2513639583a0a87b1c34a1e85170a0e51341d087b10eb64334370936b172214dc2998a851c0a2e5aa27c51728961ec43ad90cd0dc6513c3098b90a89f14dc2998a85172e50b41a98a16a89b0e141c18b311a462dd2a25c3390749206e024881aa8930dec8ad50cf8c26433c9b554478a1e11829b5c61326d55116295938ca8870f242db45f1878e12ba1e6c70d079a17c4358899916125104542837b05e609a40cd5441a1e614ac891938ca87f0d241d249998da61b3c2d18acb13322dd41a08fe704be0bca4ccc379133e266c15e86a728861b643d88d2322d62cc2358c99f13361a2c34486850d622e5c42a88570ec21cac8b583a116620e041c18b75057a081436c85fd1a460ddc584837b28522a12102c58b0d4e081419745f1933217c2a1ecb091f0318547954999a87e3bea33cc37104e517c6a2083f9142e1b4c2f585ed159619e42f8836506c60da41bc8f808cf30e041c2838316622dd409e943c8be31b3c348899f133a26644cd83a10f5e1ec43cb9443056a0b0415e858b16ea1adc1a0830b096a07cc27785f121a6411482487e7172e165c33c8808a8874aec9948a84a8831a2435888570e5645ac1d083a516620e041c18b75287a04f450b943f86922b2aa1ec2bd133e) (ReplayFast.packedGroup 6 0x2a5e9e88a96a1d318148744a978aa20e64885948705921b9c1019455163e0e843da873d01f2023454b5455a98a45ac1cc8551293618b4a4387af0f621ed43c4875b219a209c141822d06f20ac49b594b7295e5152a62c63b05921b9c10184830562402a7c0c3991f014f461bc82bd27a1530e09a9338a9830f9423953278f2e1e240f78341264d52fe0c28c39987205faa5ec48b245552c605891a6a953069c02491f8a93b0afc86253818a564e040c75439856250e2a36c3990daa431415f82370aa20374a3986b928ae3804a4e81a89c0303a4700545783ba0bca3d6d13d0f5a089a9e8c3930daa505c09e83771d0608e403880eaa703448c8715375a6ba4e2a993d32706ba09f29aec1a7014a51fa988c55121c1460e1c2916b045e4e043d746f786ee1bd60d380ab28fd114e05e935c8873440c1d0423b8f620e92113c5270c36515a101c2032942089c1e6845301ba51cc35c86a90d5a08ec157948707421ec4866936b0f0a0824a5b85f128da10e430a94410dc6145c2918a7d16520dec0cd80b126c910e656a843915d508eea3986f70dea1ae415894730d5a521c1d087b1219a1aa49b58209296e1ab4354820906f2521c1d087b1219a1d6c36a910f23064c44a2a81df06e208ec99492bb118a4aa28c1c6d50c0a187c30e93d09017202c03891e288b315c48c14453879a089ca50820313321bec379862d26ea0abc229948707421ed441384590bc6195c99f861515aa2bac21c8a9088b3521c1d087b1219a1164368549ba036202c03a81a8a1e343c442b872b22d62b54a288b24a1e34dac57d90f129354dd637d86f30c5a0de4229948707421ebc3d887b50f121f643ad90cd104e4daca5494b10bc6195c158933f0c0a52dca2a822d06e24ca495d8a6514964dd4514545584e202c4a09945514ca292c21c8a28a96f2da45928439157952c6316948707421ebc3ec87b1219a52a436854af8c0a1962a54c6770d161b8427a84f30a462ca4072847688a70af4198832f0bb201d4229549984760dda21cc1ef06823e62101c203079a089ca50843928e54f4637192a90a2e43ea92ac37106ce4952700c0e7005510e606e84390d720acc35686a9072e380291ac1a521fe053a700d49916030dc41b382f088b319dc34584588c070b0430144598dbe1b8430a85231601080e1e682272942191421c84590de6080ca578622937328a44d983491db1080e1e682272942116437982030bda52a241cc8392141240601881690446203a101c3cd044e528422c86f313721914323862d08720e5c36a820312021b442f185f11c02185432b882510564334395946d0dc650842918b6c9c032bac54894b72841240633b86851202185436f923510ae162c395894907060e82480c901120a162a101c6f327a20e5c15e832f05360a3c101864708720fe436894b102a24dcc8ab8e011dd23b7402f9100a96351c44ec8a91069202247ef84211a854f461cb86f3057a0cbc0e582030c8a1b14342820527a2005ca128092a88716ac2d186d288b30e5c22c86450c8e18b421c94430bda1a2436954ad95d60d0c4ec54438daa154491a858b120a43ec30a94aca46b2404887944106f623024dcc62d0872189c2408e7315f6185415990088df3185457d445985821a144dc44398df210e41bc80dd2886187c30e820d072e1b542a89473221e1afc35492a9076243ec22c9234a887510ca5880dca97719dc34586e121c6148c53e54b1846e50f41bc83970daa51cc691910f0d7e1aa435192a923b625249e8838300f60e8475887b5054e1cf406f80f888731be421c94b10ae216b42d1820d090248d2a58c6f9087218842bd94b0a96b149c2958a76a96348a411b83970daa51cc69186b905e6097ca4c549d87e60a9a21cc43908bf077c34482f2841b1aac10644398df2037436a8397046e0de469190c5221e52ac15f839728e61afc35486ab2552117c21c8481293a00ac07491e2a95725244bb88e926d61cb4a1054a7857e00aa37cc3970daa18b432386452956529c37c94b50c0a187ca5290fb0a6e52c2a5ad443072e52d4a5cc295034d52de99687b4a96b1b541cb86450c8e3b6469194a5296725241a088e8a94f52aca53861f2887077c2f686892885529e3228647294d52c6462852b21a1529e1cb86d51a4652944a494a711d152ae3228647072e1b5491486f3295552be2d585a30da152b628b90d0a95718b4a5194ab0bda5292a55d4a529531a2436854a786823beaa52c379218a443c160858aa94739cc4bb54a1844e067c1e654478a660f1ca2384a8a6bb1f449ae549f8cee0bd2a4ed235001e011c8ab842a8e531ca43db549b971244f45805499853e52341515497886a10dc1205495847a0a9aa49c04b08594956887925506ed524602492d0a91f15440d283232325521e1c29486a91b01c48c7548ba2060e92a44c5170dc5521e1c18b18a90b0b041bb548386ee443c11d858aa90301d4405547f834a069c03780eaa8fb0de417092eea8f700840a7547980ce3a0aa1cc1ef1f5148d6216923508454e96035916c87931cf43bc80fb045602c40e8827284ff184c78c419f8792181419c834f074a1ebc3d887b50f12433441386df0dc619dc29194790d824e94313819f0be251b45808b6d16520e0c11781ef28ea09fa9d2c60506720e943d890cd0dc6149c2958523274a))))) (q (q (q (ReplayFast.packedGroup 6 0x54661c383a083ef07dc0fa87a6849b08bc126549b8452526aa8bc08902ed545639683a0aa270abca88c70d1dd5543e39690e2a9af0af4a6b550d81ca18ec392550b8a6611829a6c4f30ddd487e372921f269934e617d87a29a63087c7d04d199a62346410f8d38a8d3144428384aa9de751a46838ec704363bcaa81c55121f553962e694e4a66f540c7a893371a95540ea81821b04423cdaa84c2bd071e0ddaa83c4811dbd54166aa8fa904263d6aa81cd1b042a34baa80c3e11cde012c135499b86f207744cd54ff8bb2192a0a5c54f029606a2a7ec50b018a02ba301c4910d4a1a1430147178e861c5aa7dc0dd0d8251caa7cc6371e5d51e60349478a87702c4a1d54f7834a01bc0d354f586f253ce0658192a9e31fe40c954ef9096432c98654ed821253ae28481a4a9d32e9c62e822318c9539e62e8c47042e2e9aa72c5cf23253a5617f8e94a9c701c49cb546b808602526a0d46b1a8153866428cbb043e3112a6ec3f70a295226a44821d042e3acaa44cd0304223402a34d4690432085c68754699d9e088c68147558eaa2132a2dc6391ce5513e7da8d41043a3d1aa1dc7612825478e15e86ad065d4476034814e9337010c13549998026053a37bc5510ded210e035918e8e070fe42f44229a17a08a21e6c49b205908a6421833902420b241018229079a026c1d287b10f6a433439e870323c602244cc870d1a2d26669b5818b06f250eca2d944f0c0a5222421c2290242210c42b872b13320e92421c1210452210c4ccc9b929ba348c10286d51335210e09083cd0592080c04d87031086478a381d4690e0508a611486e70e1a2662773c1231d0508a609082c90406026c1588229067226e415e94c7223a0d247738ab4a23b0af404d89c7142e28141c986ad011a179ca39832f1a9617642f74229856208a41a78ed884530e943da87790f62433409082c90406026c15883cd045244748f1d46923c508a64f289c713fa28140f7808d0bce08a2a6fc39521895376446834911d1536e04d8d04a9b31acca6bc14d0661535629a819aa99f02240458ab4a8d734b410a8d90840b0af4a638d230dae08121e6d0bd079909f613e835d06113b9e0458d04937326e41a48343155526e64fe8341138d1a76044808d14090f3609082c90d3a0f34a67870d0136345a34ec9b90d3a3b9c1a7946a9dcf0e5c36a824305923bac86286cb0d821b1c1708ee11dd23b9c7198eb50b22127c330803d03b653468eb8680a8d726e436a8397293a04841cb85510fd606940d3814f052a083234ed4d113721b5469189b90daa0e5ca4e81210d39210e0448d068d3b0e5c13b85510fd606940d3814f096a08343558311052a3ba47628ed906021a742e489fd10860d243f481fa937351ac4dc480b8aa20e64405546b85620484164820328d6026c4d9911d145151ae1588339074a1ec4866875b069e048416482030a56213404d86e31a0a05aca3554d3857e0bb2874c9b3068629924dcc121056253444dc85510732069c87482bd0d5a51cc416832ea1d3521c1d090e90f61534609082c9142e0f3456594cf01360d2468354cf942e0f340458b84a86f150ca1b54cd86d64d72102c2bd1a460e3c36c8204a99704fc0bf54c98d160bcaa5dc1ed0c5a0a12a5cc439282152be2ee9472a957120477854a9816209caa52c0bd215d528e119863105054f461b68272a6eb18b4348947282430d4c09053678a06133298bc545262d2a5e616910e9523012c2554485873215449ba43c980ce01bc0be412182420f24548838707421ec486694a882432a5c09082bd15220e1c24283a095230f2415982c927a1048685e82c904060f24241812115220e0c1d087b10eb651149b38a2895235104532412195d64d9c548411d8242000c08e44858f5e432c242546d8a06143c234536786823bc2980c1cf294d478e9b58abc879342f41e4494586f20e549c58197018a032c28085070fd652740154485871e04f4198854526010f261bc8a970592080c2428b85079250ec5c890cf0bce2b2a1e4c2c904062e14386823706f22a14295894516ea2b2c2f3808d079125166168d22879350841a087b10f6a0f24866932e890b0b241018379128a50ec2428edf06f22514a1d86d5152e348ca5586d506f20e5c8878551297251b27c3d1232825251654b8f87284a0e0c1cb86d5046e0de44a28a65129214aca3690c50c5a191c32282c121a2162c30281df04da0a548f14f87a84a0e843d88a971f0e4d9c5328ed928df0d045145367a19a1d6c29594130dc602c4302910c9f0f0e843d890cd29762a5c1cb86d50592080c22f82f304ba097c7c3862d0c8e1914a52848329460ec42324f878daa0de41cb910f28da0ec47c394aa952f2a5c386936728dd43a6866875b06f214ac99494130dc60dc405890e8a6cf42f41bc8a97166245ac3d890cd26d62e44a1d8a9716624d9ca5754998db25262a63c37903be1a241775367870a0de415e83a10f5e1ec48659329150a0af41c8813d26ce0cc2a54c37b250e4e2c0cb85010a2e1b8433b92bb05e60daca5447298e5203e209cc13b027152be8b587b50ef21ec486682c9079a2a14a5790e303a2531633b82f2a96f019c04b54af96ea2e14565834103de023411253678d224d9a54bca97055e0b2437393d184064f42a4dcad52882292aa2ac615045e093a9e8c4831dbd) (ReplayFast.packedGroup 6 0x11404953558eee4c4eab382b0a3eb16c434750918852120a80fce0127d932be0d88a58972f040c33847b98eee1ee4a0e80dd172e0d4c3bb87b9195e154487082b3036251bc7f34fd5836228a2657c77701ba50743dc8121172f0e642a886d523de43840d28299026a0dfc8fa46718ce20b1a3dcce0928cd1dde3dc95a3036206dc5428a171faa42e48ae8b91172e149c3098e730c762cc41ca939909022e642188541195e121c3bb4fd58f72568c0d88a8516121eb45c8928726d1380e2a280e52b2d1ee63dc8339157b0e1c9aa48038b561a3a3dcd09110064c4c1ca87b906fa42e42409477196240fc8878e0329662514aa286371579380e9ce82951c051ee61c395a30362200c51493351faa218ca3787b89fab18dc09e939d1faa54c480f882d1f52557c1994fd58c6e0a3414a8fd50666411caafc2190d224452a37d46f14c94c4e15895a0a3ef14dcace5091ab4647dc0d8955f070e4cd49ac886321221ee286dd0db261947dead193131006438428081b12abe47dc1b28196a3ef4e74a0b95a5053647daaafd36314754c4e15795a0a123185437c955f250e2b826f4c5450c6e4c4a401d5a31c1256dc85c95b90c2656ec240909128ee0df413288031bd203cc6c355bba8b606dc4f255b9836e282aadbd5a3036e4d8c4ec55b586764d4439691c4ab6718dc73950d5a1aa0a02ad8c68b05e156be0a08067030556b6021817aab4756b4ad78121217a2d645658345074a1ec486695a2ab5f42f45658a8502422d641a283a5224655343d887b5172e2e443ad90cd0ef2554487186770be22e142f3822b811a08aaad6d0bd02424da61598b5915964da458455aba1722d2a4dcc35513723f9a55ece73157956a629a837d0196066aad3c2151afd54a61c59528aae70444ab9536983a64da2ad2d417051a4e72ad1d36b21722e42ad0c64f23ed567e2e085c50cad56760668194ab371ebc86590e8ab331a9424884ca8cdf176c33755978c864c92acac33f05bd0b3e3c28751059e093a87ad12521e91be630986f8a62b0d1ca4593148f370adc1c183a30f360c2aac9c1e904dd5646961850f2b05563e75b9551aaa22132ac6d5550e754ebe19d93aeab0714cc234958308cd562e2d78620ab13008400d80eaab0f1aac92b55858d5a464aac1c3c709051e4619f830c89f70a0c3c8878b09f61d42ac0c60504dd1d76088875d26294dee35a9256a26b149489a937a8ce719cc24982c6aaff0adc16e5109870e44229d8c2b7276155f625584ad0d0e0f72abdc4831e4155e61ca85810b0e1924a9653b186764ec2abbc5810b0e1922abac67f0a46045489655298a8654a2ab0d56121c555ce08a8a7ca24714948919350aae3153c92b556f868e4b9498a492b90ba218caaa892aaadb010c06a556b85860cc26ffc3ab1bfd1cfe39f83a4aad3100c2e58810aacf037414a91eeaacb17442c5556381ca18ec23b4dff80ca37fc8a955618cee434aaafc33b15d5557636a83990aa247bc06e82a5034a53dc0a781031c570ddc14cc2991c55556e08781170e41114e22988528b3716a40f442c5858a1a0c2cd55599bae488c7ad4285808a07a2140c28506b20a02aabd2030a1e45daaaac75b219a213416b90e29dcf3b9c18653afa75e1fb29bdc11926f5554e34386831331554616c90e28a4b149408c818eaa9f4b94a2251218a561d6c8669120aa9b5044891936aa243504c89086e2aa9704d416355498b9e1ada3cac04d077d1d763ae879505b5551e03380eaaa8b0d041a28b3aaa87004c00d8092aa7b1a1c2c55511876e0ec425454ad80920bb2a2ec691061943a61c3933493331914a2e469d8406266406b42038032003c06b419f8086435a090c203059254440cf81210d392dd604580f890070e54aa142298a6611a428784b08407200c16482292a221b9c8f7820309063b7c1ca828d23c508a6401839516ea1b542a891ef0fd60694090822921d20decaa28289052a0ddc10682bf029d43a61148b750dce04841648203090643a4778422996ea1b9c0908229059252b410184831de12dd63868efb024242f4a9e8b74aa8b3b643d6954506864a1c5b45545a50e282aaa1d4f101d2550603481a0aa7f14040d394dba482061234ed5110dce08a416482b30d3a536aa88c22905665442874d44121d154f61a18a16aa7701d415355398c2a0e2c9ac5537847a031c7235535848e1b7aa99c48b24070f1c8ac41498292480aa98c70d1fcd54be2d58622aa5b07340e5829eaa3b0bb4a8e81e6aa5716bc31155298d2a1bc2947c6d9251d549e24595258a660f1c25455238292051401554bba33201d414e54858dae5212a50c04905e54666151829d0bb2463a401c229055252ec09086e710060b24a504d038a664662680cd0f1a060854680552187324d72a67c00f01d5528634e8d052942026a34ed4a10d3a533c4e34e2b815638aa70dcd491c3603b46e750f1a8f20252401c2291006512494390f0a9b30e44a6c497392e625dc015551fa1f614dc4bb551d85da16cc17847418e8203eaa8dc391065d4a4615e9290a97708a4a89549b817e186c1295497a92e0dda8c1c22f243d200e11488031476292c09082af1db254448748f8123060e4c0f691e2a69b4d343714803a93614ac401812104520abc76c949b070a52b41d08eeb0f5e1c343c483931f021ab48f194bb28e5)) (q (ReplayFast.packedGroup 6 0x501c84f90ef12b6371470a8e8700c23e4c01d82ff04f617141e291070401411e1fd858d1042581cafa90889f2b07cc2d385a30b521b0c2e786bf20d257cc1fd806b231e421435988209ecb07cc2d386c30d7e40b42048d6103e61afc36185a7205a0fec2f685cf2c053b1e16c8e609cc73adc76382131a0d387e2f692be966701040ed495b9ee2126c7ca49579fc6126c7ed46eb87320692319cf6509363d720f9c5a70b4616a42f6858d0d861aec35f82f312ae07cc54d93bd06822cca0f9c9570d7e1aec36185ed0b52168c2d3858d0d22256c1a281f3205a41248228f67070e0ea433d86130c0e07049a792eb0f5e1ef486588070c661baa4adcaa5067640b48228f670c2618549e741f392ae1afc2e786bb0d8617b42d485a30b4e16341a28fe7205a41248228f67075219ec309860703824bac3de88071c3e3ed40f9895b096a582a70fd48d25424dfc70f9037051e11bc823495b8426172c6b08821206d255e35f86bb0d8617b42d485e305e61a44356961112ae2adc1a290491ece0b6473149578bc61a4435f86bb0d8616342f685a90b46169c17986b30d5a58441c395ed1566255c4ad8345269e40b482490451ece1ebc33d86130c0e432c97586eb0f7a18cc40355ed8d7e1aec36185ed0b52169c2f182f3070e1a4435696110a86444c42e8863219a1cac9a8936b269e2ac455795ed0a662ad425484dd0a1243844df5611a22a2d129ded02d208a3d9c309861500824ef221cd0ab036a10e2b07c75b2c1b1ff4856560bac161acc3568b82ac172d7c3558b62ac1314bc9b043cd879a4122b02c3fb08125812430c8612225581e2d385a91ee23de420488211a5958166b09603897e40da6abcd5709363572b00c43f04962b6a84ad0951add57feaff8d2d04223582affd44f1ade20a41fd8d7cabfb143c28284a8abf305cc6884fd780820844afc8fd70ed6126cafdd189078957e60ed821105aa3f5a7e2cf791f8a084481b55f78a6612a2afac04109360b548e350959ee20874816505f800a417c84a95f50082126c8e3d1c7078957d6002909505aa40faaf9d0451f2208447e955f190521acc9505239893648e267fc151013633fc0ba8409205933fe6b78d6107f605846be83f119fd44fe89f83c4abdf14b48a755ed8a5a12a4284855e9ef33de41fd8f70a8631854a1855eb8a5a434a9dac091030917ee9da86210db217eaaf4c3390da1579e15e834d05e157961ca855123de069409a8e00abc718549a3d3470741578619d839cabbf174491b552d8e560e928f1c34f23c5502e110940aa78b00cc9e2543d847e50f2a5ac51d29694c5e1c69316a84714b4a175401807a50021b0c38906c14c86a96932082b30e2ca11405f80be05622b5c3a90ad54fce28e93f2abbb0dec98082f4abb71acc2654b1b870e0e141c18b1aa51b050c94654c986a65322aecd2e50321575e6a482131f3d56862d395a0abab35147cd82171fb5574e2d883e0aba31d6ca0980b106f209c41b89328a1934ca4a0983712191573e00c800f01a557362ef858aab97276c2738af4ab930fcc26555c78442084c7e355c58d12077c2db55c38f620e72ae0c50f0a0a12b2adfc3f1034521868e98860ab7b0dac1b182eeab7714fc1c38eca8897112c1d2559d83925672adcd4a123c956de0558376857f004c15f951ca9ab0deca6a50e5891e4392ad1cd051dc2086c76255a1809649c2acec1cd04d9565e1f886d0ab27169c938558194fe138c4da555f870e407a8a0d1410dc1557628f851b0a3229ca8dbd1b71dbd537615f94dcaab31b1c17a54dd86e60b04a6e554586a60612a9ec37b26020bc2a8fc53708c118a62bc85870c514f0e2b893c2aa2b04bc25854cfa8e60e64a41c3f1034948fe1bc94829deb3adc1258ef49f5f01b47b1c045012d3ce602294b691ff0b9c47f4d598daa0af491f4d199ab23d8c79c8215044234627b1cd590446086468c4f399a3a086c79c4d599ec63564108821d1a3135667d782131ab13d8e7b18f41042e3492a53c37106ce0bd27d0d4a71f323e841118d2ea94f529c6a582191a85529e10d82171fc151ee09f84cca887084475a535586f6491688794a706ed474e3ef8554a22f1cb41d2501faa2a1b8280dc729074931c600c947a95571a0ca9e49b98eb64334a0993e7016256023dcd11726d51dde88b86e28deb1e648e9846a8d6300d492242cd8eee1b543dc855101ba18b480d8399034a47bc37a82cd06f64e2c1a9910f014a04e40218184859b1ddc1cc8551034a1bd409a86b10daa1ee406e862d26aa406c8f7882d283a0c9c4dc837d1f523bac166954515560cec55142cd98e2048c3488fe70d861af4a3790172042355472d85c10b2211ac079821b00ae00c416695589373443c1bb8601203e0a6237ac77707321ac436a87b90aa24d540d294f7172e040c4dc837b2aba0ddc86286f4a75f14d4255501fa9e6407a80dce732a3d2e5e1cc86b1054a053a193c327172d3f561c193ae8f731ddc3dc94cf1c1254c4aa193551faa154487080dd23de406ca0e8399034a53dc351955f002251fca218998aabf04d42ea81391c02407c8f080a5253615cc8759592a8870784a2193370d860612a21c1e128de010ca21826ea36f46dc6a44d8381e6360aaa1c1b1118154c60d888c4a99f4d5477554778022533aa37c1790349519eaa1911ca6d3) (q (ReplayFast.packedGroup 6 0x1c6a105c13300a21b42099c5bf1ec617741f9813324c62ff47b9820b17a104ce2ee884305f2083c7b187c90f96451c919963b00c658f4b13925b000604cab1ec5bf0caa58f424d8c8f1ee6317ab1ed2b52c6e056c60c563b87e658e45fe86551ee63022099c4b9026558e65fe93bd180d58de0b092b4ac6b2ac433f8a9aac3b0cbc10b91bcac270194406560b84ba11a2ad2c6d90daa53fe14794fea27744ec5d95529999e3254b098bf8a7ab31f41118bb2921732cc9de8c648adb088c01a816f101d07ce10d8c5680a307cc48580510a1a0f8c2888691099616a436c86d7039217ac2c580170b364abc62f84b7130212745f24051921607cc02885a91ec61b6436b81c90bd6162c00b859b255e317c164807b18de1aec361856d07e631b4a7393d48adb54a46368bfd02ea167424d856caa5332045ff859d0936057c2b6529f842e4a7a54acf63191e32f466485990e0a1f248a3818917e5242eb1893bd03e601442d485e307c61b6436b850d06e614440e485eb0b16005c2cd92af152a18dcb05861311ba0224441865b06a6208c865947b12de54a4a1b893b2b4a242ab05c6d90daa587254ac6d512fa26343098c8d093a2fc20f9c0512c1607cc2d492b900f63d8c1ba836f0daa19d414f8a9529ce1b2c6394a95956e18e454a560b8b524ae463581f3ac6211fa028c05103e644ee9de8ba683e7014489d8bb280a30114210809b012e01440a88f6303e611fc24196310aa64404637513b9756166489d960b176e2eac2d483e31ec61b6436b850d0a0e14440e486910952132c24d84b716fa2604b19c5eb0b1544ee5d58f63173a1b2435d8ba9177212dc89d54198db218827b1cf630f2a0fe4a0c8266a79f2eb46508c1d189a31dc0b8879c9ec73d8c9e7937eac63144c28393bd1bb611a2b17c5130a0e118c1348460a833141c2889418ac5b2ec42018c988e731d2439c4f6386de3d8c033850d2c5701a40d44bd1981211bc5e84f6387f23d8a6ffc1c31bfd588ea0c8266a79f0fe4b118faf279d58a62898507235e3a742335623881a5884b118c8b0a1a0ecc0e485070db2144c2da866f1972573462883f904ce09643ca962b2c5232dab15c2c905d62fbc63d816b0f3958a628886772585589e6469625a77a317a9e7d62317560fe45d790950bae2ed409785b52c422ec41ba836927e2001c9e78270ac47101cb10840917620fe47d75621839216a4ab2561f81e23082b0ec6491979573636c86d707665732b0dc6d50c91586665c86b919750cae36b86d50bba0cac35b561782e2304ab0ac60b0779584e1fe90a0ac231b0465d560b97721afc5dd55658db21b5c1d99564ac0f012412e91f8ac0b4f3c5da5603999257fe32a800ca11f16e436a93bd18fa195463f926b1026194484755fb8c6e2c82afac655277a31f2af9d4072bdb195463f552b887e470aa27c05710194ef636c93bca80f1b6436a9402a79f1b6432a8bb3277b097ca954d978816365a9bfd37f1756100c643537f87f610245d65297880231da8ecc6af0995475e2008407190d471e286836f034944fe63b80651891441e6278065192d425636c86d703920ec42da858aa0df16fc2e08c4ca0db31f49e48c78a0bf164c2c88c90a093099c23d8e6ea08f01ac7b1503f8b6257aa81bcc7128fd40b630993f29faf164c1fe921c9f8b126c2ce86809f7b12dc2e3869e9eff14cc7bf84b09d673404110821b1d653ed60d8941099ff18549f941f383e633fa40fc7b10eb6433440f90e29f2b00d42cc83c2906316848e341db807a167c0ed456da56a12e42b684ed0d0220c43f34f9386f24314a4c864c9ef31afc7ad4f7187f2256c67f4f67886a119a7b2c8d506762342751c2111f511c3e0338094879b0f3435f86c30b9e1c3c81f4e9d84ba04ba1e6c6c30d7e0f347f34e8782be12e427643cd8d7e1b0c1e6903e9bb70974a484cff8b9e17ba1e6c95b0b9e17bc35f86c3205a1aec8248e871ac24a2c3e091750f7a470467f83cd082a40dc6ed8e1f09da3ed40af83f31d39376e6b0805925161ef432884b91d3a0fcc7da85cb1d463d9c1598d6104ba376c0798efa9d47084c94b91a503f93a1e35f86c312b6173c81f8e25884217ba70fc5cb23b133fe36186bf205a173c1fc960492b71b0c35f85a703e638944ad903707f640b24adce251c3e3a8c696895b03e6169c2d485ed0b1a1b0c35d85cf0d7e3de415882b319fe09dc1218f6507f601049fb8e8721113d9682a906f05aa07543b287690ca21e848a9834b1f7a0be44214e1f9a5a07cc2d385a30d7e387c7b24ea383e6169c2d186bf1c4a3a8c7b2d06907f64212751ce2512b607cc2d385a90b1a1b0c35d86bf1ef23fdc1fd8041206e42248218e8789361dac30995fa9c4b173c69685ed097d34b64ad81f30b4e168c2d485ed0b1a1b0c35d86bf1a5938568eb81d89a5b34b46cc840920d134b66968403081240b40ba905520de3dc41f880331d4648f417c82ff25423ef2696c6150c2634b46cf8d6f09364fdc020913e92b707cc2d385a90bda1b0c2e786bf1eca256c84a840907f657fc69686b30422513c6be8079231d256e7b285a70b52173c35f895b1ee208447fb8fbd064a3dcc4218e2520da1acc410846f20a9256e7ca86150c263d940f985a70b5217b42c686c30d76173c35f83fb20be411c35988431f8a3f5c7a383f100da) (ReplayFast.packedGroup 6 0x32941d986d90dae07242d9858b0bae2f02005c00b2c5e1db42768051179201240f38c630daa581c5ec846f09d344946544051801658bc02884e9108232945bb876d09da329c21f8cab0a0e14445f684b10942185457b476d8eda318a276c00b1082329465384ed1783195465444ed801613b45e08bc889db002c4208ca500a20f8c36c837506d21b54058827129fe313c10d8baf09da2f640778c1e96ef1b6436a8c630eda329c32a8ca929fe313c10d8219175e027463c4841801658bc2d494190b5213a400583e31ec61b6436b81c9194e21042c585cf0ba632b48838b77179252445e0c25d18c52dde2cc820b152b1ef48e0927c9083002c6538841195213a42d4962f0daa2ddc40d8bc9087e18dc4be48418db21734b0d476d8db216bc8d144ed808a019c211809689d3002c64440518016322427485a9152a0144005962f1ec6072427694690dae1a3c35d86c9059232b463c849d077913b636c86d70a0e14442588cab09da184c3b644e9952a0144005962f0a0e144442085b3096232ac25084e89083002c6528a950b32002c7b18b7710362f24420820a96ef002c6314a95801658bc36c88dfab16329a420d147102a3f5a3b6c8dd2c6513b624d8ab089d3184c55c420b807654aa0f9c6d92b1504ce033962a80a32fb4005cf630dae002c09985bf00a216cca34868f05d607cc2c9831b17ce082c5fb86b917f1082e1f186d90dae143436a85110d2212dcb0984cb11ca2b245f191d50c6e2fca0f9c0510b661b5ca34868f05d63d8c0058be918ea05b409985bf18365894646926b102e45d40de8c9509de1ae425b8c9280a304cc2df800b00a20f8c7b1905f03e632442f488132382498c600820b1922144428384a91ec60da41b98ab1085201145f492b309d231d20f9c5110a0e12a409985bf001601441f18f6303e61db45588429008a13b43fa88130636470493192b317b913b62df84ec83e707cc3b6c49b093a2fd20f9c13320be144428384a90b7e002c02883e31ec60da41b98ab111be10a402282f103d22a7c2d781f309db0c6c5fa41f38b7e0eac3fa867b102a204c18d8807228e58545f84133801601441f18f630a0e144464581f3095232dc24d8ab1085204cc63d8cb706d20dcc5f784e985e20b5c54f41f380a23d8c36b85b328d21a3c16482eb09d1002e02883e31ec61b5c005842903e6322c5d8805909da16cca348bef0d1e1db40b5849d05d6060438d8c7b1972085c1f98c5089db01440f98c8b00162ec401a8f63196e126c94587bd0f821f148e091750e6e1c147438cb9180a0fcc62893c72c2231ea0f9c00b03e62eac10d8c4b18be56949de8c8f0caa32320f9c4ed00a2002c36b884103e6254e2d982eb28d21a3a0f9c00b03e618149de913b0daa2f940b585f30ad231ca0f9c5110a0e12a4028800b07c610a42df84ed10820eac7b181f318da319c24d8953174e164c9458c730c0e1ef436088070cc231ba0f9c5110a0e12a402883e3001610a47b186d503e632fc5d9849b04362e0462995a50c6e32f20f9c5110a0e12a4028800b07c610a42768841152a2ddc0f98bb696ef3d8c2898507093618543098aef2c162dda54ad5a52c0a1954ad28ccb0d822a52420d4e917524ef410d93d518921954ad28c7e89db16fc02883e3001610a47b185130a0e0ce4111821929d22eac5d2913b277a13b42d9881b28d22e742348b9b093a10fc5bb44ed97560ce45db849b2c6e2e7c1f986d0801701447b180450016027497082c909d221042768be704322f8c5f293bd1ee629ce5f8865517e521067b18051008a002c04e92e1059213a463a96270432312c62f8f730caa323a276cf6300a2011400585b3013a4b8416484e928d21eec24e87bd238213b442086b9190921061f186d90dae143436a85110996320c25b927d13022e5489f91d50c6e31fa276cf6300a2011400585b3013a4b8416484e90b7e1eec3de91c124c612740f385130a0e05b41de85f30aa613b463793bd04ba11a424044ed843258ec35c8c5a89d3322c5f78c7b093a58641dec16d096e44dc38d400b80a23d8c0058c8b196e16740998c7b17de05b495281bd184104ce2ce8f6317de06243e09175077a301425c9248801701147b185bf20be002c64884e924c6302c959800b026513a67b187c9228e06245fa41339902086462b8c6d277a3dcc65f8655198d002e005813309d213b43608f630b7e498c3e491472a5113b67b185bf0a220f8c2868123099a1b5c1b786d506e60cb435b85d509da086463f95f518b913b66248c4b093658da274c1330016144428384a9008a0da41b98bd109d213b46248c4718260bc40cb8be303c60b5c12e8a55031a2f02276c0450a260da42838373043231d462e93bd18fa30641788be7032e078c12e8469178a10fc0c68a7289d31b6436a83bd2c7219548958c08877b0114959413397a2002c099804500a21b4427683bd256630021dec4b71ec60ef43f387e5228e470492d800124f90ef67b183bd09d113b69598c0c89d301147b1884109d90ef636a8069181a12dc27485690d9904ce82f85bf1ec612e493187c90f96451c8ba87c30266126c1de84e9087a4672099cc93189619841838fbc801716fc035800b02662f4624d820b893e2fa2099c0451ec6210495a400ba0be04cc03580451ec6082c9598c0d1802126c42084b70016)))) (q (q (ReplayFast.packedGroup 6 0x510447d857f003e0ec4443871b11c624941a9837926520dcc75883532a8a3bb4764842104323c025f9c5332a211c6e164857f0aee0ecc00f8017076207a45f983510d82463c77e8f071d92019438d4bf387622fcc5fe82d51c892ff61d88e5c97e70b5c16c8f5c97cb254c295912312aa14f42aa87fd17b31d6c866884d093e438a5ebc52b0a0214e45eb85550ffa1d6c866884d21c6127c1da83b10a7214ac2808bd70aaa1ff486693e70c0a1d6ca0980b108d21a6c220c44112d52f5e4a983b1076e255489184ab130d1106295902d26d6184c27c844092a72f444a983b10aae156460d90fa97a30ec477f446388f6118a5e4c387073d118e297846292ab0484498469ba19a1a6a485c95512c214ac485960c978b1d6c866884d0942438a4aacbc50a5e25445e089550b0a15dc1d886210c262ac47814bc58b0a15fc9b089650c9218dc6128bc38a9643ea5e0c3b1076e48525bbc6d50a9243ea231c3b507624e9c231860515ef02c455ccf8727cd2ac624d849d2701254e1d88f08921743343ad83b121c6213433b849f095e255246fc043292504760c6816502390f0618c83c08bfb17e42fe82a29023167c0208e151f89203630a851d0dc519be2cc820a8c97192c73b84bb1e25192e25c84b71cf517ee2fd8e37093638f22fdc49f093a3c12253cf1708023c2a23ed007043e3f7a1dec4550b560f6425384a50bf6155c23e427180820f0a005c00b04e20ef424b864a877b09c43378c79001642543ca82c91ec6203465296210b9e325c65683bd17d92036138866f18f2002c84a8f6317da05b44068ca90bae17642ea8c97220e1c6c656480d84e2318c138800b235e1954653466f84e2002c3ca85070a220bac256864a84e3002c4a9866f081e09c2337c00b0f2a19bc22a868b1cdd09c648588df1022203400587950cde0bac33b9095025e16d41d886d906ea1b5c1b4850d0daa0dcc288868b1cde42e422b827123b22ac41118219174a4754b024ab195622ae457b8ac7144e14740d9955e95ef136426a8185138d2ae656484d515952ac65618a250a3a06cc994960c92a719bc005884190821e52485c00b0f2a141c288890a91bf002c3ca85070a22237c485c41d2c45237e00588df04ce39bc20d845717622f2c0798c2091bf002c3ca868b0cdd204600587950cde0bac84a8f6317ce237c5d4881102d631ecb1085cf0ba6106c2748c83227e099c24b871a91bf002c3ca866f05d642542dc804d1ec6107404d8faf012e099c0a88c7700d2125c95a8bfe9023002c3ca866f05d6204463b840f10831a2c13348118cde002c3ca82eb17ce2ea4018816b0b6a0ec47b186d90dae01644088c830e0a1c6c3e784970e6e39bc235808f08aa31249ea91d52bd9204602c866f00161e5417590951ec61774624821b211e3172406c00b0f2a19bc34590488cdf002c3ca812f0cde141c28884ad209239bc85c86d50e1a0d4c7048c2c8edb1774368474b977212dc5d6466f80161e541b4837305e1192e737962918c516ce32a8cc487df44149f3431d8aba1c320f9cc9d096e3322028cc61096e31ba016c6551939002e0058051063a00b40f98c9900762ec20f9d621175a10840f9402d863a014400583ef193200b43658ca2805b002c2d985eb001631dc2d4802d0db21b5c0e4858b0c9631842d4800b190e58c440d88dd087e2f1a325c5a90016085c6308c4d064a206c5eb80ed178d16ce7b1807d09d331dc1b783730b9e174c650961d18990fbe18e96210c960fbc2748c7b042e3144b10874b051a587c5ed44e9ac420c746458f6309d232dc945849b0f8245d465d86d50e1a30842a9817109e10fbe325831d2c42322c028802d1ec60fbc2748cb71916141c36a85110952126c5588cbb0e1a184c23d8ab887df00d42cc96211ec631ec3378c5100ae4f1c1f78731196e451c2d9820b0312206c6d4466fac4231ec7b181c90e96573414685b317b632dc02983ee8c975884632831d801619bc18e8c87280e323a18ec66f00a20c743b6802d0b1e002c7b186d5175a32746518c61008a5694837864b18ee4acc60e870d1806154c0ad92a517d5192e325831b17d5192e10c864a8edb00eca038bb4863b19bc028800b0eda0c7464e464b98c25694626431d806a00b42c7800b1ec61b6436a8c612b4a3134837821b00ae0c7463b880d19421754325827702ea204218ec00b1ec613a418e8c9e8edb00d43378f630daa1db42749407198e332c612870d02e2154c91c476d8cde014401694071ec631fc0ba803503921b5c36c83b30b1e1db42c585b3198e48e42a986d50e1a332a3b6c5df0bb63154a278cc88cdf014432a802c89db09dc3cc44e98dae254a0f9c0450a1a0dbca5b962b012d00b6005802d19364ef4630402dac42242c36c86d5280600b49de8cbd0b7607cc646831b17e10c768a8925a83e74ef401d8bb327aa086c62985df0102471a016c1c9005a07ccae685af18cd07ce623821b227600ee20b8fae805b317c01d85931ec600b4635403b9ec620548a38c6704d22f0c01d93f5087a07ca028c6d92c5e237c0058c972c4232940288c4f00f21954654883d18c501460058c9700a232ac644831d2c42329436a865509d10c76b108ca50b82070c2c983a907663d8c36c85130dae143428381c90cde162c6568bed0bae1984850831d195101460058c972c42) (ReplayFast.packedGroup 6 0x23cc08a83b7130d23ce48488c5126251244794909917a223408881ab12a923ce45e888d130e04540b38954876f0ec41db93ae91cb0e649cc4445a6d6184c42987d1088922f61d883b701ea22f49d79530917b261c29188bd02fe04f44a480250cee234ea598383269522ae1cc947e804b03d445e817f027a2524474801707620094a5983832a6222ac498928727160bcc06b825d12ad22f619c835306a224c44a488b787061dee3bd935091574d3c453c72d26a12286881818e835f21f44558961035e00a244ccd1704263b5a1dad4891cc503d607a80d5076a0ec444c89310a3a00a446988a1125214ec2aa87fd219a1b8c302902d0c2a247c479853701a211a244cc8bd005222dc44c834507460e7c45383871211238e3fe90cd26a122f607a88b7117a147446983b1076e4ebc47788e511c614ec8aa935091df0d141d248bd81aa24c4474834507460e7c4a483872622267a45bc0f501aa0ec41db87b1219a22dc45e8931275e4d444c348bd916e1edc3ef87b1219a03d446983b70a3a1b8433b922b0aaa14ec4c09351125122de3db87df11a600a406a88c5117a14742bfc53b0aa903d6469802901aa0ec407a88c5117a14742bf87b1219a1b8433b84d5095e22da2bfc0f500522264a10857e81eb0d4c1db9435122a23bc33b92bb2a8a01ec1b5851d06f64e2c0cb80b10a02069c06f90ad0ffe1cf407a4915859203544aa48ef91a6147437088570e5615fc1d1834111ca1354471457f86a623bca8c80290afe242698888ca8aff0af42bf8577003e005c1bd951d05da002c9418d2311f645ac48a48fb8726478a477c8d3005203541d883b71292229c4a193af09aa24fa469c02907660e9c94688d3129e0e1c1d083b3251a0edc1d888a7275e24fc3d88883219a4d4448c48d387664a341d3802907620edc47d88d311964ebc477898d06820e8c3d890cd26a2220c49b48fb805203541d883b7118a4ebca59898707461ec4866935112a9234e44188fb06760d0446948fb8a7e14741d191d30f6d237634888b18e1a1b3a441c3532995198e29f911288c71afca3940d581aa213c06a96090cc60352223cd4d01e6374a077c0ef01e2335a19eccdb01e6368a06ac4630b0a15dc4588621067a15fc32488830882111c00b80250a62156446e8637213a184c4a884211b3603540798df491bb178c867897c888f152c2c285771162188419e857f0c92220c1da83b70a2a111c00585e3088215fc2bb83b3076218dc64e8c8f197a30fc30992eb1c4a1ef488a8bb523821c12458c33d0afe220c2bb847b0bdd0cf690391e70a5e118c0d8833d1195220e220888308c606c447d88ab0a62481c4a9819691070ecc1d8842308f625ac223833d88c606dc0d883870c6e43a473988631162220c395854b21c24e0c1ce893b123e0cf446e444792fa118c293861308624dac3d681b110a6242446587d1088e457a4b5c47b0cc71b5423181b116ee198c29888b112cb4dbc06e48fb888206c42a588fb1155254e1b48662924b151c266490d81ca3872485c54b11f714c42af489d8d720372443c395273121b628081968883005c00f83f9012e0fe42bf857707660ec422085ef10cb100c2068409209920e61fd84011acd20c602088308e37184c4bb4711836600a2220c5770afe0fe41d9844107f6101c2f78d72874f15341d3444187620ecc2bf83f91ac610042208d668d37101c6b9465f87660edcaed459d8b3a00a423188c50a02120429988b707660edc27184d510da51ec45e459d8052118c46285170a020ecc1d88425215a1ffc39e859d1c0e039432f889c8b3b037c253c07b01f1118e01485850aee118c253852f0a62188413f88b0894f479c231c4a708c600a4455853116ee25942c2857f0b3a198c32494f88b3b129c2318029115614c45bb89650b0a15fc2ce44a7805216142bf847b094e22c42988b77178625f42cec6490c6e3092253c47b0b0a15dc31086131e56308c331446392a6129c1d98c1d07fa118c61044a78b3a198c1d98463094d198e1da83b70aae156428a459d92a60ecc1fd8f14805316741d883b31dfa00a423184011e01167601483fb00520ecc23184071e19118e1fc857f088315dc2f740e3838a071c3a8402981c600a4220898722462552220c4411562242c23180292a9a25aa014cbc100510fa61ca81a480530fa4071802887d30ec41db9158874f0ecc1db93e081c714ac856871b0d3611041d383b507621fec3fe87ff100a1e243ec875b219a2f1439e8827109a504c87193e7016219bc33b86050f7a1f14114846910ca141ca208607016614f4071867b0cc6249447183e901ca18ec14080f90436196a1f4c8fb030e24343888d230f560e0c49f40e38b3a20e4403955b0c6a038c1f484788e37110438d87fd0eb64334a09843f27cd1c6e29590ac8d3714ac34d85550a721c6a34dc44107621ff45e2869b12d51c6e1d983b70aaa14ec29f896f27c225f2014c029003e005c012954d12e511064a9852b0052007c00b83b1004a1c6c220869b0ffa42b44b98431282202f498244418e362f944a98441130d1c6e5f28953121614ac1db871b21c621543ef9203215a261a38dc3b11e12254c5f2867717e6261c5eb852b215a1ff43ad884d07660ec41db871b02da13744c08eed0d82132a38dc95317ca19dc5f9898712162f4429590ad0ffa)) (q (ReplayFast.packedGroup 6 0xfec0c487bd238212f462d85c31c3d12f6099808119460c8465d8bf90016311429c8c950b420fec0c487bd238216cc5dd849d0a22141c25583df0d9a083c60784bd16f916ce19c8705079a334229cc0170102328c1908cbb0a7204cc2d386c319a2171c5fc800b188a1b6436b850d0a22132c25b87110b6625643e5858b2466174c62d821300ca2eec02392d7181e0c1c9564711864232ec2d38081194604cc283851108062eec02390b524e114e61908cbb0102328c099850d0a2214e436185c309961c4420183fb1776252464a4711981e33441b783730e22316c19b8307155114e61908cbb0102328c09985390b871b0c25b8cd08a730c8465d8081194604cc55985391996170c2d987cf0fd21b3462d806503fa232e36a8643156d1b36286851107be13322d9ce1f07d6316c03183df181d14e600b8321197604cc0058c450db21b5c2e688d70d92162c66785a7192a4b145fc43218102328c28686d50a2210041908ccb0a72334426584b70c6e2e0a29cc1330016311429c82150442316c1078bba8a7302046518133080216fc0058c450b2a1af42f48ccf102a4614a008bf88643020465184010b7e04cc0058c450dae1b5429c8c5b0bb216cc190820f0d7a1adc5dd8ccf096a08849e992650fe916ce00b86d70db20204651853918b647542ec81cb0802178c286851119a2132c25b86cd155616c45be8c95093a2fe229cc401001631142ca821500ca14e466893cd24ca49f229cc0650016311410a84010b7e165484c81ff10260be48e085b28103002c62280810a7232ec10a88ca8a732fe449f8cd10266002c62283690a0e0dcc28885d10d92333c17a82d90a72325425884a1124655942d18cc5128719842cf8fc5106e1c8c30a8b328a73005c5fc800b188a333c16c837306d20bd436c86d70a0e14442d3858b095a127c4914081927e3344286836f06e614440408c950a72303c26784bb1052316c19b830716be101c2048cbb10422eea29cc081127e334429c92f3197514e664a85bd06362fe2040c93f026602042ef85d1197614e44a1840d12922eea4a1c93f0102177c2e8853918b625444a78bba8a73334465d8c5b181e12ec18391c917f1020649f8cd1001631142868511128632ec2ca8539279a204c3288081181e133c929882918b5020649f89430a7204cc4a78bbb12a2020462d4951801631146688cbb0b2a4f3401988192486015c04781711859253e0998949808e4b5a29cc943197610345dd8cb100da14e24a1c6d90dae169c8ed916e927f14341b794829197496462d41338016311464281331776087449f8cbb0b2a250c4658ca307e2303c206805527f657c462d48cb8016232c62249438016311449f8cbb190a04cc5dd894324b2232c6514943927e334465d8c85001631140998bbb18b64a7c3b891850dfa2fe249fc93f0d9e005c49f8cd102662eec64281750016311410e80330db21b5c2d289430b1655942e98ca3277e316a4a1c93f19a204cc5dd8c8502ea002c62281cb18b61e741698bf8927f005c642800b188a1b6436b836906e6173c4ad86bb1ee2162c66782ef05aa246a465d40b02de30b244ac7070eea490c9e24711802e072c36c86d708020fec65d8c950ba6169c2c545b38baa1b5c36a86b7096a0fac2008f71197514e687793c90b66332a099c50d06de04cc29c8c85001631141b4850706e64fac5e78bf905da066c1698a1d031a30b229cccb1190a002c62283750a260da4283837329c208445fc82ed18b60b4c0cf806b27be2f3c9238cc504e611a4b008c94877f0dbc1b98691065e46f2145c363032d03d61b8836705d90356026812f221a0efa012c5cf1a5a17ba00fc01f004a2b0c26e8ac0804b138c26c8ac6803f270c4e384d51389005e00f80f5002d007e06a81bd0049005e1458711003e005c43e88ca803f14e400f88949277178caf44895802e24ec43ec3870a7e06f432fc51d1d9514e633b81bd002e14e444a851d2abd14e600b81bd0a3a1b8442a88570fbe1cac853893f0a7214fc43e865f129d24fe0de855492772254271898c897b12f46684937868e0e7a498c54909a524a638694f8923f14f448cc51d0aa91ac610e86b0922b141c2868560920b022407c48e99daa3cb413d8e0e91a714f467f48c59a82084c1108fce91332264761483f8d8a12a21d3c83f074e084469848bd9b6a3ae41258f0e90fb14fc29d89968b3b18dc80c457784964022220c00b186a126c62041af86ea06ba1d9d5d700090ec6005826a874f3e6410a8fe085170354012426d8eb606420d7c00b04d9007e29a9510802f06f422083a70aee22f400b859d035d005e2208551117a1b542a9828b090221f41d9801f002e0ec4049842490fb21f426e895c917b06f407a446388c60372446c383212506be2a981ae8dd72e5c375471b8a0212c22c2c39905490ede28f81b321610a2e29b90fa80530e4409e828a804b00a4a988585076e24c4a2489870a460094876850121c2234c4a440258cee0edc49880290b0a54c4a248025130d161601481b711190ede01483b72a6115de36a9502876f0edc2bb834511d115de4c3867f0a4622f489683570ef507ae1638e2a805300a448289550592005c2bb81eb0b0a188c30a8ebf03a623a2014c029118a16142bb90b90c421c6c484c4811e3123ce0d69314917b22f44468909118a) (q (ReplayFast.packedGroup 6 0x323465f8c3d18a6126c366c211153d0306005837306d20bbc1ba85130a1a141c28885d3033e4f7c2f782730b4e12a423486a122e618fc6468bcd0182126c65f40c195ba29540608b468c7f18543098ada83e704ac04080f100160da41b981f317522e8c01286c517720bbc5db82d509d2174c9ef85ef1766169c4a18baa89d32ee40058ba317520dbc1b98ba5065e0efe10893c083e704ac31f808101e2009400581f31866001462183bf0812100c61a8f8f186d0efe00585130a1a0dbc2838511034e0c9484f8c2f1c26085c90041f38d8a009401983bf0b4e3e3c95c85ef0ba613a40f9821d04263122274c4e9080631da274c403193e0b549e741f386e60dbc2e9832f0a22143426586d5156e13a45598aa50d2a07cc6418c59119605d4ab443bf877e14341b7821d0426312419281a6877f144436285070952002c1b9836905de0094286836f10a21b346488ccd0812069c19283bf18ad1b36019836f06e60b548219635153e1dac9bf918902ea4a2c26b89bb19262a843f993dd2542312a31fc12b0c7e020407888110d8a141c28888d90b4e12a463686cd174e317c24d8409167d2146288850709523204428963491b323642c085ee91b3005c36b86d90d7e2044362850d0a2255942c584cb0ba61b3402894e71541214663a840917512046005836906e61b14177463f810203c409586c50a0e144431f87058b4e011c25692708c7f1afc36287050daa1c342a9800b18ba30c46368c6f182e317c0b986610082204491c821107f618fc62347058d8a1b360058c5d18620b5463646a180161a846198c4105ae2f82350c85105aa0b645f345b394e22d148918b80897b174c421420f8016310c1698bf68257005c0058c3b01e231ec04086d90dae0dbc36a837302562ec410e8033041e314402b84bd2c5a16cc65c832f06021a8446a8aad0ee246148218cb70d9a162c2eb863719691b360058c3b006616342d591bb0c2a32ca2d9cc51001630ec0198c7b043a0fc4602815d05fe1ae491e8cb6897b03c463d80810256083c628800b18762ec410e83bf0daa445455b420f8a1a0dbc0d281cb1762083c1f895cd097a10242d944bd98f612f42d9cc8b0b621b4225ec00b187608749648bee841f002c61d8bb1006631ec10e8c9900b258b41078151011e1cc439791852382410c65b86b924fa32e2107d62d1762002c61d8c7b06d20dcc17693db17dd04ae0788ca500160da41b9820f280e32d425e82ed025512f60058c3b18f60b4c5f7412b98420da428386d50a222fbc0cb812b191612ac24e831d8c6e2d4a107cc991842002c61d8c7b06d2141c1b9851105da2fbc0cb82d30256322c25583fb093a2cfa095cbef001630ec1ba8369008e4f243888cb308ae2f2c139818d049628ba078c0810016143428385110b660c740958c3b01e22ec41078c9901360c5460284cd0d8e0d4c5f784b9196e12b416c849f169d083e09585b301020c740788bb118ca12f4a03837506de0c54158820f054d12f6286851105ee176c79f8315099d03c636a870d0d8e1b042a98c21196e32e40b885c319321b342048c8b01e203cc5ed8bcb097a0bda366c00b187605c4019850d06de069c91c82f7191615c407980071795170e02c8403220112f62b8800682570c74040812b097a311c2e1894f174d170e36085c312a60884637840d279a204c8e087050c7f496463044bd8b8607044a986d50b82085425e8ba70d8e1b046368c6f0cc2103446c8ab70bd2205440988090ca224fc3cc863f18d512f62e182150b82254c25e85e910261b3449fd1c10db2501c63090671c3e175402846cd897a07b41ba836f0daa31ac14f8132897b10042038c6118be501c9e48c6b0caa319a095c081063a170c4a986c70d8212f42e082150d9a103449f850d0a22026c0a8817905620acc2678277048625543b88773230a48cc8dd8001000600f45fb8bdd060e04aa4aad15303fa018479f8c02927f1b642008407175a2eaca038bb50caa2ecc2d693f88d9b08542e0850d06de17a440a8813230a194436681a5062a2edca008b9c8d9b08540198799234a1c2225ec0810daa0c7438685530d82170c4a984bd0a1a14442008407081a24fc4aa86cd17592556035809b02f2491c10791d6927f31346259293174912f6286836f034e06944ac806f18b20c545d284bd12a2502c9e68c4d102e45d48b884b509dd170e00586d518621c3436386c10aa630442e1895512b224fa4aac00b0802101c2068c37186a4a4c5d1493f86d214341b781a7034a01bc18a8ba3127e09dc8f582ae8b87002c283851112aa256461785c317464f2404d84a9186a11041a8840716b92566286836f034e0694038828d27d12556005850d06de0be44aa8c2f034e0a349bb49558016310c1838bfb0b860c545d145c383da002c62186d5081a05c402b893f220209dc61b93e30b85254e363894892a3002c10d8221185d253e286836f062a06924a4c00b0b2a1644620493f801630bc6208c430436235e3cc91cd286520a62068bae863b0c74040480180d6200414691a8863b143428386d506391b3695e86cc8e23141c2888f60841f1434288820f0d9b133c41445c3826630fa2d9c6cb010114e60058c471862084c5d344bdac2e2e92190c63b0c6e2cba099c63b2bf502060058c4502660204651832119762fe429c8c950b42) (ReplayFast.packedGroup 6 0x19ac8d8868e840f151c1034711908a4c22382c5d9051e0f041044017802e5792353c0172a79177600b95dc8b57005c91f458b802e4c022b6c017248913a600b93548953005c5554441802e548a09cc01702710efe00b8998877b005caa9434b802e380219ac01724a90cae00b8944840b005c1024271802e4c82107c0172551082e00b86a683ff005c9d441d5802e47820d7c0170b1500ae00b802a825b170402b8595043a00cc0d792dd025a023c19f914b213104b62ca812c835f17042ca821d23a103c68b7857b0875030603683348103011c1ed40078b7a16ec6644001802e00040408007039603042f180f10db21b5c0ea86d10bba57c42c581f30b5a07fc0d78c7f0caa31f20ffc6d52249075600b81cb0db21b5c2d895cd23aa07540f9c00b18ee087c61b41d5801606bc6198c7f044231745d4880108de2f520d7c00b043e088c61f8c31174620042378bd28003001c92c8000833f07cc608415580163042000c08102aa001c0e580f10db200040cf81af0bba19a435041af8a22144c005850d0a0e384c01684cb1565067e00380010a22144c005850d0a0e384c01680f102aa0da41b9819f0d22132c1768b40833f001c000800b01e202040aa81cb0db20da41b98c430bba19a41778a9a805b002c25a84b70972310c1958bfa800303c40aa800b06d20dcc1768a9b002e03c400381550dae1b640e58081000216c42c585110a1a1774265802d235631dc1698bea805b083c6414001802e030407880070102072c2f186d90dae00042d6876d0b15000607880c10b2a001c0aa85e3005a31f464d8cbf0b7e487416a8815102646148e086d103b2498c0008c0707d612d4195402d81e21a84005837306d203c417780c10b2a001c0aa861503aa2b648c281af102a569490e802c8103055400380c101e202040ff834b0b2a067c63a8c87043e487440a91850dfa2fa20cfc50d06de067c63b820b044231745d4806b0136069c870917e841716fc18d8be6833f165410f9163033e082ca068c9f077a01042ca86d7228e461413892eb27ee076424b82c90d1e16ac30b8c9a8417165436b8bad176e4b2c90e82c9102a451c8c2827125d64fdc24b868f0b56186c5d9419f843e067c10543bd902a4f3435c8ca084174b245f5419f843e4b248b18595259648741648815228e09c424b819f0dae2fd45de868f041616ac5f8434b8016144c28685070a2230d47098593001630cc286836f186230440d281a70ada0a345d1871521c24e920ffd259000d055600380c102aa0304003840d080249645d68c972792326c01695a518c1055692c91d6800f0304078808100160dd41b48373025605540ff8829077e11041a5840d17462edc2038bab0b620ef400382ed173a2ecc5cd827305a6092c5434441881a2ea21dfc40d17490d2e005837306d219dc177812b06de10345d182d5080213a45d683f1065a2e7c17f8a9883ff0304078800b0daa04ac55b808106d20dbc1b982ed15361a8433b86b9065e2a941c5833b269650c429585271516288485c8aae8257002c0ff812b186507fe005821f043230ba0fecc390135056619d83a282ab030407880810daa05640aa85950256471c35c81fd18b231245f185bd0dfa05b418d8769230a312c8ba8815008e16c42f4870d24e210042a98497189a07fc27541fda38e0da40aa812b0b820d2c5f381fd007a011c38885b1237249c40a8915b077e4a5caf9906c877f125c2ca86d90a2614341b79099034e205440b918522ea1c2427882430aa654bc907958286970dcc8e3800b06d20bb435c8155025616541a583bf17ee110402391b9095210045f68beb2792501c53944a986de584c5f593991e7d11062e086d70a0e14445f484ab080e4594899868f0b56184c5f843bf86021ae45fb434b8b82165437e816d05a60c6c3b491850f4220541a590990602100435c8ca1195a324c9e494072c0507f65f3831b18e905560058c2f0b8230cc10c85130a1a141c36a851103fa2fec5f0816d063630d402385b124e2125c35c8c43060205543b9870725ba384c02e8bd3228a30fc32a8c3d279200120aac21922ea1c342a9815509d6384c0ffc4b525d107f62e0821900162f8496386b90976310a0acc0c101e20564350800b186630bc10c81fd17f6058417f927483fb002c620837306d20bbc2f185130a1a141c28884ad17c2127c59f84010da20fc4709415981e203042f191c70d4207f436883f102b2315c24f8be283fb141c2888373095a1a84005836905de178c59f9597077d056606085c101e204ac4a4800b06e60da417786d5077e42645a288151026461432881d903aa00e430a800103fa07fc9b2822f0c7205643c143bf80160dcc1b482ef06ea141c28891d70802011c64b8c9f2792326c256871117d6115c24f8bc704e6484a095c21f042a3122060c0f1010204ac36286a1018107ce60c82d5184d0306095808103e61b1428385110e0a0dcc095808103e61afc1b780f10d8a0304197800b06d20bbc28685070daa144425483bf153e2d4c59b844127de132c5a786950682320a220c5110a0e12a4005837306d20bbc28988510fe50efe1b9836f065e002c1b482ef0882232c24d8c8118ae0efc66648cb86e60dbc1978c7518960efc64948518c262d1c234809b10234fac034817e8fe7144428384a900160dcc1b482ef18fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3372414c11111651cb60e5801d004e073ca8d814e8dd7214c42b87870e5609441ac839c8ac342ec8e244d386d2065a0cfc72d09a61c2c0cf8561036e22440d88869117a56cc37545618e5a134c0cf870b0ac222440d88869240e11fc85c936310e115860db819f8a96134c3858581003a15842ae819f0002259c23f916f1052122c07e88a89053134c385854b0ac215740cf872d002a007404a88290af216240e4868f116e06540cb80b1241a037c07b89330e7a344c3da81750749259e396819f0a96134c38585610aba0074013847f12ce053c19690b916be2d3c44b419f8a96134c38585610aba1cb4414801d004e11ec0cf8967029e0e4490580df155a0d1c1d2901b0f5e022486590e911d5259e2a5801d00463d3c0d2839501d5067e38585610a964e8c0cf45618af200542b2852d0a6215820cfc70b0b0e072c0e480230aba11ec21d819f12ce453c24588a90d8e1b1428a84171a323d9460c4967802a008c45b8195032e0df406b48a9a29e1ae4103419f8aba11ec2bc81cb002a072454d841d08360f841038b7709161b0435c8515033e2342414d0bd11211bae0db887e8ac315e42c4868f105217ec45444d389a6152c298930b002a009c2c493090ac206541fb819706d20df46fd851489a71cb437581b709a51bae2a593090e5a1bac41488a9132e3902499d0bd126522de00a85790b121a3c41488a90bf60f8423d927091532a9449148298e5a266444244c78b0e160426346eb803a009c2a586ea89a706c443444c7898e270c269472d92ce2b6c454872d1216161c2bc86230392227c19e889b03a63e42396c8a912ce2b6c45b90b910521cb245bc89f068a4c74a1188a3116e22ca454c70b1556259c56d85810af2072c00a801d03921cb423d80970bde22a485c82b3266d22a6abb88c7115218dc04685e71b151cb65568b9712f24c749b5872d13192e5e1c3959b269d2d7e2c085790396005400e81c9012e17bc5bb4aab8ac61c2c4b38adb24122aac42b872b240e227c4638387269d2aae9038aaa92cf2b6c5af870b03622d1c499834522460e944c487b10a5a259c8f34b7d8a5e4c8a4b3c1b115b62d7c3ad9411219a072c0e490e312ce06143658b7692cf19dc00a801d012e491c23d84af12cd2dde7598d011d9e084c75e4b5f95b6158c0d88b5d8b0215e40e581c91d863b5c10a82131e4a389468b4adb91a22b6c5ae8896933f3b0c77d82d3133d2d765a781b12246508c4704b4f8e1623ac5a3c1b121792b6e298936111d60e1c468854b263a3d943bd88e122ba477c8ad82b306c655e49ae4ab18eb64334aaa958e931b24cc4c6894b07060e72557c70b26f10cf630a889a81df03bc19e4aad926656cc48e4aaba6d622b2552c8b31196262254fc70b0b092a6e2c0801d23412a2e15b913494e7072c0e78391029a1acc19b49c3872e19324ddd3510e5a24da4cfc2d52701266643b912310d1265e0898115113d263619d894a930f050c8fe4981835a55ba4bec7af238925de2a6958692e70cec1a1887692df073c0e482ec91e311ec2b148bd88f6481a3cfc0d31b6513a616986fd02da1e7a196c32d09d223c445e88cc91e323344bb88f105663b62478c0150046034c06b88cd250e0d1447844e9865a25cc4be8db312de072c0e78db105520e3c19784e9112e51143ad87b12a321ab447544e9839236b45df8579002a073400e8589004613a446882d51b76477c347497d92de25cc0e58015039a00740e781c90046034c4be8c191d6e3b64154838f065e13a44688e3505b23bdc35c8efa92fb005401180d312de25cc1598c1712fa00540e6801d00460e4409e84e910de0d1c468497d8396073ca0a496b92d63b624bbc1cb039236b46d782111b6525ce45e8351002a00740498973056634124b9c86f02d60acc71948bd85f20acc4b9446d802a008c069928501ad0cb62c38579039211b419682a90c46263244ad1ef003a008c075432d856655e41c7846d0af2072c0e681c9065a2634897829e865b3e04196846d130e0e3c0e48ef5112a0a54a4748959bfa092c705446d92de2332196c96f065a23320b0c16119e10cb619c896f0396073c17c897707220cbc1968987039226040588015003a11b404a83f1117a18540e581c91d7e3b4444a8d1088db07344be81cf03920ddc236898d9dc6092c75a446d817602fc058898d0ca600740e480230c2a382c78c928108f63c9c19488c1117a11b49f9498d915a21fc1bd83471239261e2c385790c45260607685870af2005400e862301261854688497d8b0e15e40e48c110c46092c61149778672072c0e7941692cf247433f896692df25bc15982f91db225ce0e58ec503923ad40e591bf002a00741098d052566025c3a292a71cea0fe476e8edb00c212e471985a10ad525be0e58015003a073c0e483392912505c049496b83960724a218ec48f230adc3c84961869647ba4aec5d12539256605f80bd1479255607c93910aa9254e41c8d628a5306c429480bd2bb1253e1ca920a928b15041f284789157154445549438e1620a2249c493028e133a49fc02100361a9a46cd0cd2ac1232e1c38851835a14acab74845a19a43dc37048298a624dc2400c31f27490c0e18182ff1f4d1fce74b83011d111e862c980570436426c6cb4783a9164e323b6c6ad28551c5603991708bf317e42eb81ae8cd7) (ReplayFast.packedGroup 6 0x232c0da41bf8396073c1978339179222440dac4dd1325030628f87b10f6e1d6c3ef93ab0afe2222013c24514e60e44051802701b6072c0e786ad283a0cbc19c86c7095e54b442b83a50f621d6c9d5888926d621fc26d83c710f5028e013802301b62ab449680a3048a21dc26e8a73124d028e28f8917070606d419c87f3203e0e8433b87b10f6e43343ef80a30182249a0dac3830a3e2a6c1d183ef2bb219dc3d88605016206d448e853304520f1c46c891b09b6249a0dad4630745030628f857e814755842808581027e060425780c12655009e2bc85890d1e036c01381b50146248c0df882910ee42ac26a875b124e1ec48538a73122d06fe1228917070606d40df881f073d06fe122891706822342051c1b5224606fc0da81c9014648920dfc51f110a26041c1893d09ba29cc4bf40a3836a448c0e581cf014606fc19d81cc837f06d489181cb039e06fc1d181cda82e24f20dfc1b503922ac43d840a3836a448c433851f030e072c0df81c906721b2c1a888e1127a0e0c1d182b707de2a6caec87af0f621ed43d185970cf61d6c86687790492028c2fa90ab2aa200dc08781cd0f364ec41128f4100aa16f43d341cd83de07c438b40278046036c49689830362448a011c0db004e06b40cf81cd12de0de41b1802303920ba415284c7067a241a263c0db0f3e009a174c19f03921c2c19e8561070629cc4a54027833e0734434896f06f2008c06d81b10a56009c1c193a310f10736434802301b6067c1a782e910f20e0c0d88339153619dc0e642e98e5a1a44434802301b606b40cf8339039a19dc17486c72702228c26388ac8e5b036c0d8889f10d2008c39680da898f151c263472d833e0ce40e6867705d21b1c54d8cd10702443a0e6c19f039e072417a83630e5a067c1a781cc916719dcaf5489f90d2008c06d819f069e1aac35e8755039b14ac19c81cd0392227c459894b10e60e0c48393472bb20de430294a891670ce41c388a31792270c1bc87b12bd6433487988f8913f14ac43c88910706228c1bc802690e7445c87948718a56531480f48698046067c1a9939906c625ba2b0c1c9067a15823aac1b101b51cb638582a4804f578c4384023804e0e642c4819f0daa15e42c081cf0b56036c2958587002a008c31180d303621c2c06e8579002a007401191ef01be4d842978565250242c476d8ee31b6210fc47b40278e5a067c01383390eaa25bc1bc80db1122241c3cfc1ad28811d5601380db0e5a06c498e8339033e252c1c185618a56578c2b0896e8e5b036c01383390362067c0e4833da98a14acaaf402781b6009c0d8833c8ac30de4483433d833e0d4c98e85810b121adc77c819f003a072419e8993096e455c7774027833e036c2c080150b12008c01386b7069e25bc1bc81b10ac2241c05d879e8ac3067c06d81c9067b0e1c4344027833e036c00e8027067a053c3aa81ad0e5a224443c8889072a4c342b088728eab067c19e80db113e0de40cf88a311221d544c948a3870e228a3aac94b11d6049c45680890ea922b60e781c902260bd43458988913f067c19e80db113e22b41c3852b073e1ebc865930d216623d2456c94b120e0e0caa748a3839e0724a4f8a9a913f067c19e80db128223f42958383216521a6a628a9a8e5b152c0d2433d83960d3c396833281b7036c43481cb036e0cf4460830d100a1cac85383a52a32228c1a388c711f6227a19ec0db115a21a40db85870af2072c0cf896f06f2188c19e90bd118e23ec38588a306864112456c869036e16042bc8015003a0ce41d287b10f6e43343ef936b115a0c3446088970126022445985ef0d9611ec6c348b3802a007404981cb03922dda310c21517490c360db891e81b7091445180db061a22cc2c08589039222e4460819f06a6152c31086b90e1656f49cc86b68c43161c2bc80150abe14bc2b288ad0c42184c834849d1ce122e612288a301b60c3445985230706226e0de8629a7b20e82186c69107060724a64819f113e230419d82b7073a1ebc86587970cc60c34463812324f5036e12288a301b60724a64819f11820e0c44f833b073a14743db87df05df06f485640db81b6091445188b30a4619dc1c1934b0682225a06dc8b3048a228c06d82ef113e0d4c36742ef87060cec3bd40db91660914451838301b60ce41a9877b113d036e31480db033e1c3206dc245039e072417795bd06f2226c460939901b5226e2b486299166148c12288a30706073c0e486290cee19fc44f835305de0de444d941d0e1623040de95e28c5322cc291824511461b8442b872b283a0e0c38588c1037a0e82122c1cb039e0d44a0b40db91460e0c45c88b30a46226c0e580150392008c56d839d169e212c865930d118e1c2c9b0852f01b618a4456861b1be63f4c7c88cc3048a34e25a7c33d0dc52b6e3d787b121964334986913d118e58244564aad913e06d449649bb8a3a4f621abc9bb06ae55d2555c2b72ae92a9628e86e09537543c1cf49c3a5ca50b24cbc27b1ea925ce2a3855a916f1b541cc910e905320a445b88849053265c41489228fe725cc48b834710f10c0e4e183030fe63a32181c30706063e624e1cfe506063a5a4ccc1cb03923d6c7518fe6931b07247ad49798d7e0cba4b3cf491a86084c7cc49338b0e15e43118ee2916f21dc08c88689153059c0b8817319c5056e0b3817102b6)) (q (ReplayFast.packedGroup 6 0x3c1c01a81f903121dd492193c683f309e476080311e0e0fe41ff8f130ba201f20c4c2711daa00c4783803503120bf43e2418983123c4c0fc8e7b00ee45f478f41f984f23b041388ed5042e015c0188f0705fe4b8c0fc85c504ee3cb4925800d0cde36f46ed8ee885fb1cdc9e342cb80de23e20c4c2711daa085c8a9827703120034925863b1e5906260188f07006a16647ca91c300623c1c1dd81891c7d09e61388ed5042e015c0188f07006a30a42d0832509421cc43979147230a19448e092eb280a4fdc0ec90430a420b2c78f8279213e3c4c8a987071c3e08bc17e84870a8210c43d442799e62169412180311e0e4bac21e9405238219441388ed50b42070c1d48c291c1e15ac312800d0cde091c3068dbd040645f478985cb22a6387c4038279090e1eac333456b9daa3cb44749302894309c476a80311e0e0c9401a93c6871f1dac8c4871f25d50c9601884091e0d09c60188f071c7e09c468a84a11d823ba41928e0f00a60e3c77c84090d610e3e2508ec1071e09c468a8e3f07be1e9c3648e7b0f823cc407f87492811128677482711a2a0c942cd438f84e2345471f816902a63be41ef8e7a84e338fc2e9889110863b041388dbd1e3e00c478384210dfe003421f824b084200c4783809b1c4a0d442d28ef91e620b4c250883084e300c478388911d82168403591ad0ba6210c1c782f91c7e010c4688325105a0a5c138874521ae024c78983f9026e39ec031856a91a3383c03588d125623c4a2b5c64b0ad52346774846f1ee63cb23e6c7051df11e9e0188f070d924a2c79847058d963cd2274c4211e3d04c603b9194825b20f4774405f8e0a2342018cee902623c8c71f805f1a2a10340188f13025a3be413a84e91d8201342b388e11e623b542c8821b24fd13a60988f231dd200c4789827500be34542068e3f0b2a0884274927f1da913a60988f2300be345411080311e2604b477c8e3f02d6103495e817d137e103c78f42758b8216ec76a8f2d00f220f2096c0311e2604c4791805f1a2a10347748e3f04461e9c760812d254613a476a85bb05f23cb414782748f4f04c4791805f1a2a088c0188f13081a38fc4708ed50b8211ac921881924d600349f88f1e806338fc02f8d1502d604c4791840d00623ba42df87a71df2088c951880f1d82163c8d7800c8f4f04c479185bf1c7e017c68a816b081a00c477487cd1d8201342b38f310b22127c40792b7043639ec76a80750f4d1f360b5940a80bf017c760891d1e2604c479185bf122e16547748e3f12463be449387cd103217a410a8ed51ee63cb432a8f1f27920032493c1311e4616fc0239263256639ea491c21f25452476023841300da025a48dd2591da9245e0988f2308023c4c78f93c9110a23fc006405f82623c8c02f84011e2600ec78f405f80be3c4c01d8413122d017e02f8f1e922f3ba4a0780470b6a07a440d826704b214cc233868b2b81017e0988f230b7e16d4774881b1b7a011c71f841d296e411c04b8e0f1daa01a40e1805f1cf523e6075819d2b6d04c60988e0f0b4e3c7c20d92b91f1e3cb42378f1291a311bc796459b9c1e376c0768dbc826338fc098800f00ce01cc0388d151e263b5401889171d823ba4968859b11f2100c49191cb1c3d04c648d8ec1232a3c4c4688ed5009a38fc48e8d15006205ac2018ee925a2166c491873322ea3c7c20d848304ce154c0984923a78e3be494c87e0923b013420f94b6923738fc48d8ed5064a3ba248dc91b1e26427c78f491b9222345401e8f1f25f636f40b584030426015c04793bb0e5e0034933801125cd245e4888d15042600cc03780731cf64b54789491180ce4a9a483cf7311ff1954796480187f23c1c47f8f13013a3b547b98f2d10023be410f8ec1281e57fa400cf731e5a16fc71f87bb0f7a4704931846f1cf6383c1468800813b16fc10a82191d823be4022809d25663cc473d849b256a055c71f48ff882e3c7a47ec5bf063638fa47cc06f00e6192a47bc013001e053a47ad1170dc511f623e8004828715340a145778aee373a475c389264d23860058f289073100c41c48d985d23d920a1c14326f5234600592f89197002c97a48c780164a52460c52d12e522e61a889868927153c24948ad802624fa451c1ad2859227e2d08b3283b70b640ed433586da0cd2448c00b25a51db6385876c850b16a414248898c3a5182442c41723fd21fe0058c3690f7002c61a487780162f82437c00b174521a60058c3a90cf002c62141f7838607da414d4f72469207e2a290c68d3b31c434e47f38a8253023f0c00b28f908161a782048f4f002c976479b8aa2533a396c00b11fd1c5e1a995b0866b0dd419a46fba6ba477a314c48f095517d61c284f309ea11dca2687e08b0f532409792ae8aff0e5c1bb456184ee161c2c0864d0c763cba149c29307320e542b0429385263cbc1b183990e1a4d04011429385261becabb42939dd6161c2c082930c99158631b8910898f072c4c68fa9042a405a16fc33b056e0b7a21cc3830c510fbe28f95ba873f06f4aa1433d81ca0eda174c3450682245a152c54909290926a52941083e3005400e809303e221ba122cd35042a35ca0f8c1cb039207365bb86cb076906fe28e843905b2407a0dac67d0cf615ba060c341073d009e05180db048a0e445398027018206fc34881b511220e1c4958662836b) (ReplayFast.packedGroup 6 0x2cfa13cc5cf12b63892105c2d90415083e3309250841753440ec406b8b221a0200ac01500d5081600a85f8840700544b04017802a005a0ffc0152ac907ee00a84a883e300542204139802a04e20e7c015077d072e00a83bc839300541a541af802a0caa0cfc0150409062600a820e81470054105409d802a07fa04cc0150cd1018600a81ae80570054015402380c24a2200ec04d0acd00560e4801d002a072c051802303e2062404c8093055902660cf81890396073c04e832f0406026204ec18901320e4410140998146072c01181c9074e07c4362819f0312005400e809d1e923e647f28099083e10644ab83f91fb60a94a0280651529067e05181cb004607241d386bf03e106260f880a30396008c0e4819f074e005400e81890d8a07ec04e8f491f323f8c3a292a7012e0a947ed83f900ca126ca0287bd238249f435f8fe483f707ec1b180a30396008c0e4819f074e07c40e782e8831307ec0cf802301460de40c4896a83f707c413c81fa85d325e4174419f86a6067a0c4c1890ea9067e0f880230146072c0e4819f055b1b2c99b419f82f2067c15642e78a020692156c1f124f61c32101c20300450a9601180a3039607247a68f9d04223f72136c4b7200909063648f5683e3008c05181cb002a00740e48e5b1eb6131c4cc9505007a1b24361902120460b6424f859f0cc21a0441b88350e9a46240f8809925ae054474c80ff281107c61fc841f24b63fda096c6ab28e5009e298922e8047028c0e782a5182e07c444b8023025a239c1c1838511aa233c19694df004d07c605182a5182e09041c0838303e20b9a120c26d119a0ab485c824084db0a941d087af0146072475a8c15048609b43d18247126509b6152832d11aa028c0e58ec51dd60c1417d80310d823b62096c18b054a028c0e4852b00460ab447388cd07423ad409687b1049609b2173c32d11a90ab615280a303924d1c1d086050f6256744dc837d112d0a9613c81bd11cd0a4e7a182931f92084c6c442938442085469d41cd839a2262143c52b11e509e60cf9383004509d64628d411e8e086c7c642418a4e236a11dd01b2b1a03e2101c341069221e20f8c37d221d06fe1bc8d58814706fc11d80a300461c3206dd46d22b1028e44a82b3047609040df88b701b614ac1bc80a311e607c40e491ef26220a5446c94fb040509c606f901a84770ac4159837d037e08ec38686d5072e443a131c6130a4e0e1c9a34241837e0acc0d880db06fa07ec0d880db04774e0c0cf41fb916e1c320dfc2b30476008c166839f1e422d740e48ec3185a072c76b85810af216240e780db0ac20a4c88792730b56098c6df80a31e56075c4cf81bf0eca0ce41c18651074a07ec3da85c10b8a4cb211dc2b306fa242c16681bd0ac20a4c54b4209872e0a92101cab1047506261bd846d271504b628e9346813b072c0e4896680d712a4a5e405fa542572201dc1dd0b1500c60c48f2300623c1c203806b00be00c40c484290075017e77481891e4609d40188f0700be0624791859323a2017c0358d15013a383c039812d040636f46f8816b1c7d080e774806b1a2a062479192cf23f613b476a412d80623c1c02f818923663c8a04ec06b1a2a017c0c48f2300623c1c02987351c7d01c643681a480d7062479180311e0e017c01d8f1f082e23f4789405f80be003403580711a2901ae0358ed503123c8c615822304423ba477c82711d8101c601d81891e4600c44008ee880d70624791821b042a34541018ec080bf3ba401d803103123c8c02f8ed50436200468a405f83123c8c02f8ec10442241c68a405f83123c8c02f883d11fd017e0c48f2318560064007807100d601e47078d151e26088c77c92f1013a095402f409da5e2078c0f382e10ae215cc8bd820904820f0201dc03b1a2a027461581891e463ba41118ef904363b541108ec104e2003432a8f2d025a0a3c99f800f05560c4c18c92f125dd09c62d7825f26da0794008800f05ce0b84264917b0af609041e0916c813b027478f81891e4600c4783803b1a2a00d440a91470e3e4fd204ec0311e0e06247918593243a17a478981891e46170448d403b8076027478981891e4600c447e8f0680770624791803b1d82087c77c8e3f013a3c4c2df80311e0e1eec3de91c124c60c5473d403b8076411c76a409d923600ee1388ec103123c8c01d80311e0e3ebc04e8f12807709c4760803b001a080ea078ee8807709c4760804500623c1c7748f1f007652dc78980971c1e09e48a3866f1b7a097410195cf250e078a13cc77101ca454a138c1891e460854138881504f109c61388f1300623c1c02081891e4608548a3918527ea1c2421e8243050e204c32882ad001a4f0c78f81ed110a0bdc707805d0ad50ab60c48f23042a00c47838041230a1c248a3861727e90a1e0c48f2304f300c47838593213109c677480311e0e01040c48f23042a01ec6148f1f04e2387c13c877122a609dc156838f27f909e62a080410b26451c8c293f5280a1c242188521090e0a1c3a084fe84e3010410a87c90f9e46143f48709234a454a0c4ce3f04e23b540c48ec104f200c478387051df2084496441899c7e062468a811b1e2609e40188f07093a09c476a85cb256e39ec0348045012e06242748d1484f3062468a80311e0e0fe41fd92bf1e2507e616c883083131f341388ed50062))) (q (q (ReplayFast.packedGroup 6 0xc3470484c7037e0cf49ca8ad2898f14743a98a48861b1474704870d098e30b43bf87750eba0c343fe88050eb61cac9d590a70f36348cadd8b568f3756ec5b9477f8a3a1dfcadd8b2e8eff45ac3db87df061906fe8f7927b07321544a3f80ab18e206fc48f87fd100a1d6c39593ab22d62c3a3bac51d2b762a0a3aec51d2b762c1a3aac8f70ad91d4e29e83aa8e9b02246aa474591a62c1a358d44528222be2306c42f0b5f02c4ac1433d837214f419e80e5123e1fecaa6863b27e61f643028477085e16ba2fccabb1542448c15b833f15821d740fd83d303a216da2d7c1b915f2247c3fe875b282650b4058958315fd131e0dc8cff0a7e510454144a389c62e52112c1ef01120892236c9bb22d5112615e932888830e544a781a5026a0722192c391064a029490543c98cfe50c21dfc18928e50ebe3858eea8753040c1d443ad8b56031c09c43ab870a3b2a1d4c075029d0d2e28e95e285f70beca8c432f88f60cba13ec7970f120e0c0f7827c85cf176c173430385f2202c18141158a7a40b2013c115004e147c0c3853d06961ac21b5c5b107b10d6e3459526869704540d9802685cf455c19480731d050b7635786a500c1009e08a852b004e0b744ce8115030e0d2c01382dd0a8a267216ec027022a14ac0c383af075a06c416e94730d561ab44c884c7128d0b763168027022a06c4090892f224626142958187075e0eac1d688f31116091c4c885410881091e09f8976822b009c1ad8247130a230c08a8653032625d41be8903017e0efa08ac02706b6091c4c288c30a460b744ba8537019a031c0cb90ed06ca0d8c49784a3022a222c09c94ed06590b761ad8027118602c412389850752140c28083bf1206032c06282dd111604e417381a306d604241e442dd804e0d6c1238985036e048449782dd06ad0efe291846c87530d6c01388c30a460ea41d6819721da0df449789030cfe186c22486e4848f009c1ad88c30a6a091c0db8195032e222c058836506c60df4a618903065a25d42fc846c848f009c1ad88c3048e222c8ad836506c60df48ef94c3120651444ba832da3ee031c39a81390b5d091e013835b024224bc1238991077e137c4af832d004e0e1c1c28383133a243c4a386ad090251cc0e585f0865b0d6c0138121125e091c4c884df12be230c29a8347126e1ec43e3860d217217c448186772861091e013835b118614d41a390d309164ecc33b8947056e0cb48538383048d0efe013835b024224bc1a3899109be257c3a283bf12e91d161ad8027118642e490183c70be2555c481850f2a1619dc05886050dd61b7a306c02706b6230c1d483ad12ea17e4306474181ca406a39bc54f013a06a216fd0fd05bd1cd606380cd00551cc630a88f48e0f160426547058ffa1ffc40290cd104e1cac370865b074a19dc49d435b837a0d6a251c3a9075e19fc9a887e309450d6e29e851d075e0eb4765855506b6497a358c3af075a1df43fd891e8cdf456c1b19398879302940be83c9008600aa334c48b27650b7601383470676222c8708946848f1ec427b85f90ea21e4c86690b905ba1b7c12389028ccf0e6435a94d68c4b175c00a44738a7a11ca306c443004e02c405f819b06fa240a2fcc0270a3a149c4ba446d87520eb423645e9a2b647dc8ef8365018e530c09c802b06c616be1e481a08b570e540e481a08b371c34166444188821dfa2c9c3072391162621a80608b0347bc8a2879a8993433445990e2888b00ac1ea84aa8457000428a4027888a009c11583ab0a9616042c4876d0e162a7c2644589912625344b193a309be26522c0c02704560efc2c0858908fe220438581b71e41162611596090b03009c4498963036e022c1a18581203513261cc91ef24f60374a7b8c7125d24a04802422b8a9643841df8027075a2abc222897b129a258c1c1822b126a0cec3bd839d13161ebc26487d9132a1fcc2c0c0df01ca253c489422b87064a1c1a988c9036221c41d081d10f6a23b43bc85e7068208aa2bdd23722e215c400783dc8af301dc8b7456b905e1a02264d39b027e495c24584c88ac3176c17b452187b60f6427fc00f25b113b623f920689d348b4264c4cd0d5e0bda0d6c1ad138512860938fd4804f1114013847b075e0eb41df897b094222bc0c3852b03622a7c3b6896d1272131e2a08383289a13fa250c445004e11ec1df894312f5121e1be8196877f149c2644027804e2d1c01392090ac61c2c1df4419857a5362013c419004d11161c393350fba111220cc52d23cd009e24384a1098e009c2a3841909930ea41d686132685131e903884f119222ec2a584d910d64c7445283bd261a1ee445744a9857a0d349b9432f878e0cbc33b94472bfa181457b91768943481c45a44878a56149c2918969117a22d2236d13d0c36112642987d108910d2e1a587db088b15141d583ad0c6e11c2220c72708e110661de88ae87ff149c3099346877f25ec1d480bd08890ef62979160877703941c281bd0a7a17d4765439f839206a21c7d14328210d2e1d683af0ea50cbe29990e310aa50ec7c1432da8a61b82195c59112010c962a581f103490c6625d84b71d350c560908b42862708dc153430586d6444217ec4b71e210bee3db87df0a7e2462174c823104a432c866934c855b447c99a42a5854a0ab44d5811914010ab6088811514d50a9652889eb0226) (ReplayFast.packedGroup 6 0x16ea34fc55121c21a7c0dcc38503711ac61be94f28d3f06f434ec9bb07411a060fb830a8ccb2c1c3d68b8e865b456c8ef836529860cb2326c53d19fe28e230cc1390b5517e638e823488bf08dc1ca8379290a117c1dfc1cf077d16de3ad90c889fb13f48e7456b8e861e02243c6052b05096e12a825b06ed0ebe3269472865f189c48481538c26185457c410b822a042c0a98a09065e06c44d890b913ae0ebc50a90d913c6253c06f9210875f054c50490b913ae47bc06f83af13c6110e2218724875f054c50490b92a1a275a197c10b022a0cbc85e8a14865f10e44f180e522d61ed4413873d0f5e1e2431d82810cb603e410d89c4836b1ee4013415382a606c44d885310f5a121c4eb4153a8a2275ca13954d1361042e08a81b50216054c0db83af0ad60cbc2db87af0f62432c3ad944503bd16de0db95190f3e2a0a197d287129e037c0db832f0f6a1cf43d890cd01ee02c48ef86150f82148c371456b960e0e1c9a981b72a3114a632c84438c5a4e1a21cc70b04c506d60858115036e06d4294838708721e4429590b308862be2294cb8f28a22c1a21cc1b5270606dc19787b1219a4dac85e8b8e865f0e94a8c8438836b1db40db81b50f221ac43ad87630f62215c85393e70c262d9a0dad27b0d3a2122085c11502a606d40858529217215ac0db852b11e60cbc1c3819f16ad0cbe29588f307421ec43ad88a30f820cbc0008d23217a2d5a2b5c1b7217a2a0a294c11502a606d40858471036e0e843d8875b0f5e432c1ca90b903be228c23883a10f62433487186770a9614bc3e0832f00021266ae0882888e30e1c1c18b72861f1a040f0c8330f49077e8748a82821742e41cb85490daa14bc11b870b0eda467c9c286a3039e256c30f810b0706298c29588f316720de4a6f81df2b8a09cc05483d329b9042e1cb870b233e1a8c2a49385039e187c4ad86450baa0b9c348876d0dd242e40db83a1021640740f0852b0a461b6c53d81cb204107860db861f0eda1ba438590b9087a407c33b830f03c2077c878874d144e17e4554430f8c3e09bc2db8457108d042e13b8295051e026c0d48123061e289c295810a861f02241a48d411ac2077c1aa410b8f621d6c3d78797036e289c5598aa9032221340458343061e02cc05b810b1bfe35f2221c5450a5626040c381b71f6a02f429484310eb21d7c3b18ab90686432c3ec877d0fa2215c30c84712226199422190e30d3e12642b541b5822a054ca1383af036e06d43bad0bd0f350ebe38581b704c50ad624a8a7484c7559c77541b594ea098c541415382a60abc0db8115036a193c1908ee4836b0abc0db83ae82a7054c08a81b7217206d452490bd0a5623cc5978b0f06f20ad43748b1c856b022c1cc81b70e161db406e941d162e1a449f683430706429ca4c901b0f5e0ad406f87971dcd06d60da83210c9e1dd23e0d0bd17291dd60db860185623b920dad0b9036a1c2c37480dd283a4fb430e86010a5606dc8b587b10f6a1d6c39e8191016243ac0db83852ade2d040728b74836b06dc85e80e522d62a0c3da873d01f2022c3ba4027804e06d23dcc0272ab507de01381f68e43009c3904781804e1e023d5c027101115be013856e8f4b009c3d247a9804e201a38ec0270e391c4e01387128d33009c34c479194ea514451c4153822a054c31382af036e0ebc2dd87b1219a4daca388af882a706dc3d487912a9a0e148b587af0f621ed485e80e50c761e243cb875b0e7a1e6c14180f9109a1db4385941d06ba054c0b4945d16cd125629386131ce64d1c316838109291ea6a138a4923da29d23d3d317160d1e6eaa68b8e8f3355345b34791aa9a2c8a3baca6d0dd314bc23d933a84e342bca094115822a284c0db812116aa1ba41388287150109c60138277036e04845aa8347131e166c37383a50f5e1ec43da8797219a209c9b58b8d21722c1430a86df0cba196433d867d0c5a18bc31a94730d3206d435687e916e20e0c15b87910616048c3cc82711d051ba608a8a130dd22cb20dfd0cd0dc606fc36f46e9804e06dc1c2812116aa0d1c1cd87b5104e1ebc3c4898f0c76039485486590bea406c14094a30b1e407c04580890b82426433d90c0859f0e141cd87b12bc618541179431037f13dc1674115837e04540de853d19fe40b44eb90b9141116ee8b59519165d06e61c18b16822b045405cc1b90a3a578c3989205101a18541ac8349068e214c3c3882704a2093c32e80b90b2a07642dd84e7232104560df86e90372147417d81150e8a14f448f8ecb100a0e0c395879b074a067c21cc34716ad04560dc86e90a3a045429e891f1d961ff44028383219a1cac5748aa5074a19dc1a3877515bd04560dc81150a3a10e485c81b908962d2221cc6d51a4642e421c8b668dd31ba43a98ad28897247c1a3844a8dd31ba485c875316451ba60dc86e90a3a184c17d93470eff0e1459746e98372147430990d1268e18b41c2838328e61ab458b44718c821ba42e384708eeb0dec9eb475d839254da3a9c63b077506fe704851d037e26c4a2095bb13ae285436a8551073249eca7b846d13c6131c4f8833d923e0c363fe88052aaa54b20dfce09061a1b548f780df037e0cf448f87fd0ffe20143ad873d0e5603e41d281692155131ea4e8d23029d0cf628e853d123e33fc765880514720e0c3958a63074a348c1a38a56837f)) (q (ReplayFast.packedGroup 6 0x51cc316843311460e841dd86198706277a219c3a107760e0c58a43ada6ea0a02152c23b06f20eb411b82a5037a147485687fd219a0cfc0ee80cf265e09ca1d6c53d04760eb40de84190a3a42b43fd88050fb21cacadd87530c3229042e390a713490a961d6955d037a42b43fd87d90a7a08ec1d6855309021a7c21982a4894f0e541a9813f22f2037c25381808867180c8f7820d0536073c766858d0d12070c2198f1c8d3f42b43fd87d90d3e1d4cadd8a4c8d3f14f435591ef28e6037c3a9862d264a291230cd16b1499165e28c88e321590fbe3d8916a84770fbc11d81bd0b2e147c29e90ad0ff61ff440287d90eb61cac7da93ab02b218642459533276627e4aaa85c717922daa30cc51f215a1ff43ad88050e5605649d58525219a1fec3ec853d0aa61a7c2e395bb16de1acc1a886188d3f4e8c4fd45978a3a06f41d683ef215a165c85688050e5605643fe90cd0ff6432c9a8869f09164ecc8748a668d3f56ec53f45978d5651cc316870487df1a7c0de851f215a1ff43ad8fb50ff61f64865854f0a7a08ec1d68597027e171c1f7848b24ae480c348866316990fbe28f90ad0ffa147c3ad90ab219a1b841f7849f16a5171e8f780df0e31165e28f90ad0ffa1d6c402872b219a1fec3ec853d22d61b8437186770b2e0fbc2e39527095e1b6c1e7833e8b8f1c1c2198b53285a27d2219c4b50dce1aac8f794730062037c316866108ee11e421985c70d311c1e490942d10e91a7e28e83ad037a42b4402872b0ffa43343fd87d9219614f42a9916b0dc228fc33b83950e0e45e406f87190d3e296a38cc13f0d5651cc268862d07c611e2383c9a72746429c527469f870e512c46e86ec85bb55c435782dc89d314fc43044e1827e153c274423b8aa6120c2a781bd04761a7c790423b8aa6120c1d681bd04760a963868f2084771aac8f7947301be45144728f0b1c720a9427084e7080627bc11d89ae8db72c347da8a3e8d630f3c214469f89161c34332c6ab0e0d193619d8a8a83ab0754064802a8c8310942d383e08aff1b5411b857e8c7b184c37144538a7a4c921d6c3ad06fa49ec22981928c734a3492c88b88c3318643704419869e106230cc6771161180628192da8bdb187c30e806083ab075401545bb8f2a10a2229c0c508a5128e25189ff067627d22b7c5eb0bda01821cfc395073d124624884ce89470d0c1a38b3c88e303c428a445fa75a222216ec48b03f60b7422ec3d32bed07560ea8e4688a7032c04e41df818a077a1e8c3e309a10eb685c81bd0aa61c34914433f8a9e0e540d381a5028e0722197c2b11dbd0cb619f8aaa86431ac49cd813f09a2124c91680730a0600ac05290b685d301cc01542d18e4615ba15ac64321aa4c5a156c4a314290a0e23d83c70849089e1d4829c83bf032c01541af872a08dc1be86b100e216ac0e4813929fa069a038c13500e10626297855708f608aa0a9c0470309042e302946c818f042c06381af0312054c0ef81b10a960e5498e81a7077a11c406f83a10f5e1ed4865873d01f243a45c1808d1591077e0a9854b072a4c740d381a5077a11c4073813923ee2a0c536863703bd054e0a981b10ee9054e0a98a832b6629d20a9c54b072a069c06f931d08e2509c3328153103d0826295861308a64daa0c4c3970e16467c10486450312256c00b82e7155e0f44048842883730d8c9ae41b591be47920d7c0c7035e06d40dc81b11506292431c8e7314ea152c36d83bd14da077e15685e7144d06e60da864f064218020dac1af018e1db40dc870b0a924d8498485170a5e06d40d8896514e906d61d08495203e0ad43d88b870eb638120d7c1af018e14c4a1382af0db606d4327832123ce22f40ef861520321964868845d05d2148c8ef8b9483bf0c845698b0715e21e9c0728545055a100498741b5836a054c3d686db16462e3c31c8858836b2b4c583945b15f106be4a180c783be06d4085822717320e1c14181b1150206bc58287ad171a4a1c8fb8b5505a21dec5c9915b23be0d9406394c30c310b4694382d116a906be0d7915d16aa2e4c3bd82d1868a2b1a141c387131e09dc090951916aa1ebc3d8854521961d6c86686ef26a2190431e8b9305062a040c3852b2166504c42690e301660b4401387190f450a0e8ae915b23be2c141b2945129862e348fb83ac844f089c0d8801715021ac48fb8b050f5a2e32113c22707064c445b84227844e2a04295812116aa0e8480f9347224652e43d886770c0a2e4c5c6875b282608c60589590844f04845aa855121c2005c5b886b123ee0e0c19d8b05171a0e6c3eb822683eb16ac28490be83bf07d40da81bd0a3a1c3461695bb215a3c843a287fb0ffa2014240853d21961d6c866872b21723b2c0ef884d154a0e9423882d71a462d5a0fac10b0aa243840da8017037a07d419791f70d3a19341c1828283eb15448708017037a1ac434e8383046207d2141d39515d108c628e931114c614f485693f30ffa2014302872b287a0e9419c955508be2ce20fac79914c506d62dd810b165a166c0da81b1150207d4a868b0483eb2cb485c91ed171906d62a890e116e247bc06f927b02460e641c2898f02420ffc8b58b55171a1ebc3d893b106763f54ada87890eb617240fa86911726528ca39832d0c5a2a041418a9b109a08c40da45bb82161a7c2dd46db870e1dfa2ddc1bd1376) (q (ReplayFast.packedGroup 6 0x525a3a9c4dd09aa2842398c37905811c5e0a290e48d471a2c333c48f25850ebea3b91f8822b06f408a4303a4f604d48f788e50aa21b5429b85e9115602b428a83f70afa160c35183ae822b045418186670eea1d4c17d909316260e0c9888b0a8ccf0454181875311a62b32181c353060600a40bd851d0eea14ec76993f30aaa0eac1c186050ffa290415895d08c330e0c254c51f1da50c0e4059425055e18642368303018e14ec8498cff07062b3a181c353095204fc355812d060618b45679119148118661a9861880530de41a98391057a00a4a63949901450b061a9868b0e2e579c36986cf058255220bdd38b21da032c06285010272068caa3817a8c334a1c9c594db23dd04560de81148bb342f44f34115822a1d4c4ee82fb13ce199c4e587750bb21864849466785f6279c28e95e319fe1cc41c1853b0672277c33380c6822b1e6c3a980b9055e07842a98edf09c62b4440684dd02292036a9984829017154ca89480993fa285c34a8a12802b08343238014900f0adc3d888070f2655fa222c5330889201e3d787b10f464334a9a4801a53615c489747f38a56578a2c4c6052961119623291a707a616223e0c7c11a523e2410d8f44837f06fc3d847cf86ca44c2084c36502111f361bf83768f831f0410a82211a791f067e582131b19085e3e082170432088c69d42179f92085c6c4445d88ba1f3a3e0d0411ab6086c7d847a79c5e057c66f47879afe10046b842c385864ce2270c4e127351d8619d81bf2b851bae1c390da872704fc0c1427d84fa0d044be43098a4e4d22119c3932b09071e15b810f0cf60b5c33e8751061208cc0fb41c5838a071c3d14529886214a44254443891614b419f8a9123bd040e081876108861bac0d8942713591bae3b08103088647b431e86eb072a1f0231ed1ef0e162a7c9b080df01ba031c28b862d0c7a10c42a0933c8dd7509c37588008edb152c93d83990eda2a7c81b46eb870e18dc90580df263114a62a093888887040c29489d30c2a110c9ad8a0c8887274c30a91ef01be1bac22189e08dd7189c13b87a68a53184c29487f326d6214c41387870c26197405f922129361bac1ac821f0f991f0630987c08a53189c9b58853104e184c29486130f4f0abc3d34801836226d23f9d35b13b51d163a293648f4f1c2c80e4745a7ca47122bfc54f0e89040e50587610fe62004704859b072a15fc2a8927b23de040c0e48e730f4e53d43168671232520064f291ed14151fce4ec87ad14151fa64d08345134d1f8e3f1834123011f8e4de834513d11f7629684ac818323ac3d7838501811f5e1b381968f8b1f1491b47d181ca193c70647cfa0ae10246bf47c58e2a1f123e6d35913911f2605e89a08f8f21944a947c58bae496415047c1a6b6279a3d2c0bf017a268a3c0c0bd01be09c23b0c7a50ec2282c3c087a79ce61ab4a3a47818a4e184c4fe8383268d1d863d2876d0ec210e440589f90e162784a1c89c08aff0df42bf47618eda51443b08781139d1d869b588550ec2184c2939427268e0e0c7da89a88f4b1e9485e8a17141a509ca2889da8f4b42f4506954d13691e8630a8a348417167c10545d98d5a51cc47d85d9057a0e4c36a8f9288930d3c224479f920a28aa0f0c1bb09ba031a035c59103c201aa3cdc4dd0ee90ec605891de86bb0de411b83b129bd0b6e0e9824f06ba0b6a13fc7fd0eb6504a0ddc27f037607744e981bd11a506ee13f81bb03ba4e8c3cd834313760e8a3cdc0b915c91e661c3838316d51e461c181ac8f07274c9c989ac84ff06f42a9848103ba09fa3c0c38307fd09fe313827e8eff18ec90247218e421f123bec6370c76279a13ec34104f90d5e1a383568d6722a4359477583ba031a3b1c0670ff119ae2d8866a8e2314b4388475f83621e0a3acc1b1216519e617a86050cf116de1bc85b68e9b43a45264745813a0692205c40b0f41133e36084ce8d6b053435a95708b6f43342db44ab8956568a07ac04501ea266a3a1c2211eb516ee2dd82748b6f4cc42db407d9de601f41da472385aa3b1a255d369237d08e624584ab0e460252057c239015d12ae02384aa8e4701a4036932a8e33115c13740218042004cac487368c6718cc38c8723042234cc24d8d3c8e4734a424d8d1e8e33087410b8f4509363cea319c6330e32084c6ab47199f66126c7d546af8d5e256c2f74707800a1c1c10f82111f8d1c1e81c82151f591c1697984ca8db717b421946b3a44e337c0b68d0688d3140428584688d3f15c4926469d8aea15f42f7468d9de2343410b8ecc8ce74bdc2684665a8da132a2e3c5110ce60dda253c2b70222565222ec40d080e3592211c423008e10aa219c37921f10eee2a9957a8597176c2e7842a854b1a3422e423b8916132c03b925683bb08ec0ee81bd0aa60a941dd870d059648a21ddc3950a9e122c36a91ef293a072433283cf255d0a9611d81dd083206f41528b1b0d390b2e11d868b037a154ca93957a854b153c24583790daa25dc35591ef073251cc26585d705964d7494d837121d50776152851f037a42b43ff873d100a1cac3fe875b2156064405883bb072a08dc2a7851f04760de40de8419094e0cfc0d381dd01be09ac14a83a1074a56ec07c820d070605a44ff43bb837a0a9428f853d047610641dd8b1b1d950eee28f90ad100a1cac3fe875b0ff61f6429e86ab0b8e) (ReplayFast.packedGroup 6 0x43b428081a724825512049c01f012604f41a6817e8127007c0ea83952732031c1a985870a3a0524344856924c23bec76184d50126087c1088f25097a3b5a0ead545003d05a60d3823d23e501f603e855482930bcc02281e725a21adc368407d900a1cac3fe875b0ff6432c03e8a93261a2a22049d0ad100a1cac3fe875b151e01f69cf8a1f14560e2c1d0401f8aa60b2408a8395003e1a2c03e819f029206ec0f0809302d203a4146848103aa1dd460f8f21098e1b0473c84bb0061075643081d529aa22b40ef41d583aa1a346db87c9138105a61648115003e1a2c1ca81a70a12140425640938376067c1bc82370d160e5404980e701d205a4396826b03aa56a42ee41d5a3ca23dc02581a50a121c6a0b4c0e901ce05a4ad486a682d30de411b95b9279605a2049c19f01250526164811500fa067c00f868b072a05240ea86a30391075634583950aa647bc0d3870d0a1254941dd416986f208dc1ca809301ce03a40e4856d0016534a0a4c53307aa453c25888f729d503d63e3886510721a6a03ec1d5003e5124159801f0d160b2408a83950aa601f41a786670fde16ac0e480f518e2069c1da80d30a12142c11f82a50c46560a03ec01f0d160b2408a83950aa601f40b482bd0e2e05242d581c9040600ac386823d053a0fcc3674169803e01f4299868b059204540b48367076a0724247882e82d30b2408a801f00fa03d43458395057e16ac0e4822705e103d634583950a9e0d6c333800103921cdc681407d8d161fba00fc07d03c206ec29e801f0592045407a8379033e14742aa88050e5605a436a875481af1a2406b416985f621641d040f580fa154c24081e102d214f4153837b0a3a15543fe880505f6433439583a10dc60e0c07a8d5904c50a9e0f0884684c7184c4fc41698592045400f8237056503d60f0902d1419035e41a81cf01b9024e11b83b4803f01f40f081bb018e212c03e81bb0126031c1a782c9022a0e542a9801f0902035c07487f726d203d4a53899b0546108c36586c3054d03d62a9807d012612043638f2081af519c934401f80fa06ec04980c7059204541ca855301ae039c0748481003e03d40b482a31e421b2c21541698aa606ec0f08481003e037c11b8297274239bc2ee83b3076d03d61a788f701ea0a8c21586cb1d5a12e483d40f5a7420d9c1b88e6f05e9007e36382eb0d920e9c00f40d781260d3c03e81bb059204542a9848101ea035c1da40f5872a23dc0d0409380fa07840dd80931096031a049c07d03c206ec16481150aa6024c07380e9090214f407a87f70b1605a435391e506ba1e0c3d28dce82d3574c9d040f580fa07841648115012614f42a9848101d205a43b1936901ea218400286770a3a189c2aa85770ffa274c86686130db905a603e855305920454049848101d206ec0b4826327410a8e8b3929c84c739bc179416980fa06ec1648115012614f42a9848101d21a24342851d018e15543fd87d902d20a8c13186c50d760a9ea0e834a854712041bc95012741098e0f0862723e2037c316829b08a63e844e04169846e08fc14c86270ade47c2049c2c9022a0e540b482632a82024a131c07d01ea075629e883c82d301f40dd82c9022a0e542a981690902035c151829d24de19043168553090207842138e6f07c211f42d690c310a9035e11b823d01ae386a0b4c07d0aa612040b494a11c3505a603e81e10376154c16481150a7a120428e80c70aaa1fec8658169033e20f20b4c685001e0e5447b91991d060dc41b38237047e0cd442b94ad0bfa15bc21385771cde00120aec503268901f603e815d0592098c08a415d859204540ae819f08320ab20aec15d00fa0eec30183f9185a0b2408a839504ee090c11b90c5293a077439682e31d86390479981db0eca1dac328918921423c241e581c90b560754a3380770752226478a91531dad0576255807d1df630b41648115072a147430182370eea43140ee853b02d2037c07380e9051a21b401d8ed71cfa3b0c17f821102ba26f20b4c3950342519c1d48d171c823b5c15381690f3a486c0184603856612ae03e8eea876b0e54a5d81a0855b0d2c17d82ac874f405c3a18d5486971d4c26a84dd070e0d2a03ec2c9022a154c03e870d0aa247bc47d829b046501f616481150ad21b542a891ef24f64a1c3f580df10da01f43658833056612ac418407d859204542b48835250e0b2408a86d524f615443f5886d23de037c1ca8833056620c41d3846329ca191443083b500fa4b442b7860311ed21b61ca81dd098d20d634486850d7220d2435c1a112ba192a418c831076d21869b482f290b30e0c4ff4857939e4c344ed4855a40a26da425c4d509b62802418c4e31061211e06c87830f4a36da136c26d20450cd69378335054120f60f0851d0aaa1ff4866936b11a6274a3aac551072a069c3f5927b01ce0a249488754876f0edc4d0483791a62862113c371044d20d60e7947290670a6ca57948c8e6f10dc39b483191a62a3a1dbc3b7136d0cd614e9127224a175c19a45fd8bfa54ba35bc5750ae21ada417d51505e50d2e1a589d4905b33fc56b482389aa031a0aec15d12a9203e10d880e903f15440c9c37d2a42064a195c32b0cb5204e67f8a2e901b51dc387480b85ce4864a39410ba8264f9c058810a874f3e841d3947926d11dfe3bf8b0285970b2c35b479b8a26))))) (q (q (q (ReplayFast.packedGroup 6 0x196c4aa8479101e3e7a106c19301560c64009830d0666031c00a80b909c62b7200ac20d0c8a0052199c319002602ac26e830c8633064c05587750a7642e40f081af205a27b20c9c115015702ac0de844a815706f419e80ab03260b2448f88050e561fa41d240ab81560b9e28f80130eea14ec17340ab86324c4400987750a3a14ec0c9902d1da615541c180ab0366297a18cc0130eea147429d81931da60eac1c19311148106ce05381b2839f14741734193837a112c2a883190a6a064c06386ab091604b49d686250995064e29d831903260ccc28e902d19fe3b4c1d589d30706272c0e789ce8633064c1998319018e04b431692050b2e275218cc53b09aa33fc4ea41cf814e154c35682e324ba18b40e783d3063218142d1865910561caca2586d08667064c85c877509ba147429d8555100a1cac81683a5068a2702195d15d00250c6605395f70be2143c241951e8327154400981af032506ee0dd81dd00250c3604988d31399071e1c481c686070cac23c42f5a8ae005a179c53b0a7e2852178c4bb19e63a1410d8e7e85df039411784fd09f50656911819485d704e40d142e7861a1552171c55104650b7e0c283cf19821ac216ec13f02f902ae3fe8805219a1cac0a180aa858f056c3d3425b8016096a161c1b7287d0afe08a8b10857b054400f41e182a2078213fc3890d01082e01e820a83eb15543fe875b219a042c42241eb85be050e1c195e0826f0bec57140eb826e0b0a055d35114c101f61ac824e8043369c16c8de68027004c1cc855103ea09fc37d827f00260e642a886d503ea024c03e91ef027e050c24584cd004255c4039867101d602ac3e6407d818e024c1bf807d04fe004c1cc86d50aa6120431382af201e47bcac482bd0de607ac806813d09763a4a15ec46323e109fe00981f504fe005c8ef804b057d09fe03e8553090209fc0fa8013057a005c02382bf895e029e05381cb28e50af603e8013030a53ec8b480d9236d09fe8f7801280fb07d400985510732098c123807c84c7477c038935c814f072c44e407d80fa004c053809306fe49ec1cc86d5064e1bda03ec013014e0b9c03e423d8a6612b4257848f026b0f541cf407d81260dfc00983990aa21b540fa855324f614cc09d8135064e01f494783770a1e08f409c83d5095e1aeca97958308c2010c84840a7802607d4049855304c651cc1bf83990daa20047e880a704ea3a0cac49311058d09d609e954a814f0ddc3cd80a72b05098e009947303ea072c0d9c7ef002d01f62998515086e1112009c1f50026031c2a7813f24ae01f40de851d0d2213a203ec2630026031c0fa866f00fa14f40d98a3c80fb098c00980c703ea19bc9ca807c84c707d400980c70a66153c09f848b099a495c16e86d9086a13120d9c51f15fa06cc0b4c38f0aa9004e2a980130e1a12040de8f2080fb28f43d68a78802707d42f4807d0026147c0fa85330aa642b43fe827f219a211405893e70a1e121a03ec1b3002706f40098049217a299a024c13d06a205fa009c0490aa61c3400982af04c5004e0fa839500fa06940d0850901d2039c222817d2406004c04b407d812607d415e837f0aa61c34024851f05f214ec0b4827502f24ee436482b3074e06f403e42bd8092154c15e82af0e1a098a14bce9309723fe2131c1b31dd508fe75584b920f10126131804905f208fa13ac3d5276a061424180431f0901260fa82f90126154c15e870d06fe01240b485ab0036123c0be9203012d05a61ca81350272072433681688093024c0fa837f0d0e1a0c1ca85330aa60044009800f07aa111433694690a12143c9478377034e188c14b846128da120c02480430ade09d40de8836857b07d414cc7ef0532199c2d54299872a04d40e492c30a12069a131c09314b654e451741f5853207d4472829f04c64c44063853b0a3a0af415582be857b22345b2426384c607d214fc071060507d643e81f5053e1dfc59541f5853e0a640388887018e14740fa8109057a0bba15fc7ad15cd0af63fd87fd2196433498686e316ca186c57341f596061eb45c54109a1c204f41a881f50a0256b40ca4071a3ee01c409a875d027101c61ca85ab034a01c42848108853f13540639399110e0e0408a81bd114e0e820fad0e1027a07d214cc29f01260af414c91ee857b031c29d82bd053e06f498882bf2726186457342bf99fe28da15ec823053e47bc049829987321aac096837f245a0a6498885c685570e0c769429f853e0aac0ef82a5a72a2c0a14fc2ab037a28dc53f82a5070e0e843d787b721961f643ef86630d220a7c09f839522f2037c85684f507a211ca152c2ab14f629fc0498a55037a0e1c15283a114c21ebc1a890cb0cc604f4348833314f649bc512834506310aae15581bd03be1464049960f0a4a50a457142ab85560ab428c889a855b0e141c38a4c8557221c41142a791de28aa152d30d2176056214fd0d9148d0a7619d86ea84c7239441141eb9fa207aa11fcb1b055608fc13188630e560e741a2833b143d098e98b874c847f193c51e8a2b14ce293431d822f18d20d82049c1bd0125089e95e83df0851024e16480930229080e3098afc83bf14fc1c384a883ab4a848c785d30855024e1ca801f01260d4c98880d705e62c040ea92770da21b4c35486f310860526159829e81af1a1406b4093872a007c04992872716) (ReplayFast.packedGroup 6 0x3bc6888db901da382a05dc959017629e2101c61504050bb61b9800b05d9058e72a8ee302c63532196c37b065a0afa20cd0b91c110fd60d8829c831f063c0ef43d18bf21e8a1e4c41f008e49c21ddc16d0755076e24f81db230e0e2a009c01310110ede00995728207004c081431580260c521dac0130b850ece00986f88243004c09043af8026521a1d5c0130be50ea600991b4874f004c4ec438f802627921c6c01312e10e2e00984ea8713004c277437f802613c21bdc01316310dde0098a6486e3004c59d436180262da21afc01316c10d760098b7e86b7004c5c443598026283a1a6c01316d90d2e0098b28867b004c5a54335802627ca199c01316a10cc60098b588657004c5094321802627f218cc013142d0c3600989b28613004c502430380262baa17dc01315f50bd600989c685e7004c55142e7802628ea166c01315090b060098a6e857b004c45f42ab802629da153c01314b10a960098a7c8547004c565429f80262b0a14ec01314510a6e0098ab484d7004c59242638026292a106c013172107d60098b8483c3004c5bc41df80262d0a0eec013163d073e0098af2837b00b425c821f17fd06ee60284b919310296052956c8373151c1de41af835e286405f8a22835f02ec05e8a8c83330e5c8cf40b586c602d20c9c013195d01b603683f4831f004c537912316fd05ee3618f5882d301c406385470a6e157c9cd813f2732221cac4836302d24bf208ac071018e0454298828b273105a639a807326be56ba08ac071018e239407540e380e2031c07186ab284e03ae009859a81c701c419080c680e301c41a980e3035e4a1c9c583952a7e43b2038c0eb0a6250bc07180710229050e29195e2822b03ac0a186cb0a6204543eb82b301c612d42a58395129e04dc276946f054610a40258848828703ac27680eb01c6061404881378a96110209ac38307910456a1380eb81d6038c00981af00e22b843d68b4a81d703ac07180710026166c07181af23de189c37c848101be04543d68b6906761c9481d862d29f5045600986f915d62bec19d8383061104261ce934b09ee201a075c10901c703ac9c180e3022a250c589942726c62b3208ac0eb2706038c08a8543284e04d42f488bd0a86507c30a8add09ae2b6209ac38d0c7e4c7a08ac0eb12864e0c07194272a1a2b8a075c01301c603ac15f8353250e43b459285010a2e43840bd848516322b545988695290e186c2a187770dd903ae075813706a64a1c9c5817b21da140428b8485022a19dca6692ba822b04d408a94ef0dc104de00980e301d604dc5ac8b3b0712050c0098ae121b22d620a1c01321722d2c0728de8826f004c14f881f16964df457040eb81c6438498880eb0a021a44876838500262d642a180e50c861bc442f878d0e4e485c70195ab15c1038e09b80e2827b0a2c0d241378a62152c42481b9032d038e00980e3026e2c6409e829d166104f600980e323de15441cc881f15aa04f459491df04c60eba09ec0130cfe148c14f8b25243e1b941af8528826f004c988859a826b004c5c89183161103ae870850106a24e7409e839101d504560098b6926fa2baa075c1bb0662538c1b291fb0331038e009859b070a0a7c988927b23de048c06f80e32b6a050c3d787890f2e1fb434894730c5a485c73980131712457457d40e3802647b45b4408f87f2023a055c64f1219024e1668013837a004a00fc23706f20d7401d826a8027004c00f81cf0a76024c1c3865e8127004c00f81cf0a76147415585530156004c049801f0e1a077401481cf06f20b0426a8b6e80270bec00980eb0156038c52d89f5288204dc0f081f50ee903ae17d81cf0a7614740c780e300260454055855314b605a49f984a9169a155430283830ffa2cf43ad90cd01d604f4a0990e3016219dcac182290a1604d20c7c19303be064c29f80e3002629540c788128327038c00980ab16a6296ca208ae3031f13543ba40e390fa063c00980ab01c6083489181f50eea031c0c99533272a572a0fac51f015614ec26e84db0ea6281c29981f4841b038c00980ab2b0226d426e84e70a3a031c53895270cee450448f41f5878e07d20c7c2e710fa02ac009851d039e14ec2aa88050e560a9a071c01303c2063a009c2fb01c6004c15e80ab03c242e44698ae281c7112c009c2fb0156004c07190b911a6276a071c0ab01c6004e08a81af0025045605585530c9e24a423680ab0a7a04543ba882c822b13742368115039e02ac2ec41cf8eea004a08ac2fb041a14ec23681150156073c526420d88da02ac106832b0bb1083685e846d0156135459541bb827a3daa0c9c0ab054a29fa0c7c18f015606ec4da8a0d05e605a20c7c0ab0a3e146c53c40e383762834179902c81af1d6c0c780e30f7102ae0de81930156024c00f80b986a6035c17a40ab81561474106801323de0c3406f80b90a7a25540448a86841b1dd426e80ab041a14743ba853b0aaa201439587ff104e1ff4866875b0ff61f64552829b134e47bc85584a901be0e0c1d2895513d20b8c3168302853702ac106851d0eea14ec2aa87fd219a2a9433b93f30c0a1d6c14d855321260e0c9888a4f282602c426a9591166d0a6e3ba853b0156083428e81930aa6078424090ad0ff61ff43ff87d90eb6209c81693f314a6183c8499413070602dc59a82e323de18b406f82950536)) (q (ReplayFast.packedGroup 6 0x51c39a8652826b063c19a83a706b204d4190418f86b6063a12aca9f04aa0a1e09090ed0a6e06dc25581028503495c245870484ab131c0904163a66e0fd40b1425389ca0052112c351231d086e352849083eb12e425b8e9683d73a4425d9002814b019c052847b28d5078631b8ac48117022c00a40bb817a02ec57e41df90b644720eec1850d66040a0e8c50f098a130419b41cf88ba10b400a41bf80160964133844d1a0506b61f28014831706ac09090bd0662062c1d087b50e7a47bc06f890505e5062e090818b23de0e0c1c2837109aa0afa0a5c39522ce12c43e282f70295064609092871c11034e0d2882909a631c447b80d2831f0c8419d833482ef10ac225801482871984105413380ee486207ac0f5002902b605682e8821b18540df40d18a6614ac3ad90cd108a06449f3850f0b11005600a810d02ee0344590916b0f6a209c39e87af0f1218ec07290a9050203e410d8ab6802b063c0bb810d002a074409981ad056a110c9d18b810572050a0d6c1d102ee04cc1ca9399140e063c0d68349156d06b60868872831f063c0e781ad03a300540868438835b0ad41ca817702664e6450381770266000400a852b11e62d14691835f05720d0c1cd81ad0f6213245c041cf802a05dc57a818f056a0434aa6960915d9063e00a810d022a509c4e8894f2706037c56c834706ae1cfc1d88aee82ef42f4086c015021a05dc27082e708fe05a41db4177802a043454f817709d504360688133021a05de87381b7020642e49b189d0821b125406340d1955e005600a81b103a2045415a401583ea03441af83150242063c08a830906ae0d7485387b30eae1ed441381df039e077400a80c7024e12849d8869128e6094c31681eb021a05dc46b865a839f03441af838307fe078418a8121031e04540ef82cf2172073a068c18f044a048408a81df074a1ebc3d887b50fb24334413936b0d5a078406882c504a903461128253062a04840c7811503be0e943d890cd26d607843c9878501a2073c30a82db0535095624182e30d6a18b406386590a82181423295830c8e10bcab181dc84a70c54090818f022a077c1d287b1219a4dac0f087852172073c30a86df0cee0b642418253000a02c43808f7e844b063c08a8309062a0d5c1ae41f5a17a07d20c7c18f07060e1c1c2835f03ea077426a91ee831f0ad4295812107fe063c0f09347074214cc30287b1108a1d6c28785af282507460db83088267074415a8225026651245a2413383ea074415a822509da04cc503854b068e0e943d890cd26d62dec85c8af5059e2c841ca910b23be02c439f4225970604cc50384d91701074627681330a56281c1438b45044a0ae43ac8af504aa0742112ca07050e2d14295834f156e026c1a480890ebe350c12a8af483a30de416187b10f6a11242db89b922421de41af833903a22c841128ab684ab281c12a87b105870b0c55b4255940e14ac4798b4506f21d6c224941306be0ae4058834308c62adc04d82b104aa02241ca872d1a0d13b609984eb836e281a099cb830266125603883b783620ad2099c1f5263a0ae403882b507fe14ac3f99347203e2dec57a86050cee0edc1588132876f07d409b82370fde10cc2d942c19a7e12ec67a411986920d1c17940bf817e0c3419a811906b102fe1db80bf054d0ad6160849521ce4e8c472939b110e0d7c53880df14860ad40f78a20892b42f427542c194da0b0453890bd092a13ae53882c1858218f4b048a68892b439c160854b21c20d7c24a83411441125687382c10a964384375835f89d60d7c27685490e1613bc24a8b5a89df0d7c29784eb26c213b685e8b6289d706dc0d889f7022a2972244c3dd207e0f6a15cc383070e2d8a092c39726ad026686f85b1013246c421a83dc821b06dca8b4101824a0ae40868489020113a699980b489cf0ddc0f7826280df49ec03791ee89c706c406e41318916153435589770da2132c09884ae89bb3f7425c8e8c89ab154426a93a3018e03a425a880b05c61ab414a8edd096e00c226dc0a70fdd13568708e08898f239470444b1a2ce45ba256c6170f410fd630a86131519064e0c9834507e912ae0388883018d0ece31383b3207502ee12180ba8953171496f4487836e406a1adc343068e0dc21a5c3470ef64dac1ad41df86120d1c0ef432d871e0cb41a541139bce360c78e40bf82260cca05ec0bd017e0372242c121036e3824943810288fb06c4450916a88e718b439241bf870a08bc0df91c488db37340c68e4e85574dac155446386f2407c9a386770cf111862308fc104263dd2230c22104363cf2229c0052b8e569c69b444b8f0e10342019072858f0d8c9e8415b86920d0c553415782b6055a01dc03b04b5055e163816b02ae33c2222c57122ad110631b863b164d10c62828f7c884f07c4ab5802a884718dc16642e78a06479a099c64f02663b9206ec42310ba217c43190cd0e4e1cac9b58a3501ba28f41c382e70a960ef45198637217a06dc1ce89a3084e28e44a280df01ca253c516442785ce4c7451880dd147a18dc443813f273628b432782af01be3a5415a442381ba43a451e40dd8846268c1738a9f0e1628e406e862d1ce628d437484df14650e6e1c18343036e0e6a211c2e70a960e640d380df273228e4385936101ba14bc3168a350862150423b945f0fb503be297942e81db) (q (ReplayFast.packedGroup 6 0x54c1c4406386e2448c1a6405d9af60ae46b6405580aa577c02a805d0006018c03285d122de003cac98d450b42010492c8d2f25e633dc6a681c10d86354c0af86c91aa1057e24d83070b921984107883b228e1eac30583c480cb17448b7800f2b26496497980150d863a3c7cd8ff504260c1c2e480230ee61f0c10786c91fe5018e02a92f30d8655c202ed3ef00ab015416286cb1aa901563659004806b437402e402f8de6500a001c0631a3600bc740815f00aa01947a481731ea20a6c00182f905fe3cdc9508f4d09720eda001c0631a3601947a481731ea2088c14d802f1d0201540af8003011e1cbc399865122ea1dbc1988f37096a12e49378f4c8007018c68d81731ea20a6c0178e8100aa057c00180351e9605d425c838a82eb280c198417380c6346c0178e8102be3de47ac83b51e9a089c0318d1b005e3a040af8f791eb20ed47a680151f1e3d2a032c0631a3605cc14d8f51002a3d2c0328f8f1e9905ce0178e8100c6346c0328f4d02be05cc0318d1b1c8601947a6802f1d02057c7a883ab06463d2a0b9c4111e960dfc120406580c6346c0178e8100aa057c16284b9076a0cc47ac87e523820c442df83b2805f018c68d802f02ea01947a4402f80c6346c1948f4d065e05cc7a58015084a00bc7a883b502063d6423d834680cb018c68d83291e9a01640b98f4b002a00bc7a883df1e6e172c0bd83110f960ea4032417b86523d340178f51096e05ea194c0631a3605cc7a58015005e3d44113c415000905ce0178f5100c6346c0b9802f1ea2106c0024173858a4bcc7a6402f80c6346c2f1802f266e088c1f983a91e923d6495e83b51e9900be11381730786206401783288787089c1e180631a360a6c0b987030b1e3d4c22a8004878717042de8f3707e63d62017c0631a3600bc6e0845700090ca63e9924300c6346c14d83291e6e0ea4198808f096a49bc02c8f4c8753018c1e18d1a8653018c68d829b00ae0f0c047417382e6089e7a58329044e0c6c721422780c6346c14d85e3266e088c1138f488653178c0318d1b053610a42de83291eb105ce0318d1b053605cc1c5cf4d0647103c002417380c6346c19783c3020501968ba833080c700140b98421083a3d447a580631e920eec72140639c8605cc05d806308f6040c0b38eb480c702ec240817308423d4420b8f4d0b7e0e2c3de91c107520c8c188806300ca3a0418f8f36864712dc25c83231eb10ea60b984171e9a0ea425a84b928ce3a021d4c173083a3d2c0638e432a660ea475a438b82e610847a8841d1e961eec721417387923d341618f511eb605cc3658f4882e70f247a682c31ea20ae47a585a71eb61afc7ac8005008e3aec79b85cb00ca0c040b98201296e4ae44cb8e1082e70f247a682c31ea20ae47a58f5b0d7e3d6425b823b092e1dcc8ba838b02e63ad21f0c5471a050f2625f8005110a3d542e88f5105e63d2c9e486551ea50f0e0b88eb4865f0cbc16243b38d863d42197c00507663d2c20d807b030a0f0c25c8e81065e390c7a8807b07e63cdc99b846b248620643fa86bd1ead0f0e19783b31e96016403d81510786106c1db43c39eb60f8c35f8176876f3d442df833124760c42197c151065d0ece0a8832f07c601ec1dc842902a21aec7ab837f89364a2c89c831486470c8c74043478d7e024a197c3b51eb105e6011830724f102f6046808b05e902ee1a3817901763d3c05e94b6817705e41a3837f018e02441d980bb02a20edc360864b082e04dc19743b78ac63c94720841d07563c221d9c0bb068e05e436586c30a96157c30088210c96031a1cdc379276d0e261c48f0d05723c021c4c2c305e63bf21bfc37f0a8e0db4267841705cd0dfe2a385630abe105c9b3436d8a8e13349af85030abd0d7e83b82b920b50d76296957c86b73dd415c8f6c869f3fb415c8ffa84070b0c7f440bb868e05e42a581a506c64d041a3854b02f23d3c05d80bd296e0ef40d283950362080c1a991ed14a5080e0d88353147d02f60bc83470a9606941ca94771e9d02ee0bc83470a9606941ca8f4f056251dc1a381791e9e152c0d282c924f652dc1de919723ca0d3c05d80bd0c6e375205ec6270b3a06c405e87a08177189c10180bb1ba50d3e1b6836309d10d267ce82b91f350d1e0bc927b01d50cde81582b920690cc61fc8388865b0fe41e1431587f20dfa188c3f907d5005620480148613179c00a42f3880e0052046c08d0029021e0438014810b021400a42ed89be0052174c4d700290b6e2028014858b100c00a42c38802005215fc3fd00290ae61fd8014856b0f9c00a429b881a005212ac391084d017602e84a8848f0da4176423b8b4e0f220fdc3830ec1072e295884482630d241a38343153101be54f806e825b062ca5a88f280df01bc12a82470cd20d5412a806f048e19a40c7854d0d56122c265823b025a43bc2eb84930732024c92b86d50262480c0e581fb0d8a19b424083b3290217fc81c8fdf1cc240f412d8707236216f418d9026817f11e427c847480df16141cc812d04aa4e648f793a324f601bc06f818f017e0a6c0818481036e121c76f8ef100f60a5436581cf08b251dc1f040bf84aa0e649cc93a3031e49ec09691ef0622037c2c286ab096a1b9c26380bf00620e947188e351c661ebc0e185c90d961b1c14a87891c7638f41d7832d0b221984a5186988537) (ReplayFast.packedGroup 6 0x46407591ef00de037c06384d923be0a7c044901a810b07ec01d813d00ce14c40ca8103010a034c1aa831f0566189c0b140858076019c298854b03f60764042413d8a62152c09e40d383f602161598084819b14c42a580cd0e6a113c19281470516034a033c06700d21fe442440678a963d3c0d2806706c653c2042c1ed02de0594670403b822a06dc04280ea80270454042803b070e040c29b83a705ea065419a834503a61dec1ce800306b21ebc15490cb0a8a1bbc889862d22b6040c1b283670456477c0668735067e4ce40a2801284570e5400d800f01d254ec2d541fba172038c0f7c1b7020507b60b88d4283b31b2c2af41cb8a5a025411c88f6829f17342f793071b86256c0a741c99fee0ae480241c1838200541628efc808301041e2419983320b1400a9054833335f415c8d6e83273f6c15c8fdc82f317240bc419183223594162904a8323005415c8d70831f131498d418b8ab208aa0acc2b9210d053e498819908b103062b880c1003245ba0a4c49f1cd504d67428cfb04263a2a091d051058a35aa085c10b05860a6c6ba405f8a8e4a8402f8924821b1b2c364871100fd042e6c482c520f904260848d6905e63622084c0150536418207bc0f71aea0ae46b440f7802a0b1482740dd8d7e132a060c57307a610ea05cc4ad01b902ae0b38d0e80d70b0c68540398482343a014d31100d600a4373811900f900a600b8e09074a1ec43ad884d010a04440c5401781d6005c09082a7053a0d141d287b50e7a00a41bb91ef01be2414988830c8053005c09082a700de15440148263072e05643d890cd06760e0c17c86d505561dec15280a7036614cc24c4029802e048415381590f5e1e24072829d04ee0be400b80c109ce0eb200bce0901d647bc06f927b02464c441bb801704c609f414e4017807203740148377002e0a741a08abd01720b3200bc02906ee0e0c153833b053a2af41668017269e1dec3d882a5219a136c1554029807203749888029059a064c55e4039807203aa035c1212622382201cc03906ee02ac171403980720d0414e40398c2a0e0c1ce93490f62148c86686df00720e0c1ce87b5104e17941c1839d0f6a209c32c8383073a1ed441387af0f2e0af421194730d2218bc31a830b0cba0adc15d806a807318541c1839d0f6a209c3d790cb269213cc12182bd03da03bc1318039045a1794084842303da03da084c6ef059a03de1cb814880730af430a8383073a1ed4413959f0f62433436f87850f5e4d2429184f709ea09440fd87a3049e00e415d859f01ee18bc18740f7ab3e1efc32b87a9042a49b2077c61507060e743da88272b3e1ec486686df0f0a4d2427b84f50f5e1d14086822f28aa07bc01c87a30b3e0aec0ec87650f5218c42fb40d183160a9a05fce09031e02fc06882a5069a0ccc1c1885081a30d5c1b88791054d02fe186832106b2193419a40bd91e2024a05bc0ef01250216373807d8076021401d8f81016e040c0c8833500fa106417a8345074a406c39f87b1017a02c4866935106b20f1c05395f70452123430e861f077d02de3b68103071e0394037832b0a8201f431d8419090a45ac1c285f5066a1ebc3da9347203e1f6439e86050cfe11dc07b860d06b101f603e8085074d01f604280b702420cd430a80bf0c5a196430a882510561e14866872b0dbe0e841d282d500f902fe0818093016e048419a8551046651cc1908135031e1a4435c82cf1faa0e3c091823c816f02ac042810307321544a7b8e09250e14dc0d2806f0daa08cc0a78829026a18a42288652815747bc06f8472810b5824081403b82060c642a5803b072202140d880aa810b00ec1c883190a96040c04280ab936a06949d194f7028a285439a91df142222f41744085810a27d405580df02060c642979123142202dc3d787b10f6a1f643ad90cd2aaa03440e5882708f6123c085901b07aa072405f40b7810a27d41d283451391021618c803b270626d404289db033e0de44f3844907dd021618c9383288226d201dc085072a27fc1c183190a96040c297803b036226d485c928713b627d425181090cfe19dc508844323be5704069403b815627fc1c180df020600ec4da90b9250e276c4fa84a3021219fc39f83b1142100ee055808501d2039c13b89ff0706037c44781870fe614ac13883a113b64d1c05880b701661ebc3d887b50c0e1d6c39e884d01f2002401d89f5056e043c1e8403b872a007c01d8462810b27fc05580df13ce0c8c04289b5036245ac3d787b50fb21cf441380f9017f279c05580df0efa42a416d80be810b0c8c4f383830156037c4478103217220343be864f13b60abc90b8d4f18d23b943c5878f05de03cc042808d23ba1e143ea82bb26ca093405f86110c12076415a82d086470c64081847b0efa193c80582af217226d40d88f1a8157040c05589db217226d40d88319129e279c3be87d08157090c18c894f13ce0abc3be80aa84c30b1415c8d4484070d3c179820284af02245d08d0504ba098412b83c116ed0c467bd808e847f08fc25d84b71d490bfe6c882f31add09061798d08844f010ca5b4223844638841798e2684470ae41618e22841f06b406341c19a160ae4684417b817620420bac1731bc20ae46ef417385860bcc6ee415f80e2031a025c04b08ae4792056c52d09164cac056851482a735f425b8da080cb)))) (q (q (ReplayFast.packedGroup 6 0x38a413d909681bb045c0f680dc84a30bcc812417f817605fa127c6af029e19ca100c7130ee20802017c1290a1e14149c785ff099a00bc080423d8d7e134211ac235047a415a00cc0110032025a126c24d05720bcc734424d9cce0b0c73242479cba0ae472f42418586409211ec2b920e508d616182f320950836093820d002211c2104c48b041108ce05d94ca846304a48d8422fa04e0ae4817422d9ff20ae47f5414f8b4a256c3674017829e005a0c5c18b002d017e02f8016828b051400b410d821a005a115c36d002d08361ae80168413485400b420787c2005a056c0ad002d06e60dc801683bf077c00b41fba292005a0fbd18b002d07d63ee801683e7122400b41f1909e005a0f6c2e7002d07ae2188016826f04dc00b41d9a70e005a0c4c189002d074e3748016839724c400b41c7877a005a0e2cb7d002d06f6a1780168377081c00b41b38e22005a0d5c94f002d068648a8016833757bc00b4197abd6005a0cad049002d061e917801682e34c2c00b416ba6c2005a0aacf4f002d04f691880168263159400b412da3ce005a095c62b002d04a62a38016824f14b400b41258a96005a090c47b002d04663858016822f158c00b41118abe005a087c55d002d04062ad801681f7156400b40f58aae005a075c52f002d038678582b91dfd02e614d82f31a890296092801680a3005c2a388c10d7e0a02016c57124e1001e2838197014a014400b850d0a261444283855f031602ec1a8815103121b6436b856f0d8e1b041a9802d01de001c26580c701721d2c070800b0a26143428385111c262fac16c8c9e81c3502c1da8866800f054436c86d5081e500c950800717622eac1d58b9c800f05440708949000e1c0c40a8819230a490c0758877063621ea075c0330e12023c12180570566311a070cc8b06fe32da016c0170a1a144c288818b001600b420792a10f82032c1bf8951191500b628685110996031c05c874b04422544016887e80a3005c052850d0a261444283855f031601440c2841d28d101460528185002e143428985110a0e157c0c586d70db215bc052818906de105c20e8091048e014436880e12732031a070c0e101d61a84077ca1d04122a72075c1f302560fcc0de40e190d231ec64581bb196e0b541f9849b0d9a3142028c0170a1a141c2af86b900a102e664c84b71971014628685110996031c00b813705620142052c0a5048e005c28685070abe029400583732ab1029600b85130a221434283855f0312040c05280e102ce05ac5d040a5802e144c288850d0a0e157c0c4810303161b5c36a841d28d202e405290f5100606dc0aa8bdf184e17ec61282d90639029600b800b06ea0dbc13980a5241502e631380eb0c7e02e40d5811117bd03ae611816717e103865ef81711739035e25b80c681a304c43f140cd885203d2065c86f0c422ec205fc283002d02ce0d68ffa810b02141308fe8814f541436580838006020c4b340938d965754042c261002a351a041c211043a34ba031d08b058a3682014c19304220d22013c29b1ff5005e04180930e1a0214373807d0052057c00b81b10242009c1b883832a9a14ac1d0901f268e0cf43d886770c0a1d6ca0980b12b222f64199402781260214041870d0dce01f40af801703620484014802700c65534295813d03660ebc075901f268e039423e867705ae1814118873e804f024c04280830e1a1b9c03e815f002e031c0d8833b07461ec4866875b0f5e1e5c1c182b7030e438c9f394410a562134a0981c50ea219ec33e8607022e043c05980a70252035c38e8027046a1a5c13f40a7822e19f433d82b70706061c3a887ed038e1a5c2b540838126021406380830e1a02fc05382ed0be2004c0968016817f00a40db812102a2004c05f4083810a031c0db812102320e94176808301a21ec43c980290196004c0a88017017e516425340cb875e048407580cb059e42e41814083836e048408c83a50f62433404280c70106049c9b5813c810706dc0908119074a1ec404280c701a2040486687af2196065409e838d019a09ac1c184a127621a4434994730c5a032c1a580ef0a6a0bec1be819b01620e943da88270e7a196432d873f01f6181c2c780e1010607da0cac1b702420464a3240d1836e048400980d082df463438141698ece023a0b2c29b1a91058e14d801520c5051e818823b2049051603481ca827b00a41b040eb80520dea069c0e7292900a607580130051033613594370419032e00b885101a1021603780ea807743a431b911e8027021401d8121002501566978003266e084402a8d42818b1374360804383ea07aa009c0850086045401d90b90026046404982b31db20d5436093a30062031c25d84b71cea3b7403b880b01d5004e02190b9002602160218169008614dc0cb80432172152c29b836329ee069403380cd23cd019e3298043822a010c14393830087040c042804300ce509c09e404382060464042804306aa52aa021c1030232034c04280431db203146838089028d03163b193970ff1010e1c880d3010a040c0218145028e032c159808917424e8c0638391018a0c5c12b81f110d5051e0b181470197032c159414783e2051a0b1c0c50565051e93d90bd0545010e3b18043256606820a2c0852a0d034e069915f00ce0214081813d8566189c6828ee301120fd2069c0850206) (ReplayFast.packedGroup 6 0x43a0cdcedd05863b82035c06b1a1e0b1478640c3a55e0d4c0314037806e063408e8739018505c609281c6812b049438780950346006c0ef400786d2001a03fc1cf00fe05da091c0eb0221034e2be85790435033e06e93ef010900d60eb80eb024607cc0b880318d5e005c0cd806f03ae04a436582b1056642e40fb81c100620e5408080d30afe033c332825f006907de84f92f3034507ce0eb81dd824601bc066925905620774443810985660ac411b812907d20e5408480d30afe053406783550e5a013a0eec6d107e215840aa412383ba033409192590d8e0ac41598d1904120b941ca825a83bb1b24362824f25e606620ebc233013506fe0f581f68213042432741b38a56149c53c40ed81da0a6c09a410b88c2042a0bccea705e63a7a0a4cdc919b237b437a8daa828704f40408127025904f6075812c821709146904109852a06aa080c28d035503de0d181a5072a51da078cce905863392076ccf905e633ea043c013036206dc4d040678562037202dc435086e01841f6802a80a304a4080401d85660c4c158401180b603fc39083c4801b00741628011001a41d200ecd81001b0044085800d002203da006c011003a003435f82c52109003600e82c50022019c026800d00a206ec06384bb1d52232c7e18259089a021c36586c90365021e7358c9b20661fc4043908080cf00741628011001a01440dd80c709763aa47bb80f101da019cae040f1842608747e183df206503b624b8e6b01da050c84040ed9936021e09291b080a30b141338f7700a24204033c6c52109014673581490cc20234105401d8022042c00e86cb1b3100766ad95f900a201f400e86371b25014600880f7021607742268bb31aea019c011c207041d0076008810b01ee4bec68881dd01d605ac32780ed052a111a008c01d00220ee4084401d8ba20bdc9798154802300440df81d700a24964078813d1f92070c02b8023010e0a4c10b901104ce007474e81971cda37ac91b92e90e2a1d3c98d85b91d5e38a412b800d060e03fc0508200804749647e480eb211a11340c7800d00464ba406384bb1d5d008e25a81290a2a1304757830700461dcc91992c11cd904f60788011037e075caef914d001e564c103844d027903c60df90610ba24bcc75095df096a014492c8fbb002203ac0eb80f1098a00342f785a920ca3dbc330821302f103c6094821b086a4e3c4ad8060802306fc0eb801108fe4162008c57b025207cc008800f22de03c42b883d92362065a0ebccb3191a169c0ff4051837e35a46c485a70ba201449ff83dc80a3169c5d995df229a003c9388207089a01420dfc5e3053635a45d98d8103ae3654675820d01d611340c79259001a34ec11784b5025206fc28a82930982164c67e420d8b620dac1ee8011001e15ec078823083af36045d981d7001a063c2ed931b22de003c0f9418f81d611340c741d79b022ecc2f18661041a03ac22692591a7608bc25a8129037e145414984c103ae33f2117c0c725d212ec67e420d8bc609646938521092e4964149820b19d500b601682f683f307e46bd82c31b1d07e6162829b20fd075e330817882c70494365811082b311bc7f8402782b20b1401341599a8e0b0c6a5412382c60bfa018c0310572048a071c24104a1037605c8fed002a352a060cd63096e35b201cc03905360054780406b853601aa05bc0c7016e057c06e81ed018103760d682e9016e08d40c8812521c2038425e8fbf0d961afc1179079060206c453040c1846a049c41f407f80fe15ec000848b0252049c28a80c107ba003c106407f80fe0f6404083db0ae24ffc0bb40b782060bb40638129016e037411a40b7825202dc0bb8081024e08e205bc05100fd006605b847f01d606f436586c5016e03d415980e304860ac42e685cf28e611fc00c85d30afa178c8708395026e221c0d287ef28ae031c033827504b606b40a3c887018e04dc3f7843d028e07040188159006b18cc01a414785d204ac0f08a2503620bf2095c10d066e051c7af81f91cbd04361a28341166d02de00c85d30b9e15f408b81ed23d2057c06386c50d960ac41598125025a0e5409b812b01d60694a2b806704ea08bc1af825b000a1c8c0778211096e3efa033c23b030900c609180151aed006600c803100ce075c0c280b70219075e02380fb817652fa033c01900621b2c031c185008e52fa00cc5cf047e00c400c82610ba6173404d8bb91a7e0ac403380fb01ea1b2c0318d5f089a0844695839501a61fac87f919a83970bb4063406781363682018c23f08fe173c130805d0136173403394730466057c05b86c5018e00c415882e9026e1fbc01ac1b10c6e29fa00cc261047e17342e7801900ce017401a8167816e11fa01ad4730d8a0ac423f809b046600d20acc13f006b00d417480c680cf056483540358532078200cc23f006a03d413080670032026c023891105d5019e97d85cf19b200c46768067031a059c36581851341018e88d8262806b08fc23f823f25f617342e78455001a072c2e985cd0b9e3f6485180631bee24440eb80351c59072e0e580631f2e026c11d828524ee08cc39842618b9e08fc162801520a64bec1308de284c7044436581dc847f173c83c82c50572361482e823b254e06ec0638069047d098607980308483090415c902884830f8c15f824084a3094481842579f92)) (q (ReplayFast.packedGroup 6 0xacc22b93c912220b1c00e405f84160acc0df826503d607ea02ec00309ba08746a384b919ed016e6a384b71aa5015e09e80310016048402b805b00ba031c31c8141096604840cc803501250176005803100b6015c090802500be01740188121004a002c02b805b00be0304038801728e6178c0cc86cb0d8a012409d84b301260ac41598019057204dc12182370db6051a02fc1ad002a3da410e8213204a0f7c7db405b81d6058c0c1405781d6058c09085a70bde174c00c80828063002c018805702ee115c0664057806203ac01b817a806305c4005800d0176018c0718029003600c410f82191e7a0afc79d403186b608447e082b91f71003600681770242009c00dc101056100360bb8121019a1154006810b058a0b0c6928cd50496009c15993b706f206b40bb812102160b141618d2500360334226815101d6031c094866b0f82076c078402f957a29fa00dc0cb12a221a41098c50801f03ac03085ed1ecd002e0b88057006200bc00592591f5e3e840e780670566097c12e8469006a45c4974801b001e0e7a005c0571f5e00c401781cf00ce016c005805f006a019c11b814a80bf079427f81e28017019c00582e129be0acc06e405b801649648b887150e9e48dc3e2800f060a15c415994df03d1015e018802f24b2015c79f931b25d2031c076813509760bcc14d8d6c80af00c401781d703ba075c018802f01b900c601792592bbe046c2e885ef0b52015c05385a5025203ac018811080af00bc9f781be805f3e3c02b805f00b601b4075846721de01dc017874e80db0004054874f025203ac0f6851480b7501c22690ef001e1d3c103927100de449202bc057123a496402d806d00f24c6c97480c7026a0a6c160821505e234aa03cd259123a115c22a844d01d604a415982c7276e0d941b4851503a234641cd82dd06a901b602d844d00ae002c0ca82070e2a496415883950039016e02b805b00da16d440d81c480db247492c845280b7247492c91af08a5015e48e805b08aa015a02dc05b23e201b448e92591f424bfc03c8195009a079c2b380b503ea065c284871525d206a203cc91d24b24cda036d259123a16d499b405b80b615cc3a785d700de192202dd0ef001e006c3a7812924b2247429c927100b6340a02fc5ad0409015e0b2900680a710940c8403381e63742004c5e302a200a4004805300be01b403c81cf011e026400193370b2a00cc02b8f9e81331e540268e6f06a6493c0cb81ff0301023e0048049254101e604780290012017c207807900da05447d4840b1fed023e014800900be103c03c806d00a6054404c85d70d3e023c32a8ff108163e9204cc0090132455c94e807702a9026604c86c1001200a491684c102f902660148392811f3fbc2058fa280f34a8403c85df24de0894955406d80520544004805f00da35141d58ce080db103c6a4405f80a600a423f816480a700a40b8805302ca115400680090b02496422b85e300be2e9c669818f00da1e5442092cc80db00a4001826f266e092c549811509c642f202fc1710535015e2e0805706221c0a029c5e3017204840e74037824204b2004c009005200dc1c9813f26bd00de004928d025212d401485e3004e03340a8803706a61e54001859506621f4c40c8053266e017c281811080a71c0c2df9004806f00a40c240098052178c0bb80cd00121e5406181948013031c2f180290006002499b82211a8e12e425b8cf707e6354a004c00302be00a42f18027019a05dc0a88037048601b46a380330e121dac921808f0012014c6e6804b1c3101b62ca80290bc6009c0a8805900da1c2401e8ce080db16fc0b74059806601640b48708806f057c00180290bc6009c0bb812102a203640d78cd328163732014c06d0052026401b80bb0412105c059809f032502ce7fd8e4f07763fa204fc06d005202640e080370122054404f8fed1ca6127405987e7062902ce01f91470e8e0cb42c685a10b323d4480881e904d20b2408e8dd0813f12dc038806d005202640e0817f006e02ec10481210122027c7268ff507e63e6c10c8137024a02cc9ae8dcb031a288c8f68a1a81670e640ce864f02b2385a04fc099096e05fc01b8151077639641f98e492106205c8ba83150936395c35c8e5a813302ec014806d02a20802036c037083a104c7fc80910466031c25a84b7201a012409681f10d6e04c201bc02900da08cc06381431e7e02cc01482331e7e080c22684572792011c06380eb01760ba41618c611fba393c7fe8dcd02fe01a40cd900501ea0624082802b013e00dc04c84a51039026605d80290da100de01b85d51ffd00de630843d0132400416b8615006d050e05d802902860822036c0bb005208cc23f900704120b0c02383dd1ff215c40364029817600a40c9d4cb018d00a625a88210052010c13c82968053083405d8063041a12d441080291fd212dc7fa86bf039100a6024820d057212d441084bd069212f425a88211dba02ec1068193045a01a40388279012e05ec801804508da0c040018029143d083625a882108423fe425b81170d7e4032105c41f028508267f590071fbe0eec72842019fb63f841d58e4a83ff01dc0968445026107de1cd82b2826b04d425d8d8f1f9a084c7c541f381d6043a0efc0dd20263fb41bf8d4a838338cc77083bb1db5030e061812706a6506c9578185083a) (q (ReplayFast.packedGroup 6 0x6dc00780130206532c01b80310309004e09280eb038e043c974813f006a021a007c125004e03dc0d181a507d206dc039836f0206071c01b870f229a003c03340018026049485e8001003e00b403e804914ce0e0c1ff8a7901d6071c0018023030900b6092801f005a29e40e3808b00aa299c1a184870e82037c0d58a4c805b4dac020885303561cf406f879e803f04649898eea800342f402381250002071c00f82b1005a06ac06f8289052a00fc0ec852b288223cc57e8b4d06f254240ad8abf0112121a00fc1250002071c775811900a206ac3f580df01ce00fc295944104e223cc57e80b1003e2d32023c125217a00040e3807d009200c40238eeb1a0a046402881ab026e037c01f87990a56510480f83a115fa00543d889b9009a3b6a028c64f008211047724047856204940188049038e06ac09b810101be0a5401f81d90f3206cc80f8677157e073402685fb095e2e2a018c091005204dc15840018006000403e94cb006e061401180eb024e11fc04080e080470494014807b0006532c01b8027009205ac088810f08fe008c1c4806508ae113409b8139055e2c6c05783a101be1ca2011c00300321b14031869d0dfe05ec2fd822900622b12000c125000600b40a8808b004611fc075804702d6014468382ed04a60d0c0b080c7274600041408b6e80a30494045815100a20fa40d580df090e03e41a1873b0eb6228c0298055a746072a029c125028a2dba028c1250116054440681a703460e041c8814507421ec43da875b0e7a228c07c80e51655008e0018022808f04940758111038e1afc02385612b7d011e09280eb021e071c0358389089a011c28a870f012a130c0d140399aaa03cc6eb40338066352a000c12501d6043c000806b0072130407e4041824a0ffc1c082ad0f02069a01fc1b1049100561bf8014807b05fc0be402d800e307a015c0070341009e0bf8182804738e40b68ef0802f367425b8d78801f51dcac480ad0059003600490068007005c0118003001e05da001c00f007a06ac23f8023002e033422b8455000601343ca85b503ce035414887e08007008c00b80cd08ae1154013800d000601c42ba8583007e4edc14680410216028c3e781f9029a035a013c023002e0334226845501d600040358027024a044436080eb051a0a4414a82890566178422d90b901d2039c87f802b07aa0f5c0309599018e010e17481b1144901060fb8354807b008c00b803c807f115438c403d8562009a011c023006f1c549748154804b0b6467340238046075c16e4023804600940eb806f002e0ce401a925908fe00dc08480dc806f11fc0eb844d007a00dc0ab403d80fa151431b8087221100de09484c1031500d609480d3000611fa012c12903e6005c0eb807e8047075c0948017024611fc03f40178d96059c08b40119b3e366c677849f03c1002e066800f0016038a007c0bb0135002e11a82030016093406382e9035a4134007835b0b4200443b591890e3e0102008c2d31bf2227a007d04d007e0334823940f008a3f0483e82b31e72025c0e1859904ba088c0348175014205e421f801080170ce400580cd049a0bcc1618017001e3da200bc2c3018e0ba406686fd05a600f43b48749023e03fc0bc8069071204749f58172801f01140fe400b819a054404d400380ae002c00b812102ee014c2d385eb01d6000c01280bd0d96003c06480230ade222432783cb017e04941ca845f006a031c04e8050806b05dc2b786d9096a0fdc082810724e600da012c17700a60acc09780a68007005c00181b9018d000e005801700ae04840bb8053004a0f2c01a83f300ea231c02182b300b6000c10e8fde8087005c090805700ea075400581770bd60fcc02985a7004a0f2c00780c904a900d6005801700ae04840bb8053004a15bc01180eb006a2224327828f006f05dc029805d0086067c3ca4035856604bc02e40258d9602f2011c1d3002f008c00b8057004a00dc005808d00f201f4041806d00be002c02b8023004a00dc00b808d00f201f4041806d09a206ec25a80350b4e0654ac985ef0ba6015415882b3046e090c219814d0d1e03441aa8d5d1a3a076c6714083818e06b431b8d7680f3072c046805700460094005806d00be002c02b8023004a13440dd8037006a169c0ca95930bde174c02a82b1056608dc219814d06aa1aca01ac057001600d4042406d80ae03ac0c38455006a033a02fc05f00a5008e184808d001600dc02b8177019a115422b807100da11345d880231ae501c6159802680db03340bb8195276e0de404680f1061201b48fa8d8c80db03340bb81951a4a0b6424f80ab13dd017e0dd91e92b42057202bc037027a048404d403781d600dc018404380a2031c165804280a308f402840318062002c02b8f3900be03342d486750bde01b4049819880db006406640578062015c02fc7950186099a02bc0310016015c036805f019a16a433a85ef00320a82036c00b0062005c066805f808a03ea02bc2b100520212018c03100ae017c02484bc80bf015c01480570062002c02f8121003a006437f401d8242005c03682b104f202941598237048608cc0af80c70176178c075843d003a52dc11381bd0866036c362807905d201c4123802f1dda06346ec407985d201240864071809202ec15c82e9025500760908017056600740bd82c680db) (ReplayFast.packedGroup 4 0x40018005024a001c03e8103038e00ec1848086800f22a40928007013500160018001001200c40bd8005006200a4a6580c7022a52fc00d8063008a002c00c85ef0dfe053c2d284af001a11fc00e8042801b071405b4009830a000e0928001000a0ce400181c7001a045405d800901ee068c1f4822b23ca0ac406380c500710026000800d06a602ec08a815100060ce4002813f018e0024158801b04ee06ac1ca8137052a0b7c0ec8011001e1b1c365842902ee012c0098017002a127c0d8802e802b339425b8cec802703cc0a484b71b4a378437a8dc6801f0acc12180030002001408b815301e6003c20d86c90026422400a905480270ed483880152149003e06685bb0f2a012c007401185620764159824300060ce400286c1079a1af4193802b0b76096c939801101e6003e6f28def00b23712004c0bb02a20ce4004800f0d820f3480b400f8002001413686cb1a963fec1da9014801b04940018007838e07ba002c125001e000c0e38005007a07ba002c12500ee003c00181c7036e040c09f80bb06a604cc93791570afa15c42f58275002600141588009001a405c20786c703bd00160928115038e06ac1ca81372252096c00281b5000e49ca002c04f081e0f3c22980050d1e03bc010811301e60092009c11501b20acc0048032801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34922 : (runProg 6 (evenMask 217) (s34922,get4 s34922 0) p34922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h32 h39 h44 h56 h62 h64 h72 h74 h79 h80 h84 h96 h103 h108 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u32 (R u29 Z1504 29) 32) 62)
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s34922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R Z7657 u24 24),(R u1 Z3 1)⟩,⟨Z962,Z5014,Z962,Z962⟩,⟨(R u44 Z1826 44),Z6256,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2720 113),(R (R Z7070 u24 24) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z148 8),Z4087,Z7788,(R u8 Z148 8)⟩,⟨(R Z1171 u24 24),Z5178,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6524,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z2970 u60 60),(R Z7308 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z429,Z4350,Z429,Z429⟩,⟨Z1369,Z5489,Z1369,Z1369⟩,⟨(R u109 Z2313 109),(R Z6779 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3258,(R Z7447 u80 80),Z3258,Z3258⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4652,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1553,Z5773,Z1553,Z1553⟩,⟨(R u113 Z2514 113),(R Z6858 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3525,(R Z7543 u40 40),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R (R Z7686 u24 24) u64 64),(R u65 Z28 65)⟩,⟨Z1005,(R Z5078 u84 84),Z1005,Z1005⟩,⟨Z1863,(R Z6328 u80 80),Z1863,Z1863⟩,⟨(R (R Z2781 u120 120) u126 126),Z7128,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z195 1),Z4140,(R Z7848 u64 64),(R u1 Z195 1)⟩,⟨Z1197,(R Z5346 u84 84),Z1197,Z1197⟩,⟨Z2156,Z6596,Z2156,Z2156⟩,⟨(R Z3024 u60 60),Z7357,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z485,Z4441,Z485,Z485⟩,⟨Z1395,Z5550,Z1395,Z1395⟩,⟨(R u45 Z2334 45),Z6797,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3327,(R (R (R Z7467 u40 40) u64 64) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4905 u84 84),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),(R Z5972 u80 80),(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64)⟩,⟨(R u49 Z2532 49),(R Z6883 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3585,(R Z7572 u24 24),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3856,Z7718,(R u1 Z45 1)⟩,⟨Z1091,Z5103,Z1091,Z1091⟩,⟨(R Z1945 u40 40),Z6392,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u39 Z2804 39),(R (R (R Z7201 u64 64) u74 74) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z267,Z4170,Z267,Z267⟩,⟨(R u93 Z1287 93),(R Z5397 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2230,Z6684,Z2230,Z2230⟩,⟨(R u124 Z3085 124),(R Z7409 u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z547,Z4490,Z547,Z547⟩,⟨(R u32 Z1418 32),Z5611,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6817 u64 64),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3399,Z7495,Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4943 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z6052,Z1735,Z1735⟩,⟨(R u49 Z2579 49),(R Z6947 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3637,Z7599,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,Z7754,(R u1 Z102 1)⟩,⟨Z1135,Z5131,Z1135,Z1135⟩,⟨Z1971,(R Z6460 u24 24),Z1971,Z1971⟩,⟨(R u49 Z2895 49),(R (R Z7240 u40 40) u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u8 Z303 8),(R Z4286 u84 84),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1335,Z5438,Z1335,Z1335⟩,⟨(R u44 Z2253 44),(R (R Z6752 u24 24) u74 74),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R Z7428 u24 24) u80 80),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u44 Z575 44),Z4572,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R (R (R u29 Z1483 29) u30 30) u61 61),Z5667,(R (R (R u29 Z1483 29) u30 30) u61 61),(R (R (R u29 Z1483 29) u30 30) u61 61)⟩,⟨(R Z2485 u80 80),(R Z6838 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3456,(R Z7514 u40 40),Z3456,Z3456⟩⟩,⟨⟨Z928,Z4970,Z928,Z928⟩,⟨Z1763,(R Z6180 u74 74),Z1763,Z1763⟩,⟨Z2626,Z7003,Z2626,Z2626⟩,⟨Z3688,(R Z7637 u24 24),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3767,(R (R Z7662 u24 24) u40 40),(R u1 Z10 1)⟩,⟨(R Z984 u84 84),Z5023,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u44 Z1833 44),Z6280,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u56 Z2738 56),(R Z7076 u80 80),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u8 Z158 8),Z4098,(R Z7795 u64 64),(R u8 Z158 8)⟩,⟨Z1177,(R Z5315 u84 84),Z1177,Z1177⟩,⟨(R u45 Z2096 45),(R Z6540 u40 40),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z2987 124),(R Z7320 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4368,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1381,Z5502,Z1381,Z1381⟩,⟨(R u109 Z2318 109),(R Z6783 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3263,(R (R Z7452 u64 64) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4670,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1564 29),Z5797,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z6869,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3536,Z7554,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,Z7691,(R u65 Z32 65)⟩,⟨(R Z1014 u24 24),(R Z5083 u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1868 u108 108),(R Z6341 u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2785 u126 126),Z7158,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z227 65),Z4150,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R Z5357 u84 84),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R Z2183 u108 108),(R Z6616 u40 40),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3030 124),Z7365,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z532,Z4448,Z532,Z532⟩,⟨Z1403,Z5567,Z1403,Z1403⟩,⟨(R u45 Z2338 45),Z6803,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3337,(R Z7481 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4909,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5988,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6911 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3595,(R (R Z7577 u24 24) u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R Z7731 u64 64),(R u65 Z67 65)⟩,⟨Z1105,Z5109,Z1105,Z1105⟩,⟨Z1949,Z6408,Z1949,Z1949⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7215 u24 24) u74 74),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z283,Z4187,Z283,Z283⟩,⟨Z1307,(R Z5407 u84 84),Z1307,Z1307⟩,⟨Z2235,Z6696,Z2235,Z2235⟩,⟨(R u124 Z3093 124),(R Z7413 u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4496,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1430 32),Z5619,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u109 Z2411 109),(R (R Z6821 u24 24) u40 40),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3417,(R Z7501 u24 24),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4951 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1750,(R Z6072 u40 40),Z1750,Z1750⟩,⟨(R u49 Z2590 49),Z6969,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3644,Z7618,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,(R Z7762 u64 64),(R u65 Z116 65)⟩,⟨Z1140,Z5148,Z1140,Z1140⟩,⟨Z1975,(R Z6477 u24 24),Z1975,Z1975⟩,⟨(R u113 Z2921 113),(R Z7259 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4296 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1346,Z5448,Z1346,Z1346⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z6758 u74 74),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7432 u24 24) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z579,Z4595,Z579,Z579⟩,⟨(R u93 Z1488 93),Z5675,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2492 49),Z6843,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3493,Z7522,Z3493,Z3493⟩⟩,⟨⟨(R Z933 u84 84),Z4979,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u39 Z1784 39),(R Z6196 u74 74),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R Z2652 u60 60),(R (R Z7015 u40 40) u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3729,(R Z7643 u24 24),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R Z7673 u24 24),(R u65 Z20 65)⟩,⟨Z991,Z5041,Z991,Z991⟩,⟨Z1847,(R Z6296 u80 80),Z1847,Z1847⟩,⟨(R u56 Z2747 56),(R Z7083 u24 24),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z182,Z4118,(R (R Z7811 u40 40) u64 64),Z182⟩,⟨Z1182,(R Z5322 u84 84),Z1182,Z1182⟩,⟨(R u109 Z2121 109),Z6560,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,(R Z7334 u24 24),Z2999,Z2999⟩⟩,⟨⟨Z471,Z4418,Z471,Z471⟩,⟨Z1385,Z5516,Z1385,Z1385⟩,⟨(R u109 Z2323 109),(R Z6788 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3318,(R Z7457 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z695 u30 30),Z4675,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5810,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2524 49),(R Z6873 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3543,(R Z7560 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3843,Z7699,(R u1 Z37 1)⟩,⟨(R u29 Z1056 29),Z5090,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6356 u24 24),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2791 56),(R (R Z7189 u74 74) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z247,Z4156,Z247,Z247⟩,⟨(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R Z5375 u84 84),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R Z2187 u74 74),(R (R Z6628 u40 40) u64 64),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u124 Z3034 124),Z7390,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z537 u15 15),Z4452,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1409,Z5580,Z1409,Z1409⟩,⟨(R u109 Z2359 109),Z6807,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3352,(R Z7486 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u32 (R u8 Z791 8) 32),Z4915,(R u32 (R u8 Z791 8) 32),(R u32 (R u8 Z791 8) 32)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6008,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z6934 u24 24) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3615,Z7583,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3876,Z7737,Z88⟩,⟨(R (R Z1119 u24 24) u30 30),Z5117,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z1957,Z6428,Z1957,Z1957⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R (R Z7230 u24 24) u40 40) u74 74),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z293,(R Z4262 u84 84),Z293,Z293⟩,⟨Z1317,Z5424,Z1317,Z1317⟩,⟨(R Z2239 u108 108),(R Z6712 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7418 u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z565,Z4556,Z565,Z565⟩,⟨(R u124 Z1449 124),Z5633,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z6826 u24 24),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3427,(R Z7506 u24 24),Z3427,Z3427⟩⟩,⟨⟨Z883,Z4956,Z883,Z883⟩,⟨Z1754,Z6108,Z1754,Z1754⟩,⟨(R u113 Z2604 113),(R Z6976 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3672,Z7625,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4062,(R Z7768 u64 64),(R u65 Z126 65)⟩,⟨Z1145,Z5156,Z1145,Z1145⟩,⟨(R (R u39 Z1998 39) u40 40),(R (R Z6489 u24 24) u64 64),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u113 Z2934 113),(R (R Z7286 u64 64) u74 74),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z358 8),Z4318,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R Z1356 u74 74),Z5467,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z6764 u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R Z3237 u61 61),(R (R Z7436 u40 40) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u44 Z583 44),Z4601,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u93 Z1493 93),Z5693,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R Z6848 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3500,(R Z7530 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z944,Z4985,Z944,Z944⟩,⟨(R Z1813 u103 103),(R Z6216 u74 74),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2681,Z7029,Z2681,Z2681⟩,⟨Z3735,(R Z7648 u24 24),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R Z7678 u24 24),(R u65 Z24 65)⟩,⟨Z998,(R Z5073 u84 84),Z998,Z998⟩,⟨Z1854,(R Z6308 u80 80),Z1854,Z1854⟩,⟨(R u62 Z2751 62),(R Z7109 u24 24),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4128 u84 84),Z7835,(R Z191 u84 84)⟩,⟨Z1190,(R Z5340 u84 84),Z1190,Z1190⟩,⟨Z2144,Z6580,Z2144,Z2144⟩,⟨(R Z3020 u60 60),(R (R Z7342 u24 24) u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z478,Z4424,Z478,Z478⟩,⟨Z1391,Z5527,Z1391,Z1391⟩,⟨(R u45 Z2330 45),Z6793,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3323,(R (R Z7463 u40 40) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4705,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5856,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2528 49),(R Z6877 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3574,(R Z7567 u24 24),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3850,(R Z7706 u40 40),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),Z5096,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1917 109),(R Z6372 u40 40),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2796 56),(R (R (R Z7194 u40 40) u74 74) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u8 Z259 8),Z4166,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u29 Z1260 29),(R Z5383 u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u44 Z2198 44),Z6668,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3079 124),(R Z7402 u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z542,Z4479,Z542,Z542⟩,⟨Z1413,Z5592,Z1413,Z1413⟩,⟨Z2382,Z6812,Z2382,Z2382⟩,⟨Z3376,Z7490,Z3376,Z3376⟩⟩,⟨⟨(R u8 Z795 8),(R Z4938 u84 84),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1712,Z6024,Z1712,Z1712⟩,⟨Z2575,(R Z6941 u80 80),Z2575,Z2575⟩,⟨Z3619,Z7591,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R Z7743 u40 40),(R u1 Z92 1)⟩,⟨Z1125,Z5122,Z1125,Z1125⟩,⟨Z1964,Z6444,Z1964,Z1964⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R Z7236 u24 24) u74 74),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4275 u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1327,Z5433,Z1327,Z1327⟩,⟨(R u44 Z2246 44),Z6729,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7423 u24 24) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z570,Z4566,Z570,Z570⟩,⟨(R u29 Z1474 29),Z5646,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2475,Z6833,Z2475,Z2475⟩,⟨Z3451,(R Z7510 u24 24),Z3451,Z3451⟩⟩,⟨⟨Z907,Z4961,Z907,Z907⟩,⟨Z1759,(R Z6140 u40 40),Z1759,Z1759⟩,⟨(R u113 Z2614 113),Z6982,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3680,(R Z7632 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4074,(R Z7774 u40 40),(R u65 Z130 65)⟩,⟨Z1165,Z5164,Z1165,Z1165⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z6504 u40 40),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u62 Z2952 62),(R (R Z7299 u40 40) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u24 24) u40 40),Z4342,(R (R (R u8 Z378 8) u24 24) u40 40),(R (R (R u8 Z378 8) u24 24) u40 40)⟩,⟨Z1360,Z5475,Z1360,Z1360⟩,⟨(R u45 Z2303 45),Z6769,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3245,(R Z7442 u80 80),Z3245,Z3245⟩⟩,⟨⟨Z599,Z4618,Z599,Z599⟩,⟨(R u93 Z1531 93),Z5756,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z6853,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3512,(R Z7538 u64 64),Z3512,Z3512⟩⟩,⟨⟨Z957,Z4993,Z957,Z957⟩,⟨Z1818,(R (R Z6232 u64 64) u74 74),Z1818,Z1818⟩,⟨(R u113 Z2708 113),(R (R Z7038 u74 74) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3756,(R (R Z7652 u24 24) u40 40),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R Z7658 u24 24),(R u1 Z5 1)⟩,⟨Z979,Z5015,Z979,Z979⟩,⟨(R u44 Z1827 44),Z6260,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2731,(R Z7072 u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z152 8),Z4088,Z7789,(R u8 Z152 8)⟩,⟨(R Z1172 u24 24),Z5182,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6528,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2975 124),(R Z7312 u40 40),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4351,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z5493,Z1370,Z1370⟩,⟨(R u109 Z2314 109),(R Z6780 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3259,(R Z7448 u80 80),Z3259,Z3259⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4654,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u32 (R u29 Z1554 29) 32),Z5778,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u113 Z2515 113),(R Z6860 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3527,(R Z7544 u40 40),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3826,(R (R Z7687 u24 24) u64 64),(R u65 Z29 65)⟩,⟨Z1009,(R Z5079 u84 84),Z1009,Z1009⟩,⟨(R Z1865 u108 108),(R Z6332 u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7131,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z200 1),Z4142,(R Z7851 u64 64),(R u1 Z200 1)⟩,⟨Z1198,(R Z5347 u84 84),Z1198,Z1198⟩,⟨Z2161,(R Z6600 u64 64),Z2161,Z2161⟩,⟨(R u124 Z3026 124),(R Z7361 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z512,Z4442,Z512,Z512⟩,⟨Z1396,Z5553,Z1396,Z1396⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6798 u40 40),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3328,(R Z7477 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4906,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R (R u32 (R Z1631 u24 24) 32) u64 64),Z5976,(R (R u32 (R Z1631 u24 24) 32) u64 64),(R (R u32 (R Z1631 u24 24) 32) u64 64)⟩,⟨(R u113 Z2549 113),Z6896,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3589,(R Z7573 u24 24),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3857,Z7725,(R u65 Z62 65)⟩,⟨Z1095,Z5105,Z1095,Z1095⟩,⟨(R Z1946 u40 40),Z6396,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u39 Z2807 39),(R (R Z7203 u24 24) u74 74),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z272,Z4171,Z272,Z272⟩,⟨(R u93 Z1292 93),(R Z5398 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2231,(R Z6685 u64 64),Z2231,Z2231⟩,⟨(R u124 Z3087 124),(R (R Z7410 u64 64) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z548,Z4492,Z548,Z548⟩,⟨(R u32 Z1419 32),Z5612,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u45 Z2394 45),(R Z6818 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3403,Z7496,Z3403,Z3403⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4945 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,(R Z6056 u24 24),Z1736,Z1736⟩,⟨(R u49 Z2587 49),(R Z6951 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3639,Z7600,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3886,(R Z7758 u64 64),(R u1 Z103 1)⟩,⟨Z1136,Z5132,Z1136,Z1136⟩,⟨Z1972,(R (R Z6464 u24 24) u40 40),Z1972,Z1972⟩,⟨(R u49 Z2902 49),(R (R Z7247 u64 64) u74 74),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),(R Z4288 u84 84),(R u39 (R u8 Z307 8) 39),(R u39 (R u8 Z307 8) 39)⟩,⟨Z1337,Z5442,Z1337,Z1337⟩,⟨(R u44 Z2255 44),(R Z6753 u74 74),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R Z7429 u24 24) u80 80),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z576,Z4587,Z576,Z576⟩,⟨(R u93 Z1484 93),Z5671,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6839,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3458,Z7516,Z3458,Z3458⟩⟩,⟨⟨(R Z930 u84 84),Z4973,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1765,(R Z6184 u74 74),Z1765,Z1765⟩,⟨Z2628,Z7007,Z2628,Z2628⟩,⟨Z3710,(R Z7640 u24 24),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3769,(R (R Z7663 u24 24) u40 40),(R u1 Z11 1)⟩,⟨(R Z985 u84 84),Z5024,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1834,Z6284,Z1834,Z1834⟩,⟨(R u62 Z2742 62),(R Z7077 u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u8 Z159 8),Z4103,(R Z7796 u64 64),(R u8 Z159 8)⟩,⟨Z1179,(R Z5317 u84 84),Z1179,Z1179⟩,⟨(R u109 Z2110 109),Z6548,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2988 124),Z7326,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z460,Z4388,Z460,Z460⟩,⟨Z1382,Z5509,Z1382,Z1382⟩,⟨(R u109 Z2319 109),(R Z6784 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3296 124),(R (R Z7453 u40 40) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z671,Z4671,Z671,Z671⟩,⟨(R u29 Z1566 29),Z5801,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2521 113),Z6870,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3538,Z7555,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,Z7694,(R u65 Z34 65)⟩,⟨(R Z1015 u24 24),(R Z5087 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1869 u108 108),(R Z6344 u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2786 u120 120) u126 126),Z7165,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z4152,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),(R Z5358 u84 84),(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6620 u40 40),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u124 Z3031 124),(R Z7375 u40 40),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z533 u15 15),Z4449,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1406,Z5571,Z1406,Z1406⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6804,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3339,(R (R Z7482 u64 64) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u8 Z788 8),Z4911,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5992,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6915 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3596,Z7578,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R Z7733 u40 40),(R u65 Z68 65)⟩,⟨Z1114,Z5110,Z1114,Z1114⟩,⟨(R Z1950 u40 40),Z6412,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2835 u120 120),(R (R Z7227 u24 24) u74 74),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z290,Z4188,Z290,Z290⟩,⟨Z1309,(R Z5411 u84 84),Z1309,Z1309⟩,⟨(R Z2236 u108 108),(R Z6700 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3096 124),(R Z7414 u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4510,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1437 u60 60),Z5620,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6823 u24 24),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3418,(R Z7502 u24 24),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4952,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1751,Z6080,Z1751,Z1751⟩,⟨(R u49 Z2591 49),(R Z6972 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3647,Z7620,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4051,Z7764,(R u65 Z117 65)⟩,⟨Z1142,Z5150,Z1142,Z1142⟩,⟨Z1976,(R Z6480 u24 24),Z1976,Z1976⟩,⟨(R u113 Z2927 113),(R Z7260 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4310 u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1348,Z5449,Z1348,Z1348⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z6759 u74 74),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7433 u24 24) u64 64) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u44 Z580 44),Z4596,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1489 93),Z5679,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2494 49),Z6844,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3495,(R Z7523 u40 40),Z3495,Z3495⟩⟩,⟨⟨Z934,Z4981,Z934,Z934⟩,⟨Z1789,(R Z6200 u74 74),Z1789,Z1789⟩,⟨(R u124 Z2662 124),Z7022,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3730,(R (R Z7644 u24 24) u40 40),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R Z7675 u24 24),(R u65 Z21 65)⟩,⟨Z992,Z5042,Z992,Z992⟩,⟨Z1848,(R Z6300 u80 80),Z1848,Z1848⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z7087 u40 40),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4119,(R (R Z7814 u40 40) u64 64),(R (R Z188 u72 72) u84 84)⟩,⟨Z1183,(R Z5326 u84 84),Z1183,Z1183⟩,⟨(R u109 Z2122 109),Z6564,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3015,(R (R Z7335 u24 24) u40 40),Z3015,Z3015⟩⟩,⟨⟨Z472,Z4419,Z472,Z472⟩,⟨Z1388,Z5520,Z1388,Z1388⟩,⟨(R u109 Z2325 109),(R Z6790 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,(R Z7459 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z718 u74 74) u77 77) u80 80),Z4690,(R (R (R Z718 u74 74) u77 77) u80 80),(R (R (R Z718 u74 74) u77 77) u80 80)⟩,⟨(R u93 Z1592 93),Z5838,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),Z6874,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3564,(R Z7563 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,Z7700,(R u1 Z38 1)⟩,⟨(R u29 Z1057 29),Z5092,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6360,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u56 Z2792 56),(R (R (R Z7190 u24 24) u74 74) u80 80),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u8 Z249 8),Z4162,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R Z5376 u84 84),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R (R Z2188 u74 74) u108 108),Z6656,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u124 Z3035 124),(R Z7398 u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z538 u15 15),Z4466,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1410,Z5588,Z1410,Z1410⟩,⟨(R u109 Z2360 109),Z6808,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3355,(R (R Z7487 u64 64) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u8 Z792 8),Z4916,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6012,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6935 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3616,Z7585,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3877,Z7739,(R u1 Z89 1)⟩,⟨(R (R Z1121 u24 24) u30 30),Z5118,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z1961,Z6432,Z1961,Z1961⟩,⟨(R Z2839 u103 103),(R (R Z7232 u24 24) u74 74),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4264 u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1321,Z5425,Z1321,Z1321⟩,⟨(R Z2240 u108 108),(R Z6719 u24 24),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7419 u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z567,Z4561,Z567,Z567⟩,⟨(R u124 Z1455 124),Z5637,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2435,(R Z6827 u24 24),Z2435,Z2435⟩,⟨Z3430,(R Z7507 u24 24),Z3430,Z3430⟩⟩,⟨⟨Z894,Z4957,Z894,Z894⟩,⟨Z1755,Z6116,Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R Z6977 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3675,(R Z7626 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4066,(R Z7770 u40 40),(R u65 Z127 65)⟩,⟨Z1146,Z5158,Z1146,Z1146⟩,⟨(R (R u39 Z1999 39) u40 40),(R (R Z6492 u24 24) u64 64),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R u113 Z2939 113),(R Z7294 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u8 Z364 8),Z4320,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R Z1357 u74 74),Z5468,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u45 Z2297 45),Z6765,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3242,(R Z7438 u80 80),Z3242,Z3242⟩⟩,⟨⟨(R u44 Z584 44),Z4602,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u93 Z1495 93),Z5697,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),Z6850,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3503,(R Z7531 u40 40),Z3503,Z3503⟩⟩,⟨⟨Z945,Z4986,Z945,Z945⟩,⟨(R Z1814 u103 103),(R Z6220 u74 74),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2682 49),(R Z7030 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3738,(R Z7649 u24 24),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R Z7680 u24 24),(R u65 Z25 65)⟩,⟨Z999,(R Z5074 u84 84),Z999,Z999⟩,⟨Z1856,(R Z6312 u80 80),Z1856,Z1856⟩,⟨(R u62 Z2754 62),(R (R Z7110 u24 24) u40 40),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4130,Z7844,(R (R Z192 u72 72) u84 84)⟩,⟨Z1193,(R Z5342 u84 84),Z1193,Z1193⟩,⟨(R u44 Z2150 44),Z6584,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3021 u60 60),Z7344,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z481,Z4430,Z481,Z481⟩,⟨Z1392,Z5531,Z1392,Z1392⟩,⟨(R u45 Z2331 45),(R Z6794 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3324,(R (R Z7464 u40 40) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R (R Z722 u74 74) u77 77),Z4706,(R (R Z722 u74 74) u77 77),(R (R Z722 u74 74) u77 77)⟩,⟨(R u32 (R (R Z1627 u24 24) u30 30) 32),Z5956,(R u32 (R (R Z1627 u24 24) u30 30) 32),(R u32 (R (R Z1627 u24 24) u30 30) 32)⟩,⟨(R u49 Z2529 49),(R Z6880 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3575,(R Z7568 u24 24),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3852,(R Z7707 u40 40),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),Z5097,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),Z6380,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7196 u74 74) u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u8 Z261 8),Z4167,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u29 Z1267 29),(R Z5384 u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u44 Z2199 44),(R Z6672 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3080 124),(R (R Z7403 u40 40) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u79 Z543 79),Z4480,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u32 Z1414 32),Z5593,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u45 Z2383 45),Z6813,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3393,Z7491,Z3393,Z3393⟩⟩,⟨⟨(R u32 Z796 32),(R Z4939 u84 84),(R u32 Z796 32),(R u32 Z796 32)⟩,⟨Z1729,(R Z6028 u64 64),Z1729,Z1729⟩,⟨(R u49 Z2576 49),(R Z6943 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3620,Z7592,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3881,(R Z7745 u40 40),(R u1 Z99 1)⟩,⟨Z1132,Z5126,Z1132,Z1132⟩,⟨Z1965,(R Z6448 u64 64),Z1965,Z1965⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R (R Z7237 u24 24) u64 64) u74 74),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z298,(R Z4278 u84 84),Z298,Z298⟩,⟨(R Z1328 u30 30),Z5434,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u44 Z2247 44),Z6743,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u62 Z3175 62),(R (R Z7424 u24 24) u80 80),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R u44 Z572 44),Z4567,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u29 Z1475 29),Z5663,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2482 u108 108),Z6834,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3452,(R (R Z7511 u24 24) u64 64),Z3452,Z3452⟩⟩,⟨⟨Z908,Z4965,Z908,Z908⟩,⟨Z1760,Z6148,Z1760,Z1760⟩,⟨(R u113 Z2615 113),(R Z6991 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3682,(R Z7633 u24 24),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z141,Z4082,(R (R Z7775 u40 40) u64 64),Z141⟩,⟨Z1167,Z5172,Z1167,Z1167⟩,⟨Z2067,Z6512,Z2067,Z2067⟩,⟨(R u62 Z2953 62),(R Z7305 u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u24 24) u40 40),Z4344,(R (R (R u8 Z379 8) u24 24) u40 40),(R (R (R u8 Z379 8) u24 24) u40 40)⟩,⟨Z1362,Z5476,Z1362,Z1362⟩,⟨(R u45 Z2305 45),Z6773,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3246,(R (R Z7443 u64 64) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4619,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u93 Z1532 93),Z5760,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),Z6854,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3517,(R Z7540 u40 40),Z3517,Z3517⟩⟩,⟨⟨Z958,Z4995,Z958,Z958⟩,⟨(R u44 Z1820 44),Z6240,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2713 113),(R Z7053 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3758,(R Z7654 u24 24),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3764,(R (R Z7659 u24 24) u64 64),(R u1 Z7 1)⟩,⟨Z980,Z5016,Z980,Z980⟩,⟨Z1828,Z6272,Z1828,Z1828⟩,⟨Z2734,(R Z7073 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z154 8),Z4094,(R Z7790 u64 64),(R u8 Z154 8)⟩,⟨(R Z1173 u24 24),Z5186,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6532 u64 64),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z2976 124),Z7314,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4352,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,Z5494,Z1375,Z1375⟩,⟨(R u109 Z2315 109),(R (R Z6781 u24 24) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3260,(R Z7450 u80 80),Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4655,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u32 (R u29 Z1555 29) 32),Z5782,(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u113 Z2516 113),(R Z6861 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3528,(R (R Z7545 u40 40) u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3827,Z7688,(R u65 Z30 65)⟩,⟨(R Z1010 u24 24),(R Z5081 u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1866 u108 108),(R Z6336 u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2783 u120 120),(R Z7136 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4143,(R Z7852 u64 64),(R u65 Z221 65)⟩,⟨Z1199,(R Z5353 u84 84),Z1199,Z1199⟩,⟨Z2170,(R Z6608 u40 40),Z2170,Z2170⟩,⟨(R u124 Z3028 124),(R Z7362 u40 40),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z516,Z4444,Z516,Z516⟩,⟨Z1400,Z5554,Z1400,Z1400⟩,⟨(R u45 Z2336 45),Z6800,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3331,(R (R Z7478 u64 64) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4907,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R (R u32 (R (R Z1632 u24 24) u30 30) 32) u64 64),Z5980,(R (R u32 (R (R Z1632 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u24 24) u30 30) 32) u64 64)⟩,⟨(R u113 Z2550 113),(R Z6908 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3591,(R Z7574 u24 24),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R Z7726 u64 64),(R u65 Z64 65)⟩,⟨Z1101,Z5106,Z1101,Z1101⟩,⟨(R Z1947 u40 40),(R Z6400 u64 64),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2828,(R Z7205 u74 74),Z2828,Z2828⟩⟩,⟨⟨Z281,Z4172,Z281,Z281⟩,⟨(R u93 Z1293 93),(R Z5402 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2232,(R Z6688 u64 64),Z2232,Z2232⟩,⟨(R u124 Z3089 124),(R (R Z7411 u24 24) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4494,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1424 32),Z5616,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6819 u24 24),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3412,Z7498,Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4946 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,Z6060,Z1737,Z1737⟩,⟨(R u49 Z2588 49),(R Z6958 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3641,(R Z7604 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3946,Z7760,(R u1 Z104 1)⟩,⟨Z1137,Z5133,Z1137,Z1137⟩,⟨Z1973,(R Z6472 u24 24),Z1973,Z1973⟩,⟨(R u49 Z2907 49),(R Z7248 u74 74),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R Z4292 u84 84),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1342,Z5445,Z1342,Z1342⟩,⟨(R u44 Z2257 44),(R Z6755 u74 74),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u62 (R (R Z3183 u30 30) u61 61) 62),(R (R Z7430 u24 24) u80 80),(R u62 (R (R Z3183 u30 30) u61 61) 62),(R u62 (R (R Z3183 u30 30) u61 61) 62)⟩⟩,⟨⟨Z577,Z4588,Z577,Z577⟩,⟨(R u93 Z1485 93),Z5673,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6840 u40 40),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3488,Z7519,Z3488,Z3488⟩⟩,⟨⟨(R Z931 u84 84),Z4974,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u39 Z1770 39),(R (R Z6188 u24 24) u74 74),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u56 Z2635 56),(R Z7008 u64 64),(R u56 Z2635 56),(R u56 Z2635 56)⟩,⟨Z3725,(R Z7641 u24 24),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3771,(R (R Z7665 u24 24) u40 40),(R u1 Z18 1)⟩,⟨(R Z986 u84 84),Z5028,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u44 Z1838 44),Z6288,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2744,(R Z7078 u80 80),Z2744,Z2744⟩⟩,⟨⟨(R u8 Z160 8),Z4104,(R Z7803 u40 40),(R u8 Z160 8)⟩,⟨Z1180,(R Z5318 u84 84),Z1180,Z1180⟩,⟨(R u109 Z2115 109),Z6552,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2992,(R Z7332 u24 24),Z2992,Z2992⟩⟩,⟨⟨Z462,Z4396,Z462,Z462⟩,⟨Z1383,Z5512,Z1383,Z1383⟩,⟨(R u109 Z2320 109),(R (R Z6785 u40 40) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R (R Z3314 u96 96) u120 120) u126 126),(R Z7455 u80 80),(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩⟩,⟨⟨Z682,Z4672,Z682,Z682⟩,⟨(R u29 Z1568 29),Z5802,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,Z6871,Z2522,Z2522⟩,⟨Z3540,(R Z7556 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3841,(R Z7696 u64 64),Z35⟩,⟨Z1042,Z5088,Z1042,Z1042⟩,⟨(R Z1870 u108 108),(R (R Z6348 u64 64) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2787,(R Z7172 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z233 65),Z4154,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z5362 u84 84),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z6624 u40 40),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u124 Z3032 124),(R (R Z7376 u40 40) u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z534 u15 15),Z4450,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1407,Z5572,Z1407,Z1407⟩,⟨(R u109 Z2356 109),(R Z6805 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3341,(R Z7484 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u32 Z789 32),Z4912,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5996,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6932 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3613,(R Z7580 u40 40),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,Z7735,(R u65 Z71 65)⟩,⟨(R (R Z1116 u24 24) u30 30),Z5114,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z1951,Z6416,Z1951,Z1951⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7228 u24 24) u74 74),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z291,(R Z4254 u84 84),Z291,Z291⟩,⟨Z1315,Z5418,Z1315,Z1315⟩,⟨(R Z2237 u108 108),Z6704,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7415 u40 40) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4511,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1442,Z5624,Z1442,Z1442⟩,⟨(R u109 Z2420 109),(R Z6824 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3420,(R Z7503 u24 24),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4953,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1752,Z6084,Z1752,Z1752⟩,⟨(R u113 Z2602 113),(R Z6973 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3649,Z7621,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4052,(R Z7765 u64 64),(R u65 Z118 65)⟩,⟨Z1143,Z5151,Z1143,Z1143⟩,⟨(R u39 Z1994 39),(R Z6484 u24 24),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u113 Z2928 113),(R Z7278 u74 74),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4311 u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1354 u74 74),Z5464,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z6762 u74 74),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7434 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u44 Z581 44),Z4599,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1490 93),Z5688,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2496 49),Z6846,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3496,Z7525,Z3496,Z3496⟩⟩,⟨⟨Z936,Z4982,Z936,Z936⟩,⟨Z1811,(R (R Z6204 u40 40) u74 74),Z1811,Z1811⟩,⟨(R u124 Z2668 124),Z7025,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3732,(R Z7646 u24 24),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R Z7676 u24 24),(R u65 Z22 65)⟩,⟨Z993,Z5046,Z993,Z993⟩,⟨Z1850,(R (R Z6301 u24 24) u80 80),Z1850,Z1850⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7094 u64 64),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R Z189 u72 72),Z4120,(R (R Z7816 u40 40) u64 64),(R Z189 u72 72)⟩,⟨Z1184,(R Z5330 u84 84),Z1184,Z1184⟩,⟨Z2133,(R Z6568 u64 64),Z2133,Z2133⟩,⟨Z3018,(R Z7339 u24 24),Z3018,Z3018⟩⟩,⟨⟨Z475,Z4420,Z475,Z475⟩,⟨Z1389,Z5525,Z1389,Z1389⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6791 u80 80),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3320,(R (R Z7460 u64 64) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z719 u74 74) u77 77) u80 80),Z4691,(R (R (R Z719 u74 74) u77 77) u80 80),(R (R (R Z719 u74 74) u77 77) u80 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5842,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2526 49),Z6875,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3566,(R Z7565 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3848,Z7702,(R u1 Z39 1)⟩,⟨Z1065,Z5093,Z1065,Z1065⟩,⟨(R u109 Z1905 109),Z6364,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R Z7191 u74 74) u80 80),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z257,Z4163,Z257,Z257⟩,⟨Z1254,(R Z5377 u84 84),Z1254,Z1254⟩,⟨Z2189,Z6660,Z2189,Z2189⟩,⟨Z3044,(R (R Z7399 u24 24) u80 80),Z3044,Z3044⟩⟩,⟨⟨(R u79 Z539 79),Z4467,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1411,Z5589,Z1411,Z1411⟩,⟨(R u109 Z2362 109),Z6809,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3357,(R (R Z7488 u64 64) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u32 Z793 32),Z4920,(R u32 Z793 32),(R u32 Z793 32)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6016,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6937 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3617,(R Z7587 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3878,(R Z7740 u64 64),(R u1 Z90 1)⟩,⟨Z1122,Z5120,Z1122,Z1122⟩,⟨Z1962,Z6436,Z1962,Z1962⟩,⟨(R u56 Z2841 56),(R (R Z7233 u24 24) u74 74),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4266 u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1322,Z5426,Z1322,Z1322⟩,⟨(R u44 Z2243 44),Z6725,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7421 u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z568,Z4564,Z568,Z568⟩,⟨(R (R Z1460 u84 84) u96 96),Z5638,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R (R Z2459 u40 40) u64 64),(R (R Z6828 u24 24) u64 64),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3433,(R Z7508 u24 24),Z3433,Z3433⟩⟩,⟨⟨Z905,Z4959,Z905,Z905⟩,⟨Z1756,Z6128,Z1756,Z1756⟩,⟨(R u113 Z2612 113),(R Z6978 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3677,(R Z7629 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4069,(R Z7771 u40 40),(R u65 Z128 65)⟩,⟨Z1147,Z5159,Z1147,Z1147⟩,⟨(R (R u39 Z2000 39) u40 40),Z6496,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨Z2942,(R (R Z7295 u24 24) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R (R u8 Z375 8) u40 40),Z4322,(R (R u8 Z375 8) u40 40),(R (R u8 Z375 8) u40 40)⟩,⟨(R Z1358 u74 74),Z5472,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 Z2299 45),Z6766,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3243,(R Z7439 u80 80),Z3243,Z3243⟩⟩,⟨⟨(R u44 Z585 44),Z4603,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1497 93),Z5701,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),Z6851,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3505,Z7533,Z3505,Z3505⟩⟩,⟨⟨Z953,Z4990,Z953,Z953⟩,⟨Z1815,(R Z6224 u74 74),Z1815,Z1815⟩,⟨(R u49 Z2688 49),(R Z7033 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3739,(R Z7650 u24 24),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3803,(R (R Z7681 u24 24) u64 64),(R u65 Z26 65)⟩,⟨Z1003,(R Z5075 u84 84),Z1003,Z1003⟩,⟨Z1857,(R Z6316 u80 80),Z1857,Z1857⟩,⟨Z2770,(R Z7114 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4136,(R Z7845 u64 64),(R (R Z193 u72 72) u84 84)⟩,⟨Z1195,(R Z5343 u84 84),Z1195,Z1195⟩,⟨(R u44 Z2151 44),Z6588,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3022 u60 60),(R Z7352 u64 64),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z482,Z4434,Z482,Z482⟩,⟨Z1393,Z5545,Z1393,Z1393⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6795,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3325,(R (R Z7465 u40 40) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z767 79),Z4707,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R (R u32 (R (R Z1628 u24 24) u30 30) 32) u64 64),(R Z5964 u74 74),(R (R u32 (R (R Z1628 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u30 30) 32) u64 64)⟩,⟨(R u49 Z2530 49),Z6881,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3581,(R Z7569 u24 24),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R Z7710 u40 40),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),Z5101,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,Z6384,Z1924,Z1924⟩,⟨(R u39 Z2801 39),(R (R Z7199 u74 74) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u8 Z262 8),Z4168,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1281 93),(R Z5385 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,Z6676,Z2209,Z2209⟩,⟨(R u124 Z3082 124),(R Z7405 u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u79 Z544 79),Z4486,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1415,Z5597,Z1415,Z1415⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6815,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3395,Z7492,Z3395,Z3395⟩⟩,⟨⟨(R u32 (R u8 Z797 8) 32),(R Z4940 u84 84),(R u32 (R u8 Z797 8) 32),(R u32 (R u8 Z797 8) 32)⟩,⟨Z1733,(R Z6036 u74 74),Z1733,Z1733⟩,⟨(R u49 Z2577 49),(R Z6944 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3632,(R Z7596 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R Z7746 u40 40),(R u1 Z100 1)⟩,⟨Z1133,Z5128,Z1133,Z1133⟩,⟨Z1966,(R Z6452 u24 24),Z1966,Z1966⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z7238 u74 74),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4280 u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1329 u30 30),Z5436,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u44 Z2249 44),(R Z6748 u74 74),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7425 u24 24) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z573,Z4568,Z573,Z573⟩,⟨(R u29 Z1477 29),Z5665,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6836,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3454,Z7512,Z3454,Z3454⟩⟩,⟨⟨Z926,Z4966,Z926,Z926⟩,⟨Z1761,(R Z6172 u74 74),Z1761,Z1761⟩,⟨(R u113 Z2616 113),Z6992,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3684,(R Z7634 u24 24),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4084,Z7782,(R u8 Z146 8)⟩,⟨(R Z1169 u24 24),Z5173,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6516,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u62 Z2964 62),(R (R Z7306 u64 64) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z406,Z4346,Z406,Z406⟩,⟨Z1365,Z5480,Z1365,Z1365⟩,⟨(R u45 Z2310 45),Z6774,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3254,(R Z7444 u80 80),Z3254,Z3254⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4620,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u93 Z1534 93),Z5768,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2512 113),(R Z6855 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3521,(R Z7541 u40 40),Z3521,Z3521⟩⟩,⟨⟨Z959,Z4997,Z959,Z959⟩,⟨Z1821,(R Z6248 u24 24),Z1821,Z1821⟩,⟨(R u113 Z2714 113),(R Z7068 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3759,(R Z7655 u24 24),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R (R Z7661 u24 24) u40 40),(R u1 Z9 1)⟩,⟨(R Z983 u84 84),Z5020,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u44 Z1832 44),Z6276,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7074 u40 40) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z157,Z4096,Z7792,Z157⟩,⟨Z1175,(R Z5314 u84 84),Z1175,Z1175⟩,⟨(R u45 Z2084 45),Z6536,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2986 124),(R Z7319 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4366,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1380,Z5498,Z1380,Z1380⟩,⟨(R u109 Z2316 109),(R Z6782 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3261,(R Z7451 u80 80),Z3261,Z3261⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4656,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u32 (R u29 Z1557 29) 32),Z5796,(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R u113 Z2517 113),(R (R Z6862 u40 40) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3531,Z7552,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R Z7689 u40 40),(R u65 Z31 65)⟩,⟨(R Z1011 u24 24),(R Z5082 u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1867,(R Z6340 u80 80),Z1867,Z1867⟩,⟨(R (R Z2784 u120 120) u126 126),Z7139,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z226 65),Z4144,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1200,(R Z5354 u84 84),Z1200,Z1200⟩,⟨Z2179,(R Z6612 u40 40),Z2179,Z2179⟩,⟨(R u124 Z3029 124),Z7364,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z522,Z4446,Z522,Z522⟩,⟨Z1402,Z5558,Z1402,Z1402⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6801,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3335,(R Z7479 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4908,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨Z1659,(R Z5984 u24 24),Z1659,Z1659⟩,⟨(R u113 Z2551 113),(R (R Z6909 u40 40) u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3594,(R Z7576 u24 24),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R Z7729 u64 64),(R u65 Z65 65)⟩,⟨Z1102,Z5108,Z1102,Z1102⟩,⟨(R Z1948 u40 40),(R Z6404 u24 24),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2831,(R (R Z7207 u40 40) u74 74),Z2831,Z2831⟩⟩,⟨⟨Z282,Z4186,Z282,Z282⟩,⟨Z1304,(R Z5403 u84 84),Z1304,Z1304⟩,⟨Z2233,Z6692,Z2233,Z2233⟩,⟨(R u124 Z3091 124),(R Z7412 u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4495,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1425 32),Z5618,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u109 Z2409 109),(R Z6820 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3413,(R Z7500 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4947 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1749,Z6068,Z1749,Z1749⟩,⟨(R u49 Z2589 49),Z6962,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3642,(R Z7606 u40 40),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3947,Z7761,(R u65 Z115 65)⟩,⟨Z1138,Z5137,Z1138,Z1138⟩,⟨Z1974,(R Z6476 u24 24),Z1974,Z1974⟩,⟨(R Z2916 u61 61),(R Z7251 u74 74),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4294 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1344,Z5447,Z1344,Z1344⟩,⟨(R u44 Z2260 44),(R (R Z6756 u40 40) u74 74),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3211,(R (R Z7431 u24 24) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u44 Z578 44),Z4594,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1486 93),Z5674,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),Z6842,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3489,(R Z7521 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R Z932 u84 84),Z4978,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u39 Z1771 39),(R Z6192 u74 74),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u56 Z2647 56),(R Z7013 u40 40),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3726,(R (R Z7642 u24 24) u64 64),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R (R (R Z7666 u24 24) u40 40) u64 64),(R u65 Z19 65)⟩,⟨Z988,Z5037,Z988,Z988⟩,⟨Z1845,(R Z6292 u64 64),Z1845,Z1845⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z7080 u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z165,Z4117,(R Z7810 u40 40),Z165⟩,⟨Z1181,(R Z5320 u84 84),Z1181,Z1181⟩,⟨(R u109 Z2116 109),Z6556,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2997 u126 126),(R Z7333 u24 24),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z465,Z4403,Z465,Z465⟩,⟨Z1384,Z5515,Z1384,Z1384⟩,⟨(R u109 Z2322 109),(R Z6787 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3317,(R Z7456 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z694 u30 30),Z4673,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u93 Z1590 93),Z5806,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6872,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3542,Z7559,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3842,(R Z7697 u40 40),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),Z5089,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,Z6352,Z1871,Z1871⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R Z7173 u74 74) u80 80),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R Z244 u77 77),Z4155,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R Z5373 u84 84),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z6625 u40 40) u64 64),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u124 Z3033 124),Z7383,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z536,Z4451,Z536,Z536⟩,⟨Z1408,Z5576,Z1408,Z1408⟩,⟨(R u109 Z2357 109),(R Z6806 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3351,(R (R Z7485 u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z790,Z4914,Z790,Z790⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6000 u40 40),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6933 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3614,Z7582,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3875,Z7736,(R Z87 u74 74)⟩,⟨(R (R Z1117 u24 24) u30 30),Z5115,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z1954,(R Z6420 u40 40),Z1954,Z1954⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7229 u24 24) u74 74),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z292,(R Z4258 u84 84),Z292,Z292⟩,⟨Z1316,Z5419,Z1316,Z1316⟩,⟨(R Z2238 u108 108),(R Z6708 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7417 u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z562,Z4512,Z562,Z562⟩,⟨(R u124 Z1443 124),Z5632,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6825 u24 24),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3422,(R (R Z7504 u24 24) u40 40),Z3422,Z3422⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4954,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1753,(R Z6100 u64 64),Z1753,Z1753⟩,⟨(R u113 Z2603 113),(R (R Z6974 u24 24) u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3651,(R Z7622 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4058 u84 84),(R Z7767 u64 64),(R u65 Z125 65)⟩,⟨Z1144,Z5152,Z1144,Z1144⟩,⟨(R u39 Z1996 39),(R Z6488 u24 24),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2933 113),(R Z7285 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u8 Z355 8),(R Z4312 u84 84),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1355,Z5466,Z1355,Z1355⟩,⟨(R (R u44 Z2267 44) u60 60),(R (R Z6763 u64 64) u74 74),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7435 u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z582,Z4600,Z582,Z582⟩,⟨(R u93 Z1492 93),Z5692,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),(R Z6847 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3498,Z7526,Z3498,Z3498⟩⟩,⟨⟨Z941,Z4984,Z941,Z941⟩,⟨(R Z1812 u103 103),(R Z6212 u74 74),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7026 u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3733,(R Z7647 u24 24),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3797,(R (R Z7677 u24 24) u64 64),(R u65 Z23 65)⟩,⟨Z997,Z5050,Z997,Z997⟩,⟨Z1851,(R (R Z6304 u24 24) u80 80),Z1851,Z1851⟩,⟨(R u56 Z2750 56),(R Z7108 u24 24),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4126 u84 84),Z7833,(R (R Z190 u72 72) u84 84)⟩,⟨Z1186,(R Z5335 u84 84),Z1186,Z1186⟩,⟨Z2136,(R Z6572 u40 40),Z2136,Z2136⟩,⟨Z3019,(R Z7341 u24 24),Z3019,Z3019⟩⟩,⟨⟨Z476,Z4422,Z476,Z476⟩,⟨Z1390,Z5526,Z1390,Z1390⟩,⟨Z2329,(R (R Z6792 u64 64) u80 80),Z2329,Z2329⟩,⟨Z3321,(R (R Z7462 u40 40) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z720 u74 74) u77 77) u80 80),Z4692,(R (R (R Z720 u74 74) u77 77) u80 80),(R (R (R Z720 u74 74) u77 77) u80 80)⟩,⟨(R u93 Z1594 93),Z5846,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2527 49),Z6876,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3572,(R Z7566 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3849,(R Z7704 u64 64),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),Z5095,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),Z6368,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z7192 u74 74) u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u8 Z258 8),Z4164,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u29 Z1255 29),(R Z5381 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2197 44),Z6664,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3051,(R Z7400 u80 80),Z3051,Z3051⟩⟩,⟨⟨Z541,Z4468,Z541,Z541⟩,⟨Z1412,Z5591,Z1412,Z1412⟩,⟨(R u109 Z2364 109),(R Z6810 u40 40),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3359,(R Z7489 u24 24),Z3359,Z3359⟩⟩,⟨⟨(R u32 (R u8 Z794 8) 32),(R Z4937 u84 84),(R u32 (R u8 Z794 8) 32),(R u32 (R u8 Z794 8) 32)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6020,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,(R (R Z6938 u40 40) u80 80),Z2574,Z2574⟩,⟨Z3618,Z7588,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R Z7742 u40 40),(R u1 Z91 1)⟩,⟨Z1124,Z5121,Z1124,Z1124⟩,⟨Z1963,Z6440,Z1963,Z1963⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7235 u24 24) u74 74),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4274 u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1323,Z5430,Z1323,Z1323⟩,⟨(R u44 Z2244 44),Z6726,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7422 u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u44 Z569 44),Z4565,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1473 29),Z5642,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2469,Z6829,Z2469,Z2469⟩,⟨Z3434,(R Z7509 u24 24),Z3434,Z3434⟩⟩,⟨⟨Z906,Z4960,Z906,Z906⟩,⟨Z1757,Z6136,Z1757,Z1757⟩,⟨(R u113 Z2613 113),(R (R Z6981 u24 24) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3679,(R Z7631 u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4070,(R Z7773 u40 40),(R u65 Z129 65)⟩,⟨Z1148,Z5160,Z1148,Z1148⟩,⟨(R (R u39 Z2001 39) u40 40),Z6500,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2946,(R Z7298 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u8 Z377 8) u24 24) u40 40),Z4334,(R (R (R u8 Z377 8) u24 24) u40 40),(R (R (R u8 Z377 8) u24 24) u40 40)⟩,⟨(R Z1359 u74 74),Z5474,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u45 Z2301 45),(R Z6767 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3244,(R Z7441 u80 80),Z3244,Z3244⟩⟩,⟨⟨Z586,Z4604,Z586,Z586⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5754,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2509 113),Z6852,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3506,Z7534,Z3506,Z3506⟩⟩,⟨⟨Z954,Z4992,Z954,Z954⟩,⟨(R Z1817 u103 103),(R Z6228 u74 74),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2705 u61 61),(R Z7036 u64 64),(R Z2705 u61 61),(R Z2705 u61 61)⟩,⟨Z3741,(R (R Z7651 u24 24) u64 64),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3806,(R (R Z7684 u24 24) u64 64),(R u65 Z27 65)⟩,⟨Z1004,(R Z5076 u84 84),Z1004,Z1004⟩,⟨Z1860,(R (R Z6320 u40 40) u80 80),Z1860,Z1860⟩,⟨Z2779,(R Z7127 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z194,Z4138,Z7846,Z194⟩,⟨Z1196,(R Z5345 u84 84),Z1196,Z1196⟩,⟨(R u44 Z2152 44),Z6592,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3023 u60 60),Z7353,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z483,Z4436,Z483,Z483⟩,⟨Z1394,Z5546,Z1394,Z1394⟩,⟨(R u45 Z2333 45),Z6796,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3326,(R (R Z7466 u40 40) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z768 79),Z4708,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5968,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u49 Z2531 49),(R Z6882 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3582,(R (R Z7570 u24 24) u40 40),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3855,(R (R Z7711 u40 40) u64 64),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),Z5102,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,Z6388,Z1943,Z1943⟩,⟨Z2802,(R (R Z7200 u74 74) u80 80),Z2802,Z2802⟩⟩,⟨⟨(R u8 Z263 8),Z4169,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1286 93),(R Z5389 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2229,Z6680,Z2229,Z2229⟩,⟨(R u124 Z3083 124),(R Z7406 u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u79 Z545 79),Z4488,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1416,Z5610,Z1416,Z1416⟩,⟨(R u45 Z2385 45),Z6816,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3397,(R Z7493 u40 40),Z3397,Z3397⟩⟩,⟨⟨Z830,(R Z4942 u84 84),Z830,Z830⟩,⟨Z1734,(R Z6044 u80 80),Z1734,Z1734⟩,⟨(R u49 Z2578 49),(R (R Z6945 u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3633,(R Z7597 u40 40),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3884,(R (R Z7747 u40 40) u64 64),(R u1 Z101 1)⟩,⟨Z1134,Z5129,Z1134,Z1134⟩,⟨Z1969,(R Z6456 u24 24),Z1969,Z1969⟩,⟨Z2893,(R Z7239 u74 74),Z2893,Z2893⟩⟩,⟨⟨Z300,(R Z4285 u84 84),Z300,Z300⟩,⟨(R Z1330 u30 30),Z5437,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u44 Z2251 44),(R (R Z6749 u74 74) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R (R Z7426 u24 24) u40 40) u80 80),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u44 Z574 44),Z4571,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1480 29),Z5666,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6837,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3455,Z7513,Z3455,Z3455⟩⟩,⟨⟨Z927,Z4967,Z927,Z927⟩,⟨Z1762,(R (R Z6176 u74 74) u80 80),Z1762,Z1762⟩,⟨(R u113 Z2617 113),Z6995,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3686,(R (R Z7635 u24 24) u40 40),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4086,Z7785,(R u8 Z147 8)⟩,⟨(R Z1170 u24 24),Z5177,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6520,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u62 Z2965 62),Z7307,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4349,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,Z5488,Z1368,Z1368⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6778 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3255,(R (R Z7445 u40 40) u80 80),Z3255,Z3255⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4650,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R (R Z1552 u96 96) u126 126),Z5769,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R u113 Z2513 113),(R Z6857 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3524,(R Z7542 u40 40),Z3524,Z3524⟩⟩,⟨⟨Z960,Z5001,Z960,Z960⟩,⟨Z1822,Z6252,Z1822,Z1822⟩,⟨(R u113 Z2719 113),(R Z7069 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3761,(R Z7656 u24 24),Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34922 ok34922)
