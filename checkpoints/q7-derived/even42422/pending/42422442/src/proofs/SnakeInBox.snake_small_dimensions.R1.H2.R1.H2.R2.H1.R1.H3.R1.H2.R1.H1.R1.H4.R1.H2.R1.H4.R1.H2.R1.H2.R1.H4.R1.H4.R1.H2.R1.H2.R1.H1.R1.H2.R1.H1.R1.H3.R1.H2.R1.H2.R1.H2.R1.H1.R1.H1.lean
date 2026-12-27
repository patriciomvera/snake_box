import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s32638 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6715398548333900709904) (lf 57349) (lf 57349)) (node (lf 59926403964941) (lf 116561118134336) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344237589254090412032012) (lf 138001997496390) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17248919785) (lf 135256305746036) (lf 17248919785) (lf 17248919785))) (node (node (lf 110510650499207) (lf 7822230222052832739358) (lf 110510650499207) (lf 110510650499207)) (node (lf 134702591025331) (lf 137998104920076) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415303) (lf 134149546344456) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436585126035516) (lf 1071964470836330564) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 44533509398541) (lf 116561655005256) (lf 44533509398541) (lf 44533509398541)) (node (lf 2056363) (lf 140747891441684) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 1062926485121794060) (lf 15101305045) (lf 15101305045)) (lf 3162407)) (node (node (lf 118759605059732) (lf 7527172397661583638574) (lf 118759605059732) (lf 118759605059732)) (node (lf 1026937276696404100) (lf 1130504672680280102) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7986815079) (lf 127554355527716) (lf 7986815079) (lf 7986815079)) (lf 3228009))) (node (node (node (lf 4630585349) (lf 7822239221555506102288) (lf 4630585349) (lf 4630585349)) (node (lf 1062944631225090188) (lf 138552156323916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395921) (lf 138004279394384) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566517) (lf 9076843009546522525732) (lf 8389566517) (lf 8389566517))) (node (node (lf 3020005387) (lf 109961766567966) (lf 3020005387) (lf 3020005387)) (node (lf 31339772796967) (lf 1130537656284774412) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348809) (lf 8707745983091911983112) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304157438144) (lf 140750776565830) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 12013723795) (lf 95669054717996) (lf 12013723795) (lf 12013723795)) (node (lf 12685058221) (lf 16845684774) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 134149948997646) (lf 1843297) (lf 1843297)) (lf 3424567)) (node (node (lf 1288081174635470870) (lf 9297978767246163886132) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1646665) (lf 1107976778201088038) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 15838576688) (lf 16577781959) (lf 16577781959)) (lf 3449251))) (node (node (node (lf 13221798021) (lf 138548129792016) (lf 13221798021) (lf 13221798021)) (node (lf 1071952929991475342) (lf 1130494775062216712) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48933972369477) (lf 140751985139800) (lf 48933972369477) (lf 48933972369477)) (node (lf 974963) (lf 1062968266563715120) (lf 974963) (lf 974963))) (node (node (lf 918813498284261508) (lf 100067101294636) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653869361651925158) (lf 1130512367651176462) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 140746615816200) (lf 778333) (lf 778333)) (node (lf 3227913) (lf 140751984590928) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 9297978762848117375020) (lf 1237015) (lf 1237015)) (node (lf 12953575599) (lf 15973179502) (lf 12953575599) (lf 12953575599)) (node (lf 876645) (lf 8560262105793049591822) (lf 876645) (lf 876645)) (lf 3342661)) (node (node (lf 99517413499013) (lf 7896161325630509187124) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 138004682096688) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478797) (lf 127556503011396) (lf 68726792478797) (lf 68726792478797)) (lf 3539327))) (node (node (node (lf 13355786375) (lf 7527046288075924013086) (lf 13355786375) (lf 13355786375)) (node (lf 12148170899) (lf 1130534357481406472) (lf 12148170899) (lf 12148170899)) (node (lf 134704470204565) (lf 140753998405750) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986815033) (lf 1107986671322398776) (lf 7986815033) (lf 7986815033))) (node (node (lf 96217938911367) (lf 1474612) (lf 96217938911367) (lf 96217938911367)) (node (lf 516147) (lf 747682760227078164) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 9395896332) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 9076897090125446414440) (lf 3391773) (lf 3391773))) (node (node (lf 100615985488007) (lf 138550008840236) (lf 100615985488007) (lf 100615985488007)) (node (lf 140750441922744) (lf 1130512369127571492) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564549) (lf 10066722838) (lf 7852564549) (lf 7852564549)) (lf 3490135)) (node (node (lf 126456052433063) (lf 9298077847537477845046) (lf 126456052433063) (lf 126456052433063)) (node (lf 972888033719779464) (lf 1130512371275055172) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16980484269) (lf 15972810832) (lf 16980484269) (lf 16980484269)) (lf 105562780467216)))) (node (node (node (node (lf 1161938600137375748) (lf 7822203192758487072784) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 59926672416781) (lf 9298113881832055013440) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871693) (lf 1130531063107223622) (lf 130305886871693) (lf 130305886871693)) (node (lf 17181802728) (lf 891802890870849572) (lf 17181802728) (lf 17181802728))) (node (node (lf 13490004101) (lf 7379517371482252951582) (lf 13490004101) (lf 13490004101)) (node (lf 101716973625493) (lf 891797947766325260) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 8560036922513145774088) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664527037) (lf 8560262135479863541828) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 79724190736521) (lf 116561923440716) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362575917) (lf 1130494776001740822) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 1153040261258608652) (lf 16980353237) (lf 16980353237)) (lf 3309863)) (node (node (lf 1302683) (lf 7822338317239982850094) (lf 1302683) (lf 1302683)) (node (lf 1468220762355195910) (lf 1130512369261789222) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7449927751) (lf 17181212708) (lf 7449927751) (lf 7449927751)) (lf 3244397))) (node (node (node (lf 2483200005) (lf 105562780467216) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 138552693194836) (lf 1433647) (lf 1433647)) (node (lf 1513262256791060496) (lf 134150821412944) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 139104664576181) (lf 972868784883367974) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3020005381) (lf 112160789856286) (lf 3020005381) (lf 3020005381)) (node (lf 65424767508519) (lf 140754333827084) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288981) (lf 891787498379329544) (lf 6510288981) (lf 6510288981)) (node (lf 3219847) (lf 9076770970644182138950) (lf 3219847) (lf 3219847))) (node (node (lf 5704425491) (lf 7084360466799689891884) (lf 5704425491) (lf 5704425491)) (node (lf 1564735) (lf 16845832248) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 738668407435853838) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522875)) (node (node (lf 122606218043535) (lf 7896071253637961613364) (lf 122606218043535) (lf 122606218043535)) (node (lf 40136939708425) (lf 107762541953072) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 2097200) (lf 1908841) (lf 1908841)) (lf 3375485))) (node (node (node (lf 1543577607) (lf 98966650126366) (lf 1543577607) (lf 1543577607)) (node (lf 26941189365777) (lf 882790748243132424) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135043605) (lf 1130537662458789992) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 7305793459875714990136) (lf 7986667575) (lf 7986667575))) (node (node (lf 918828891648401540) (lf 1409068) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9076653868811560468630) (lf 1130522263255973902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 9002983960264349253640) (lf 680011) (lf 680011)) (node (lf 3244301) (lf 1108013059601662032) (lf 3244301) (lf 3244301))) (node (node (lf 10256632915856606773254) (lf 7822284272944942678060) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819226783) (lf 16510050422) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 108861583835156) (lf 1990885) (lf 1990885)) (lf 3293511)) (node (node (lf 125355869642884) (lf 7527136373262611120182) (lf 125355869642884) (lf 125355869642884)) (node (lf 57730333745161) (lf 1130511270958104632) (lf 57730333745161) (lf 57730333745161)) (node (lf 13429788191944845590604) (lf 17181474884) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 6641539514444890226704))) (node (node (node (lf 11208417415) (lf 9297933719155262193694) (lf 11208417415) (lf 11208417415)) (node (lf 16308920467) (lf 1130538755527983112) (lf 16308920467) (lf 16308920467)) (node (lf 9002984002601856041108) (lf 78074452492296) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852466233) (lf 9076770962947600744504) (lf 7852466233) (lf 7852466233))) (node (node (lf 783713206245908618) (lf 112162400469046) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1548467) (lf 882790749048438804) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 17181016076) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522845)) (node (node (lf 10134659209) (lf 7379508373079091216430) (lf 10134659209) (lf 10134659209)) (node (lf 11953940565911115726917) (lf 1130531060825522212) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16443580645) (lf 134150485868566) (lf 16443580645) (lf 16443580645)) (lf 3375457)) (node (node (lf 1400875) (lf 7896161326730020814902) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1130522266879852612) (lf 1663051) (lf 1663051)) (node (lf 139104127393965) (lf 127557845188696) (lf 139104127393965) (lf 139104127393965)) (lf 116557896908816)))) (node (node (node (node (lf 1138823) (lf 7084360451406527102992) (lf 1138823) (lf 1138823)) (node (lf 90673421238057828838834188) (lf 7896125307828606435400) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062970472097464516) (lf 1098987171132375110) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577896691) (lf 7969876235535350530084) (lf 16577896691) (lf 16577896691))) (node (node (lf 1006739467) (lf 7896026205547059920926) (lf 1006739467) (lf 1006739467)) (node (lf 134702322458773) (lf 972862741059141644) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 972852292208689160) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513899808129212) (lf 9003056050843736145988) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 9731948684) (lf 1835104) (lf 9731948684) (lf 9731948684)) (node (lf 499765) (lf 1130512368188047382) (lf 499765) (lf 499765)) (node (lf 794719) (lf 7969669057857863204878) (lf 794719) (lf 794719)) (lf 3178801)) (node (node (lf 156136825323532) (lf 7896161322331974303790) (lf 156136825323532) (lf 156136825323532)) (node (lf 127008023060679) (lf 1130522264866586662) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 134151559610406) (lf 6912794663) (lf 6912794663)) (lf 3244399))) (node (node (node (lf 10000343173) (lf 7822320286348798918672) (lf 10000343173) (lf 10000343173)) (node (lf 61026049777679) (lf 1130480481410842632) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 17181139024) (lf 14430150867) (lf 14430150867)) (node (lf 139104664330421) (lf 1107986671322202160) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 95117487743115) (lf 116558836432926) (lf 95117487743115) (lf 95117487743115)) (node (lf 93696104730989123407855654) (lf 738675560569667598) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384981) (lf 9076689871766028861448) (lf 14564384981) (lf 14564384981)) (node (lf 3326211) (lf 9076843028238220197958) (lf 3326211) (lf 3326211))) (node (node (lf 10182981059645083369476) (lf 7822230229749414133804) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 532543) (lf 16845946950) (lf 532543) (lf 532543)) (node (lf 141302345474265) (lf 7969822180245194080270) (lf 141302345474265) (lf 141302345474265)) (lf 3506497)) (node (node (lf 999903581552459918) (lf 7822320306140008218676) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57730333745223) (lf 10402529328) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108541542600) (lf 118759604551736) (lf 128108541542600) (lf 128108541542600)) (lf 3473789))) (node (node (node (lf 2617368583) (lf 112160789856286) (lf 2617368583) (lf 2617368583)) (node (lf 1369129474381430800) (lf 85221278613512) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 102762974726248130400518164) (lf 1130537662727225452) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 135805928259766) (lf 9002893914660080746552) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 25840603750407) (lf 105564793733166) (lf 25840603750407) (lf 25840603750407)) (node (lf 4362543159) (lf 1071941932995690510) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 9076842994153359736840) (lf 1810635) (lf 1810635)) (node (lf 3490067) (lf 140753998102608) (lf 3490067) (lf 3490067))) (node (node (lf 14429642899) (lf 109962706092076) (lf 14429642899) (lf 14429642899)) (node (lf 11806208975238779568176) (lf 747687708499165220) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 7305649324896429572116) (lf 1876069) (lf 1876069)) (lf 3178833)) (node (node (lf 1324114368627269638) (lf 9298023804341949300790) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 128107668906183) (lf 1130531062167699512) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726093) (lf 129755660517446) (lf 15906726093) (lf 15906726093)) (lf 7526983229984559317008))) (node (node (node (lf 1122313) (lf 7822203200455068467230) (lf 1122313) (lf 1122313)) (node (lf 31339638579221) (lf 1130484879725854732) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587207) (lf 9127198728) (lf 48934106587207) (lf 48934106587207)) (node (lf 1693418338057388088) (lf 891820483728162884) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 9346855575561) (lf 109964048269376) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564851) (lf 137998642053140) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 7969732107153134878732) (lf 8389402717) (lf 8389402717)) (lf 3490079)) (node (node (lf 14563860617) (lf 100067235512366) (lf 14563860617) (lf 14563860617)) (node (lf 11953940565911115702276) (lf 1130534359360454692) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15906676933) (lf 972859988790345750) (lf 15906676933) (lf 15906676933)) (lf 3539297)) (node (node (lf 11611234443) (lf 109964048269376) (lf 11611234443) (lf 11611234443)) (node (lf 128656552321162) (lf 1071964473856475204) (lf 128656552321162) (lf 128656552321162)) (node (lf 7449927727) (lf 17181638744) (lf 7449927727) (lf 7449927727)) (lf 6715389541134645952528)))) (node (node (node (node (lf 1089541) (lf 7822230214356251344912) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 123158724870216) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854107422429315212) (lf 140754334302278) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056519836713138) (lf 8707755005684329529380) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476787339) (lf 105563719991326) (lf 11476787339) (lf 11476787339)) (node (lf 9002839869819446395028) (lf 1130533258238197772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 7305793433487435923464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050849) (lf 1044943972181082182) (lf 17249050849) (lf 17249050849))) (node (node (lf 3422740499) (lf 138552827412566) (lf 3422740499) (lf 3422740499)) (node (lf 1024061) (lf 1130534358420930582) (lf 1024061) (lf 1024061)) (node (lf 778271) (lf 101164599672846) (lf 778271) (lf 778271)) (lf 3195187)) (node (node (lf 1302559) (lf 7527091336166825705524) (lf 1302559) (lf 1302559)) (node (lf 117661167575174) (lf 1071947981182058534) (lf 117661167575174) (lf 117661167575174)) (node (lf 15638257831) (lf 13288128560) (lf 15638257831) (lf 15638257831)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 9298077826646756917264) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 1130485978969063432) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 1071975468972752984) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513849524) (lf 1062958370958917680) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 112709673787525) (lf 9298113863140357341214) (lf 112709673787525) (lf 112709673787525)) (node (lf 135802102669479) (lf 85221681004558) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622493385) (lf 1062924286098538504) (lf 123709622493385) (lf 123709622493385)) (node (lf 3514795) (lf 1044953867785797712) (lf 3514795) (lf 3514795))) (node (node (lf 12147925125) (lf 7527091331768779194412) (lf 12147925125) (lf 12147925125)) (node (lf 4228243487) (lf 15570526312) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668572) (lf 8560181040999756775438) (lf 140752589668572) (lf 140752589668572)) (lf 3195205)) (node (node (lf 55528894341157) (lf 7896125296833490157620) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874309) (lf 127553751547952) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 17181376568) (lf 15906726091) (lf 15906726091)) (lf 3383707))) (node (node (node (lf 4765048839) (lf 6420241643651337650206) (lf 4765048839) (lf 4765048839)) (node (lf 3557187603) (lf 1044920334828765192) (lf 3557187603) (lf 3557187603)) (node (lf 134704738771141) (lf 1130538762373087342) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913385) (lf 9076689898154307928120) (lf 7986913385) (lf 7986913385))) (node (node (lf 87420906365063) (lf 138550143057966) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953526455) (lf 1130538755930636302) (lf 12953526455) (lf 12953526455)) (node (lf 1827019) (lf 90169349013516) (lf 1827019) (lf 1827019)) (node (lf 3162391) (lf 9076843038133824847960) (lf 3162391) (lf 3162391))) (node (node (lf 12282159239) (lf 7822338316140471222316) (lf 12282159239) (lf 12282159239)) (node (lf 1441187618913452080) (lf 1130504672546062372) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047258149) (lf 1098959680724140052) (lf 7047258149) (lf 7047258149)) (lf 3391829)) (node (node (lf 127005875364007) (lf 9298059833138968330294) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502109321) (lf 1098979474550980664) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980484325) (lf 17181491270) (lf 16980484325) (lf 16980484325)) (lf 94567664025616))) (node (node (node (lf 1188989884648439812) (lf 7084360459103108497438) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64325255864357) (lf 738675560435449868) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 9127460872) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 1153030369411907652) (lf 2056427) (lf 2056427))) (node (node (lf 44531361898505) (lf 117660629778496) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466539) (lf 1071941933398343700) (lf 1466539) (lf 1466539)) (node (lf 761941) (lf 1153022669072302092) (lf 761941) (lf 761941)) (lf 3227941)) (node (node (lf 14564139157) (lf 7379562416274619760686) (lf 14564139157) (lf 14564139157)) (node (lf 117111747289221) (lf 1130538757407031332) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 107763145932836) (lf 15369543845) (lf 15369543845)) (lf 3309923)) (node (node (lf 15771984011) (lf 112163071557696) (lf 15771984011) (lf 15771984011)) (node (lf 59928820162629) (lf 1107993270875504708) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407344877742) (lf 130857722298476) (lf 131407344877742) (lf 131407344877742)) (lf 94567664025616))))) (node (node (node (node (node (lf 90117) (lf 7379481334988652527632) (lf 90117) (lf 90117)) (node (lf 33538393350181) (lf 117660629778496) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939107644646129676) (lf 972886381565771846) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15973843176) (lf 17181868148) (lf 15973843176) (lf 15973843176))) (node (node (lf 13490004103) (lf 7896017198347805163550) (lf 13490004103) (lf 13490004103)) (node (lf 134702322573477) (lf 1130504670935449612) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441649815) (lf 135249057988616) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088509751603462204) (lf 1098986069003206724) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 44533509398537) (lf 117661166649416) (lf 44533509398537) (lf 44533509398537)) (node (lf 2056347) (lf 16845553686) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 140746884251660) (lf 15101305037) (lf 15101305037)) (lf 3211559)) (node (node (lf 972878684649324680) (lf 109962840309806) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1026937276964839556) (lf 882796796832153638) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047274567) (lf 129753378816036) (lf 7047274567) (lf 7047274567)) (lf 3309929))) (node (node (node (lf 1409392645) (lf 9297978747454954586128) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763674252) (lf 7896161338824648720460) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750363153) (lf 138004547862608) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852433461) (lf 7305739406784581795878) (lf 7852433461) (lf 7852433461))) (node (node (lf 5167489035) (lf 7822320294045380313118) (lf 5167489035) (lf 5167489035)) (node (lf 31339772796951) (lf 1107970729880502284) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510288983) (lf 9002893888271801679880) (lf 6510288983) (lf 6510288983)) (node (lf 3162371) (lf 8560262136579375169606) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 7895990184446622285868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091061) (lf 1269808) (lf 16980091061) (lf 16980091061)) (node (lf 53332555800657) (lf 135249460641806) (lf 53332555800657) (lf 53332555800657)) (lf 3359035)) (node (node (lf 1288081174635470862) (lf 7379562419573154644020) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 44535120453701) (lf 1130538757541249062) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 15972810800) (lf 16577781927) (lf 16577781927)) (lf 3539321))) (node (node (node (lf 7231862348606289805445) (lf 9298113855443775946768) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1071961176664260750) (lf 137997836484616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610181) (lf 1130533264412213352) (lf 64327403610181) (lf 64327403610181)) (node (lf 974935) (lf 1108004263508508720) (lf 974935) (lf 974935))) (node (node (lf 7527046280383705464964) (lf 105564659515436) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651925142) (lf 85221681266702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761939) (lf 8560262102494514708488) (lf 761939) (lf 761939)) (node (lf 3293449) (lf 1062977062656868432) (lf 3293449) (lf 3293449))) (node (node (lf 30238650327059) (lf 7379562415175108132908) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953575583) (lf 16846274670) (lf 12953575583) (lf 12953575583)) (node (lf 1594336947366314084) (lf 90169885884436) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3162439)) (node (node (lf 125906229502117) (lf 9298113875234985246772) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333810761) (lf 138005084799024) (lf 57730333810761) (lf 57730333810761)) (node (lf 68726792429645) (lf 129755526299716) (lf 68726792429645) (lf 68726792429645)) (lf 86871082516496))) (node (node (node (lf 10134610055) (lf 94568603549726) (lf 10134610055) (lf 10134610055)) (node (lf 16308936883) (lf 1098963530357309448) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406084) (lf 76974940848136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986683961) (lf 140749837041720) (lf 7986683961) (lf 7986683961))) (node (node (lf 6420178585566483398790) (lf 116560312827956) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 516139) (lf 1130494775867523092) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 129751768203276) (lf 1728667) (lf 1728667)) (lf 3440925)) (node (node (lf 118208171532423) (lf 7896161321232462676012) (lf 118208171532423) (lf 118208171532423)) (node (lf 140750441906360) (lf 972867689868099620) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852564517) (lf 108861718052886) (lf 7852564517) (lf 7852564517)) (lf 3359067)) (node (node (lf 126455515504774) (lf 116560447045686) (lf 126455515504774) (lf 126455515504774)) (node (lf 1044945627757707400) (lf 107762542051396) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906480301) (lf 16375513168) (lf 15906480301) (lf 15906480301)) (lf 109960827043856)))) (node (node (node (node (lf 1106053) (lf 7895990169053459496976) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 9298122889031309770816) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 1130533262130511942) (lf 130306960629957) (lf 130306960629957)) (node (lf 1990771) (lf 972867685371478052) (lf 1990771) (lf 1990771))) (node (node (lf 13490069641) (lf 7527091324072197799966) (lf 13490069641) (lf 13490069641)) (node (lf 134702591025317) (lf 1130512367516958732) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976533143) (lf 8707610875103090622472) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445872513900345131228) (lf 8707836088069808390212) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 79724123619464) (lf 117661435084876) (lf 79724123619464) (lf 79724123619464)) (node (lf 532541) (lf 85222217875478) (lf 532541) (lf 532541)) (node (lf 16980353229) (lf 1153049057351761932) (lf 16980353229) (lf 16980353229)) (lf 3326247)) (node (node (lf 1269907) (lf 116559910174766) (lf 1269907) (lf 1269907)) (node (lf 1468229558448218118) (lf 91269867634726) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7449927719) (lf 11140464678) (lf 7449927719) (lf 7449927719)) (lf 3342701))) (node (node (node (lf 4630683653) (lf 7822284257551779889168) (lf 4630683653) (lf 4630683653)) (node (lf 26941189316623) (lf 138552827412566) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396644407632368042000) (lf 138005084799056) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 134706483601589) (lf 9076770953051996094502) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5167489029) (lf 7822338308443889827870) (lf 5167489029) (lf 5167489029)) (node (lf 65424767508503) (lf 1130485979371716622) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288969) (lf 7969885227341442498568) (lf 6510288969) (lf 6510288969)) (node (lf 3227907) (lf 1153040265150922822) (lf 3227907) (lf 3227907))) (node (node (lf 3556941829) (lf 7379508371979579588652) (lf 3556941829) (lf 3556941829)) (node (lf 4362592311) (lf 13154607172) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457315920) (lf 7305658328797149446158) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3350935)) (node (node (lf 855771350710796430) (lf 9298023803242437673012) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 48933703852103) (lf 138001863180336) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621353597059760200) (lf 107764488110136) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3391869))) (node (node (node (lf 2617319431) (lf 100066161770526) (lf 2617319431) (lf 2617319431)) (node (lf 35737416622097) (lf 1130511267736879112) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974726248130400632900) (lf 1130538761970434152) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135805995245751) (lf 882806687403638840) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1171471) (lf 116559775957036) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 1044920335231418382) (lf 1515577) (lf 1515577)) (node (lf 1558297154291384394) (lf 1153040260990173192) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3162383) (lf 140753058463824) (lf 3162383) (lf 3162383))) (node (node (lf 10256777044238822162438) (lf 7896071249239915102252) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 864796144030826654) (lf 16846340214) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990887) (lf 118757188632596) (lf 1990887) (lf 1990887)) (lf 3342663)) (node (node (lf 125356406513796) (lf 105565330604086) (lf 125356406513796) (lf 125356406513796)) (node (lf 119310502125765) (lf 1130512370469748792) (lf 119310502125765) (lf 119310502125765)) (node (lf 13429788191944845590572) (lf 13288210502) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 6715326490739862650896))) (node (node (node (lf 13355901063) (lf 7084333437505344225310) (lf 13355901063) (lf 13355901063)) (node (lf 1089971177462849682) (lf 140747891343368) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9003002017000365523092) (lf 7969633025762309292040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7047159865) (lf 9003056044246666379320) (lf 7047159865) (lf 7047159865))) (node (node (lf 783713206245908614) (lf 1490998) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1548459) (lf 891797948303196180) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 738667307924226060) (lf 1810525) (lf 1810525)) (lf 3359007)) (node (node (lf 12416376981) (lf 7527082325669036064814) (lf 12416376981) (lf 12416376981)) (node (lf 11953868503918762827780) (lf 1062939682415673380) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15638241477) (lf 135249997512726) (lf 15638241477) (lf 15638241477)) (lf 3408225)) (node (node (lf 3154485291) (lf 9298113876334496874550) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 1044942876092203076) (lf 15772262603) (lf 15772262603)) (node (lf 9298226494919463764140) (lf 130856380121176) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 138548129792016)))) (node (node (node (node (lf 1204359) (lf 7379508356586416799760) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 9298077857433082495048) (lf 95119232770189) (lf 95119232770189)) (node (lf 990904631520952460) (lf 1130537660177088582) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662547) (lf 8560172045895129923620) (lf 16443662547) (lf 16443662547))) (node (node (lf 9597722763) (lf 9297978755151535980574) (lf 9597722763) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 1044920335097200652) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 7305739390291907379208) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9335178535360133824700) (lf 9076843027138708570180) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 9731948680) (lf 2064508) (lf 9731948680) (lf 9731948680)) (node (lf 8389107765) (lf 85222218137622) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 90169483231246) (lf 6510338079) (lf 6510338079)) (lf 3211569)) (node (node (lf 156136825651220) (lf 9298113871936450363438) (lf 156136825651220) (lf 156136825651220)) (node (lf 118210990497927) (lf 1044926383417786406) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 135251071254566) (lf 16040927463) (lf 16040927463)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 7896107262643771342864) (lf 11074084997) (lf 11074084997)) (node (lf 96218744414351) (lf 698136016694919176) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309199059) (lf 17181925456) (lf 16309199059) (lf 16309199059)) (node (lf 134705544077493) (lf 107757508788272) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 112709673787531) (lf 117658348077086) (lf 112709673787531) (lf 112709673787531)) (node (lf 93696104730989123407855638) (lf 1130493675953225742) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509769) (lf 1153030365385375752) (lf 123709622509769) (lf 123709622509769)) (node (lf 3350935) (lf 1153049061244076102) (lf 3350935) (lf 3350935))) (node (node (lf 12147925139) (lf 7896017206044386557996) (lf 12147925139) (lf 12147925139)) (node (lf 4228309039) (lf 1269840) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942040) (lf 882783597659455502) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522881)) (node (node (lf 8191210140077751713934) (lf 9298059832039456702516) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 48933166964745) (lf 16844980272) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449976939) (lf 127555697705016) (lf 7449976939) (lf 7449976939)) (lf 3506557))) (node (node (node (lf 4764852231) (lf 1294366) (lf 4764852231) (lf 4764852231)) (node (lf 1369129474381414416) (lf 137997836746760) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 119311307530437) (lf 1099009161364930670) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805928128694) (lf 891813886658396216) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 9961448974183116652550) (lf 109962840309806) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362543157) (lf 1130534357884059662) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 8781713103371979554824) (lf 2056413) (lf 2056413)) (node (lf 3178773) (lf 8707908156658962727000) (lf 3178773) (lf 3178773))) (node (node (lf 10671546503) (lf 7822320301741961707564) (lf 10671546503) (lf 10671546503)) (node (lf 1441187619047702584) (lf 1130494776941264932) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 828743700665794580) (lf 7315726437) (lf 7315726437)) (lf 3211601)) (node (node (lf 1324114369164140550) (lf 7527172402059630149686) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 119310502125705) (lf 1130533261190987832) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726061) (lf 130855172161606) (lf 15906726061) (lf 15906726061)) (lf 86871082516496))) (node (node (node (lf 1188959098322862084) (lf 7895990176750040891422) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 64324987412517) (lf 698140415009931276) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 101164197019656) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693417238545760312) (lf 7969885260326791331908) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 26939175854093) (lf 112163071557696) (lf 26939175854093) (lf 26939175854093)) (node (lf 1564843) (lf 1044920335634071572) (lf 1564843) (lf 1564843)) (node (lf 794717) (lf 891789696731316236) (lf 794717) (lf 794717)) (lf 3522847)) (node (node (lf 14564139159) (lf 7822239238048180518958) (lf 14564139159) (lf 14564139159)) (node (lf 117111747322053) (lf 1098968479434702884) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 91270471270436) (lf 15906676901) (lf 15906676901)) (lf 3162467)) (node (node (lf 15772000427) (lf 7822320312737077985344) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 1130534361507938372) (lf 1679437) (lf 1679437)) (node (lf 1648378493627318318) (lf 129757942218856) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 7084324422609508073488)))) (node (node (node (node (lf 872488965) (lf 9297969740255699828752) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 138551887888456) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097415308) (lf 118757658394704) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007157) (lf 9002902910864219226148) (lf 2007157) (lf 2007157))) (node (node (lf 13624270987) (lf 7822284265248361283614) (lf 13624270987) (lf 13624270987)) (node (lf 9002857884217955877012) (lf 1071941932861472780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 882780299124572168) (lf 1777753) (lf 1777753)) (node (lf 17249050817) (lf 1071965570347958342) (lf 17249050817) (lf 17249050817))) (node (node (lf 10109185075051545919507) (lf 6715398563727063498796) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 12953559221) (lf 11007123492) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 9530114062) (lf 15101321431) (lf 15101321431)) (lf 3424565)) (node (node (lf 34636696838159) (lf 100067638165556) (lf 34636696838159) (lf 34636696838159)) (node (lf 126457260597382) (lf 1130534359494672422) (lf 126457260597382) (lf 126457260597382)) (node (lf 16577847527) (lf 655408) (lf 16577847527) (lf 16577847527)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 116557896908816) (lf 13221601413) (lf 13221601413)) (node (lf 131404458745999) (lf 10402988040) (lf 131404458745999) (lf 131404458745999)) (node (lf 16309182611) (lf 1130534362850115672) (lf 16309182611) (lf 16309182611)) (node (lf 1103514964915290292) (lf 118753162035248) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 112711552868493) (lf 9298122870339612098590) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669463) (lf 1130504671069667342) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272277) (lf 1071931485487497224) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 1071975465952673872) (lf 3547567) (lf 3547567))) (node (node (lf 14295408773) (lf 100067101294636) (lf 14295408773) (lf 14295408773)) (node (lf 516143) (lf 16846225512) (lf 516143) (lf 516143)) (node (lf 140752589668568) (lf 972855590743834638) (lf 140752589668568) (lf 140752589668568)) (lf 3227973)) (node (node (lf 1315106069726666756) (lf 116560312827956) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 44535120437257) (lf 138004279394352) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 108864805060676) (lf 16040943819) (lf 16040943819)) (lf 3408255))) (node (node (node (lf 9597689991) (lf 6641602572536254922782) (lf 9597689991) (lf 9597689991)) (node (lf 7717953587) (lf 1130531058946473992) (lf 7717953587) (lf 7717953587)) (node (lf 119311307415701) (lf 140753461534830) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913369) (lf 972878680488017976) (lf 7986913369) (lf 7986913369))) (node (node (lf 96216999387271) (lf 105565196386356) (lf 96216999387271) (lf 96216999387271)) (node (lf 12953526453) (lf 16845537300) (lf 12953526453) (lf 12953526453)) (node (lf 2056415) (lf 9395634188) (lf 2056415) (lf 2056415)) (node (lf 3211543) (lf 9076897081329353392216) (lf 3211543) (lf 3211543))) (node (node (lf 14429642887) (lf 9298077842039919706156) (lf 14429642887) (lf 14429642887)) (node (lf 106115624304824) (lf 882795697320525860) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852630117) (lf 1107966880113098772) (lf 7852630117) (lf 7852630117)) (lf 3424597)) (node (node (lf 127005338427527) (lf 112162400469046) (lf 127005338427527) (lf 127005338427527)) (node (lf 128106595131529) (lf 1130537659237564472) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676941) (lf 14496235600) (lf 15906676941) (lf 15906676941)) (lf 95667175669776))) (node (node (node (lf 1188989885118226438) (lf 7379508364282998194206) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 64325255864341) (lf 1130493675819008012) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 118756383326216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 972885277557784644) (lf 2072701) (lf 2072701))) (node (node (lf 44533509398543) (lf 138551351017536) (lf 44533509398543) (lf 44533509398543)) (node (lf 1466523) (lf 1130534358286712852) (lf 1466523) (lf 1466523)) (node (lf 8389369933) (lf 7969885229540465754124) (lf 8389369933) (lf 8389369933)) (lf 3260709)) (node (node (lf 14564139145) (lf 105564793733166) (lf 14564139145) (lf 14564139145)) (node (lf 1026937276964864197) (lf 140748495478820) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9003074085041038983332) (lf 108862657576996) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342691)) (node (node (lf 1417261) (lf 7822338327135587500096) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1130538759554515012) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960233) (lf 134156257230956) (lf 16040960233) (lf 16040960233)) (lf 7822194185559232315408))))) (node (node (node (node (node (lf 90119) (lf 7527055287578597376016) (lf 90119) (lf 90119)) (node (lf 26941055082509) (lf 138551351017536) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 1130522267014070342) (lf 130305886871749) (lf 130305886871749)) (node (lf 17181819116) (lf 17181884534) (lf 17181819116) (lf 17181819116))) (node (node (lf 9731907717) (lf 9297969747952281223198) (lf 9731907717) (lf 9731907717)) (node (lf 103916265447589) (lf 882790748511567884) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 8707601867903835865096) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224719085) (lf 1107993268392165444) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10035389090457605750792) (lf 138551887888456) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9224227824150015983770) (lf 738675561106538518) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 8560262104693537964044) (lf 16980386013) (lf 16980386013)) (lf 3227943)) (node (node (lf 118759605059720) (lf 7822320302841473335342) (lf 118759605059720) (lf 118759605059720)) (node (lf 1630279) (lf 1130511269750145062) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 134151425392676) (lf 7047274535) (lf 7047274535)) (lf 3342697))) (node (node (node (lf 2483134469) (lf 7379562399781945344016) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 9298167931624653324364) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513262256791060552) (lf 130852286480464) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 68727329169461) (lf 8560181054193896308774) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3020038157) (lf 7896107270340352737310) (lf 3020038157) (lf 3020038157)) (node (lf 34638441930791) (lf 1130538755796418572) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973401673) (lf 9076680864566774104072) (lf 5973401673) (lf 5973401673)) (node (lf 3187075) (lf 8781623065464292442182) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 9297942734051098345516) (lf 1220629) (lf 1220629)) (node (lf 16980091053) (lf 2056240) (lf 16980091053) (lf 16980091053)) (node (lf 12986944728738600517712) (lf 17181032462) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391803)) (node (node (lf 10551960982613777367054) (lf 105565196386356) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 48933166964805) (lf 140748629696550) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 16375513136) (lf 15503777959) (lf 15503777959)) (lf 3187075))) (node (node (node (lf 1105927) (lf 94568603549726) (lf 1105927) (lf 1105927)) (node (lf 1071961176664227982) (lf 828747552714588168) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972254741) (lf 1071984265065775208) (lf 48933972254741) (lf 48933972254741)) (node (lf 974903) (lf 1108013059601662000) (lf 974903) (lf 974903))) (node (node (lf 918828891648401546) (lf 109962706092076) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9076626847213796245654) (lf 137998239399950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 8707836055084459556872) (lf 778323) (lf 778323)) (node (lf 3326217) (lf 1071984262045827152) (lf 3326217) (lf 3326217))) (node (node (lf 47830836371475) (lf 7527136367765052981292) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819292335) (lf 16375832692) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 9932505108) (lf 1892581) (lf 1892581)) (lf 3211591)) (node (node (lf 98967590576260) (lf 9298122882434240004148) (lf 98967590576260) (lf 98967590576260)) (node (lf 48933703852041) (lf 138005219033136) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792429613) (lf 134153572876356) (lf 68726792429613) (lf 68726792429613)) (lf 6346391609265000529936))) (node (node (node (lf 11208351879) (lf 7822194193255813709854) (lf 11208351879) (lf 11208351879)) (node (lf 12282388627) (lf 1130537656016338952) (lf 12282388627) (lf 12282388627)) (node (lf 8117540287063797563540) (lf 8707493781512778776584) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852597337) (lf 8560262128882793775160) (lf 7852597337) (lf 7852597337))) (node (node (lf 711647915559436422) (lf 138550545711156) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1414164371881738282) (lf 137998641790996) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 2056395) (lf 134149814779916) (lf 2056395) (lf 2056395)) (lf 3473693)) (node (node (lf 118209782210711) (lf 9298113870836938735660) (lf 118209782210711) (lf 118209782210711)) (node (lf 1613893) (lf 1130522264732368932) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 118757322850326) (lf 6778560549) (lf 6778560549)) (lf 3490139)) (node (node (lf 126456052375686) (lf 117659958689846) (lf 126456052375686) (lf 126456052375686)) (node (lf 1044953874296258696) (lf 138001863278660) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104127590605) (lf 16509747280) (lf 139104127590605) (lf 139104127590605)) (lf 112159850332176)))) (node (node (node (node (lf 1138821) (lf 9297942718657935556624) (lf 1138821) (lf 1138821)) (node (lf 90671650296583557193433100) (lf 112163608428616) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121509793800333) (lf 1071965573368102982) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986913395) (lf 1071946878650023972) (lf 7986913395) (lf 7986913395))) (node (node (lf 900799099506311300) (lf 100066161770526) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134702591025301) (lf 85221547048972) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 882780298319101960) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345131196) (lf 9002983993249698086980) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 79724123619464) (lf 138552156323916) (lf 79724123619464) (lf 79724123619464)) (node (lf 8389140541) (lf 137998776008726) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 7305586271203111387150) (lf 1826911) (lf 1826911)) (lf 3244331)) (node (node (lf 1269899) (lf 117659421818926) (lf 1269899) (lf 1269899)) (node (lf 12027736550504451858438) (lf 137999850012710) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7986798663) (lf 129753513033766) (lf 7986798663) (lf 7986798663)) (lf 3162479))) (node (node (node (lf 4630814725) (lf 9298023783451228373008) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060967) (lf 9298122900026426048596) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728595) (lf 135250333057104) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 972878680487821360) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5167751181) (lf 7896125284738862252062) (lf 5167751181) (lf 5167751181)) (node (lf 65424633258007) (lf 10403037198) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709622509781) (lf 8560181037701221892104) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260675) (lf 8781695123058330501190) (lf 3260675) (lf 3260675))) (node (node (lf 5704425477) (lf 7527082324569524437036) (lf 5704425477) (lf 5704425477)) (node (lf 4362592303) (lf 16845930564) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401323098192) (lf 7969741115451901263886) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375425)) (node (node (lf 999886538786652302) (lf 7527172400960118521908) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729796874311) (lf 108862053597232) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257865) (lf 108863999754296) (lf 15638257865) (lf 15638257865)) (lf 3416479))) (node (node (node (lf 4764803079) (lf 105563719991326) (lf 4764803079) (lf 4764803079)) (node (lf 35737416605713) (lf 891797947497889800) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762089264516544363790356) (lf 140753058881640) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805189939383) (lf 7969876246530466807864) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 25840603766799) (lf 138550008840236) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737953558581) (lf 1130531059349127182) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 8707908112678497615880) (lf 1827037) (lf 1827037)) (node (lf 3244303) (lf 1108019656671526992) (lf 3244303) (lf 3244303))) (node (node (lf 10671546515) (lf 9298023798844391161900) (lf 10671546515) (lf 10671546515)) (node (lf 1581121) (lf 2097307) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 134150351650836) (lf 1990891) (lf 1990891)) (lf 3391821)) (node (node (lf 1026919682631049348) (lf 7822284278442500816950) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128106595147973) (lf 138001057972280) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429720636300764741676) (lf 118760544075846) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 7084261372214724771856))) (node (node (node (lf 13356032135) (lf 7379481342685233922078) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 698136016963354636) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 8707502788712033533960) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1693418338862825560) (lf 9076843020541638803512) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 783713206178758790) (lf 117659958689846) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1548443) (lf 1130512368053829652) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 7305649320498383061004) (lf 6510321749) (lf 6510321749)) (lf 3408159)) (node (node (lf 14563860629) (lf 98967723868206) (lf 14563860629) (lf 14563860629)) (node (lf 11953940561512800755716) (lf 1130533259848810532) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638241445) (lf 9076536757075279380502) (lf 15638241445) (lf 15638241445)) (lf 3490145)) (node (node (lf 10994736874783114616842) (lf 9298122883533751631926) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 13758980235) (lf 1130531062973005892) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 134154915053656) (lf 1957999) (lf 1957999)) (lf 6420241635954756255760)))) (node (node (node (node (lf 1204363) (lf 7527082309176361648144) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 116561655005256) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062962225558880396) (lf 1107994370387132486) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880275) (lf 9002893903664964468772) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476770955) (lf 7379562407478526738462) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759972) (lf 1130531059214909452) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 828737103596027912) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014640521278) (lf 1153055658179723332) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 9731932296) (lf 117661971955796) (lf 9731932296) (lf 9731932296)) (node (lf 499757) (lf 137998776270870) (lf 499757) (lf 499757)) (node (lf 778327) (lf 91268994875406) (lf 778327) (lf 778327)) (lf 3244337)) (node (node (lf 156136825651212) (lf 9298122879135705120814) (lf 156136825651212) (lf 156136825651212)) (node (lf 127007083520135) (lf 1130531060959739942) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577798375) (lf 12348489776) (lf 16577798375) (lf 16577798375)) (lf 3309935))) (node (node (node (lf 13221568645) (lf 112159850332176) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971431) (lf 1130481580922486792) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916691) (lf 1130531064315183192) (lf 14295916691) (lf 14295916691)) (node (lf 1135041812513980628) (lf 972885277557686320) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 112711552835723) (lf 138549069316126) (lf 112711552835723) (lf 112711552835723)) (node (lf 101717107957927) (lf 747682759824424974) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272279) (lf 972852292208951304) (lf 15101272279) (lf 15101272279)) (node (lf 3416479) (lf 9076897071433748742214) (lf 3416479) (lf 3416479))) (node (node (lf 14295408787) (lf 9297969755648862617644) (lf 14295408787) (lf 14295408787)) (node (lf 4228309023) (lf 2056272) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095064) (lf 891790796914212878) (lf 123709958095064) (lf 123709958095064)) (lf 3547567)) (node (node (lf 1351717) (lf 112162266251316) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 118757658394672) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960491) (lf 134152767569976) (lf 7449960491) (lf 7449960491)) (lf 3539325))) (node (node (node (lf 2617434119) (lf 116558836432926) (lf 2617434119) (lf 2617434119)) (node (lf 1466419) (lf 972862740790706184) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 1130537662861443182) (lf 134704470319301) (lf 134704470319301)) (node (lf 1112522164304265398) (lf 7969885253729721565240) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 87420906365067) (lf 112161863598126) (lf 87420906365067) (lf 87420906365067)) (node (lf 106115288719541) (lf 1098963530759962638) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 9003074032256896827400) (lf 1810587) (lf 1810587)) (node (lf 3195157) (lf 8781695132953935151192) (lf 3195157) (lf 3195157))) (node (node (lf 12282224791) (lf 9298059827641410191404) (lf 12282224791) (lf 12282224791)) (node (lf 1441187619047702576) (lf 90170355744804) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852597349) (lf 9002893894868871446548) (lf 7852597349) (lf 7852597349)) (lf 3244369)) (node (node (lf 10847144912193109417990) (lf 109963377180726) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128106595147913) (lf 1071957876786708536) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639757) (lf 134153707094086) (lf 139104127639757) (lf 139104127639757)) (lf 7822131135164449013776))) (node (node (node (lf 9740205138888510980100) (lf 9297942726354516951070) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64324987412501) (lf 10403020812) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 107761266884616) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072827) (lf 9002902928456405270596) (lf 2072827) (lf 2072827))) (node (node (lf 44531361898509) (lf 1572928) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564827) (lf 1130531059751780372) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 76971183046668) (lf 6241820749) (lf 6241820749)) (lf 3178789)) (node (node (lf 12416360585) (lf 7896026214343152943150) (lf 12416360585) (lf 12416360585)) (node (lf 117111478853765) (lf 1130537657895387172) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 11006246948) (lf 16443547845) (lf 16443547845)) (lf 3195235)) (node (node (lf 11745452171) (lf 7896107289032050409536) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921925) (lf 1098986071620747332) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943791) (lf 134155988795496) (lf 16040943791) (lf 16040943791)) (lf 7379472327789397770256)))) (node (node (node (node (lf 1409359877) (lf 7084369458605781860368) (lf 1409359877) (lf 1409359877)) (node (lf 846771849111306380) (lf 9298113886230101524552) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395977) (lf 138003205521488) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329415253) (lf 8560262117887677497380) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7453250302387237781643) (lf 9298023791147809767454) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424645268) (lf 1130534357749841932) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 7969876220142187741192) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224555201) (lf 1098987168514834502) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10134659219) (lf 7379481350381815316524) (lf 10134659219) (lf 10134659219)) (node (lf 12953559213) (lf 16845668388) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 118756785979406) (lf 15101321375) (lf 15101321375)) (lf 3522869)) (node (node (lf 52228882882575) (lf 7822239241346715402292) (lf 52228882882575) (lf 52228882882575)) (node (lf 1035945575462789254) (lf 1098969578946330662) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040911047) (lf 14496235568) (lf 16040911047) (lf 16040911047)) (lf 3375481))) (node (node (node (lf 11074183301) (lf 117657408552976) (lf 11074183301) (lf 11074183301)) (node (lf 855780147877691534) (lf 738675560167014408) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1089988771796639890) (lf 1130537661385048152) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1135041811574325428) (lf 129749620490288) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 112711552835717) (lf 95669054717996) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968320663) (lf 882790748645785614) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368585) (lf 1098953083654373384) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 1098997064119550032) (lf 3178761) (lf 3178761))) (node (node (lf 14295670933) (lf 7822239236948668891180) (lf 14295670933) (lf 14295670933)) (node (lf 516127) (lf 15838961772) (lf 516127) (lf 516127)) (node (lf 140752589652184) (lf 1044913185855504398) (lf 140752589652184) (lf 140752589652184)) (lf 3260741)) (node (node (lf 1315106070263537668) (lf 117659824472116) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 57730333745221) (lf 138004547862576) (lf 57730333745221) (lf 57730333745221)) (node (lf 9224444023324234301610) (lf 13153992772) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441023))) (node (node (node (lf 10134560903) (lf 6715389548831227346974) (lf 10134560903) (lf 10134560903)) (node (lf 11289920813158069854226) (lf 1130533257969762312) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 134704738771093) (lf 1130538762775740532) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913337) (lf 1044936275599687736) (lf 7986913337) (lf 7986913337))) (node (node (lf 96217938927759) (lf 109963242962996) (lf 96217938927759) (lf 96217938927759)) (node (lf 105565532897460) (lf 738675560972320788) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826971) (lf 101164465455116) (lf 1826971) (lf 1826971)) (node (lf 3277079) (lf 1153055659521900632) (lf 3277079) (lf 3277079))) (node (node (lf 14429905047) (lf 116559775957036) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231151800) (lf 1130511269615927332) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 9076843000750429503508) (lf 7315693637) (lf 7315693637)) (lf 3539285)) (node (node (lf 127005875298439) (lf 7822338321638029361206) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107668906121) (lf 1130538758749208632) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676909) (lf 15570108496) (lf 15906676909) (lf 15906676909)) (lf 98965710602256))) (node (node (node (lf 1188989885118226436) (lf 7527082316872943042590) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 64324987297813) (lf 747682759690207244) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038389123694614) (lf 127552476479496) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711436585663037532) (lf 1044942872669454404) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 26939175837705) (lf 112163608428616) (lf 26939175837705) (lf 26939175837705)) (node (lf 2056371) (lf 1130537656821645332) (lf 2056371) (lf 2056371)) (node (lf 761933) (lf 8707754992490189996044) (lf 761933) (lf 761933)) (lf 3309861)) (node (node (lf 101165137297544) (lf 7822284274044454305838) (lf 101165137297544) (lf 101165137297544)) (node (lf 954875284611965060) (lf 91269867372582) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1892455) (lf 11006509092) (lf 1892455) (lf 1892455)) (lf 3178857)) (node (node (lf 26941055131685) (lf 7896125303430559924288) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162573) (lf 140750642962500) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248936173) (lf 135255768875116) (lf 17248936173) (lf 17248936173)) (lf 9297933711458680799248))))) (node (node (node (node (node (lf 155659) (lf 95667175669776) (lf 155659) (lf 155659)) (node (lf 59926672416805) (lf 7896161332227578953792) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713566560397) (lf 1044943975603830854) (lf 112713566560397) (lf 112713566560397)) (node (lf 17181819112) (lf 747687701318516772) (lf 17181819112) (lf 17181819112))) (node (node (lf 110510650499205) (lf 7084369466302363254814) (lf 110510650499205) (lf 110510650499205)) (node (lf 134702859493557) (lf 1130511268005314572) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116164807) (lf 7969741112153366380552) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719037) (lf 140750642348100) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10035389090457605734408) (lf 1671244) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362575925) (lf 1130493676490096662) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 8707836057283482812428) (lf 14832804045) (lf 14832804045)) (lf 3260711)) (node (node (lf 118759605043336) (lf 112161863598126) (lf 118759605043336) (lf 118759605043336)) (node (lf 1468229559387750471) (lf 891803996086911014) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 7986864231) (lf 135250937036836) (lf 7986864231) (lf 7986864231)) (lf 3195245))) (node (node (node (lf 4630618117) (lf 7527136352371890192400) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763625100) (lf 117661971955796) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513254010118275088) (lf 138004682096720) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 139104664576213) (lf 9076689888258703278118) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5167521805) (lf 9298059819944828796958) (lf 5167521805) (lf 5167521805)) (node (lf 31339772698647) (lf 140747891376140) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332425) (lf 1153029265873731592) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 9002983994349209714758) (lf 3195139) (lf 3195139))) (node (node (lf 3556941843) (lf 6715425585324827770924) (lf 3556941843) (lf 3556941843)) (node (lf 1135012671898681516) (lf 12349300792) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1585320401457348696) (lf 6125057700878335901710) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3506491)) (node (node (lf 105014031999119) (lf 7822284277342989189172) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729259987013) (lf 138001057775664) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 16509747248) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3219847))) (node (node (node (lf 1006706695) (lf 95668115193886) (lf 1006706695) (lf 1006706695)) (node (lf 35737416622125) (lf 1130504670667014152) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327403610133) (lf 1130534363923857512) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986667575) (lf 1108019656671526960) (lf 7986667575) (lf 7986667575))) (node (node (lf 918828891447050372) (lf 112161729380396) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651826838) (lf 972862741193359374) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 8781623031379431981064) (lf 778315) (lf 778315)) (node (lf 3195149) (lf 1099005860212703312) (lf 3195149) (lf 3195149))) (node (node (lf 47832447049751) (lf 105564659515436) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292319) (lf 16846323828) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 107762072190996) (lf 1925349) (lf 1925349)) (lf 3227975)) (node (node (lf 125356406571173) (lf 7379562420672666271798) (lf 125356406571173) (lf 125356406571173)) (node (lf 57729796874249) (lf 882806692436803640) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 135253084520516) (lf 68726792233005) (lf 68726792233005)) (lf 6420178585559972954128))) (node (node (node (lf 13355835527) (lf 7895981169550786134046) (lf 13355835527) (lf 13355835527)) (node (lf 16308953267) (lf 1107970729612066824) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406036) (lf 9076428662987640897544) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852597305) (lf 9002983986652628320312) (lf 7852597305) (lf 7852597305))) (node (node (lf 783705509597364358) (lf 109963377180726) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1564861) (lf 1130504671472320532) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 135249326424076) (lf 1663131) (lf 1663131)) (lf 3490077)) (node (node (lf 7896026205551422750854) (lf 9298122878036193493036) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 46734412161093) (lf 1044925283906158628) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 127553416003606) (lf 15906709733) (lf 15906709733)) (lf 3318163)) (node (node (lf 1035927981531652230) (lf 138550679928886) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044953874296242312) (lf 972885282054144068) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 130307497500845) (lf 2097232) (lf 130307497500845) (lf 130307497500845)) (lf 1179664)))) (node (node (node (node (lf 1204357) (lf 6715425569931664982032) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 7822338331533634011208) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 1130534361642156102) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852679251) (lf 7305793448880598712356) (lf 7852679251) (lf 7852679251))) (node (node (lf 1138699) (lf 7822239229252087496734) (lf 1138699) (lf 1138699)) (node (lf 134702859460757) (lf 137998105182220) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061571270) (lf 74772159791112) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513900345000124) (lf 8707908145663846449220) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 79724123619464) (lf 1753174) (lf 79724123619464) (lf 79724123619464)) (node (lf 4094074925) (lf 882790749182656534) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 675618014800035854) (lf 6510338135) (lf 6510338135)) (lf 3457325)) (node (node (lf 156134677839884) (lf 138550143057966) (lf 156134677839884) (lf 156134677839884)) (node (lf 1468229559387742214) (lf 972868789379727398) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7986798631) (lf 130853024677926) (lf 7986798631) (lf 7986798631)) (lf 3211631))) (node (node (node (lf 9463472261) (lf 109960827043856) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060943) (lf 698134917183275016) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 138005219033168) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461493) (lf 1044936275599491120) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 81000834017446539126980612) (lf 9298077834343338311710) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424633159703) (lf 16845488142) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441764553) (lf 9002902895471056437256) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293443) (lf 9003056051943247773766) (lf 3293443) (lf 3293443))) (node (node (lf 5704687637) (lf 98967589650476) (lf 5704687637) (lf 5704687637)) (node (lf 4362592287) (lf 13288824902) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490649) (lf 7305739393590442262542) (lf 141302345490649) (lf 141302345490649)) (lf 3408193)) (node (node (lf 999903581552459926) (lf 109963242962996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120453641) (lf 138001997414448) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241481) (lf 12348686392) (lf 15638241481) (lf 15638241481)) (lf 3441021))) (node (node (node (lf 1543626759) (lf 109961766567966) (lf 1543626759) (lf 1543626759)) (node (lf 1369121227842879504) (lf 1130512367248523272) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 102762974726248130400632852) (lf 1130534364192292972) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805928259798) (lf 8560172056890246201400) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 25840603750411) (lf 100067235512366) (lf 25840603750411) (lf 25840603750411)) (node (lf 3825655861) (lf 1130533258372415502) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 9003056017858387312648) (lf 1810643) (lf 1810643)) (node (lf 3522833) (lf 140753863868496) (lf 3522833) (lf 3522833))) (node (node (lf 12282159251) (lf 7527172396562072010796) (lf 12282159251) (lf 12282159251)) (node (lf 11806208975238779568176) (lf 2097403) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 133056612319460) (lf 135249863294996) (lf 133056612319460) (lf 133056612319460)) (lf 3440973)) (node (node (lf 1368103) (lf 7896071254737473241142) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 1130522266074546232) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980484331) (lf 127556637229126) (lf 16980484331) (lf 16980484331)) (lf 7379409277394614468624))) (node (node (node (lf 7305658333200028598407) (lf 95668115193886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339638579237) (lf 698139315498287116) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 8707538817509052563464) (lf 1761367) (lf 1761367)) (node (lf 1693418338862694456) (lf 9076897063737167347768) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1187857) (lf 138550679928886) (lf 1187857) (lf 1187857)) (node (lf 2056381) (lf 85222083919892) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 738667310071709708) (lf 6510321741) (lf 6510321741)) (lf 3440927)) (node (node (lf 12416376969) (lf 7084369475098456277038) (lf 12416376969) (lf 12416376969)) (node (lf 11953940565910847266820) (lf 1071946881670430756) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16443613413) (lf 828744800177422358) (lf 16443613413) (lf 16443613413)) (lf 3514795)) (node (node (lf 11745468587) (lf 7527172407557188288576) (lf 11745468587) (lf 11745468587)) (node (lf 15772246155) (lf 1130533261996294212) (lf 15772246155) (lf 15772246155)) (node (lf 7449960495) (lf 135254426697816) (lf 7449960495) (lf 7449960495)) (lf 6641602564839673528336)))) (node (node (node (node (lf 80273610948740) (lf 98965710602256) (lf 80273610948740) (lf 80273610948740)) (node (lf 103915460010125) (lf 117661166649416) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097464460) (lf 1130538759688732742) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880243) (lf 7969885242734605287460) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624254603) (lf 7527136360068471586846) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759956) (lf 1062934733606715404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 8560117987306438590472) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014103650366) (lf 972886377069412422) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1543675923) (lf 138552693194836) (lf 1543675923) (lf 1543675923)) (node (lf 8389107757) (lf 1130533258909286422) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 9529851918) (lf 6376054815) (lf 6376054815)) (lf 3309873)) (node (node (lf 1279072875734794252) (lf 7084369478396991160372) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 126458200129735) (lf 1130533259983028262) (lf 126458200129735) (lf 126458200129735)) (node (lf 15638257863) (lf 13153894448) (lf 15638257863) (lf 15638257863)) (lf 3342703))) (node (node (node (lf 10000375941) (lf 7822338300747308433424) (lf 10000375941) (lf 10000375941)) (node (lf 131404458746023) (lf 1130484879457419272) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309215443) (lf 1130533263338471512) (lf 16309215443) (lf 16309215443)) (node (lf 1135041812513980596) (lf 108857020432432) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 95117487743109) (lf 7896161313535881281566) (lf 95117487743109) (lf 95117487743109)) (node (lf 101717107859607) (lf 1130494775464869902) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384969) (lf 1044909887320621064) (lf 14564384969) (lf 14564384969)) (node (lf 3449251) (lf 1153055658313941062) (lf 3449251) (lf 3449251))) (node (node (lf 117110136283283) (lf 7084369473998944649260) (lf 117110136283283) (lf 117110136283283)) (node (lf 516151) (lf 16846094424) (lf 516151) (lf 516151)) (node (lf 1153045214564942040) (lf 7969885230639977381902) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178821)) (node (node (lf 29140078338053) (lf 7822338320538517733428) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933703852101) (lf 138003205521456) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960235) (lf 135252279214136) (lf 16040960235) (lf 16040960235)) (lf 3359103))) (node (node (node (lf 4764917767) (lf 138549069316126) (lf 4764917767) (lf 4764917767)) (node (lf 3691421747) (lf 1130522262853320712) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 1108016360619688046) (lf 117112149942421) (lf 117112149942421)) (node (lf 135805122822326) (lf 8560181064089500958776) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 96216999387275) (lf 1425454) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416639157) (lf 1107970730014720014) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 78074720927756) (lf 1827027) (lf 1827027)) (node (lf 3277077) (lf 9003056061838852423768) (lf 3277077) (lf 3277077))) (node (node (lf 14429708439) (lf 112161729380396) (lf 14429708439) (lf 14429708439)) (node (lf 1441187619047669808) (lf 137999715532836) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258181) (lf 9076689878363098628116) (lf 7047258181) (lf 7047258181)) (lf 3375445)) (node (node (lf 100617059360903) (lf 7896107283534492270646) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906181) (lf 1130534360702631992) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307900154029) (lf 135253218738246) (lf 130307900154029) (lf 130307900154029)) (lf 9297870661063897497616))) (node (node (node (lf 9740205138888510980100) (lf 6715425577628246376478) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339638464533) (lf 16845471756) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 108860778528776) (lf 65426915254295) (lf 65426915254295)) (node (lf 2056435) (lf 9076689904751377694788) (lf 2056435) (lf 2056435))) (node (node (lf 26939175854089) (lf 116561118134336) (lf 26939175854089) (lf 26939175854089)) (node (lf 2056383) (lf 1130533258775068692) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 972854491231944716) (lf 8389369941) (lf 8389369941)) (lf 3195173)) (node (node (lf 14563844233) (lf 9297978763947629002798) (lf 14563844233) (lf 14563844233)) (node (lf 125908377247941) (lf 1107975678689460260) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 101166076067876) (lf 16443547813) (lf 16443547813)) (lf 3228003)) (node (node (lf 15772016811) (lf 9298059838636526469184) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162635) (lf 1130537660042870852) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911023) (lf 135255500439656) (lf 16040911023) (lf 16040911023)) (lf 7527046280379342618640)))) (node (node (node (node (lf 2483101701) (lf 100065222246416) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763674276) (lf 116561923440716) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388905489) (lf 127553751547984) (lf 44535388905489) (lf 44535388905489)) (node (lf 8389566549) (lf 8707836070477622345764) (lf 8389566549) (lf 8389566549))) (node (node (lf 1155085) (lf 7527172388865490616350) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 1098963530625744908) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 8560172030501967134728) (lf 5973401685) (lf 5973401685)) (node (lf 17248821441) (lf 1107994367903793222) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013707411) (lf 7527055302971760164908) (lf 12013707411) (lf 12013707411)) (node (lf 16980123837) (lf 11141341222) (lf 16980123837) (lf 16980123837)) (node (lf 14967038111) (lf 130851414065166) (lf 14967038111) (lf 14967038111)) (lf 3408183)) (node (node (lf 1288081172555022350) (lf 7896026217641687826484) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 126458200121478) (lf 1130537658029604902) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040911015) (lf 15570108464) (lf 16040911015) (lf 16040911015)) (lf 3424633))) (node (node (node (lf 13221666949) (lf 123154966773776) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664260774) (lf 1130493675550572552) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 1130538760896692312) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1044953867785797680) (lf 2023543) (lf 2023543))) (node (node (lf 774698310208405636) (lf 98967589650476) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7010591510958326464662) (lf 891797947900542990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272265) (lf 1107960283043332104) (lf 15101272265) (lf 15101272265)) (node (lf 3211529) (lf 1108004263508508752) (lf 3211529) (lf 3211529))) (node (node (lf 954862087049461892) (lf 7896026213243641315372) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575607) (lf 16846258284) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 140747018469390) (lf 843877) (lf 843877)) (lf 3293509)) (node (node (lf 10773348927599370608644) (lf 138550545711156) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 48933166948361) (lf 130852286480432) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 118760409858116) (lf 1941613) (lf 1941613)) (lf 3506559))) (node (node (node (lf 11208302727) (lf 7084324430306089467934) (lf 11208302727) (lf 11208302727)) (node (lf 12282405043) (lf 1071941932593037320) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 140753864188020) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986815065) (lf 1098979471933440056) (lf 7986815065) (lf 7986815065))) (node (node (lf 96217938911371) (lf 112162266251316) (lf 96217938911371) (lf 96217938911371)) (node (lf 516157) (lf 1130493676355878932) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 107761535320076) (lf 1728715) (lf 1728715)) (node (lf 3375389) (lf 1153056759033544792) (lf 3375389) (lf 3375389))) (node (node (lf 118208171532435) (lf 117659287601196) (lf 118208171532435) (lf 118208171532435)) (node (lf 140750441922748) (lf 891802896575283236) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693605) (lf 90170020102166) (lf 7315693605) (lf 7315693605)) (lf 3424599)) (node (node (lf 100067236438150) (lf 7896125297933001785398) (lf 100067236438150) (lf 100067236438150)) (node (lf 1044953874296258756) (lf 891820488761327684) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16980484301) (lf 15838576720) (lf 16980484301) (lf 16980484301)) (lf 100065222246416))) (node (node (node (lf 9731907719) (lf 98966650126366) (lf 9731907719) (lf 9731907719)) (node (lf 93091568025198314593337364) (lf 1130494775330652172) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 129751499767816) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436585662906428) (lf 1062957271447371844) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 44531361882121) (lf 1638472) (lf 44531361882121) (lf 44531361882121)) (node (lf 1400987) (lf 1130538756333289492) (lf 1400987) (lf 1400987)) (node (lf 1024093) (lf 972854491232206860) (lf 1024093) (lf 1024093)) (lf 3326245)) (node (node (lf 118757323341960) (lf 7896071250339426730030) (lf 118757323341960) (lf 118757323341960)) (node (lf 1026932878649892996) (lf 137999849750566) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449944167) (lf 118758262374436) (lf 7449944167) (lf 7449944167)) (lf 3211625)) (node (node (lf 26941055131661) (lf 9298077853035035983936) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551661581) (lf 108862053679174) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248936169) (lf 135255903092846) (lf 17248936169) (lf 17248936169)) (lf 6641611572038928285712))))))
set_option maxRecDepth 524288 in
private def p32638 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d12823c7670e11411626c8410a08715342fc50419f5a1df281fc22d03a140f62a68634a0771584221836e892f0f3c7d84495892a135c24b4f6f80da3dba81cc4b1206f10c424950358c2215d42a75033888a0dba818c57508b23eca677c01f003633ba817c58d08f20e32816c0790d871d9c361502b8b420b1e030839c858b0b1417882c6818700bc08480c2a05315a42d850278c6a098c31c50258e0a1b363cd86cca047120c1ce502183a2407e7ec80788f27045c15381d302961c1c36ec7930db90a76033839a85330a741748298a03b144419e869520373bbc0d050198a02405e28d85349eab01b47aa501582ae147c249501389020e5a808d01113560c5c4945011861a0c1c1848934a01f00e40e2500d865e144c7cc463d8a0212e429a46398c7a152431c500b8a0a1a6429c47998a06106a387c7990e1d402631086231411401e2bc81cc88af115c2745005812602fa801c6110c6d400630885750c6d3ffe2fc86029ffb0d1c1a481e69ff70d1415f47858e561e127fbcff71d8e3ae43348e5c9ff3009410581ba9fef3fdc75e86671cb53fde33586651cbd3fd604980e28187024c06146578cea1a82329c6530a96195a7f9c3411ecd14f62808503070514ee29e84cd0a753fc63e0872985ca1cd43944fef85661ef4390c7a10e413fb6328864f057a124215dc2bb09213fae28e85349fd3024c0604fe7831a03027f2c4330c3138be04980e49c5b38b47174fe383e2005a7f0c04d1f993f7e15481d29db70d041ad4e6f8b220e2a734ce6f0cce19947344e6f9cde19ac76d4fdd80b20e327edc25f0609399632e865b1cc938962cf854e99133894656805919113896025804d1c493f6607586bc8f570ebc3d54fd78b3e017c0f14c678202040c63348199fae206c30f88189faf1884311884288a7114c7d94fd580ee1bde37b8fd38f4e1afa38ac79b0e293f462d581d11f9f03ac3be4fc78f4a1c423d5c7ab1f8e01da7e6c38b1f9701dc7e4c7431f8f1e9435e47b78f6e1ee43ab4fc5802600540724fc398563f0632c8c2e9f7f0f1c1d68a4e9f7b07bc11e4fbb97b609dc57e4fb9825e3ede30f8afc9f6b1ebc3adc7a10eb53ece1ec8fb1806a0e0230ac54f0cee185427447ab8e021d0c0e9864707190d4619683508d6b1eac35a876b0a4d1e7e3d7866f0d6f1adc3cf4faf89e219f27d6c7a50e853eae15488e68c2719dc3094fa98aae0ee41b64fa78d921be2309c61309d13e9613b8559005206f27d1cfa3020203cc68d4fa399ae03ec6704fa18c621a3a064c1570a3e06ca062c0c5001a0322781c3471e053e667cc85269f3f141c1b984129f030cb47c0462d8c5a189c2a74f9d862e171c3404f9b8a523e661aa86ef8eda1dbc39841af831206ba23dc47b0ebe1bba7cbc527088e064a348c50b0d213e5633a868f0d2218442b7854e9f2700cc1b1c5770516072a1b0c36305ce0d827c8c03f06f91aa635f86a780121aa43534e438a5238fe34b8e319dda1da2717ce3f1c5e198c7224e2d9c6238b43308e429c6319ac32f8e309f1f15ac1bd4f8d856e07927c5c55903753e2607e80ff1b353e1e30882bb0ca93e1613383049f07141c20b4f81861a0d5275fcebf1cb6397432f8e609d7f3afc75c86631d913afe33586611d7d3dfe02080169efb10c42744ad3879a3dd2205c57108160e0a36ac7a70da91e363d2878c95a32b4c56884e89ef715e4020837e8e7f1d9c39f4f798f4e1bda7bbc6110ca93dd62cb839a9ee7047c18246ff89021952359c6b30dfd3d3e00b809d831a0272375cf4f0dd51bce7a28ab88d771bcc29486bb0ee13dae7b586ea9ee317b41214f6f8b4a0e6a7b6c5a303c93dae3dc87689ed304d409d80169ecf07bc1214f658a0e11927b1c5a5073d3d862d281e68d931e6c3644f5f863e0d7a39ec73d0daf1e4c36b47898f361e227aec6110c693d6e28184128e3b1aec38e4f598cea1a427abc7a70e713d562d281e49ea71b843b54f519df21daa7a7c7b90f511d863b787608ebf1adc3af4f4d8e7e1d9c37e4f4b863a3ca2371c71b0f421b8a7a4c15703093d1e39c87a70efd3d160c4818d01c925e6198833b12f13d0e31083130cfd3d060f7823e9e7f15143284f3d9e7a19943338db09e7b36cc3348de89b6b36d46f6866b1be93cee1ac87b29e730654340809f0b7e3ca279bc59b0ca13cd619e88889e671a54798ceed0f513cbe3dd8f2d9df23c82795c31d06b53c861888f209dd30b6c7744f2983de088a793c675064a17a43494f258cb619646f44f2380b6023400680e49e4313fc310867e9e3f3c2c1a94f1d8e5e1b863d686e09e373c2c1a84f19893e10bc2274f17885e11ea78ac0bd03820892789c1930cfe049430d84669e23097c787c1ef06420c12786c4ff03253c2e77c872e9e130c841114f0789fe19fa782c13d030d3c0e0c48155035d3c062ba83808ee71bd4075c7a50e0103a6074801101d51cce35d87328d4b1a943b985429dff146434b4efd823a005a0d8c18903613bee21884669df31eb43d54ef783463bd63968ef38f721baa778c1a31ddf1efc378c76f0de13bb63dc87b69dd7027c1114ee986360d6a773c321043d3b961aa86e78f6e1ee439646b9865a0c2c1238355014a1cc40ca83598d721b9a1abc35905be0d5a771c4f30616064a296c513065e0682295c3eb0821130629684c10a55) (ReplayFast.packedGroup 6 0x350c6bb8d731b0a0a9c13d899b058a34a62ca906499d7205c16988288d47099409144539c3634a20a2cd1319b235f483984531b6a05dc8718ceb1c3635e46af8091004e0fec0278a17105e021403f8f4f114205146bd86a30d621cdc3a59024a1cb112450750e39c3635ec1d18d78a1c31b3435550df88ca137c2094e1d89b214d26dace1b1afa114c6da8e13a0e6357c6bd8d7f08ea285a708c7190e7536d66da80610f56384c70883b91c3943764d790dd1aed3d3e0d684d71e9d43766a1827b1b09436e28e81ac88a735f46758453022220ba86cc1170046434e04886a69f4311847804e1b80c20e62229c4531a2535b603087aa88a7381c8398d7d08a601fc02f8e1b02f633ac83285951ad9386e22980611a5135462c990649a533e5c6be44539c0e41dc70387ab006a15ac1c0837f0a0e41cc70d817702f640c42298d290b2617ec20b85bb07da153c00b8269024534a614c8d7d19d604446bb8d731aa201442c88d29102e08ac16982509e9f06ac0d682f105e613640918f4e9adb0b146bb8d731ada207a70dcfa11c0d35466768d511c3603d48694fa19afa1eac7cb4e079afa381c0308fa0a1af0fb404e50d596be2d8427450d384f6205a6b6c2a7055235b2868c3fb06d940961b6853f071533ae68980fb01ea33aa7e7cf47219539967e790ca9c270f0c1db8e129c1b432c2ab802b0efe3d5c1b74e07a04a35f2694cd291c0e383467580511cc9433e2c1838aa14f014485350cd8b0a0742865c5570b5543262ce839ca0e705c483950c79cde42e68239058a0e741cc6be50af84e21ab2839c05d07323e5c47f504f87f63ea2812c3991f4140866898d7b1ae635d47bbc0531eed3ff68278e6e9fdb15c41bf4fa19b020eb46bd4f979afe0eac6bd4f779cde1644115904e9e7b1a7c1b04e65812208c470bc0d3204a0742707c59f03c536d66da8e17074638426dac3b70756383a3dcc6d700111eb62d2839c8f57165c1ce458f8b1e1eaa3d3c4f31f2d1e962d18fec8f43016c1cd479b809640823bdc58521711de62a985aa8eef06247fe476f8b1242ba3b6cf3d1b691d9e02390a68ec7012c829475580aa41ca3a6c6591cc91d2633a8fa08e6b0ef47bb46e98e6a1ba2367c7350d9d046e3b7811a8e571dbc3b646b18e561ac2362c72b0d891abe3b386ae8e4f1d9c3a4471b8f421c6a356c7ad0d591c963d6874c89971ee426541ed8f3607b238cc79b0ea909763d3825c8d8f1e9c36346a38f4a1a8a2a1c77b0a851c363bc85428da31ddc2a144cb8ec6132a172c72705c91ab639282e484bb1c6412e41ed8e1a07b208dc6d10235002635680088d571aac00446a38d460022357c6af00111ac63588008a18b16741cb508380a6420a80cc4ad2031416602c90589fcb19dc7f24ff98abe3fe2737c0591cdd03260c480c88d2319d43484f2b86823caa091c18b0245186633b86188b7b19e42de468f8cea1a3a346c6750d191a2e33a868a835b06240d641b3831206ca0d5c18903551a4e33a86929e0f0c6478342bd80d20af23c7c5a10f1d3e360348f8c9ec301b47b04f278a163c9a693c05300b2349a861c6450fbd089e0a68016844308841758226a1830f3c1cd476580c20e7a11bc4cb05ca08dc3b24f7780563dda85fc59d07353c461e98481205516362b8858c856b0d1478842378ede1c9a11ac05f1fae167c11a823705691c2e395870a856b079415a8304a17b166c8218f36a177166c32750b9845a3f427b6c01501cd390e2888e42857b0af47b64ffd9ffa06aa85bd0410b5542d615c90b38b460782809c5a120251d663d68758a0c315d48308685087e4004858c26d02613dde2ab90329ec7168c15c8f7688bf01b47b1445788be115a857d0830462413a856c0f100ed42ae2b79060a15311d41c650a78b0a414a852c067073d428e2ab90a18afe16aa84fc0fd00ed42762d1864e8f0b1b143c285aaa1371e1436250998e7201e2244cfd900e5121e2448486a12f165c1d0839aa04701ac811478f80d612341ce47758a861e3c3d387748f2701543c950958a0e119a003c00701a5424e2cb909180c20e6a847c5b30be51e1e3d387868d971e9436547918f361e42846c2090aba0ffc2e6508b8e02093a844c01501d91e5e2f9870b0e561e5a82ac56b08b64152391c7b90e460b92843c5950b62152432845cb8b66172a842c27b089204c2841c58907154206308865088db165c1ea839a88d311a4267846c80fb016403e507f871641f606986cd0e8d3f1e26f84d9091d09460e882510e033f1c380507b8b6215243275079867e0afc174835aa0ef1664832c3db20c941d60158445022e0dbc0a587370db31e9436c50738a7e41b615381d28b1b00ec836407d8b1a411c03e45cd8b661732838c1170295408e2cb83d1204541be11480e6a08f411c3a4506d881e0dfa206c40d080e13a2243c48709d141ae0ae8184a0d31e9c3ba8542a0cf165c1e690658ad616c27efc7490be61d9c3ca407d8b1e3f7a03dc07b000201f2831c02106dd418630886850c693f4e37086ec8e733f4c39c505f804240ea82ec58f055e074a82dc6110c9d415601f9054a0b316440e94f8d8b323e3282bc5930bf141561eb8380a0a708ac0e85051845203b2827c749208e07422c6c58d08e60e32826c46f0ca5412e005857508b20e023a1c7430f4a1af403c50499eae)) (q (ReplayFast.packedGroup 6 0x49262b981c8a3e704948f9524786823ba291bc315236a189437487b5246d491614686369fe3191412b8ff10d29490e18d835ca4831e7c7834f7181963dc291fc06903bd48f62b981c6a4770c6c8d451b18a0246c291cc2db06c148de2e384fb0d053e7627d8f9c8cdf127c30f866ea46b1d6c227523383ae3fea2e9c5dd0ba6153a918c085022948be19892018a2a4802916c61b1e0d48ae321922986621a52877c33f21dd489e3da91c28e37188438d52259dda488e28891b88f6f10bc24f8643089e1edc34a52218a2e3bb490fc33d24013cce28b833d0c863ccc8e151e3864a478a90ec5030a69486605b9218a43743ec16252198162005a90bc25f052d485626c8416a427104c78dc57107011d7678d867e8e3b1c743ae52118a3246e2907c0bb02291c6e12b871a8563073c158471b86261c6a906c4b50a75478e28291e2a41715d41bf5209886a048a903c6e90eb91e8e39987a2a3c71a648f152058d3214ea901cef90cfd48063218694a3ff1ea47a151fd843a15cc0e5471b84fe1c6c8fdc7af0cfd47e618c84ff0b7e1a028fbc31d237947d62188490a3e7186c14b49d78c8619144eb51f18a3612d429b51ef80fe03b28f6ce1d082d47ae18c8680a3d304f414b51e780ca005a8f2c61f0c4226c28f1c5e11eb147863d9872b0a49477e2f191dd8176088a8edc4f71e8547661468638a3af1474781486d86760cf443651d5894613028e9c33d1de21a528e8c5a1072d473e04f85bf044547363dd91cb9df23d0a8e4c4c50895471e14d82f9043d471627b861f0cfd470e30f8f06a3833cc433f51bf8cde1adc3de51bd86820d7a8ddc6490d2946e619b86450d2946de26b846284e709cc10851b18a3646c28dac30f09ea02b48d9c12f032d46c625685368ec31d843df50918b4242428d7c577038d46b60a0863f058546ae0358398a3530cfc16c835ca34f012c1d9859100f23f241c651a58aca44ca8d1c56d234300cc0e4519f82ba35b61ea8d6ca33b011c07b8072a2a344c437b807aa07700b48a88f4d20753bf60318efca337040c03d51998b2207428cbd13301fa3f528cac093018d464e361807a823f047c135519180ca079a844c0632112059a8c7c01f01fa3f548ba4f899f1201ea8c6c585231715642d5518980ce42fa8c3c021213240ea810c449204143ee03290faa30b00e40e45049a09239ba8b2c57922c9460e37b81bca2b700f48ad518183f6044c062517f806e04fa8bec5790082442a8bdc1e3056a07928bcc03d0aee0a440e5517780760df27a7c3cb1e9d122e245839ea2eb156489951738af201041c15171867e3ba28b7c583076a007c8b6c5590f0945ae2a685470c7545a62ac857f223244ca856c01b008e42b28b3c48307961eb28b2c0410701458e00d857f01fe1e163c280768df71bec0de516187e60db285bc57f216d457e020910c9f4300fc7d0513f8ad644fa81fc58b207d457610280aea2b715b48acc2890395455e0368ad2a2a309e48a8515580d63dd28a9c56506d945462b181bca1a31594868514f87d616f28a6c25f05851c1e2cb829c8df71bec09846d78dae1c1a8a5c56b07ae16c28a4c077228f3f640e851458b2e0f442d851438b3216c28a0c069221944fe1e6837ea27b16940f14fcd8b12013400d80ff1f9906fe13681bea107011c7e59082842f0a1410b513b875a16aa89cc3fb11f942de85b838aa26f0db47a385aaa26b016c084809321fd44ce0128205037544c6015912f84ee06f2836c05520d944b62bb81caa257097c1a282c2a253133424951278a8a0e6a892c3211e51448e05d8414a24304f477d511f82a2048a88ec03300be443288dc56d039144667bc877f0b5543062d290c0a22f1404232911589ae14d2889c02d0aca40cc13b91118e821acc0de510f877a443a128c051045616141284217842e0712887c56503763d341b7510d8b3215b4885c1e503c6072c15a81c8a21315e40e55107863a0d6c1798222a20b15e40e451039ef20b3c0de510180c20f540464e6580c211b237dc6d70df523b616582c5054e23b238fc02d0ab216ac3bf8f571ef20db40dd83f303f6030a20dc5851cc90ace38f82b2882b1054268841a9ffb164402c822d1ff9438e01590e2a1ff164402c80eb20de074287ec5e30c05079e11c859f03cd43ee11c8e0e9f9f3f3c82750f9868e0b0a87bc43b0c2e048a87ac58321e71df4878cfad071542a602b90a8a1df0b641ad5025804e0fec21387530ea23d5c7d69024a0fb014c841822f20f943b612f8292a1d7168c0f150e983ee153a343c6870c71344e2308382828b05146894d799c22413a0a2c1451afa35e404587e6a1cf0fe47d450e3888a0daa870c5050d1543762b88382a18f0d041ae507b8b3a0e7a839c50108c9399673290a6a0cb140c2084137826e048a827c027209d40862b0836e9f2f3d1c1b44f4f88b60e02709c2e70591381e87080d29b0300d46bdc56b06fd35e607d8d7488a716542d841459a26381c0bd81771c36114c0a28d7920421664814829921b935e60178d7b00a635f46c08d750b0603ec1c587471f5a1c643be8427219616ac1f98d790aa20dfa703ce1b08a6384a6dac2a7218d114e6be845321c535de2ca907a9ae726340a389709abf017c0464d438b2a416a229cd7d1c36114c0bb8f9688a741cc229817b20620a6470390771abe) (ReplayFast.packedGroup 6 0x314c5ce8ad50572079a539caa316ee463c8b4804b008e315c5d08ff915ad299e0c6818b1efe299c8558aa716f6463c8b4804b1749299e0c6818b1efe299c5538a6316f5299e2308611031a062c7bf857105da0bec3428637052617f45338a73160b01ec7c48103151929ce2bf84e709ba135427186bf0d861b543c185ab0ab229e46be8add00363f3483090d5022e1684582848d1f0d299e54d8b6f14c74adc8ba4a4589aa138c5e38bf517fa29cc5fc45bb893624c41b2866b0cca197c2dd84d509c629145318a6b14ce29ce2b790ab0c221a1492284648b7724c43358b6b14e63d5c3bf90a30cbe19941b2849b09aa138c62f84630b7611945938c5718b62f5430886852489317e49892c1164f17f45934b6b8042197c33285570d7e1b0c7ab878306de428c21f92c116d616142fe8c61174a317a960cc5718b642ac629438d809a0e32593cf89154d29ce0108735164e3e24537816b00f201245394ba58ade18448558c5b174a4afe2db8e24a57b0ae432852b98aae15645d4804116a94ace0268078a54315ac1eb9142a52b1bdc039493192622c8a8b1c10107f61fda498c93116792b460248072952f024407980ae92630bb417f8223253e2b448b18a3b126200d459584d509ce00d420c8209256524c600c84e709aa28bc01a8033006210645428a9714f24a54549859312624a8495c83dd20514ae65378a8509aa138c5488465088a2562498ca6f14f22a1417684d505f6138c54f829b08d624c294acf8b0dfa1cfc8738a8ca2c7458c53a4785809a154c1da85830f09458e8b180fd04124a7c00c929507fa4a8460f80411afa45d437c86fd0e2a1b0c127822925564674561529589ce135420b80fd041201c417682ff04464a5295bc6fd0d863e2294ac1150fed458e07e8ad1253e00648b1855f22661bf43619295009a01ca94ac55f22661bf436186f90d9203f41048019256e0e840398005008e02bc1fe9294a56f157c89986fd0d861be436480fd0412465c8568005015e0ff49508ac317fe0f348c45295958646245ff516395a2458c10482ed05fe088c273818b09aa06347bf84192542231a8b1c5ff16f53fe60c68189047203b2498c44904fa24c2568c2ff05ea2b441218229253e0bb4111818d0312458c95c8019252a3fe4517803500662a1454b8a790aba093c0dd908d9ef21c4a7fcc209049e1c4c3c38f79211a3fe495b8041006a28f295bca4900662d6a94ac4e709aa2a6c52f8209006a10649598bf0a2c70bfc17a8ad1047e090c114929f00324adc54b91630abe06ec37c8715049e0bfc17a929504854ade17f82f515a208fc121929f031a062495b92b981de039295bc18d03163dfc1148019256e4ae495e8209049e1c5c3618072a57b2a141d492bca57306340c58f7f257201da95bc18d03163dfc95b807b25731afc3608f570e2a093c1048a850aba4a841b652b7809a0e8495e92b9256e303295ec3a1256e2a2295cc209049e1c4c3c3908d17be4ade2d2829ca2c7006427384dd09aa138c54b8a7901fa4adc12787170d863e2403983a1009a4ae2568d16315a22c6a95dc51324d14ae614e90d4a56f15f42d2859916be2d9c0268553076a1e12568cad122c62d0454b8ff90df21c54956818d031203b45564ad1a2c62d0454b8ad0a56b012c81f4ad185da0bfc111818d03122b4445e52ad845e03cc1275163a2c62d02949c59903c5458e26a84e7031a062c7bf8419253e00cc17682ff044616cc8b18a85145e15749568a7d03c615f42cc92931525458e104916325670ffc4ab5163841229249598b8303c616942cc8bdf17d601341da855322c62f8a959c22d11791c06116858b0096093c38081d0a563426c7c452af878e2f8a956c22d0b16012c3cb81d0a52f1e442f94b6ba136432a568c22f01da29b254bcad1252e2a5a568c20504122daa55acab5045e08ac5cc4ab589ce137426a84e3156a08b456852ab831a062407652a9970608ac55e52a7831a06240768f45045203bc8a452a59fb201da951c32f06a54a8695083fd07f22a12950ca8d07fe2f8a94fc18b031a005a94ec04d0b064a6e2ab8784a53344647c55297840e29e294ac0ef1e894a4e0c6818b1efe2a1400c8033145e0f042d587830d864a460c6818900f6467407780e514d91d2628483230e9145f62d2806d22f9071e14581c6a51f02b40ca528d8bee0e6a2e8c5d10bb6153a2ddc5710ade118a0b1c6790b7613a20afc15f02c6005a936c5df0a1610c4257837324da118c945c52b0c594a2621884af08c9091614882448bb307d412145cf8bb2173c2a752878c5218bc2a752858a224a0e9118e310a4d4a061a3851f02ca06ba93fc54b0a8a18ea93ec3e707c2165c1cf527b89e6499293cc34702aa06aa93bc51f02ae06b293ac51f02ae06ba0b0c34702c206aa939c4f324ca3d4c293527189e64994937cf530a511b3e3678770a4db16b41c883dea4d7137c26c8492a4d3068c933cf6b0a4d499618a80a50329498e73e8cb707523a62930c09f0196044292fc5b907e1409e8138292848b15dc0e64241848a0bcc120410d813e043290fc517243d497677c91c2a4b7146c25a8534a4b318843118a1ca4af13c47a152558872048a929c03101193d6618f8f58a4a30c7c34e835ea49f0c6c16d835ca49b01940ef524b8f1e1eb41605235a46a1eba77fc33d1dfd))) (q (q (ReplayFast.packedGroup 6 0x28cc5424a4d85fe0bd4043859900e6078c1218a59031a062452680e501de2ccc53a8b2f165600161fd8004949b0f543d0408794fa021c526471794a229d2043ca7d010e01cc38b8b2f14bf0f3c8c44717964601cc599871705da0bfc10e8a5f09ce13542098a7516562ce41dc8a72952f139c26e84d509c62a2410290d494fb1c5c5998073164624c453e8a97156a17ec5538ac722ea1bf439f8a59209e4aa2563cacb04562e4a553cb5104562ac254bc2f505fe08f446b4a7d85ea0bfc11e8a7d1645021e59182ff05ea2a5c11e808714fb29f45368a558456235a043c2f505fe2a5c11e84e705da1c5c10e8b3300e62c8c26a8a5514b2104c55383fb253e2b1c102894f010e458a563c10116a2349c5588591012208ac83f4a55831606341d18a55154f2d6c55e8b83040a2a8e1158920952f0bb417f8717043a2ccc0398b2309ce135453a8a4d14be29642098a73075a0e8c5f54a7382024a7c5359139165529ae04387e5015a1f6252cc18b031a295601a801694a3081458d4a4d85fe0bd452a4a33840a2d6a3a9c583075a3f3a38bc18d031601cc389c033002d079e2fe8c3080e72c8c17f82f5031a06240398a5117b21c4c61281e7047e2e2c076822d021e201a353c279117d079e59181e714661a9c2cc871305fe0bd40f18ad704851b262c88fe080e71c5c039818b031a1b247bf8a4c80e71c5c519807315120ebc5918bd91262079c3538fe10b1229ca039c71700e62c8c0f38a330d4e24c41fd875317be0ebc2fd8a968ea72c8c0f38a330d4e24c417f818b05da06347bf821d0c0206340c58f7f119208145bd40058746009c21390250ea6001436380ae80e701cc38bcb231466079c53586a68e272c8c49881e7146617ec353407392622c8c0f38a330d4e139c0c584dd09aa138c0c68bd914b20ebc1dd8a8917be3dfc86a820500e61c4c2fd8c0c8e2706340c492ad049e414455f407380361c4c38b86c70d8602bc0028072952f3f345f84a5996462f6452c86c10e32109a52ccb0516451a9e0c5818d1526296460f8c0700362f641d7804d15462a5c1028b671efe2fac0508017007a2bcc35386bf00e91a9e7ab86a702520daa54bca9314b2307c6038bd9154601341d7801b09ce062c26a818d152e2d9c7bf841307c62fac4a78017007a070457989ad025e01d439c836a952f2a8c02683af003606340c48fcd00ee465c62286bf0a7e1b1c54b8acb254e03b411c8b92954701341d7801b031606341fd8beb1efe2d9c8cb853f1fc128ce0f38b39212e2b4c0c6818b002e2c8c4988f7507a229ac3008aa718822c1435f8a331eae30c45fe8b7b07f600f48718b0094d724c43008a6a94e717ec54d4a5f8bf624c2244c04b091240fa52ac23f2555293600d8021150928f62c48fe094671afc7bc91a517f928be7d380ae8d93007c00d8a78848b00f412241e79262297c2db81e707422c8c17f818b05da0bec271818d149215c47bf821d14e628bc51e8a51040a00948ba83ad07861be45268a550d9216748c490c91466120454b83f30a9e0dec2f586270c3129ce0c6818b03ce29247bf8a5f07422c8c1e383b5151a33bc6be8bff22ea462437e8ac30d86467252fc1e70316063452f8f7f149329241e092ae949329441dc8a4894bf079c591818d031229cc5178a5f147a2944102917502021be438a92ad049e28cc114811501c529ce1e483c1078e0ed45ec8be318362a346778c251afa2ffc10291750df21bf438a86c3049e08b45c5916715a22c4a531cc3921462f9a1c6cfcb071929168c4810e83cf2c8c51d81e712622f64539801b148a298c54884e709ba135427190d5231e45a40258047181a2e1c87d8abe953f2f7c5b58b5a94c7006c5ec818b031a3dfc5318bdf1523160c7f04a6380362a4494e8bfe948b28ec4988b2303ce29cc0c5818d148a306c5318b631efe2f9c548d04f0e821b147c44a63a31e45a4025804718722e3c7fc8ac6948b24c459181e7147629cc5318b1b0b5224c45918a3b03ce29cc548860717b2006c0c5818d1efe29145f8857f256216ac2aa8bf5153e2c3c0248ad10d7a03ac81f8aa317052e962a685ea954724c4342818d03163dfc5918a3b17b22a8c5fc8661178e0a2c31c8115097a1f8a551c481215612f43d64a9f83160bd417d818902e6120c0b38bc72496198425e90ab17f1291695890a3219615f42c08a4518ad2a46531801b031606342db85fd0b3a3e2435f86c31eae1e0c5bd85731efe2a442a78bfd209e432c8108581185218446164a91831606347bf8017007a2bbc8278ae894e72f645488ba5154629e42ac801f25221afc3618f571ef21e0c0de8a9f0b562a142bf858107962a6c539848121912a7e1368a79003e156417684d506de428c865843f0c462a6c2be8581153e16dc2fe8a731f2a18e2551c18b031a15cc7bf8017150a006401e8a6f25221afc3618f570f06408485190cb153e2a6c2c085850b6e2a8c53e86111c492e960c5818d15122e942c1804d1efe2a14010929a97b3040c07e8a8c974b29e45448b6b809a45ba593c077009a2cba56bc1151e892b5602c877a94cf0244079907c948b12041cf45bb89023d8a0f3cb231262062c0c685bb03ce28bc5248f7f147a45a452f85fd14d5079e591849b1262062c0c6866b0cca197c5228f7f14e6299c54f8bd916e6463c8b4804b008e) (ReplayFast.packedGroup 6 0x150401c80370076139c07186c30f0629d4544804b16452a2636187830d7e3d5c59e8b8317262b842db859d2042432c5ce85810ade2e84308854e94eb2d6c5a8876f8aae16142d5454189ce038c5368b3d031606345e3854107e6103c548876f151201dc35f86bd1eae03ac5a08fa917061d9c00b806714e92a260c5818d008a005a3b7ca6d09ce150454880e3178e2a243b74a91967a06340778103017e2a4c7a68b4095132cf420783f30d7e1b0c7ab87831f5246345c1454181c62f1c2738a6d031a031c7f381fb01de15047c586fd0d861dbe03b804b163d15067f380ef167a0634063821b178e2d545a8804b0b0a01dc35e86c301d61e0c3b390cd21961502273c0e314da2cf40c680190042007c00e84e70ae2103c2c68383018e0f2c10d8b6318722b722a0ca7504522c12273cc2d16b5038e5368071167a15043b780e30032008400f801d09ce103c59544e7831a031c10d8b5b15ba15c42c6838308b60f9226aca9b154d038e59e818d01c6135427380ef018202fc53981fb04361d045448d7c89cf13540718b3d17fe013403b86bf1eae139c539c3f315962a6a273c04d00ee1afc7bc8b3d031a031c0fd821b1f1635f226ac0e30206135435f8b2689ab040c59e84e709ba1354271818d1eae3de45398b2b1f520fcc06381fb04363e2c54890d494e7040c0388b3d09ce137426a84e3031a15c4207858d0706031c1f2845903f6086c7c590d516e601342c1855500ee426c89d40e3967a002c01d8039153e29cc1f980b901c63d5c5658bdf15362d6c575c10316d52a7e01c800b03f602dc0718f791f162c6a071c0e30d7e01e2071c18d031201340258047170e2afc11c80e294e700e401b803b018a03bc53986bf00f529ce54f8f791eae2cf42ab836f087e2a445758b5f204206f4608826d0ade01ec31d86c30c221e0c60a858121951dbe59e818d175a01342c18a730ede01dc35f86c31eae3de43c18a931682031c95c85aa96830fcc2078bb11f522ea2549cb3d03f6086c7c58b548edf06343b74a73809a2cf40c680ef14e6006401080c1081e2ea2539c0ef167a063453980c1017e0fcc2078bb103f6086c5d48fa916aa1d04544c6b31f1529ce01d8ba90b0643d4865454194da2cf42a080ef14e62eb45df804d151206760c6819d01812a2695c90b694e703bc0818bff184a160c59e8a7315363f9c0628019007600e40fd8b5b0ab24a62539c583009a43cc851454194da15045398a93152230342bf8a8921462ac68c9878295132cf40c5818d17be00ec00b8a89008a45b2553c0c7043635f254dc40f17c52a4e59e818b031a00640018021003e2a4c544907d23ce29d2544c4e709ba1354271818d21aa2a245ef4a93831a2fc45448b6e94eb063455e8a89156129ce5368b3d031a2a6c3b7c019152515065368b3d031a29cc02585850a822eb45df876f157229d47f08a938042007c5d48b551513103c53cc21b018d29d6025800b00324a9a2a0ca7316821614025822d207e1dec3828541252d29ce5368b3d170e2dac6168b5094db29b453c807305fe0bd4032823f00e22a9a536cb9900e601143898a6d180e2eb455f8a89012229cc85686bd0d96034c1178a79181929b603980450e262a4c1da858314da006c7f04a6d8b060ed45368a7521e21af2565c55706d91d8e2c8876295272cf45dc8acb1526307c5338c450bfa313260fc3af183d2a6e54d8bad17722efc2bf8fe097331c4c039807100ce316a5c9cb931732428c5c14a75a15a29d262dc10f0fcd29e653c8b3c98832e2c1158ac2985b00e46164007800e052a61cc4610cca2dca618c15d030130b62b9821b039108de0c6823700e530a623a82af13c9306e1188d7310dd2ff6005802f00e508de7f3819d8bc602fa0cdc19b033a08da37dc56304fa1bea5f5c0cb02152f9e17f82ed031a03040628039043d2f66017808c978f062c0c6806d002d2e3e2b2802d16f73f540dd4b6789ce13540c680c5017e00ec2084b338462162c70b4b2f897e12d41cb4b23878e16148b64b0f8a32068a582c06725552c06708836c95e701940764ad789fe47aa55acef506a52a9e0c4811501d12a6e5dc83b517592a16036913c869f1cbc1a74a7d956a201a53cc5fd169929ce1e38bfe94df45d4535d08d049d296684d877894a30ebc7e64931845a422c81f47b98f7204c238bc475234d1c4e0398b2314ea03cc07e8aad00b628ea0f3c02d0aca1c5c8d2407380e61c4c0f389309467160c86547179e9a0db2043d1750ab24462039c07314b21c5c0438a33149b0eb41dc8bde946706340c5801716461c5c27384d500e629642098a7502020bfc1768033043a28cc1fd8a4c810f2c8c38b808709ce13540398a5908261c4c2cf81e314ea040417f818b05da063400b8033043a2944519904f0e821acc8ba8b1a946700cc5198a6b118929461d0928c8e2f24c427384d500e6296420987130bf62c8c53a82ff03160bb40c68beb07f6005c019821d16ce0814463471380e6062c0c68713164601cc38b8a5105fe0bb410e88c894a329cc5378a5094e700cc94f4a6f94b228cc53783b9152608145b34a6f94b228cc0c5818d002e00640188a6f040a2d9c5b7857f1f9d29be53c8a93153629bc2b2857f1c1a428c3bf8f79025e06f2526cd79084d1c5e0398b23149a07ec8d1871694a32a341028d7c9467)) (q (ReplayFast.packedGroup 6 0x1a84304508d82b60e4c24a508b962646b40d0507f899e137c20c50698dc209348034f719dfe3dc4587505f89fe417a830c359152d417e34090539e762a5a828cef90dc213fc54b8681013e16fc892504f899a4852819cef90dc20c8427f8b0b152e1a0417c91cea05f01940f14c4d8a323132816c5ed0c0540965778c02844f054c113502180b60232803c72f06a93fe60c381811fcf01740464fd5813e3e0a7e7c33903453c3e0c582611e1d3f3627f83191f96064a7a2c4b7030903860708f449f973cec7834fa78e1e1b927d1c1c11fd13e560d8809318813e1e31a82969ec73c741aa4c1f8a0e307a7afc37308293d3e14c8b5108d13d362248e0c9e8b037c00b4f358266005a78bc2630c3139a613080169ccf3c3c131854e9c2f141c1b98bf508c5384636f8ef30345360639786e117e135e604d80930825318611f8c61048535ce01d83e69a4f43a41824d138072446a677cef91535318603281e498bf3c741ab4c5b9f46336c6cd80f51a2d315e07f8cda98a7098c1824c4d819a068a32ac5490a8a1952112c2250535311618281f30a9d070e0e18220988306bc0d8806301cd30e601d83828ecb0f9c3b283de984b017c0ef4c1f86e6104260ac1c1044130461b984bd08d130361258f80980f07cc8a74c038e660d4a5ffc34706092ff60f985bc97f3051c28b81a097eb137c2084bf189fe4992112c2f90449187630e906897c7097c87c4bdf8642070c5eac1ef043d2efe2fa85f70a9d2ee61d19024966701445994bb58b0a1de25d8c3b325652eb6016910e97530eb485b4ba18b0644ea5cec3b91f9d106e1dc841a955b143c55648338ac620ca568c01d15a12e6628c91d2972700948684b8b805640ca5c3c05120a52c8e18a8b22962714645894b05866e2c1254bc319152d2e0e016915296fb01648cc41c78aee071a5bbc3bf20bd2dce0159020891716742454b6f807e3d3a10bc039042d2d8e035916696bf015c8174b5b8b1208bc8474b559cd21964330865f1ccd07362b981cc94e715d45394b51808244125a0c3db1b011eb603687ac967301048034b27867a3bcc7768b2696570d0c93a4b278a322c4c0d0863f0282124a591c4fd251d2c7e28e84bb0a6d2c6e27e83531e3a4a3a589c33d0d292c2e18c84ff0dc23be40c991f31e0d2c1628a91ba95f313e49324aef8a323bcc77681a105561a52544c4fd15112ba6288852695c31da42934add8a1e13cc293447b88f60682563c09100461ee2561c3371e692afe34d8f5e957b149c55cce310d292ab624e8f16954f05541a382be953f08fc121809323cd2a6e18691c4952f13fc0ca4a8d8bc6088a544c0a70329073601c821b039929f62b792be94eb012c86642198ae608640e44a73807e344a531c3db21252936016856506dd28ee0c5818d09cd20ce13e81bc89c709b431c423780160e6a0cec06301d9038e2ab83bd0ef502060718a3b01022ff403f929e81032cf45fe82370106020417f84dd05ea138c0ce80730e26018402f805b00ba08f42488a4d0fb629cc5dc8bad16162ed45318475106529ce040819d00e61c4c17a805f05fe016c11e87db149a018456387e314c729d41d683c3180529360ce8073167a17ec52682f500be0bfc02d823d14c62df2526c07300b60bd402f82ff047a1c4c53e47678aca1d9a0cecb3d17fa0672524c565005a2a22040ca73010201845fe929e8103038c51d8bfd253e2ff45248081167a017c02d8a9b151a2e1c5ff8abf214e08ac07d870511fe1c54526824f0ae216340fd81c9152d2a3602d8aad0102292454d805f00ba011447f8b3d074e0eb45f18b8b162615c47d9858d214e116c546870321b22bba54dcbad17622a4e1d688fe9493292459c4767805a1d9a544d02104fa4442040c0e314762a24039871301021f9a544cb3d03160634017819d0102005a53acc41176129ce0718a3a94db00b42b281ba94c72efc02d8ab90462235a071c0e314932cf43008b4c8ecf0db47a681ba8a83150481686fc8e6b15948a845418aca44c2071c071167a29b407183a10b1a292459c44e78072005a071c0e3167113567ab9161018d038e5368b3d031a139c07180190042007c26a40e389ce038c53685410e6a1d9c5e3803b17c51cd6022806d0e69150627380e30a82298c022873580ce2ec439a8b8a94c7150427387679716012c5d88585254e1cd656180f7254a1d9a379c0f700ed16ee025877a8a83139c07186f30e6a03bc03685bb0f061b0c03c8f450a811cd60368ff9176203dc56146f381c62f1c5368039156201b42738071167a1bcc35f8f571ef229cc2dd8ff91afa46047c546f3956201b403b85411ff216ee8518c248a83011c56144e781c629b42738541001600ec01b80390de629d45448ff91536155c55890a321962dbc57c858122a2315c5ea8a932146408439a8c530b76298a54dcb5b0ab22fc42bf8a91956216aa544c00b007629d401c8037167a2a445ad8ae9157a156402380770d7e1b0c7bc8783037a16ac13e85810afe2fd45fc8a8917e12a460058a75007200dc0388b3d15263ea41f98113018a07ec54d86bf0d863de43c18f8b2146432c56e858120422a4254dc077008e2ab2549c7410d8a01ea548cb6f16ee2dcc544c5b70c2215bc7124a75831203bc08180f91c5e2ae2379c541001629d4077810301f21bca53ac07b14da) (q (ReplayFast.packedGroup 6 0x2327b5cf6b0341335e68d8cd701fe31a2976cd1725da366a933c51324ce06829d0c0ad0fa14e7e0199020a73b24dc939881ca73705fc1448184844b0c8401d803f04494e669cc8ce101fa31e29ccc1010206318a9cbc2f905d60a6a62bcd9b18ae31c2503c4a30952281a9cac2610266048a9c9c157096e12429c8c06300ca46929b0c24d10891f6e3ed936093ff13c427789fea71f108c509538d9cd20c129c5c0610225363e117822b1b1d4e2639585289233128c48c4831895212ac418536b81ee03ec65a536191a24dac46147dba6c21f6a9c3c54b0a8a18d29c2c5af07054e0e031805b03054e0625488b8a53f0c3494f9118a6ff1f0c426824b108d4df654d830d1e3d4dee9bd885904961f129bdc247049a1f1a67bccf70416382a9bcc513065e4dde2948f6b03454dd62558894a6e72ad40d1537186724aea7c0c32d1f024abc434536f884610844c0536d895612a44f9536b84921f829b4c4a911554d9e4239365848e2112934c513065e49a27c3d2ab1f0d4d8e39584c08fb74d743ed5361849a092c45e535f91f60c5c461535d848e1f629adc8f7238a23ea7b8ceed1de607bc1a28f708027004c005813ea6b32c8c78e92aea6af2d4491e900f08291b8e31186e2a6ab15dc31b45418042150237bc0790dee06ea765c6671d954ae600692b8a6a7003400580e4a3670c4427c91b2984b077c612806902f94d4616c8360a6270c741a0931283d30c440f44c4d867631329a7c51f206d4c561a29314a69b36248d7923d0d194d2e1868680a693168430a534783d60c3c35650438a96410a99bc431266d4d161928304a6430c449904f2d9e5a1cbc16983568dc70c4437193069b5f0de402146198876186266eccdd1b5e04046ca53439b524d0669280fb1bcd003e00a800f01814cfe7798eed1ee14cf6183932ca67702641115339849636a2878c24b061643c299bc4b108cd4cd69838f3b23b51b8e09786e2a66700bc060533184ca0b0a786c7a90dbe0c4478682751e0d4cbe18e835ea65b0cc498f532b8bbe1a2a994c72d0f373bb490041e98c8a07a2390c2010e450ac61d985910f3507a619b82cf04ae14645898b991fe21ef406581e90e420ac411e427f825e188c13f53278b2e153a992c2e905854a461a392908c23184493f8650a6470d0c55f53219e5a1cbc98fc2d306a54c2618c9308a0f300dc802502f82aa41e2358c12702561ac2553d27902aa40bc553531d83ae08f298dc26506094c662b681caa62f3f4c58753159de63bb484582f91ee14c4e0f78f390f761bb47b853118f6a3d0a987cf21261b3cc4900530ba59a137c7cf53098dc23be4786827b1e0d4c1e18884f9025e064a982c32b06a53ce618c84ff0dc23be479c4f71867a3dc25fcc33517f14c0e30f8fcaa603151431b52ff89fe473490852fd8dc2064a97dc04122114be62b486368dc71b8c13f468389fe0c643418a96a5ef088c10f92f5807244b2979c4d908254bc601c803705254bbe0628ce8a5db03e463852eb9f4e1cb2974c341157d493e1a0869b249d4b9e32291bea5cb38bc033805b07c54b8e121823f00ca38ba577c33715de1b7a970c519067a068296fc3230c62142434952dd867a2bba587c33d161d4b6e283841909be11aa96cd2cb00660a4a76dc31b1db54b5e7798141033d4b562b6856905314b4e5a88414a5a317b40658240a59f12bc21892cd86e63d92778c33d0a323bc2965c29325560722964c431095e141c1b98462a58f3bb496385ed1dfd4b1e19a8ef31dda2c3c15680cb0e4607a4121528da51a0902962d2c100d208f2156c3370a322c4c15681a098a719dc62952c3806e00e414c52c1848608f40f2c59f03c93df62838f7ca573002c07352b78dc24992958c6111e7e18d2957c30906a9461695591850525422e28c833d1de63bb484552ab852615dc14b4bff84be2ffa954c2010d594a9e28585df0d253e9e7768b12841f3e9c10752a586620d5294fcf0b06a93fd67fa800b20094a767858f06a5370fe45c152978a0e1042948c51f02ca06ca947c5a10ca14a362d18650a4970d643df46a98d5201e27e5cfcb17e149161a18ee88d071ba4341502fa05e0b0a919c4e109a61192913c6df06763bcc62652159e3a0d4a23dc51708f547ce2d68602a3d731cc0818daea3cf016c02f823ca3a70564919428385f20a0c10f51cf864207048a851bb86322a22355c3191e1907b60f686aaa35b0e9c6544eef867a3bba828c31920a1469612f82bea0bf0c6482f5199813e4182341c7b50d05368e6c58d170462368a8c6c22d1bfd1bae375867ca3031b8454b516f8d4237c28b6c1031a3540be2d1902ea2cf1654328516386323c343749226a2c304f42588180887b10f4274501b8a2e0cf458281472035454e19d9200a0a7027c8295033863240ca8a8c02f04393bbe0f7823d1e82032c2f68eef161d44f602f90eaa277090c11e859f2273017c0f24eef9dde3bfa898c4470cfd2f7e2ee8bdea16713ec1fe86809ec342cc7b081df00d212520c7c125031d4466186867ea223195c5a7510f83de0c8c2f086930516087a882c63f1625063e04f818ea1f304f414c50f585ae30c2879c5e3044143c67b18a88a1c7029466d46918bbe1a4286cc30b151143563508da8a1a300ec23250cd80b6018c0bf50b782e606ba856cc030f81425e7aa8494a11f) (ReplayFast.packedGroup 6 0x19645d154ab8cee5282a53c67909ca0c0c26d84d30cbe2e8c9a48577294d52a626d857909a619e4272830326922e8c9aa8659173d529e3328b9ea94b2e349aa8b9f0aaa0ed45d0810315614a3e33b928ea947294c1e18a56a9431684240864ea93f15e433c84e50606136c2698fc10aaa304c61e93490cbe3172831c5570782418aa4ec6591bf93f067e083c70b553f0633c84e50606136c2698c0118564d247e0549b9766429c81f8c271802462456254998cf251529aac6770cea4d52a4bc06701cd426e2d5909b2855413635e8fad209a3f72a4ac5850cee19d435e86c31f5a1e0c7ee85ab0c8e155462e935585164d52a49cb95177619e418082f7047a2b342fc8f7729231674604548f8cf20c0417b859d231208f42fc548d83f6513c0258bbb0b3a311c610948b820624c2a44c3bb180142e685c8fdca64f19e433b9326a90f19e4272830309b6134c5fd934917c1521633586671879520e33b86750c69520600d801d14e151fe3338c2aa8fb15e433b867528f112163358653090a3012a29c6750cb2514c5ed8459270d51ee00d80ff00ed4fe69fc916487ff0ffc1b6547988b218d2a3bc64312e951d6a3a8a57180a0ea45f45475a8ea292c1d98be0a8eb0e941df8a4ea2cf19dc8b35471a8e22fa41dc8c1ca8e71244329445d88ba18d2a22d44517ba199c62e54458cc25112a38c3bd07862f92a37cb3707862cd2a36cc2f28d719845e6546997f6519e3308bc8a8cb120c8d55463a88e510aa30d461075a0ee45f0546198020e9c5f25443a8862f3aa2fc5770c6951763248fdca8b7198460b5459971a016460054578a6a195aa2ac59d0bf1514e330865f179d51462a2864ea89f19e433b85790a9d513611485f88edf51345c0876f1791513633c84e50cee0c0c26d84d3289a4d242a7859d289e19845fd544fa146198462c544d8ae615dca2685850cce2e7aa26c7792897199c62854498cc22e8aa23c66b0cbe2f72a22c65917b5510e3308c3e970f3ff45c08b9f0cd640c45c84b0196422c948538aae88570fe42ae8b0108551dce2c88b870ee629b2a20c20703750146028822b1fa133c61038cf0a747017c9d1543f8aea3beaa1ec3a307f215741c5800106d950ee2cb85b09fa316147e8541d866213c4a0e5439895213b457454378bc618127cdc32f0a263e6a9bbc51309e24ddaa1ac72f0e621e9e3708ef90e561e9c783530585a24c1237bc2070ded4bd614592f4a8670bec17a82bea8630a7c82c542f853e03ac82c509f8036427aa16c01f00ed50ae0258076a4870d049214fdd8b223f72a14cd7d1cbe354e13e8d529ec73d8c7715427893a2b729f8d3f12451509626f84d108c52f6605f8bd8a8471cfc1b853ef8a224fbaa10c50708c53bee28084ad1df5507e27f85251ea23c1aa0ec30d15d24e643b587711df21ccc88c865d06a547a612f82d723d1506e3cf9118a8330c748775417863e1a6c34854158b2e0e5a8a7c4c10dde4cb22eac5d5229d4c7e183931ea827143c2518526a46b476c3129234834b0cf40d2535f86764e62817c2d9205d2ec600f8bb0963f0c2c9af48338a022c7a30cc029106509a61348618891701ac245541185fe02042df82ed0445503e00f8d7c8f6f14543db4ff1866e3fc2476c14111d9163e02c858ea81b0cdc4b7521586164852468c3310676234271fc5111c7e149a9b5c48326d5327664e83b91985502e14a8fa10525502618b867ea80f0c540ca5405960a221aa01c14f02455006008800b018d4ffe9428936a7fb0c2c1989215a42a065221cc13308714a5e22d9296a7f715d41c153f988b20a5a9b8c0cd26e14ed679d8f9c9dd72c2c54b82f91dd52af6289833d1579202e40587c69f9f03347e7434b86960c129b5c06b073902fe008800b017d3dae7b58528a5db16942a7516d8a261b7c3708ef30ed6068c07d85289873103c61c4c69a5da4ed48b68c6883f307e42de4c6ba6d64fe40818c6aa7f34dac69d53f786163e6a9fac54507394fce1918692a7e34e243df53ef957214a29f6c51124514fae28883311f3533861ff8ce09c870cec7214fa38642087c7d18222a7d312f41f253e7a50a1f2a8b4c3c722d104de21a81369fcb098c7f253e5878239ea5ffc18917fd2c6e18a8b1aa7c7178496f53e196161daa9efc6bb161d4f761858194a7b713bc27689faa6c34d8442652a5861a4a929b0d3610f854f662b985eaa23f459420a44398872447a9ebc5a50ba14f5692690eb22994f4e1658182a7a305748d24d01840e081468053cf884610842548a0ea79b10ec7c34f919ef60dec7c88575053140f62b7903d0bd54f2e2b4856d05294f262b58380a78f13c42768a08a78b4a144434225808208929e1c4a3095222da141c32105054f0619192870d254e662888abc98af4e6462b53bf8a16104221ec26108792e962a48ba4887b0bf4131843ca77b0c2c95149f5895627d29ddc0b9002d04de1308136a77315cc8d0511f84c2447a9dbcb230fc9202e4008bf910154ed697680f701f631e27f2c62b1fc927be21089eea7670c8414b4c45864231129d8c62b08cd4d6e9af935a9e6b00dc79a53af8dc22c8a9d6ce971d720ed465a51c78642471a9d5c57106f530e62b88c38a7530bc4173829aa74f2134168884a99af4d9c4264c6399ae318c67080f118f1318e07a80f918c54e9603093a38066))))) (q (q (q (ReplayFast.packedGroup 6 0x242e33b867528bd1de63a98125159208c426984e108d61de448584af11fd242e4858a718c86243a485c577046219e433a88df185a17ac0fd890b154a2f140808004921719dc6a1909d0c9e2eec5ca859b1ffa311a46fcc431a8637f23bcc43f0b0638323a9cac90462134c270877922f2237c21f8463166a29c401383fb11fa0dac2578737121603ac3218bdb0ea62bfa5edc6790cee15b457d4aff989642743299431172929c659a877922f2138426988df08c610fc56482310cee2bfc5ed8a710b7e0fe447e8369095e3d5c485877f0c8628cc62590bb0c0529c68bc8aff17b610fc1188a711f7e15cc6218ba10efe1df47ab8fad06de00048674a71a2f22a8457f8c33185a29c2619cbd30cce310a550cc51185a2a825edc5570ac2312257fc03d027a4c6257ec3f911fa2bee2d6854e955319d4480861f1209237e46f8b3487ff009c1ff4a378c0230ca46fc77911be0fe41fd8a3715ea30b43008aa895eb15b411886790cee2ef42a785990b262e5c578cffd189d28de1fd83f922f228dc5389179185a2f4ca258c4294e32a0c5508667152928de8bc8385046219d47df82890ae631448ac817907bd237e3bc8ac91212237c0bc8ac90cea243430f877911be2b2411888fd22f20e1451b817707c528de5ed86790cee0bdc17e856d0a9e16642ca82c1173e317415488e891bf2b2433a890d09ee08c447e83850cf219dc26d82f705fa13841ef856d22b6153c2cc85950582123c474861f12160cdc3db477995922bc4538877911be242433a890d26aa3eda3bccaf114e22b2411884d309c210fc2359233146e1de457a4a7187f20fec57b8c2d14e128de47e84af1216350c3218afe8ef3160c3bc8b9d14e11de62ab8231185a2bdc1fc8f970ef1237e5648af111be19dc33a863515e20e1411886790cee0bbc33a82fd15fa0a5c8ac81cb006600e42a78a3707c629c4528859315f5237e17784d30cea0bf427085730aee4aac57b8afd08d60fe4484890d0c4a237a8f2c6770b464af28acd1e512091c2e2bb870a9f570b047d54fbf807a456260dcc51186e196c6fe470b8cee19d48bc870a951b08b4469470ba46618d2118c3a10e162a347bd8231155f2abc1d783a917c92abe52983a3149508c638583a1151a3dec1188a4f29122f82546caaf0e1608c418082ef09b60bdc5648b51289e16642c98a8d23be08fc7ca80e916620c0417b823f17d2294c5308a43148228d4116948e97d30ebc59a4ac989ca134c2098c2d08212aee55d8a4f18020f146024abb9576294c1d58a5695770ebc1d98c1c951b13942698a8d16a2104a546c30105de2a32557cb3b04621c2c52acfbf14a60ed4600470b846200cc385931925f62954a308c0894ab1c2c97d8033263208c4a308be88e1708c452a946105ee0c04385805b00be08f402e8b21155e306c5814a5587420bbc17e9165027a51a452a8bb307562edc0bd945294ab1c2c02f8365074215e4a2794691592459402d805d14aa2aea564cb8d07562e440bd945895770e8417b8301047a136c0d982fd15562b141d583ad15922cec0bd84530962164c15f8aba94ab1c2c17b830100b6017c11e8a54a8d30e84118870b16a23deca3482f70602016c02f823d18022b045c48baf0456523e07d8806a8d30c0417791de98370bdc26d81b30cf219dc17e84e1167615b42a785950b260b2424c8c1b1685516617782fd17222e140bb9453a0620a5a55dd459156e2aeca298ad8a8b351645c08ba3173611e4155822f12e9516660d8bd718b2514e23c88eca7ab30245f4cbed07463082385c2ef05fa2fa4a47870b25f52fa61d08033011a514c00a823105de0bf45f4817702f64f5490c918503894f5601983a104621394180808d28a62fa40bd817702e2518407786790cee0bbc17b82fd013a035ca3493d525b24aac0fd854f28b22cb41d18b30a8b330845d98b8d28b2164c4988c26a8a700cc17e84e1002e514ca47c3a100660234118830105de52845f4cbe9291e30141d18c1ca91f0edc1d28c0097d32f845f283ab17d151a618082ef038a072c2b98222a8a705c40bb8122846308c4a29948f296e52eca38817b1e2251a2a5dc3a128a6523c9d2830105de52865a891df1ef51c2e818870aa8a708c4a5a945317da5236a5a857925da2e54a468b50a8a708c41e383c92942513ca5d86610cb2514c9aa8c2aa977136c269867909ca0c0c2bc9349185d528633b8be9297252845fd54b98cc219645e4935517ed52ce33c84e50606136c2698bf30af245949a4845918ab316432c8c54a91f08c4525857909b6134c33c84e506064d2453494b514b6294c1d091650786295c893c4590f2719645324231a96e0f0411883a1077a0ee43c98a5294732984520830105ee08fca598a428f2719dc33c854f0afa4bb460e817102ee05ec70d8b8d162a2bc45e6846f0f251c2e0bb854382f60a5a118d4b7077a0f041d085770ae615142ab829d224e0114035806d00c228e45208a5714ba299451a8585291e29842d9823103aa52ac53441d58c1a0abc2a1870b03a952de59d94b58ada4c9aa59c22d119d1bfe33b85a10dfd5216a428bdb0cca2f3aa2dc5a31796516c60454b18042439a976c6790cee4bb2a57d44b17a552b65e48bed0cce2fda30ec7870c3a17227e4cfc90711073614881cca13b19dc84e54a7a94e2e449aa8b9f2956) (ReplayFast.packedGroup 6 0x2bfc4758aab291e03ec11587d3107a051c5844aab956e2aac1578ad895ff0bdc17e82c9176e2dfc5e28c2916192bf62df8acf0c052bd615c92fb00820bf42708af495f70ae45a883cf274a02ec7bd4af580b604240498e2f1efe089c56dcf3502452b3e15c8b510b7e0c0417782230e16513c2be80410462136c17b82fd296a164c2ca8599154a0f6c5a09165017602349cf805d207206cc1648ac9942e275480d88a0954b293c5218a61148216cc1168fdf1cdd1dee26d84d328ad1c2e2df870b0ef52a0e54a8aa50cc22a0a3bdc2b9289e1dec15c8b5106020bbc111944f0462136c2708ac90b2a16b42478f7b017620bc50b864302062f12564c07104620f9447f4a778096522a4e9cfbf2129242e7df84668e170ae4a27890b0b3e1c2c1eb85bf0afa2d4411884e509b60bdc26985f713a612e48b9841701763e5407494930aa616ac3be80eb160128de5948b4b0cc22cea4e9c2b90e160f5c2df92fb05ee19d451b860892170ae438583d70b7e180a385c5bf0572513c385877ba96a1dbe2ce86028e170ae42df944f04621c2c3b785990c051dbe5a18b3116423ff4592470b8572459427285bf1ef64a5ca2782310b26167c59d8b2115b62c942a9801d11a916ee2ca86028573350ca5a8b3b1a861dbc97685770b7652d4385807115ea2b2411882b907f21dec5e188fd0cb20f9ca558bc48ef752c43a086c523350ae66a1876f25da15dca5a94ad1a861dbc7aa82b912151dbe2dd8d43296a1c2c57a823113a6154c3b78bab170a012c7a3877b045252645f9476f95ea16ec118870b1a8652d44e994b11eae1dfc5da94a70edd274e5f68bbb172a00842ae83f902061d4e624836c8b77350ca5a870b15ea08c42dd8bef188600842ab8753172e2ef446ac5850206426a3a9c5bb0cee19e46a18753189e16742a7857718a21c2c5f78021296a310c57a823121f62ef45678103008e01dc35f8f5716ee2dcc61b8af702f252ba3a9c5bb1a8652d46218753172e4bb42bb8c510cca30dc03685a5073e1204a4e47538b762fbc6a194b51886155c385823100961dec5de45bb91aa350ca5a870b15ea2b241188677185a15cc57d85d325da16743a983fb152a2a745408a7f0aae16ea3a9cd430ae652d43a98aff17d923566a18ac906020bdc53b8bef13a615cc2f692ed175608fc5c2822d11a929de57e8d43296a1c2c56482310cee008453b8c430ae62bec2e98c3325da2eec2be859d172a311c58ac22d17b529de385802100e2350ca5a8af515fa0f9c11885571f521cdc7ab80eb0efe2c548508a76962b350c3858b15172e161402581d3053e191437f8dfc962b350c976857716bd2bf6564823111f92b8e7b78b968e172bd45648753046219e433b870b0ada52d45f08ae315fa302a571c753296a180460c470b9a862bd45718b370e1629745258c2d14ee28c42bf8b9c94ef2bd433c8677185a15cc2a7857d0b3a2e7454e49d38cf219dc5f78bf30ae616742a7470b8ea62c544e98ac90cee1c2c53b86650cbe314462e8afb0b42174a53bc67909ca0c0c26d84d3186e30f42b98659269230fa4e9caf5159208c417b82fd07a63c445cf8a7702e23d541fd8b0313a62c847cbc2af169529de59f8c2d14ed2cde5718af5159208c433c83010cee0bdc6218bed14b630b42b98a9525da153c5dd83fb172a16740808c47047e08b44c0808b10092b8e7cb8b3b165a0bdc17e8ae31eaa2cdc5cfcf1102e205ec1614b3795c62cdc9768577168d2cde57192ed0aee1384269846315ea0fe4564890908862cda571caf507f216fc56482310cf219dc301859d0a9e15dc7db8b9f15c619945c84ae3973e134c27083d302ee2b8c23590e49f6f16142ce85530cf216ac3bf8f5721ce0004a268fd09f2f3e5c33c867714b629842ce854f0aee29947d5c6590cca29a4a558a569f2f16fc8164f4d97960bdc17e85950b32305c7d58b889e8f012c7e84e0d845a29d26a1c7531661312639c942a97b703f4025914896bf314432c94ab1bf92c565f7857315ff52e4a434af58ea63004a5a8c2115ea1d4c60094b5184219e4272830309b6134c2bb934926aa51b257dc6790cea4f6257acc2b155319643328c2f2956307251bcee90d4128ce02990ce8ea71d4c596490ba9722fea3bccfad01d6517482c4753959208c433c86770ef2242c2b68afd121615b43bc855d0ea600ac09282311466520c21f923306de1cdc3a08fad0d8a4acc52983dd02e2114c58a8b5f185d28ce09286790cee134c270846b18562bec554490b8ef21d4c0158125159208c426984e1121615dc2358a370b0628cc7a68c2a9467439c7a38a32946f308462483f908922422485c7790aba1d4c01582310cee19d451b85830b5638343bf843f08923d5c873890a946f1de42ae85bf0ea600ac5648385046219e4180867705de30841fc88fd06da0f8c39b873b00661e240e481fb0b9a311c7128223292644d45ca47798ea608c433b86750ef2308c2b98a371842160c706843f0892242e31a8c2a8ef31de43858753024a1de491983850462242c2d483df120211142248c3c92171d4c092877924662b241c2823117b62a84224890107be30cc57a47798ea62b24118877912162bfc5ed8aa1089224046198af5188530ce33c8677185a15cc57d8a9497b70fec4834aff8b062e743a987791216160c1188f4d1541)) (q (ReplayFast.packedGroup 6 0x2bde9da8b2295eb0b5c9e84af18c3e507a576c33106a52b661fe8dc295ab0c643708ef921662a5a567c3fb07f2417a564c61b024a3f3255bc09f20bd2aae1e283b31ce10dc62248370954b00bc6b946f78abe1bda550c04701f20f1c03b4a8380922a0a54ec04d003e2dea541c01f00f12a06025909f0e720ffa534cc6b1b3928e631891e8946f02943ee41e787f6079a1ffc55d07fd150e2a18de91bb60eb46e64931920611ce2398d6308ee375a239c47508e635aa223c4471a8e110c6a64447888e11146e2490b88e6285a46fc4652416119a3c9c55f28811e0672b86631d611c2e08b87b88b1f3dec05d8b508a87150c6ee83b11b95150e1e183ab1b9d1216280853485730e8c824929a855315645d04231805a0dba0d9c04100fa2f1c8be407d836601f460e82b9289e4bec1548bcd051630ac332865b04610aa6331866b046330bc2ca8c20836706cc03e8231184106ce0d982b925f60bbc17e83d720aa4fe2118c1b300fa2f34a3f947d057106ce03e82b9289e4bec14581b30b463f0c15c944f0366166403e8c20836701f415c944f04620c0417b8bb3171a06cc610859307ae309c11f8a8c836706cc03e82b9185e4bec1458659185506ce15c92fb05160ae4a27859b0b2a168403e8231176630046158b8d1842309c2aa8ad480fb0ae497d82ef05fa0aa40d9807d2062116c2a1407d8e16121432982b9289e1c2c2cd807d0b524bec30391710ef5121615c944f0e16168c2cd85a10b1e01f4154823109b61384248864d09091de661b866b17a512162428ba717022f2c7fe8bd6890b19ac3338485176e2e1c61d476f86323c7c56b470b80fa163ca23807d2886163e0d982a9057215e426984e11f26242a181cbaf178a11cc5db41b3857245cc2bc82a91f6606cc5a883030bc630da181c2b90af245cc03e81b316a219dc33a86350cca178c628407d85520ae403e83db167501f615494b703660ae4a2792fb16a208c47bd9165060601f42f18c0a80fb04f417784db05fa138414b903100fa165424785e311be2f4c3318c3680fb2f445dd8c3500fa2e542d18663189501f603e8ffd1896166c6234303857245947bd82a90af213847c98fbf02f64252154c1b3057215e42c782a91f7e1c2c181948d0572513c2be8231181630245768c2d0b26166400e8a8b175e303c58a8b8886071c2c15c857905523efc97d828b0b1e06cca27857d16a207ec11886790cee0c0c6058c1315da30b42aa801d15162aac5d788d51f822e243c087831c4a1c543618c0f049e4ab4568822915822c4415b924c86070ae42bc92ed055252a415c944f0b3a4bec38585791556136c269867909ca0c0c9a482a90516163c0d9857d16a207ec1b2823100961e4c03b86c30f06527c2d583cb0aaa52cc4988bc28e170ae497d82a90516163c5278a65296a3eac52d42a98b1e0ae4a2785790cf2139418184db05ee134c17e870b149e291c97693490b3a29041608a69055228e2385c58f0572513c38585990b4a516a385caab0b1e0ae45a881fb289e1c2ca468c09175e2e242c9804b1262303a385caab0b1e06cc15c944f0afa08c43858c2d0ede2a2c5d78bcb1712006c5ed8661045a305c2cd8c0e8edf16a455582b9289e15f45a881fb0af208c433c84e50606136c26993490b3a2a0c3b78779174e2f5c58a8b808ef351240258661178a24c462c470b85722d440fd944f18162ef45cb859d009624c4627458f870a0ae4a2785790cf219dc2c785991c4a1c2c1f282b916a243f47bd470b8e160ae4a27858f0b4619e433b85791c4a166451b8a810ef231643308bd68ef32a0455582b904621de451e917908b2520461c8602950306cc6218c47185a294454a4a3785724bec145858f289e166459d870b0572513c2c785a30cf219dc2bc8e2518aa1de602681b314a22ea42aa8aa08e170e1415c858f289e168c2cc81b316a2297452d8a690bc63dec8b9912707c9163e0d982b9289e08c43858a370b1e2ef45dd8c2d0b262a045288bc08b1f08c415c944f0e1628dc55581b30ef2164c2cd8c43172a312c616876f0b1d1de60d98779155606cc15c944f04623ff46278c47185a165454e8c590036163a51bc30105ee290c5208a5b0b2608fc530822d0b5a260a385c2310e1628dc5218a411ffa298251bc5a9070a0ae4a2785a7036608c40268a37154a2aac03b801b153a30b45788bbc955706cc08180ff177a30b45404aa58d7a50bc8264a9d95023ff454e4a3783661de65cb8b9b185a294453f470b8572513c2cd870b0ef22dfc5d194a50cc22e023bcc2b9289e166c0d98793164a08c4081877928551e4e2d482b90af200743b78c2d1bfa2bdc3308fbf17a51de615c944f0b362d440fd82310d7a1b040758fad0e2a41647ee825305a2191ca4a8bdc8edf0ae42bc801b29023efc541470b8572513c2cd92fb14d21984523828b0f2506ce15c944f0b7e1c2c56781b30ede293c15c8231289e1c2c56781b314b6154c2be8385146e2904552859b0b5629a43bc877c946f2b3c15c85bf0af219e433b8e250c0506ce56782b916a216fc18082ef0446513c1188afb15fa167c57a81b3158230245d78b890aa601420d9c2b9289e2bf42cd859f16a216fc18082ef04462bec567823115ea06cc05d808b1ef506ce0d9816f146d06ce17b8301047a136c17e84e1036612641648ac907b2) (q (ReplayFast.packedGroup 6 0x136c17b8b691842081c1fc894f07460edc3018673181217b48c4879d03623bb477f88608d4b1a941dc873fa8e20f040bd8a528d4b157403e84e31afa0fe403e86750b5644dc3bf802b1eae2b7c1b4828d087e18e2271c55d005a081c94c41d580fa19d46118b6d188600b42b283b903aa1a94865877f1eae3de411881bd087e138a352c5810b0a37f48f28b9683ab310c03e86790cee15ec62881d50aa315f42a741d580fa2db42b2802d21961dfc7ab8f790462188c0de4059969e01f433c83010cee0bbc02c859923ca153c30090290aa215ac2ff821f03aa1cfc3528b3f00fa2c743cbc20711891a9626984e508221a945f28bef0f42030c3cb83fd150d1e865578f6f17c11a9626984e5082219dc33c854f0aa247943d08c23185630bc3068c2700fa35f42d985870d4a1bd458a47a187460eec4ac8a5d0f42302a4acc3f90f2e3dbc527479780fa134c2708175018611ac3cb8207119f082453d479780fa0bf4177829b0cea25644ad8fb912591cfe03e8bb316ae2f045de8bab17862f1401685b307f2161c306870d0e7e4a6c1b883bb15ca05d452141d5969e01642cc860109a6139433b86790a9e15ac2088f6f03aa2ecc5d79349177a2eac0f0c3f91419075602c8599169e0c042ff82f704860784949805f00fa0bbc300821f022643bc3ed4059969e01642ff859709ca134c27081d520ce1804814846308221e5c5db8bb3177a2eac5e183f9076e110c5074797a0ce424c164c30105ee08fc03e82ef043e1e5c16488cf149630741dd8a5694970efc1db8a52919f23144678207151a2e5a467c4e109a6118c03e8b531f3608b44c242c980fa0c04177821f14c230ec6138c4f078a2312157c22d0b16012c8a3942c83ab52ac17e82f720460b242cb807d06020bbc8338601205216c4630821f0aa20abc1c78b7116a62db45bc8b0716ea08b42c585b300aa07521c7c4d309ca104417e82f705920e3c5c68ba3172e2e1410383f90c8a24e21c7c8cf1f2e2c641c78b16919f233c460822d189d0abe26984e508220bf417b82c900fa19d45bf8bb3177a2d5c5e08bc517562c345e1858b0b660fe401682af0c1a2784386861f28451e5e03e8be5170a2fbc5258b5d17e6081c53b4059969e2cc402c85ff0c0205ec3cb42b996fe2ecc5de82b91755171603e830105de087c17b823f0cea2d5c5b88b5316da2de42c4822d0b6624844c785f30c8217143ba47978f2e2fa447f47979482290c530879714b901665a780591662242e27084db091e01f418082ef05ee17fc300823f043e0c0c85c8b8d17222e8c1d5890a8607138426d848f176e0c0c5d983ab142d42e64648c4f1a5308b446b4c4f80fa2dc41038c4e981f2e2403e8b6106020bbc17b8baf0bfe180411f8c0f043e302c1c7c22d040e22f202ccb31265a11bc8b3829f217234a42c88059071e4162694cb8d075e0e8c5208d2917094d265d583a3176542e685c8b20a65b19dc2ca864ea65300b47ab8f79046218940de532581e629ba22ec07d0cee0bbc33a82fd0ad2117497c531d8cea18e48ac8b46a5e30cbc18584f3032a1b848b690069deb303477a8c4ca57b0d140f7825f056a3c3c0c6941125e2005c9c8931ca56f0be41758292a21301045a89125221129be1028a6ea56702cc9dd45738ae64afa51dca3b00e54ab60928ee2a52f0b4c84d514f860e453a895c2d7225549362519398a46711e46e6520b89e647a657487691dda48aa8f0c73323970c2c98251ad868e05548a4c2d72299449e2518adca217037493c50e584be422a3a7c75b0e9d1ede30f84f70f6d42862798ae8a13713cc84d4bdd9de63bb42968bdd2451427e934900d045e38fa84dcae90ee21ccc576c30b15d9363e0658d8ea09b0b7c0ca42d5867e0b52824c3411e81368e25492849b1f363c6d14bd18a222f42823cbc724450b5616a914ca05b4adc3b54ce9814a33a27efc0e504813f7625192729f873d0c25191e09f83144c9394fbd8c42507a7dbc76b15d13eae99290ee9c7b082c1028e3c9f5314449394f9b80fa2d945ae844316e93dae35a86809e8f01f46be8207176538c61808e309e6b0b6479e4f2f9e623e72795c2d91e55117622e82928ecf081c3b34f1f8aae00b489b4aff81ba2bfa78cc09f02213c2e1fd83f919c53966065810c9c730cb41aa4ce19b7a33846ef4e3180fa087a712c09f032138269378b229b870c5410481949ae701f418082ef043d3596279830b1f3535361da8c9a9a971bbc1a94d47a75e1daa6a1c08b0225341e8e5876a99e7027ca034c9980fa442a63dc4f90c463c62639c1930dc21cbc5764c6ba60e481c2274c5d888e352a62cc50918ab1a6c2f08f5897ab17845ea4c4b8d361d22624cf0b254530a61988c28987f0abc72c4c3d86460a5a61bc3a918f930ce6398dab075236b2614c30726524cb260cc6431e5e2c4a3aec30d0eb9305e28f93929803022c0c34bed8a121192346c3250bc21a325eec14117a718fc24a4bd1884214a25e3ce310a492eee2398d64976b146c2484b9f868603225c3ce391c12082c6794b7b85e608725afc3411f791e5e2d98796966f141428d8532962b081c53647978b121e5a588c2051a0d0e3e823838e961336fc6e683a918f52c0628983351ed52bfe1a481b08f2f01641168797207d2bf61e091ac95f72bec64c83ab19352bee1db83a51951) (ReplayFast.packedGroup 6 0xd6c32b88f1066212ec25a890112064c3454d42c9969e016407181e100fa0bbc17b82fd05920d6c32b8177052612ec98e42c99ede2cc41d68b3484f713dc91a4253806a0df20efd0eb0586077a071c0e303c20164129867709b613843d2946281a703ec06942539ede038e0f0827b04a6078402c807d04f619d45a782ef05fa518ca4280e31f420a4c80040e380fa038c3358a57176e2d945c88559003e235460e40e380fa2f3c5ac8ba7148e2e045e485850096038c2718bd70bfa1de213dc1e128de0bdc02c82fd04f605a415f88e716062c841538b2884f7016403e82ef05fa0a4c46e82c904f50c0e84884908603136c270928f28e50b2633b84d30cea138431b86390aea119215cc6392002119213ec4bb1031078659d8059169e01f418084e50cee0bbc2698675071e117497c827d0c02087c16482b9060609ec82a841103c235f45e68279185507860f0844307762f2413c8bf6888719d448288c50c42081c62841e180fa2d745b683bb03c10c0e03e830105de087c46e88bf0ce60eec1d78303040e2d748338b6086072fbc8338c0a85930c0c5218bb311ba0eec1d78bab20ce2eba15cc07d148e28fc37c86a714c909f65a7805909c219d433b845d25f2134c2e2856b08c6159c2ff827d176e2f0c5d983031756290c22183c5136109f613e8f6f059109f603e830105de087c33b84db09c251d415c87a504fa19e45e58c0516c22f8481d8c128cf301f460d8797147e2d945ba8b5d009a461a15cc07d05920ae45ab45c58cf219dc2e2445d80fa19e433b82ef05fa0a549e5845d0b8b4c9c2a785990b2a2aec4858f4c871f2d3c02c8b3b071e05c43d0438f969e016417b82ef06b61dec17b8675169e0164177835b0d420e3c2b5803509760e021c7cb4f212617142ca8599071d17165a7805905ee0bbc1ad90930cea19dc35082fd0b8a0b0c25a864e8b8b459c89c838f86020bdc2ff823f0c0201f4177821f181e17141c782b88f430bdc177835b0ef50c0e03e8ba716ae09e45e1427d86062eba13dc07d04fa2d645ba827b15bd09f67dd827904fa2b9a15cc2b9175d1ce62cc91388e032e4c39c947a8d4b012ca1645818cee19d42ba947884a7528c1e383c91839016602c8b2483ab51849ea4059969e19dc26d82f709a619d427081d504a600d402c85711e3605d40bd853508ce18dc77486568aa313fc90a405991fe01640ea82530b020c0417b855100be018402d86a5047a01fc380822b1242523c33947018e022b322a8c05904a605ec2a84701958a0eb456046a5972a2e241d68b8c8aa3150c85f860284a707542c08059169e01f412985510e021a946be8b69147e0f1c46246a58d4a1e823fbc58323151e866108c4314b63024081855f0e7f0ebc54e47018aa216042c685fd0d4a308452d8a951812294462346a594aa25422a8c07d0aa216342fe86a51afa28fc5b08a7b14a22dc2352c205152a2a3c5188aeb1515154603e86730df2040c2a88b6d18862dac60545518df2040c03e820716d22d841e3855315622e82129c1d500b22d3c03e855104a61be43528b69040e310a37cc07d147e081c52e46a5969e01640ea855104a619cc03e83c70d4a2db42ac801f11aa2b8a352c673078e01f42a982071ede2d4c028860323122aca339cf471845094e1c2807d04a61a946be8a53003e19cc7c546a58aa21a948c486028d4b094c2c085510d4a3dbc51a830105ee08f45518a408d4b0f1c08187f50c06462408942538d4a154403e867916d230846218a5b0abe040c00f81bb0df21bf43c487150d86094c127834d04521c041f985cd28aa311a380c03b0b020df4380919515991c0603e8b69003e040c023822b00ee2e541e287ad186a12b432b46a58aa2160427284d3082e1cfc3528c211886296c54a83fd02061fdc52286028d4b154439f84d309ca105c2c086a50e02297451883fd118d1c061e381030e011cfe03e873f119e2db239fc207040a2a62380c603148a1fd2352c38500fa35f45298a8f22ea19ce37a80eb0d4a2e3497685750ce51a96025949a8aa3160403e86790cee19d42b8858d0bd617f49eb86a50aa235f45298a8f184e2e3407e822d14dd154618082f7047e154403e8a4116a62e6c8b48a7e8aa301f42c287010aa228fc5b88a7b078e08b400d8bda8aa31564102855114611c0646288bd078e08b453046a580fa2da46108a5b152a311c5ca8103040a1c022c0c07d06020bbc10e858d1c61075602c8b3b03aa2d3c03e86790cea16046be8be5005a15942fe8c270afe1a9439f90a31e3e1dfc1f98f571ef217ac11881bd0ade10fc92c8c2a8e7f1cfc5f246a580fa35f45f2802d03f63e2c7bc877f0e7e428a339cc2b0cb225622c0c1d5169e2cb42fe8b430b0215fc1dc85570cf219d478f918b07e61dfc7bc8a6d03f617ac2b78b470cea4ca450d458180fa2c722a8c3c7003e23520eacb2d09a61394208805900fa07542c0857b0aa219cc3528d7d1856138c55494608d4b19cc03e86790cee0ee4271860316ea153c2cd865916f119ce03e830105de087c33c867716d2308410383f9129e0e8c30194910a9d154633c86770aa1160602c81d509a61394208807d06020bbc10f86730d4a16042c287a112b20fe44a7820716f247945a94959985e47945c647a187725184a3894ab185d19ce30d807d06020bbc10f80590596)))) (q (q (ReplayFast.packedGroup 6 0xabc64185911bae1bfc6e38a631bee37941e7822b214e4c9407d870519ce1c542c6824f040e37f237fcde50dfe348c1578c830b22375c39b8dff23120e841ea81e71bee339c2c2871e8e6f1bfc69182af190616446eb858b0e8a079c673802f02121c7c6fb83d50e6d1d162c88dd7055e320c03083a107723dd46fb46ff855e320c2c88dd700c2379420d846d1bed0abe5b78dc70d4a2e246fb8b6f1b8e15946f28103055e1bfc6ff83f90e892e265b78dc70aca007c1e08b9496df007c02585911bae2dbc6fb85590b0a2e2481f90a71bfe348c8c483a117292e2600f870301d63de45c491750f260e84673858d1bf92dbe00f804b0b22375c1e68b6f171a348c11585c50d7e1af47bc80eb0f2607446fe853f0b1a44cc6734b8d8b22375c8c48de5055e37fa5b7c5911bae0f342b5859700962e3469191891bca37fc08183c5207e37bc3848b6f26d61b0c6a78ad11ad52e365c68def078a37925c6c0f70b22375c1e6856b0b2e007c5b7936b1a9e35ac56886bf09123de44988dfe8d4b0eec6f245918b221a9464183af1bc91a962c886a50df7371c1d18de48d4b2e342b58591074200d41c0843f1bca0eac6f78171206241546b58e011a9e00a408b86fa8b231a942c88c828d4b1a946f24b919bfa17ec6ff46a5803e2e347fe81031bfe1a9435f8f7912612e366fb8559171a2e44641801f172b23546f24b91971a16462c88de4971b37dc1d68de4971315643be85aa952303ac89a90a71a4516462c88f771a462a446fb85591742021c3be913519cd2a467fe8dff0bfe3812498c7930e8b17ec6fe4737a1263f9c6eb873702f637bc39dc49512611cde6b58db51b6d187603083cf01190abe08182ae8b9315fc08183c715210e1e3338db686d30fe42d9857f0772155c1c3943d21ce2e0c1b487450056361c30e8d4f084b45e470043878b661cdc39d8fad0f1a1e2438c83870be61724212833b09e249325c2c66b1bdd1c063358db68a831c042a08ce70df2353a0c7c4d909ae3e7c0c792cc9703002c1cc479f89e218843cf8f428acf15a42b3868a96ff0b643294b7988b630e24e9cf9313a52dd60c5921928212dc697d841496db12d40bb90f70c9d08761a281ef047a075c33a8325043a48640c5931a843b0c9433a834503de50447c2821c96d30c2c7cc4b6586162cb25b0ce3d19e929162588a4496bb144491541e180fa07825acc12f18f50dc6015837095fb0ee457e4b5780fa45f25a9c07d22bd2d1e03e914094730c8c51c4a33875a28ca5a1c5692005069628c81a4881301f488e40978812025a476c56d03a910f62eb8c06839f073c47642fb85f610f259fc025232d2cee19f8abe966b45e41104b31a4421da2596cd4b0a4d2ca6132814f1ff52c9619285e923b92c8605d90f2963b19d49a24b19814e417a58bc2cb18052ac655892a2945f2c3c1178efe8377009451781ba962b12fc7f54ae59b1e2b92586c5650dfd2c2627e9214960f0c2c19785131aca0d5407a8ef696070c2c9f54afb849a438a578c32517a92b9e279857295cb345468f822d1a2d2b8e1858f6295bf13cc35c4acd86222a22563c30b09fa064a562d1cb158348943964abb8e5a3bb49f64a7b8c3629ea55ac42f0ef12ace28084bb1fd52ac63968ef31dda2a32557c4f115570c341698c491e852aa67a894129547121428091b694a7293c6718a4b14a6336254ec20517592a662789118952b4a741a94a8f86162a1a546cb0f25a23bfa545c4a909c52a1e28984f306a64854396809f1de62fac0d14a7f9df2495a53ec4f10a4d29ee0928efa94ef49ac20b47a389e24a7a338c3530f4619c2532c4ab2509298618781eb1fe1296e2938f53280d295e0728c6281c7038c5844a558a0647b21a7c6ad069d294e1038cda949f292c6c182051b41292e10582091ae9291e17382be948b18c48904a438b2e4292520c4a915e1041608286cf0a5128fe07082428183004400580c0946b2ad40d04a3184be0b5c14b495989fa029c90a490b9b6e36c432f8db291e31004264844c919f0cb412393588bab0cbc18587bb0f7e1f0437086f10e66065458780f306a907de0fb85d4918f076c12048c5869203740d54351848e0d4245ec5691eb9083e052820f24f515ce18580a520d2501a10ec1ef1ece08f4794857304391e961858c728f433bcc29647978dc23be4789477b86624e623bcc4f9025e31aa1c6c01f02060ebc1c647538112020c00b46ff80420eec3a946f9812600dc77e46f3877e01ea353cb512772105233cc29916a24b6a339c24d18be49922f5ca7d0b6e189c2f542318aca111411845c5808e1bca2dcc067073116068538fd9233913966f28d2301f2320a151c1190546097436d814a89c713b429344e18d562b1c54b445d8a0614e20acc14f02b24aca04bc5b9012e0fc21c7c3af23350bde1dd929a83a71614025801f05ee074c03c855922061afa17bc04b003e407a164c0f91fc1078601e910c83ab00cc0e540e395f60efc5554059969e01640f080e305920e3c0ea946503aa0bdc17e82bf0dfe11742c084e1185e0ee45fd44e189c20ee4a3544e18b02519a22ec1d505ee0bf415f86ff2889075617e82ef14aa16a40ea90310cee0bdc1ad81710cae0afca2286510ca6151480c8fb2888713c42888f6a859307847b782c914aa0e3e02c8675120a2d3c07182ef05ee) (ReplayFast.packedGroup 6 0x29ca164cdd7170a160c11783a100062de46f28dfd14b20e3a146cb85009a000c22d8de5175229442a98ce7187237f203dcda7045e37941648dff0afe0f2c6f783a10006040c03d866b0cca1b0c6db8e011c0a1e0c14684610c7216ac34285531bf90b2611783cb1bde000c164846103c50b2611783cb1bde078c6d3822f1bca0e84001803f169215d453982c91bfa4afc207840b080a184c673848b1ad601248c78d87048b178c12242c9820645e45428d8704520abe00f8284845f000c7d08e010cce36dc0018fa11c0205e40ddc6651bdd014e37f8d92808b05d464140038006369a014cf6f1b25000e0dd8dd7000637dc6f283ad000637dc029822f206238042aa81bb1bae160c2d580291b0e15e4029822f1f6610fc1ec80451a46016c0208d4f0efe1b540e5808d02e209b40848d6b19ce045c0118130845f000c6fb80531bde00a46c3822f1f26078a117c3d71bed078e3328e008377014c0148d870af2011469180031bee0f3c24b8f7b0376386c6f7843113a61c020ddc579055e125a029c0031bee353c641801d00a606ec6eb81e3078e37920f1cc831b26012c6fb8de511aa040c2a980771bfa1af40758e0d14ea37fc114859d071506ee64180531b26000c6fb8d4f003a0ed46f28ffd11aa37fc2a981e31bf9014e0018df71a9e00740dd8dfd00a6375c3c281031bc9014e0018df7059237fc2bf81bb1bfa154c0228d230b4a08bc2d58de50f061b0c02942c9808a43ec69141bb837608e66ff81e38bfa38120ddc0031bee353c00e80291b0e2d246f283c7020628f43644053878e466a014c0451a46000c6fb8d4f005208ac2ac8d9300a6320c1648dfd0ae206ec3bf8f7922ea3e2c30c8ce703f638042078c390bd637942e48dfe8377320c6fb81bb03c6375a0ddc22b1b2637dc2d2822f0376169411c838b8b6e17e2164cc830456364c6fb80290f263de43bf81e31bae1694117918b0afe43ec6ff422f87420a720f1c3b50fed014e1158d931bee014c7bc877f03c6375c1548de483c701948604053a2ea3e2c3c98ce703f637f420780c2808b000c6fb80531b0e156402281e319060f3c6eb8de5146641045d041e3808a0e840298d870456364c0018df71a9e00a402380f70b8a463c0f186bf0d86339c6fe8f790f0615c42078c391f1618640fd8e010bd606ee6ff857f231501160298d870456364c0018df71a9e00a40228229045e37fc0dd8dfd1fae320c07b81e3800637dc0298d871a9e00a43c986fd0d8608ac6c985c515a22dac1e48d6b1bae2d8c6f741bb80a6361c1158d93000637dc6a78029008a08bc6ff859f045215642b8858d19ce03cc048820503760fcc1bf800b03c50a163c9820714d501161158d93264a339c02281b39ede375a022c58d1bfa1e4c02286f480a7000c6fb8d4f00a60004011801d19ce320c14285790082032c5a4805f036630b464c8dd71bfa167c6ff8b5b0b021e541d08727219d014e2bc80410196000c6fb8b490716320c164805f036632646eb859f00a637fc2c083a1219e299c3a38ce70f2230b45ad8dfc8b034e8c2c7811085930e2c64180031bee0a166c990a70e121c9c16480031bee15e40208497079e3dec1428db70b022e141e794648b0336dc0018df70cce38048188180850b01840b781c903964e9409b8fe3050a477a1c5c0031bee2d242c08d9307161b265ab8dd687af1c046f7438ba33a1af4022cfad00890b266eb804594663792001cd4f008a348c6d380031bae0f345318c83003a03dc8ab8d930456361c0208ad322ca01ac21f8d6b022e2b4435f86d521624c62001cde5008a348c0298da70ad6353c07d80030b2616c41c28b4907420f6c1eb8c831bde00743648d9300ea1afc35e8f791f5a0e2c1c4853f08e601a47c68b531b6e44bc6c340039b4e011469180fb1bfe0b241d083db20fa320c0019082859301146d38d2301f60b242b591428593348c6d38dff045e364c120822b100e361c089811107b6163a0d3c3af059101166a781a700c6016c03380651ad6320c6eb8d930dfe361c6d3801d022e011400587171bde0f5c8b2843f22964c642c9826d1bfe04c436b903e834f1bdc6c38041034e37bc1eb8f7b16922d4c88d93190e2a164c8a547158642369c6c98dff1a523d040f783490bc6477c71791248e0b05ec6db41a795a6375c6d386f71b0e1c146418b4916a6364c6a7801d00962d2c38b91a7076635ac23780790d7a03ac95a8dff009601e435e80eb20b20a7c5be8229211206a40d385fb008203ac5be822922364c64190871521fe3e5499d47158642045406a821327191c165a48b531b26298c6eb8da71bca0eac5318dd71ffa35446ff46f79bca1bfc6c986f7254237ba37bcd4f0dfe364c3828da70dee1c54641803501191c5608183c50fc51bde6a78da700520e841ed83cd1906375c08186f68e0b369c01480ef0e0a0e841ed83cd1906375c37bc04d147a1bdc5c847058e0a37bc6d381b50e2a320c53181091682375c6738b21075608144a8471581de00a403883c5022a01ec2c686bf1bfa3de43c9470581de369c1eb9077190604542c691571bfa375c2af82070e7d1bfe1158da68b23199c70042af879e12c42dc422b8b22375c1578c830dfe371c5318df70456348c52f8dff045a1c14077810914de339a382c6ff1b8e0abc64185911bae187601a861c8457)) (q (ReplayFast.packedGroup 6 0x361c0028df70b0a000c6e3801b19ce2e746f2401b800a37dc0018dc7274a04246f28da70836348a002c037190639946eb801b000a364c70285ff1bfe3ff46d3401b8742006c6c3856d008a50ec6eb404580061bea01bc0051b26000c6e3803707520efc6eb8def1b4e08ac6c3856d228900de0028d93051a00dc6db80051b26012c0018dc70042456c6a78da700f21afc35e8f5701d62dcc95a8e011bfe4bd42fd8ce7150237f201bc0051b26012c0018dc70042011480f8036808b000c3528dc6806f00146c9804b0006371c01090990036361c0028d930096000c6e38021008a375c0238d6b204637bc5bb8de51c02013429f855d03a200dc6fe404d8006371c1b68b8b07f20fec6a78dfd039a339a023c0051b26000c6e3802120da1d542c5836d1bfe17ec6fe83f91bc901160028d930096000c6e380210e8600147378d92806f00146c985fb231a369a00dc053000b001464180031b8e006c6a7802b1bca0eec02280371b4e011c87d8dff011e28f46eb83d1030d011e6f28005008a00dc6db8c830036353c0018dc707761cd46c38b491a46044c02387e3030e05f41e88b471bae00e45dc8ce6808b379464181031b4d00de0028c831f1a35ac02480031b8e0eec00d8d4f0056166403a86bf1eae2dcc7009029006e339c97a8d8705ee08c46fe8def0bf60f446ff8a3d1bad00de0018dc707f62e4c1ff836b1b0e37f421f828b038e178431c4005806e339c5a484091b0e017c6d38de5040a000c6e38101000a01a201bc0031b8e2d242048d870aca017c949859922720d1414f801b1a9e00bc01b90fb0466042454f91011abe375c1d083dd029e37bc6b58057009900de691805f1bca011401b806988da375a01bcd6b009e000c6e38b490812361c2b2859922720a7c00d8d4f070a0e8c0268def02f600da026c47320e900de5a484091b0e006c6a78599030200dc1ee90291c0101160018dc7169210246c385992272006c6a78f8d1b6e467c6eb83a302e2444c6f740378006371c1d18a488037006c2378037190605dc6b68def02d211ca01bcde50006371c5a4807100420eec01b8d6b009201146c381e122f2019470084e50ac201d435f8f5706da0fe41fd8dfd185a339a022c01b1bca00dc6b580490006371c1dd802108de011469190fb1b4e37fc0818a3d08be375a022c0031b8e0eec01080f9010e01da01bc01b08de16640348037073e375a01bcb4900d207846c38f8d1b6e000c6e38de5077601c41c2804d0a82348c03d816d07c1006e00d80451bca000c6e3801b22b6361c2b2802d1f1a35ac02483bb01a6348c6d38b3f020601dc5c78ce70d7e07ec049803709a9034e6f28071019603e408987e680f7379407c80cb0006371c1dd807101fd006e0018dc70036320c03d80d31bca13941dd80ff82261f8a069c07b0036320c6d38de5011f43ec6ff80031b8e00841dd8103147a06ca03dc01b0006371c5a483a100f6375c1e8806d1bde37940f08d87011e369c0f38ce7015f1be40c2408f8006371c6418de509ca1bcc043c6bf1eae0bdc6fe86011c0901ee00d8c83009a2d2403d806521f607846d38dff1b0e16241c68de480f7006c1d08c83009a000c6e3802109ca3f2403b401b82d2017c94982290b3244e41a28b490812361c01880031b8e35ac1618265002e023c00d83a107aa37946eb805700f6348c0498da703ce339a03dc3890e8e1b340698da6803705dc6f780031b8e06cc1c283a5092a240a001c01b1906021c6fb800320ee364a001cda700f6000c0438df720aa37bc00d8c8302d211cc24a8d6b0456361c8ad81cf1b6d021e0578d870036320c1178de507b237bc1d0807b1bae160c00180ff0efa3eb48548a331ad6348c37c8da7010e339a07fc0af1b0e379403d82a91bad02be0018425045e006c64183d9037501ee00d8c8314c60f3c1178df6803701ec6fb81d31ad6006c6eb806b15a5006e001807b1bee069c6c3915b1b6e2d2401f81d31ad62d1c6c9804b023a41546f7812516960ecc1228d2300c61be477e8ce7011e026c00d8f890d520ac48d386bf0d7a11bc23886c701d6416414f82a50542059c08d81a908ae45cc1f98de501fe02bc18a81eb05c909160d38d8700f637dc5a48003007e074c6b58b471b2641546f783b31b4e1d8c07b91930e11074e001807b1bee41540d38d8722b601c40a08184834f01ec6fb81a71bae455c02941a7800601ec6fb90551bde0ecc026801f034e35ac03c86bf0d7a3de47d690a90b1237fc4988da6834f1bfc6c9800300f637dc82a8def0766069c1f9801f00e200fc08e8069002e2ec404786bf0d821b1c38c8de503a6139421341d38df2369c6738c6722b9069e029800300f637dc82a8def007e44fc6eb8a731c02069c6db856b06fe0e847c68d6b08e601347e48a82834f158c00f8bb104f2460a03dc1a71b2637940e981a71b2601ec6eb8aeb1b4d069e11782c906e6091435e80eb14ea08a40d38071000600fc37f8d8705122ce46d3920f214e04fc0098f6d1a450b260018a731c0219946f7845b22e60a3637f8d86848b08bc1d08da7233637920e9c2451b0d069e11783a10006074c03d81a683a736dc6c981d31b0e45e42c841a7848a375c6db828d1bfe160c6c3801f21f6348c0d38de4848b369c03d8dd7000615e47df8db70592339c00d80fd0f0a37f43338e01048a) (q (ReplayFast.packedGroup 6 0x27922c8c6af0e19161604789748b0712f406943d3867613c406683d3189916063708eea87a72e6437692bb1df20f4a2bfc31708b515f632294768af319144ef4563862e1576288845a8407489c8dd40f981f2080c3b545578a261aec62645558a3a18f22a9c7750be515061268d81254914fe3c486d08a6f04dc00b404d809a338227ac3e9082d139e1a481890bc60c840f78bdf224a314c6b980bd177e3c3c51f4217842e19fa272d2f1160e03cc080937889ab3ce43b54497a62a1da21c3c4f1070d00de31080368927097c553448b85d22a9a242ceed2209069e2e981a688e34714798922288db4d8c3d9445ba38a3d4454544578cc6149a226c5290ee21ccc99e44418e5a1da43d4835314fa19a454c42ad8c3642520e2c33d1de63bb41568722804f07148d78026884b0c348dc86e72609106e0f78345056a3bbc6298d7303b2174a200d2e108022c3a207c4ff0dbe1ea46e18ad6881313f419e8b0915de4f72202c2f321151006310804f1e423f343d9811702560d640a58a9721a61b6a1ffc6ed0f762c4c970863f02820b521fac09f24290f7636f87690f522a5c859852887b347843b843d78aea0dea0e8c4bd03a10f4e32d8f0687a3177c96f43cb886e3c5a1c7c32d21e106c632d867e81c3135c21a813b01c206c21c6c30726090e2e0458114870f341c293436f896245ba1b6c0d901aa005a1b5c34901c206aa0b0c0d902c10da62788aa91e850d8e03093f5092d0d3e28d85050a710bde200874f08990b96282869d0a6d0b2677c86e10d5629ec78340298a3600a2158cf69002e0de423242a980763c02152c39707321514005837e854312442d0829c84df1414137428d8c4637b2137c6990a6d091614f80568473194c000423586f64eac2ba868a84672e041be423186ea4a22117c6230ef1015e329805681a70dcc069861b1c2e50942df8ab71f3d08ae168937c8437027c7af42178c361a042df8e1684071b848dd41ed8d3e4cba0f3c61f253d078e77986f10e5a1efc9518663245107863d491c283a7022c0bf41d18116060a0e7c3ed1ed1073634f853a838f12fc29d41bb8a3e47d20d9c23d0fb506a619881eb06120d3a0d3c1ef05d2099410f84e71e51066e9c78a2482cf3bcc7768a2e8237097c61e410380ea03fe7a98acc81f313ec5e840eb83fe07b2069c5071f9a3c1c09287b32332437a061c0670f5501466808b60809b0134028408f89e24734911408786620c34a0e84f106a6198c33491c127d901ee288852880f3055493c817d01aa03647b440778bc63d2a03ac4ef17a101b69308b0e80d307d404e405580aa4172020c04106c5019660f84df2599016e285932a80af191c000405389761212028cf0b19bd01366708f0b15b1012e3218000808f2a6c3d48eed245d00f68e0921e806f0b4c3ae4029886212b4249402796a200f4234401b8966405a002c1c11cd1000e02780911c0d00060028df70006371c00083b91bc900066d380271b26000464180031b8e008401487830d8617146918065003600146f283e307ce040c2d28036808b00e47f44029805237f40028df70006371c8518238805300a46f780271b2600146fb80031b8e428c6ff859f0002320c01085570b56160c6eb806d1bca52c408187410d8a00de03b8049073e120c6b54029800a000c000801b09360f9a013c0011906000c6e38021000a37dc2ab8b94800337940008dfd1b4e009c6c9822b1b0e00cc0028df70b0a000c6e38b9d0836339c691810904364012000c0051bee009c6c985851b4e000c6e385570b5601443bf8d231eae016c1ff8ce70212024c6f290e7000241bc7e840279b4e006c0028df70006371c5a4805f004e15f42c18dd707a637946f78037005237f41fc87671b0e32642bb81e2805300146fb80270afe08e2013c0270036000c6e380051bee155c2d591370efa0fcc7d68de507f22e746fe8ce700520f4c6eb8a331a461c7c061821b1b0d00a60018dc7000a37dc01385570b5637945ce8ce7226e0fd43bf8f5706de13d47bc805f1b4e006c6f783df0cca11045c585a51c02353c0268d8714da06f40b4871f040607f46b58d230eee03ec04581750f8636dc137819a804f00146fb80031b8e009c015802d19ce353c6c39179185a38046fe83871f26380400d80051bee2d245a58217046a37fc0148dd707a606ea014cde5000a37dc00183691b8d006e702801b1906000c6e380051bee00840148f57159637941fd8ce721ce37f41f990630aae01146ff857f0b561e0c3618aa11a46024c0238d87007229e2023cf790006371c0028df70aae06f43118e010d0a011a022c0031b8e006c641802100523d5c0028df71bca439c2fe8dfc8053369c3bf86bf0006371c00d8c83004200146fb8557214617146ff8d23231201146eb401b8006371c0028df70aae00a46eb801b0efe01165d08de48037000c6e380450036364c0bb8d4f005600146fb85570f0e3d5c7bc836f16e610fc700870500be000c6e380051bee155c5a48fa51b0e38140198577039232640fd859f270e37fc33d86850b9637f2023cf571ef22e0c5268a6d07e610fc0fd903c808b37bc0028df700521cec0b78700806f00146fb80031b8e00bc018803319ce353c6c38445153900a6014801b9b4e006c6eb8de5000a37dc2c280031b8e155c5d0877d173a2a44673401b8dfe) (ReplayFast.packedGroup 6 0x3bcc370872b03463b8c294804f0122049435892cf251205fc3a58835079e0e241fe85e11ba11a960228037037212bc21890150c7e2aec3a0444d86622cb20dcc0451076205c98386e10e5e33ac352931e820317ac9368a04808b011401b810103721134502810324da27e2226cf210bd61ecc3a789f885c31b843b58a8a837304040228a0109da4c1c370876b0dde149c31184c50ef104064d28045806e113421084f3008a1394454887f05a6040445a926d116212a484d4045806e113427981b905c2040402285918dc21cbc99e4045895e10c40c484211dc604949678a210a12055c022870d08cd0b86279842105a604043c386e10e5e4c7c170832d0dc6262c50f859114511e1e27993dd260e027c50f8a29096e055c3c3421b849638e20dcc037089a108427989b50bc61e2439781b90dc226ec10d93dc8f130c2c9829281133506e625484ed03711e1e2f4850b1e4e49fc8b58417082a40d4935444d91c213cc288844c8e9f0d6456646ff85a24852236d1c3095211b22f5d2c915924b3a01bc0370bd620a237ec5270de712ac41745eb806e1d0427987310e5620bc03dc4ab15d100de01b807b084627c40ea88a080f717ac03d85130de613cc29487690ed63bcc3708c4d0dfa0c440ca809f064a1b744bd46fd8bd62692379c51309e614a43b58ef9134a1b3e7908a0480f717ac03d803726ea12c46ed45eb83aa00dc0cd914f10fd066e25588a080f700dc03d842313e2285445084ed09c901ee03d936d09821dac370819b140101ee03d81d589e6139203dc5eb006e178419284f300f61dac37090d927ba1b3c04f8f271e5203a41108c630aee0752367c8ab260e21f22f5c0370bd5066e98389a481e303344bd403780b2062428f8037086203c43828423135e141c2f180bd13e213cc27483ed02be0b4c0808a1b1e4e1644386849b213504067a18f2d0f66040483040f1806e10c428f818900b2148436784b102ae0a8480a81bb2522032431f85a121221a841a4908101e2066a367c1890bc2142419286930962055c022870c81e3508420680f0817b0de405e8414806f00dc21189af142a27c42549296806f00dc9b6863b89821da47768611a5021be201bd281006e011431d849b0d9e3c9c308927f008a055c2f0851f24ee4ae414e8f010932137c9df46cf89821dac37084f30e9d011619283490b222bc436e8045019118ee01b8157064a178436792910542133c21b86930c7649fc8b585691ffd1b3e36786ff09821da43b88eed0e661bca367cf270a16184493593bf0552105a01bc5210c7200dc3a386a11c0500de2798037093613043b58ef90ee21ccc36740378c72148401b936d0e8e1a8476e403782ae13cc01b834901921bf424a863f0f0b14449f840378a421a8401b8ec08543055c28f82a120291c9e25588248bd7148427986a11bce17ac393883115d100de255830b0a220cc401b89b308b626c201bc4f3095228744c2824b006d1d3e8a7830b21b24fac125896a8dff13cc9e784ab0a2214a43b586e11606092c4c08acd12d11b3e94083310d9e2a6c98f91cb13411b3e36791cb13d51b3e3a791188bd713cc21185eb0f09066e279819b0dfe1444367419b89e6144491487bf0f821cac399819b0a5117ae18585eb09ca229a2f5c3310a2217ac99a943510f603cc1aa45eb914603cc2f546cf8a521b3c55c478593e6268c99a89f683371484210819b181a4dba3c1c421113d1dfe01a8fec8efb1df43bf83a7186d1dfe6e783c118ed1df66dd8dc1076a31d23bbc65d1da11dd601a803f02fd1c2638480b5002d1c9e3b587271df21cd23b3ce29054e396a39dc3e507c215ac1c147278e4e1dac3b88ef90e661cec1978767263e206a3b3c81922311d8e25488b08eab144c454474f9e860c3430f930513391d1e80489ab0c3e269a3a2c4a910411d0e254883a8e834cf440b473f86621da481287708e7720ac41691db10211cde26791288e6b1f543e68a9b0fad179e25487d48baf179c2eb854e8e131c2400b472789e213b4421471f8c96153a38cc25f0c9a3112227c61f089d1c5e9318afd1a9a39c238ac3310d9f0ceca06410789821b3c083470d8cea147c218934f0376189c27485a10ca218b494883ef292d1c0628887010d2a13c43df872b0982108c50d40f1998234fc0788d028e133f8c86b47058846108450647018862147c0dd8499093618fc9cc46ff884627ba37ecf6f23123d0237dc63f0ef51be691189ca8def488c4f346f582ba44aa379c331263e488c4cd46c18ee21ccc98f40758a2201d20adc15b0d811bbe2548a008dbb178479446d78626480a36ac265163901d603a85270da312a450f46cda50a2742364c42113f11b1e254889a8d8b12dc84646c3884222a2360c151002d1afe1c983e08d7b188c35dd2230c8a0b3c8df46af80ce005a354c6451fde488a352c2e10dc5073e7af8c1f00ca02fc0e7469d8952258a2c8cf2715e20c942ef8f290072139c89641b98dde2ba20dbc1b703721642345c14b00131b74004468586622b9a33dd2eb2395199632289ce8bab13fc2ea8b128c33034c45240f38a2613c419e916d152e040407993de8bf7144482345f1862206522f5cb0725e10a36254828c8aeb15d481345cb818238ba2e4c09f209d1716310861f138116de28894348b5718342f885ef0a7f14fc2e6459d811e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a6c18f868d0bc2088c97a821e8d074b9c9114273862e171c59180ad0dbe1b9434187230e1e09ca4b4c2f3157d24c627992848bbb4a144a041c38bba070a47fcb230ff108c6284823091ab1b2441445d7807e175a354c3370d5100ae0159084837706ec7b0424588de091236ec3250db9158601b890e86c70f3c1b143718ac20dc2452c30b15291fde1978a348fc714445ee420f862a083a3e0c32125791e9e19285e10d251e56185909e8f2313c41868b2c8f1313cc5b2478795aa1cba3bcc9f9083a27c23a7c52121a91d2e59189468e2f27447ce89368e270b2c03b463b865a091c957435185a2488c373830906a1167e90c81108b032bdc3fc43ef906a171c3fc41f987de07e21afc31120210ade58f8194806f00dc3f342798c8a200203bcef900ed00c6019803084d72d5476b403180624adc8e7423f8632144c22d41bb950a42d415b8494834f00d41c14077a3f2160201bc03700ee47dc01b8077063a0d7c1a18da901d24d02079c63b092902d613c8d5280ef00dc07981ef06822cac0dd807725c606ec01b80f300ee0c740f785e3043e027c34d80b5248e2cac1a085ff1c5e479c03392fb25ca13cc28886770a521c5c3b59181120902d61a081ef063a3fcc5af859f047e01dc2f180b5043e1d2c0eb81a714760c12133c15b030506ee07981bb1e5600da0ddc03701e6099c9238b2b068207bc18e874f26a63f140dd92e30e2609ac2a481cb0bfa087a3a7cff316be1d2e2cf913918d1195e0ec86568e270d040f7831d060a17f46b9426781021c4c2df8be6834f099c0ec81a68e83188c45c471f88622fb2079c03701e62cac0744719899a4112079c037173e235c429869b019a244c0798d168e130be40918fe28bd317a459a8f268e0316547e346e38a923cfa33bc42311fd195e32682c48c7710dc32846118b4242022ebcfed1f421a4a2dbc03500621192273c05d00c247d224cc2f903e61c7c1614449884226d2037c39300dd10f67b7909105890e86322899881ef34846d280f7190108fe33b85d71ae508ee01a93fa837707bc18e91fd1e95057e0f791e7011a00cc8a840f198ba37b42248dbe817b062c7b9407587920ef464d40378742057c03a80370476178c5a780bd037603c205ec23b017a08fc1d0c075105108fe0af8075006e148411d85e3047e03c488881ba847f13cc03a928113961bbc942423b82be01d43648de683b70c6438440f181d203c4692415f806e148424c815f00ea00dc29081db09e620ac254823b09ce1f3428886a115164a142858769103a443c98a423b80ea076c41584a90a42195c0af84f3006e0c8435092850dba178440e8be70569076e0af81ef006e14845ef823b0bc644942db8ee7016a1a842858f27221e18a41488bbf087a153c0ed85ad21f9076e21c815b002e05f40ed9021048108ee0af8075006e0c8429084f30cae1a8436e85e117ce0ad428886c90a521da477686f882bf00dc290849900ea20a429086a10bc2195c03a80370476142c79386290c5e184425b815f0dde1c020afc4b70872062411f83a1210216840af8c170ea6137c05a84168c2301d49b6870d0dc601d4386863a8477148435085e100ea00dc27986c90c2212dc37784c10ed23bb44bd87190df24d7c0ae863f04751c6636485ed1c85184603a86c926da1b8c26087691dda01d4308470d884627c2384c7bb0f4e1efa380c0e901e2347237fc50914891b8e07480f11a351ac64e689c906ce271a078c0f1113116de1908f148b57133c5fa44e5813e1bfa257c13d259d01d603a87e689334f8c350444b89e61dea1d0c3470e3108fe0ab873724d6178c8468417047e10e419080c90e120bcc78a423f816a039a11dc73724d6125435093f307222ff4943415f8b4216541f24075806e148403a93e3047e178c888815f0d4206ee6d48b4d17be18146f385f50bee03ec733823b1a49057e03a823f017a00dc29080e927c61a849a140bd8a4200dc88885e30a0e4f8c21881890a3e139c27483ed18820ca428f8431017a057c09b81ad002e019c0dd8499093612bc31f8700847f08fc1d08521006e01d49f186a11bcd0e8621081d5115108fe01b807527c60c842908189074207bc5ef834918a62efc121823f1f46174c35085990c0d0e8601b807527c61484350844b095e4f8c21883a088971c146f343a186160e8410d85b687431cb477693ed0c7e405203ac4f309ca01d442943899162059654d88b480eb06242798037064205940f7834909ce2f7c6298bbf04863e8c2f085ab0ed601d20b2c30b09e600dc0fd8331071217840b2835506a6092c165898b09524c149cc89710c7e055c5f141658cea0624396872f0e623bb437087590e5643641d08f270c3618bc314844b0ab60d1c0b287192291112e27993dd013e12a454584c508960d9420a455ba446278a1d0d439143d0e26198830b07120d541258087131d0e2619883a107e613cc398872b0712156a352d22313d516ae3708ef921b2287c54d8a208ab71cbc77c872d1dda28a44c591192696144434b93ed0ab616aa1d0c30b07420d5412585b7930e03e44c743a186161cbc37090d9143e16dc510438989522ba2022c50b278100de0228037105106e61709306806f00dc0dc84af008a13cc1d0846f102e0c1c67586a50a221f4c1978aaf254628d490a88410e5a1cbc39881410a12) (ReplayFast.packedGroup 6 0x51c23d45a585ae057432682c50b4a1252075c5b501d52e360118002842b2f1c90f4213842a084c20a4351a1de15f2107c351041e25b4922897a9717128c2fd4b898a964c02245c48b21dd2df603f80d90225083e1078b2b16fa243a107c20f06a226925c2cb7d0ac12e0e93989349703205c21189ae93eb281c1ba86408ef73be42df8fae892749cc4ae420f86a2083c92284928c83128c4fa44938926190411c86658c861992320c4390ef6190424d84b7001602142798b830ef22e025c1d2b302292e062fd89ca841f0d44922820e96fb13cc207420f90520cec1078b7b8ac213cc3cd4767926e12862549272841f14441078947121e49c493984ab11aa12a44f884af140109263b38d70841f14444a381eb24e649c4124820f0936127425088d50b7e28044f8813d00c91c5e38b89c88cf33be43708319152e1aac340809f024a16fc33c4b6f81a6285a35cc42124e11396211927086a31ae44b686b909e60cb41a88087137e178419284e5081e26f2272d27525020bcc4cd84e504450d46196892f048e0d44288876f1336128c94089bc881f128c2074b658176178c88f8b208afb194c2be80008d731ae42498b648d070b443414b6596f22d945b741e7848e079a5bcc65316ef00045b9c6450c8627925b7c64124ea055c3bd813905e20b9c0a5849b0596426a0f9c5e3286e477c30481f320ad2d96190864124ea02dc0e08b7a8dab02ec19085e30da92026190834d0a42178c8ef81f3101217e42c9908e90131a84a1b477b8c8204e43208157010a05fa35cc6b912da1ae45b78b6509e61dec5b5890e8ef713cc28883310dfe055c40484a90ef61e24942863f05962f8c4004b658d722dbc5b2880c96e3370c5334b6f8d722dbc34289208ec3128c5b846b98d72205c35c876096c7416c025476186162d8c10d85610e62128c3958adc8d731ae43b08b6f16e52dae5b5941296e70cb45b9851126ba1dba5b9c4a30952243c37f883a96e3143c9054b6f806e243c28784f316d247a25b5c7691dda2d725b4c4a3121d1ae635c8b6b0ac11ae63b0824b065a2da4279824b065a1ae4288876e8d7312a435c895c96d31bfc487850f16d12dae287824b065a2da6251876e8f37504c3cd87688ec31d844208b6589e2021a556d27b12c11d861a685210d424ce2324c649160a1d845564b6389e61ae44974b6180ee1daa3b7c4f316d114fe2d9853e866702ec2f18b7116410846187819704ee0842159c25706664d1c159472189fe06c43b7872124290ac628382b096bf056413292b296b712c46184b57a01e1c725a9c14f26612d362df8fd48e1301d43844af587c64fa486e4adb85d2384a03acadb00ea29d256dc3b707860f1464f4969996e4eb41d88ca88e13327465a46db807e0dfa35fc0b718290afe0ef82be893301fc25b86be83bb0bcc16b815d08722bd424c81dd1fc51b56110822303820bcc0f88227035e06ac26b80d902661c2210ec21d01b628bc5ba86d48d271424349468d8d360d844b4868c8c8349dc21c836c835b089c26784cd035e06b417880d915b60db212ec69b2471052e96c817c8233046419e8519243e1a540a5864104ba1b6a5a5c08b010a3fb25a4c4b1086249b45754b1d8a122c725a3c7bb243d2cfea0080c71ed2434259ac0d70bb11c7e258871e948f0ba4523426584ca04d49044591a5d62bb227cc591260d13d627c8acb16b210bc04f875709ea132a58ec5df16074acc5814b09897a385a564cac904812c1e0ff87228e3b2ce491e841884ff2d6438e827e9607105420b837907da005a57ec1290d1517962f2804489270b5c1a3849295df022c7a24aeb854249da574c643237e454a56cc2d315b12b9e00b8f6904612b661988b1a95a70b4c58d4ad19ed205fa553c347154d0a8e7768723162619041514a4583de29124f9c0b12432056c03f8184890b12144f9440585f2101213fc31104fd2b2e8d9920716b12916885834914892b2606b8016958301fc00b4133826604e400b4abb80fe060a117c42f093e08ba189c621062600f255bcab702292ae65ac920723692adea00809301d9113e217844e955f3f4c7e7442d8a3210b45934aa98a02119a550d2190441106e190841a8f2f0c643cb4a9f86621b7c3708167200d2a068a98a80953b4eac7c78608953707ac13941a9848e0b3412b81a8952b492c9004a91a15a48a2542c3111fe12a0e27e93dc95034b845878b13022e0344322868a8cf7191433d4a7ba432043a53cc0011e4a37b432f8df4886f124424a84371e6e4a32349c3250d264b7c97b428385064bda53ace7d1d720efc65b4a7387360a749c546d583de0d1436a44459a8a11146ce4a6f87ce165c1f04a6d8c7237ea270c11709c129ae323879e94cf13c49a5447b866a191c23d4a6392b6499441c4a5f83ea005a4f7c1f513dd296617c82eb052d29463218784949b2c8c3f94a49a2a6211a522c0dd258a231251fc6530095103e321935e83631cb420792ae810f0c341988511283a021c220872f1dda3be40d893ec947b2b0498244019e421ea47798400946b40b42604a33862e11c249dd1cb127510b621684ca945f486436e4a259fa649924f9ceed1de64b845468141212d27be1a28fda8b03160442049d381ae036c00b4985916a2bdc4314981892e149a4b8d22311250f7618c84ef07b925ae99f91fe8d1b)) (q (ReplayFast.packedGroup 6 0x88c0f88fe302b601fc9e98a8683771bfc27781c1119e12a44ae4077810e2102020c06f008a1bac02085e90aae17ac2b0851306720c2c3628ef300ee12c419c8513034614b40658141037612ac50646c5888224322f5c557087e13cc18586eb0672144c2f58ef3034614b41858a2112ae046478e863a8bd71cb431d844112b5155e2ab86ea88db12a42364077864213cc18583390a26149c596876b059601dc51045e98dfe155e27986d1038111b62558a0e880b20e422d8836808b010402286ff13fe01bc4fc86eb08da101437f819103ba12c421f83390a260f7409684ab1de627c40d181a1019605040dd446d880a10b657b8946880b1bfc50241dd806e20b457b87f2825b0c6428992bb24ce149c7a98118808b0104375806f025a4f6c28981dd0dde0ce428992bb24ce149c3b586e10632011408c41dd93f6070e18c845a825b4f6c4fc81c3140a1bbc2f08a010a26149c3b586e10ed23bb477983392576033c19086f9025a0b5c2028a811c4a088a0e1c6ef0a26149c3b586e10e950646210855682531fcc2bf882a80f70c84186876b0ee22c5c03b406f841e214a022d1c30f5e1d6c30f831909de11b422d8acf23910106020807b0dd601140e1806f145604a424d84ab16dd04a619c851303221e4412382cb0252257a037c91b1456138403741c387a213cc48d81c0808b280c020c04100f61bac29080450d4207740e1829f085a169609e84b121e910b618583390a2613cc037842d034614b454f80cf01a2064c0ca811720e2008c00441f3819a21020eec32103e615820e1c33909e6077424d81c30862141c09e84af08ce186c271929f048e1576255895089c712ac50d41c389e60c2c19c8513085a068c29681c30e5e12a43708119145110b618583390a263bcc396863b08820fa62548964842712a43fd41dd80de10c428384b10616144c293900d0ed6091c3cb896080df0ce428984f30ede149c123876b12c233bc4ae40458646177c1e892a70c5e10e427981c1093601142b091df0176088435f8fe303e2084c0ee85e91ec24594145815b00fe4e0c0374045893613cc28585df06162a7c0ca809f082e413c1f483eb085a011439685a5038718ec49d41c186721e52020c07b0dd6138c0e0843f096212bc0e18041116620220e1c33903861c9c43880cd0e1a4dda0e1c5eb09e228120e0c5210d4210e42ae891d0642178c8ef80bb0d7e07047f194370386077485e86c4923b144c3d1455d94024f1c25485ea89c70ce428983d1140213b425484e32576499c3b4876b01a2050477686e124462c4c37c863f05ae2bf48a6855d128d22ce25589f090e312ac4fb480989e60ce428992bb0a4e499c3b58a050dc22c7c08c47a3940a28042bf89468bd74dc4414455d85e60b9c8ef856080f71bac107807a83cf02ec1c58b6483832d942b0407b9166079c218807b038204f425890950c36157402085608abb0cb49b287a31169079e0e0807b0bd6079c40488650aba18ea432c4a910c9079e21c891d03ce0c842f191df16422d9489181f11efe1bec36241e7923a0cb4458886303ce22d22f5c03726f63e042aec72f1df20e22133c5f90b26182203dc1c1113a13c41338431096217ac2838797112a1dac03d42678632157444d41c191320c8c95385df25be21c4288892323be2c845b281f105220704145808b096e099a491c76312430cb49b2876e90e30cb401b937b0a221dbc2f384a910e1247e0428016923b13c427688b8923712a451341918a261dba096c0ab025a0642439c6ff0ddd21c656f8864900b144c0018a8a8e27013c57e46eb81d625b2100ca25161d04a61908b6114f9000e279832f0a261da43b58ef30dc214b40d18ee327ba04b4094800281d71c4c16d831b01d613c4107886f0a260804402813d10e243bc77482f106520a4c14b857d0382186c21c84b113e6060488381410b7e1bac0d0487185b604f418d91711dd215f417884b110174b6478248058a260b6c18d91711dd20bc418c8b0b08b61eec90889728403083c075886f09e20804401c5610fdb2cc4a094201841e03ac389886f0a260b6c18d84f110e208043f683191006128c255890f123a12bc48f842124de2a22401c3190fda04f428984f10a4e1da43b58ef30dc23be45858a890cfe097c48f861b1016141c99b420190de21c416d831b15ee080424d84a30956243c4008805095e200a400c13d05b63f2c12ac61b1e9d080618b851309e2149c939876b0dc23be458581950d02095412f820110020cd435648719242144c18b845b1315211e25b8c00808310c421c813d0642477c59085e30a0e3d9484a81f103822c0c020815b15751c4e07584f1010e25ea0ddc137027a074404581bb00de29ea270c321065e144c27885270f121c4c3b54119809e13840c940eb841e03ac16d81190a2609748b889770afa488c32287bf203a1cac0a08a8b22c2264a405c513101649cc4918bf91235046612e887481d7083c0758119131e211c4bf84a30952264451c867b12e9050e2898ef325ba14b40d192150f4a050c5c6484789521bfc4c547298dbe198c7d3411990ea128c25488730dfe21c2075c20f108e25ec27985130a4e1dc4942876b0dc21da47769269065e499c0278e3f02320c2c3b78ee327ba1ca408b8023012203aa57ec315280e02840c9802315f925fe251897e8b6b) (q (ReplayFast.packedGroup 6 0x4c60248513003a015c37f811b05960cbc098849b02e6084c184817d06a505ce0ea804882630cbc28987888093007402b86ff02360b6c165837109e604c4024405780ae126c00e811b05ae0b6c16581730a260dbc09e817f028216d433981dd0e4e12bc4134673827a05fc0a084f313962c0446a870d01a628122dac30b0fed0dbe0b9851300ae046c16d82cb0f46144c24d830b277a05f63fb872f02821b84956817e82e7015c00e811b05b60b2c1b884f3095604c40b9889d10be225457b84af112d05ce02b849b06e2046c16582db09e604c409e801d08624d840a4c3570e5e3be445a8a990c3642544c288a882631b1c43286730bcd015e00e811b05b614841b780570a26046c16d82cb09e6149c3b587711df21ccc9de935a80af046c16d83710596012628885b4803b046c1b8890f09460b6c487850f05ae0b2c3b3801d0dfa05f49ce401d827a10fc16d890f05ae09b49b08d9d1a8a31c40b9801d1ac2045c02481310da61b6402b81488ecf143c2da86fd09e6149c3b48ef317f227343b3881c8dfb143c19787888b6b4d8427985270ee21ccc1ab885f24e61f32270d439111d05f619a81470b6a130c933411b8236061c1b884e10cea0c8c23c92e909e606140a08f0516f205f43b186fd03aa21ca37ec7df0cf61f820bec17d1b61138608d84f31e0a148435c8df12486138235ccedb0d411a0e34d90c68aeb2d442ba82988bcb1f7c3f084250fd511e612f91d3101604ca1f4ce5308f239820bec5e5274d046e1b8849b1db6046c0be832316f212dc25886fd07d24a9c30d868282fb14843508db9274e1ae40be814109e6179235cc513024a04f427985270ed61b8477c8ee326b5046e2908edb22220dc412f91d30d720c8c4058133023643b49558629177e0d1451d8d2703b23f7a405c18d13dd1ae624d837109e614843508da90d724d82094c12910591c5e19a87168fab12dc85283e2894323140a9814d221603741a4808509411cf606e811286e30d243ea825f02aa46b416b91d31ff6076493a8f0324f2135c06f813302fa048c1b5803320b60a62015c11706e21cf401544e189c223d2404c4b70112060a400cb0513911f561a4927516f11e1e210927312ad1dee52688268dfb0fa4260876b0ee21b8439986fd24f64eda37ec93b11851b1625489488d071a0c418936d09e61a143c2864511811a0e260876b0dc21da4776868324f6488c3ef468391861a0c46046b98a26260233bc65508a5158e42f8563113518be025890e8bcb0cf4933409d83ea035c1f680b3013917767aa91390b4612522e8c5450a8e1792037c06f0fad10462839421284a1044219c4330ba1160697e876a8ab70ebc75141ab835606bc802904e8aaf413c01d87188a47501c54b896489c711bc51f44a194be4b0223dc5f7118d115e386882487ff0c54279819287d319dc3f342d5952e501c3fe40f381e6124212ec3230bbe4a9c3178629177e07dc12086030b324a1a0f9c1f521ad07165fc81471de61da48ea94130986148c23d419186f211aa022d24b023101064878041008a0b6c21c84ef06361bac10781f30a260ce40c8825d22e20d6c17881c505aa12c409e8f05108e060414b80850282186c4f981a124ce441c376877b09c50b56277851305aa0c641ee8eed08b6156a16ac9e71b4628a20e2c2db06360d6c178917104ba144c27786c5038a0b541ee8b0b1dda059c3b58b1308ae365216ac3e90bb9071628981eb15ee2c8c18a86df0dc207143b58a8b13d5064610786eb03e60b5401b819085c32bdc59182e110850f4e4218da31045064627781910b010b5601b81f305b61a6c62583f3018a0ce4277819107a6084c933935f250a050431f82d50fe10f4e28980ad164633e436f86e125ba1dac1ff8a8b104107ce16d84ef063609742ab825d006e14440f987c501f221a20f9caf70d721f5a03dc76b2871011602082db0dd6011419c8513063607cc12e8ee905e201ec1e984b1027a06040a081a10dda2c2c51043d38a261e1a03dcee905e20b6c12e84390672144c18d807b09e608fc06581a325761bb458584e2847f044c088807f256507ce3758045008200dc0f9823f09e620d42898fcf0dda1b841e98a62847f00dc6258513106a287c250895683e700dc289941703e610c428384b1095e13cc11f87970dda1dac62686fc847f144c4208aaf155907cea0b84f303e61e5411f83d310751e562548a2883e70ce49b892bb03e608fc41d4787943e070c51046ef8956254a022c041041e0112368d1c511551b16258813d10151afe0428ac0808b011416d831b04ba13cc2abd17106b60bc403d81bb0a224f84156c19b0a4d06ee4498a65114d01ee25b884701160e2c0578112808b00dc02287d110c21444939849b26d2312c40088ae808b011425488b1095e066a022c04509e600dc28888630a4e0c5c3b5845b1df222c4a048431096204f4156406f8f8a158c3ea4045a82e22d2020c90f00de011437580410376155c03d856083a319ec4f5407b89de0ce403d815d05ae0704270813d03a2021c27144e18952021c514407b89de138428984ab0d7e138c4ea807b23961e1c29446bf8616022c54385eb85a223aa270c5130a4e1dc439984e10bd3472c4f3455789de233c0438960837706ec2b085e10d7e0c8c27783390872070424d830b153e2a0c563809f024a) (ReplayFast.packedGroup 6 0x9b409e843f06a6149c24d8f4f0c360d7433f825505c21ea21aed41312cd0d4e279830b0ed21dac77986e10a5a0d4c466435784aa0d4e1978513054611021a6c0d3282627f218dc1a30342013c385430984aa06c6278832f0a2606c4170c2a30f41095609e86e10dd21cbc3da93bd15320b2c12a42d58dc20a8a160c1a105473bcc08c81a2852b504c505425d926e07144a541f79de61cb41858441239625020eec1c5128105f64a687f323762512098c06f0dfe28e45bc412991262c1445d4071810e224a037c07102520dc4037924f10be0cc42798865250a1e6c42e829510cd04a603881310252128c34e412980e204c40a4806f064619d421c812904be0b5c8e98479101605744048016825301c409881290cf601c40ee813180e201bc011c51309e6149c3b586e10ed23bcc927813102e60cbc934852d1dc64f741ec804f022e008c048879b0d1505ce3f6894a8263144c27985270ed61b843b48ef3249e11bc14a93ff24d214b477193dd07b2013c08b802301221a2a038c37100e213cc03781730262126c1b88173278610e419885730bce05f49b48b2316361b7c776866327d905f619185df0ba2142c953825d0c52036c5df92b303ee180c20b92870b2e1c02098c371026205f414a85110a4e1dac3708b2306621e6c456429586460b5c33a8479146218a412f92ab21da474c1a2815d0cae28ec693417d862a42843b586e1164628f4445413186e20c8c2e892a70c522efc0fb92870a2205f412f82d7068a0764098417da49e0cc49d3878882e7493c363924f0a22149c3b586e11646225c2ef93c5064619d412f82d7068a474c23c8a3121da4aac3148a3b1a4e2efc0ec85bb058104c637d82c080e305f4038806f052a0c5409883230936144c33a81e30a5a2c3c0a080cb003a097414f846d02e6277214fc32f16461ca458d42958cf601c20c1c527201a49a459692670ed21dac0278eed0dc2501c0ff8b5d054505f603882290952000e0ea84f30a26000c293407180de01c49278a0080e301bc254833d09e6493c28985272732499c3b4863f02823bb4895866508de488c038414389e60754197814282e7022c16b8479030504c6279817c80e3144c27985270ed61b8495d871324cd01be038817300de04c2109c3190dc23be4898819283e70cbc18c85130a4e49a4933876b0dc2000c08c41dda48e1b12098c8cd00e313cc0988087248e04c403883710ac504c6038837110ad01c60388131248e13cc18a85130a4e1dac3708ef90d02370c3a7413189e601c4923817d026228220bec5130a4e1dac3709407062a1da4779826d065e403493487890a5a07fc0278eed24020a8a098c5130a4e1dac37087691dda3bcc19e928525c22c3c900871280e301c41b8938100e213cc1b884a9248e021c44d41079ede1f8a022d01d1732011458940718f2a01be2799247010e247202bc5130632116c096401d803a015c33a832300de01c437f8b7880e3041c0388371003a015c09885e70cea0c8c0378745095219ec415413180ae493c03884f3003a015c33a832300de04c41149285103a2014410413180e213cc00e80570cea0c8c037837127cd01c602b8323026201c42548a0103aa01c41b8876282630b6c341407180e2041e16d805706461a0a038c071003a015c33a832300de144c0ea8931273901c600e80570cea0c8c03784f31f520dc4083406f84be0b5c098405780e204f402b806f02fa07cc48792470e4e0774967882683e7128c037417d80e201bc02b817d03e6491c289849b140a10b493884ab13f2034c22b41f382fa01c409e806f0936015c1b8889905b63d3c30d8fcb116905f602b9247128d05ce1b8886280e3491c038414989521bba094c4a9127901c60388057123901c6037805706e2491c363406f80e2015c1b8806f0252491c27985130a4e1dac77c86e1087e09b4416877b1e0e04b430d83350cf20b5c40e412989e61f5c3e287cd15ee0b6c3e88fb7020b3be4916867880df01c42798057003a0dc4082831b05b601bc28985270ed61b8409487fd07fe049496c825f07a504a628984f30dc20b5404f8ef906321aac56b81250b7e15d409482e1082a1012094d1c30ff501be1b8807100dd041609485130f9901c6038805706e2491c0824107a50a2172082c4f3020a144c08392730a26149c3b58ef90dc210fc136812d23763c1c19a89450c364e7416b8678820b3ea442f407180ae01c42898105020e0d0416d831b0a421ae41ae413188f24b62083d27312990416038851309e6149c3b58ef900ae0074082810705b60c6c28984f30a4e1dac58582f9053e13cc19a92bb01960d0489d410786820b6c28984f30a4e1dac77c876924e6041a08dc29500fa11e2083d0e5238624f2082d27323862522038c3711f52211202bc34d00ae126c08280710a262da43a1813d21ea1792082c1d500e3015c24d834d06e24d845b48763027a10c487a93a70291015e185805709e601c4289900d0a4e1dac3708ef90fd62dc43ec407186e21f0a02bc1d50a220d3400e837126c213cc293876b0ee23be4399835705964e9c45a8a67153216fc30d80570f0e19e41c4405784be474c0388371020e041404f80cb009207cc099829900662d4400b907f2805012605380a510c1007608d82db003a015c098887302360b6c09884f300920b5c28992832739)))) (q (q (ReplayFast.packedGroup 6 0x83c1b4816c815305b4054808f041d02a60cb816d008603740a9801d15fe231428681410152053449940a9829a02a44dc419782da07740d8820e82db03740a9816d032e07cc12a81c583ee071212ac9ed2646273a0f9c04301ba054c0cb84f302da0c2c0f9927902c2055428880d5066209947b48017010a01e40bf82cb09362cb20f9c01d13be267c56c893e832f05b402180dd0a1e1d8427981dd032e49e40b0815503ee03541328f69002e02140bf849b097a1de429287691dda23449004197841e13cc0f984a3032e4c8c4f3419786221c5449b896f240202b40f587bb0d5a1b840cb827504e22ba20f9c1f3139107de93c816102aa0b6406a8265123e01e20e9cd47282505b606e8153003a09142888ac502da083c542895f03d626320b6c8c5028205344e293231351054e93b80d901aa3da40ab84b103a60a520a6c2cf04ae1aa2021c0dd003a010c1078153029a05b42ce80dd003a054c0b6814d0086083c2be825522a506ae123876e82a7141c781927902c2055426c80d516be09945ab80171ed202146d7414d803a0374021820f029a263c0a9816d0a2206aa0b6c51f02ae12c42188491202a0a5430892c882a7037400e8043029a263c10789e70676095c58287bb268e25820a6c01d01ba010c107814d26462d24288815302da273c530894a82db27941838a3c82a703745a486532646054c332800082a7037400e804303ed053600e80dd00862d242be40438a0e2bfc46284a1013a09cc26c8153029a089c0b692b306f21c74021429588622baa139caff118a027426b8153029a0ac212aca7f0f7506e62108a1e81bb09cc59581b901ba0954500427f8a16177c31f8a7684e706e413980dc84f714447ee40dd8372037441d42738a22289c251849284ab1a144ae41b981ba095428881b904e6007459589a484e7007440b89bd0a22007424e9273125d095627680dd04aa007412e8685125d097600e881684ab04bc16987a482e70b647d540dd83ba03741a3817301ba4a040ee8255144e28040fbcc29041d03760ee825504ba2cac513825503ba097406e81f7143d037612a81dd04ba13cc20780dc84bb0974500820f04160b344f1420b8a2249d419482f102ae49dc27987a50f12049424d9255041605fa12ec20f140209744f489630352264212ec9e3160a1b9c1c6425583ba083c03dd3070dc201ea105c08506d906c625181b083ef0774107895d13160cec0f58273264628a20f9d32313c10776250873c838b4a0450141b1859e29aa0d5c9ed14c2259a06ec0dd041e505c0d889930356023c4b941b1a82e2cac06e820f062206ac0e2849d036107164ca847112e906c6097842f04f6263a0d5c0dd068605ce16c848a8217095c167827e81bb128446280dd02a60534959810a826310744544117a1d216f2082c1af0aae06aa075c84b08e22152054cf2f237101be04e823f01b64acc91880168047051c324401d89e609b400e8041081e03aa00ec06f0046169416b80a9026213cc00e837110ae2bdc4288511020a1daca098527093612ac30c40238262008c185801d06e228f42798070815304c401184f3003a0dc40438868804700741b89247113100760b9832f04da01bc21f84f30616008c0d8801d0152097c16b91d3068a01bc51c811702e604f40ee8f4f0c6618ac5df8b35123213cc1979267038a0504042853683bb02a416b84f30a26126c4c040a9804605cc18584f3065e09b4037843f03ba02a40d8c1b104aa126c09640a9887e09b405441dd80de00740b9802306160cbc09e863125be0f440ee84f3065e144c293878924ce112c3b582ab0dc22c8c47441c589e6144c29392690ed6032c370810d27b9008e08b817300de008c51c82d705c1008e08b8173061613cc197826d00de00740778513087e08a401182e1038a0b2c0f993bd0b6a126c39682550545008e0b9830b065e0074037813d0c624b7c1e8802303bb126c7a7846905962d2c54341c583ba259a08bc173061609b4037843f09621bfc2d281c5061202a6279832f0a2617a4396872f1de61b8429681a31dc64f740278117015202843dc41c584da01bc37f84b102e60c2c279832f0a2610fc0fb852d06ae01bc0b986ff0cf625020b9c06f248e071427985a50a2605cc1058af704ba149c24d834d0c81097657b806f1472491c58f84f305ae1dac77c867f0c3619e44fc420ba48e28e427982d7092e0a520b9c06f038a491c27985a502e5071600e826d248e144c037813d09e60b5412e835306ba2bdc1b7820b038a149a105c25d062a13cc289843f0ed21dac77986e11df206540c9867f0d0202a405082090416186c18d8469066a2d444e784a31c150dbe57b831509e609b4923851300de10fc24d85270ed21dac77986e11df206540c98681013e02a40508a4b0b7e0dbc18d435389e6491c09e85090c621d2496f83d10bfa18043298fe50b9e0d4c29485270ef2126c04583e507ce119c7aa839513ea10d456443538ed21dac77686e1164620044fe42d589e609b4923851300de10fc25884310dfe2c7c1a9833d05aa149c160867f0cb60112160c7a90f663bcc1ac82c085ab2c7c21f82d50ed10d4e37f924714090b563b582d506a5071632080d3139207144fe436f866a4b4c4e4435d941607144e843538ed21dac7798ef90f2e0684283871685c313cc185832f0a26) (ReplayFast.packedGroup 6 0x50c00e86eb119e24ba054c0a901ab0c2c1988142815300744da40a1803a22a407080ad10c5027606f80430662019427980d50a26027405086c10a5210744c188cf12a10286289898712ae0284054409d803a027425589ae820f00740a48985113e1d54457813109563ef206fcd4301bd038627993dd0dc21cbc99e887e81bf01940be80df020e15740704107861613cc1978189093612ac569832f0f360b4c99e81071421037e00e8183125612ac06f4183830612ac14f89ac83070c2c279832f0a26060a0bec04309e604aa0a4c85b10fa2bdc442412b8a220074156876b0ee21b84399933d10b62c8c43e40e1865e038204ec6eb0a260074054892e80cb02740328331003a04ac0458a8f05a62382095c4f3003a04ac0e084ab135e02844a8412b89e6144c19883f301de1bac3cd814902564cf20a4c4ab0dd6038628980e080cb000c04e804306620354021808b06e612f4537936715c6049403284332599035628888a101aa2164255892081ab21bc0cd80a8813b000c04e84f30a260354370876b0a52149c36f822907e603bc89384ab02f9041e39681071561027604e80430a2213cc18580d50dc21ba43b587b50a4e126c0cd821701160dcc08283e114de117c20882410bea18b425188ba82870b4c543410581160dcc96783e107263da207cc4bd2615000e0018a010952000c47b800301f2144c27985270ed61b84983801d0006269207cc043003a03e2001c1050006064418584f3065e144c1698b2d150e022c0a4400786160cbc2899307025e1b7c3708a9f15c63bcc0a1876b0a5a068ca13824f009e001c3884191803a24ba06fc30b09e60cbc289801d0f12149c16587690e7e4c544934003865e000c03d8189032202840cb80ef053e0cbc06f419795a626220c8c18909e60cbc28980ef07e60284614931f095604ae0cb872c8143064418584f3065e144c31d8247153e1cb457181951de63bb40958127014214b40d1869508ee0344004c00920e106460d4819081bf037c11484f3065e144c7798eed0a5a1a5423b931f0956065e398817d271106461c681430e59062618584f3065e144c3b787890a4e1da43b586e1032606541388b06800700744dd84a9000505f6779814302f9000e28980a9000505f619785130a5a068c02784270ea2001e36586d9000d05ce25189c0820b05cc082804300f622c2082c043020905ce94b816d80860372082c01d0952220207cc87901cf01ec44d40e185a61e2206fc72d263d037600e884881ab13cc78c93dc81931d2c4fc404381c2035406e80e10086243c28f81572072032406f80e701f21084364868512ad03e6279863f0a2214a43c2876b0dc249c40be40e7819203740708043121e037c279801d06be147c0ab90390c7e144493a832910821a543dd8ef907de1a0206fc0dd01c2243c06480f881ab2cac48740c981ba010c070890f24ee032425884310a3e055c24885070542019c07383731af1032625884310a3e055c248834901920a8403380df01a903e628f8157207212c42188491031219d4284848701f24a4413282a100ce026c57340f98a3e055c81c8189096210c424885090cea121c2d086510a9a0fc404d927681c3038407c810502da10844ab416d80861fe2082c50f1fba13cc07081d302090536370876b28250416021883481f303842878043003a0414279814d01f205b408185290ed23bb4582893926a21a6c7e1895a82db143c02184a31f8617ec3fe8b3b0fe103e6107892d0fde4ba407c8934829b04140708043003a05b40b08c29029905b62798a51125103fe07f8528820b010c28784f324e204141a1825d157e3f0c42041058a1e49c427980e1008600740828e091852209a082d27109e6205440880ad24de2a0a070c04301ba0074070816d020a108c4978173282e0da44b0417382e625842ef81531852250a0b9c58312a10416279816d0a1e037429487690ed63bb43708173020a17c404f8fc3160a505c283894122a60554781892504ca0dac26c8379082504160b68173282e0d0c279850f0a521dac77c846f0086007449a8ad7147e16fc0aa810482e713cc28785290ed23bb40b6801d02e630a44a3417396ba24a20b6c27b01c3010c07087d882c330a43f940e1808613cc06e850702c20d0ca0b816d10820384251864303623d0c3cf87a90f621ecc776870f06b248048a982e3103e05547818265020a13642df8211013e104c1bc836b100d0386237804301ba007410784a30c862e041b984bd02a603842ed86372006152c76f86010ec905b600e80dd008613cc0b094170a1e05b47e194170686141c287846f094617ec29288230ed205547818eed04ca135c8a9880d06d605cc817813b06f2168c82d846a82db141c287820f1716206c251880f283e0554781861b04ca0dac26b813b03210586021801d02c21d8440883691059058600e80dd09e6141c23785df09462b743b586e1280e027c51f8f0309b2106459c8a4e82a712f40e7414d803a2514081892881c312f41b985071822038423140d59ed24b32054c32d035501e616786470565010e06e8153008605b4054814d00f2035410781c513be24fc2c2833b1535035688589e480f30534054816d008603740a9819724f205840aa851101aa0cc41328f69002e021403c817f0596126c3c8419793be2bdc49f414d83ba)) (q (ReplayFast.packedGroup 6 0x505c062869b19d2008c05080dd0006505c062869b00864e842f38d09159612dc41e40dd8006505c2768043003a037407c84a926e24ba437540f989520402050c4a900860074050810b028e3f0407c4147828e042e05080230086007418a87d30a26054422d881a814313b4011800300860074050810b282e49cc51a85130f05042e27687cf10260c540a440a189da008c0858003282e010c00e8101061e02840a8c4ed029304bc03b40a1a7421f4409780a0828f13b4085c423146903e607c887a82031f2403c881481d703ac67b820919e103ae70f8b111c81008e00180230936010c00e810109e603ac085808b1a860454065809f028e0b640a489171e423cec291414989e622044ce8513066a3844291410b81d6007408080230086042c25184ab24b2228c50e8f070f523bb49088400815f02bc0c34147811602bc60041018006008c021941725d204b42548100825b022c55b8d42821712ac4d8410189562402075c4a9004501de28985810a4d012619e80568047010c03b800301d60cfc011815d05b22bbc87782e9058618fc02484f315790126279801d109203e442b862124ae1ebc28886b710aa2904336812f07720122075c077008603ac080810b0a260e1a085c51309e6149c03d810b0ed10406021807701d613cc00e8101062e04b4375833900ad04b62898003003a0d0429387690ed63be48e292c71339040694289a081d70074080831501d604b2085ceed0d4903fe99f8ae080ef000c021801d063e505c97490ef09e601dc07f807900f6242207fc8550c461aec42540778dd6042c1d0935e8047008c03c80ff0046010c00e8076825b22e435e8892820322144408a3310ed01de03b8101246e2152080c8b9157222ea07fc0230006010c18f90ef003a042c03c88550c46040407f410b909201e628984ef015a296a011c043003a008c279807700f601e451688b724ae144c35a407989e6143c085885480ef13cc18a807700f222044e1833d025901de441851300ed01e6287807902172cc429340798a1e116c44240238006010c00e831f282e4ba48778023021601ec2be8a2300f22772085c8ad021622aa011c99910fa26dc01189b882172d643ab8eed14910406085884a81ff1aec44840f9914e4cd445140d195ea180a050c4ef083a0d9c25380a10ed6149426384c505ed0286392875911e101de4e2845b1381012631291db1f6a1142001c0430092028444c800301962c3c03b86ec8143028406884f30092000c06588290402251a050c01d0006012428880d101fe02841af84f301960cf40d192bb0dda1b8415b8193013e049425580f913e1028627980cb0bbe02840808b1d00c6019c0a18b9909622f4a080c4f301920404188833d161e2e6495d86ed0c7e199424d86e102a206542e490368203268c532899681ff0344024800301fe0074024800301960d7c080412b80f62822080c4f3003a0cf458792bb0dda3bcc3708ef9056e0404983894914123c3495486808203269c10989aa81ff032c28585df09e60cf45878b9925761bb4378863f09364db450386c50dc21efca038eff013e17b420b84150c060f347e340d18092010c44c40cf90f2226c99a889c813b1bac983897c80f3051c03c4049819e0274289800301960cbc0d18ef30e5a0754024801d263e1fba067c09d009213cc289800301960cbc0d18ef30e5a4ef437686e11dc64f741858355003a07fc8578a36813b010c43180490006010c9a9900515f61f4a024c0030092144c065832f034613cc934830b0a26078a024c0490086218a024c0430092000c04e88a9119e21ba04ec04301ae036c431804301ba0c2c279801d02560384056807b147a30a404388ab111622b44578f69019208c400b40498086218c021851109e605b499e872d0e5e1cc477686e10e563b8c9ee8527024a027c02480f90335012624d84f30dc24f7404f804324464f0c02493ed09c2057413f40498dc24c1c7718ef9061622e40248331013a3c1a064c14f04c901263709309260e22e2003c513084203fa001c0070006012446a851109e614a43b580778dc20322024c003000e010c00e8049065e075441a87f919d62c6a024c4f30a221f4c02493dd0dc21dac3618528800f010c001801d000e14442798899105226944a3927124ca49cc38686df1de63bb49708b1308ee243c03d81011401001e0218003003a13cc03b851110c60cbc0ea87ef000e1fec0b0808705a6243c3fe878924da12ac3fa407789e6000c00e80cf0a260cbc0ea881719d601ec61480770f1220ec487926d0de5033e342804300061f4a04ec2750e41019692b84ab0d69000e03280430292000c00e8899067a251c18a897b13f226943a581eb015a1b7c37287231de63bb40b3870f04b2096c5878b131dfe083406880cf0b0e17bc0db4003813a01940a4833d09e6144400189f90e961b7c370879b1dda1dac5018eff0df214a42588431164e17b41a287790bb2022c08784cd167d05260218065000622640a48583014228120a4c4f30a22050c2588431128e0c544f881490b7e177c50284ab0885052627984ab0a4e1da43b58b270dc233cc8274143867a190429387691dda480450140df89e60cf4502879b0153023c20040a1811612f41b98a6f0a0e177c9458b08813b010c44c806581be019404e808b00860cc4050830b0152) (q (ReplayFast.packedGroup 6 0x15c03280030bc2013c5908b6522460f4497d404f92f222844f88a0d09e61e6c01389af001319ec279879b0616144416992150f4a1fdc9b980a30156049c027800880cb015c4f88003000e0b4c614820b142d015e00184f300ca07bc522851100ae0c74a0c92e90682051c3b4876b1e724cfc0dd40578006019403c800300ca144427981470ed21dac77686e101ba12ac2798003148a14440a381010ed23bb4779822901de4a140828f71151a0cf490f8f6f00ae1b344f6880503a212c43f1410589e614440a387691dda1dac0018131020a22748288878820b2d743c28087117618fc44286f5037504063b887330ed63be43b484ab1e42000c52284f3267a04047b8889c81bb13cc36e821d013e4f7437c406580060104032409d8bc60272032c0650dd6000c003810501ba506425584f3250a0cec446805713cd0416001868d00ca000c00380dd8a2213cc25585270ed23bb4375833b22a6009c43f89b5134a059c20e93f680cb000c136833300c90276133943680cb000c032809d2832144427984ab020a149a04ec51109e612ac293876b0ee23be43998f21267a2812032c0650006178434684f3013a144425585270ee21ccc99e89f8813b000c288831109e61074294876b0dc2065404f80ab014608847bd831109e61444294876b0dc2064c09287710e661da47768ef3267a02745408898813b1444279886b013a1c7c0a1406580060194a0c93231656194c00081070af209144ed406580ca241c29086a101b9040699e86cc80cb0c4427984ab02020194255928513b5019600185e1064a13cc78184cd0a1a1e9c0328aa7059611344fc41018956000c2f08325062213cc20e84c10ed61b840ca809f04460bcc93a84ab083a13043b48eed229e0402083c511083a13cc2558525020b1da43b58eed1df23c8437b410192f6454c50140d1893228ba05ecd4301b62dd40458115016e274c0f780bb063a50648de834101a217dc2ff85fd1ae6087c18280bd25f604843ea817e81a30d040f7904918c23d542d680d081f312f456840c785ae1f02050c5e10d2501062f18b210082079c05d80791f061b54088811507da47ba03cc5e31642010405d912480ef4e6c773407585ae11e2032c2f90505012627b844e8087126c03a404186664d5a013c26d0081008e28c81e2800f29141074003803a009c02184f30202000c011800710c6144c02487ef1e421ecc1ac88fe8093108493791ba800f007443487fd000e24d2011c02700f2255a001c101004e008c03c84f3003a000c04584bd0092144c6a18115019650040498f69018e05fc1ba814108d2067c30d86ed125e1b5c4b040498006022c080802709e6010c00e885b10d204548298f428007009c02180790202041c2798065003a000c024892b062602b2024c513083a14a43b58ef91e860122001c0270006010c01180790202041c2798065003a255449a8311083a12ac050928500ee259c07c894080cb00744ad892d10c2253c28980648203009c03c81010ff200744ab8103125d040600180790086042c0138951000601e4013869b12ae037620e8de6815313cc3f6407980f202a4011802712a212f40698960815b4bfc20040a9804e01e44b0810101b901e6a0b8002804f009c0a884f301ba144c00e807924f649c422484210dd24c44510407981ba04140a88027003a01e40548af7108102a640a80a9107101e612e84a306d201e441c402780461424001831f020a054406280dd004e144c34d868f1eb2189c2e785ad015a029493d816124e502b601180dd020a054400185090d363d64013831f0d1e189c2e785ad018a20d447f8079015a058636f8d0b1dda197c58941518046009c0019417097a034c489410581ba13cc0118027097a144c04581051a8604540658093013e5004a038f690dbe4b5c0bf410ba5d204b2082cd430716024c036c08b097a0dcc08283e114860f9a013c01d004e01b4417927b0dd21ed40858a1b1e4226ba085c02700da03742898003105e49c4a0b870480db037403681018a2613cc032804989e612ac024406d81ba144c27280270fd6037428984e5004e000ca0b84ab00f21f92028c0511af9009e06e84f30006144c011801d00da040457b8151004e042c376876b0a4e126c79086210f663f341ac8125280e027c08880cb033e068c0a0833503020b644734027a6ae009c258836914210546036801d135d040603680dd062a000c289801d11ba04040a893511b5236240fe8ff111cd054634d8904829307a44ec410180da03740018023003a06d49ab80270202284c24d8078828f12ac293410b862a1b8477c940714961a02036c0dd09e6144c25585270ed21dac77986e100da501a080c31f0d364d3207cc12505b22d6a06ec04310a5008e01188cb01f20374011801d00f6144c0e1893481f301ec001869b063e46a42768023003a368c49340dd8086008c00e807b10b5028628984a30429008e050800300860074458802301ba13cc93d86e90f6a28a47a189ba81bb505c28981b924e1008e011883b0143028406e810101f2042c25b801d0c720a32085c04326060074442851309522e0a07cc0dd003a008c021810b266a1f2428980f8821701ec40d403d903200f2080c0dd0046243c24e850f24e6143c00e807b01f315fc40d40dd81f2008c06e830f0952054207cc0230006) (ReplayFast.packedGroup 6 0xc21440bd800620fa055c09302124cca054c3310aa1028e259851b2439028647f8834813b03a462d406f868a2d4c037407b8006244404e89bd00f60b4c576872f0dc24c1c90284bb144d01ee04e807b1379027661488e0811f019c83d408788e648cc000407b86624c8451540798c86164202dc5df00b61c64154904e80cb0194440861f11090196310874080af015c1358b551cd6198c77040578c361d345aa8ed90cd239b2021c7090086015c53a83bb1d11015e1e393e4809f000c488404b8006286201bc037122e188447140378c3e188c472402797fa153a00ec49f1f6a0122003c11f0695000e001801d004e001c0f78037009e0d24025832117fe055416b91ad213a4692027c003004e491c02b84f3009e01945b58245110d0196001801d004e491c2909111018d013e05480568007001c0018057006e019403c84f3010e013c4d24079809e26fc2798057029a009c00186dd013e13cc02b904d0f35019618e8064809f013c2518056809f001c03d8079004e000c02b84f315ba1da43b58eed0dc217c404f8b05013a023c7a588230bc6013a04ec05706d2015c56e87691dda2c143b88733267a2742047c0270ac20c7426a8adc80f301e402b8c2900ae0da403d8a048097194c025805680f71444013800309e6149c3b586e10be2027c36e4079804e3cac0014027804e015e00180070ac1009e237802700ae000c18e8350804f009c1078c2900ae25ea032d0ef147d015e19d8003000e2dea013c00700f2019401388750dd6015c00140278006019403c87c70dd61584614886b18b2505c081802680f32e1400140718b0e154a032c4f31006000a02bc3690ac1013e56689e0808b16641624027845e2622004d0891a85001e0018007001201c40228065009e000c00381ef0012015c013832123be01ec279833d0f36488c03c407b8f763ce450240798a2627444e489cf07ba12dc242402780ca011402b8009009e022c4d2851309e60cf401386ce80af013c004808b09e60cbc54782d1010e23ba022c52100ca1a840278003000e07bc004808b068a023c03c805700f6269c254804480f713cc4b5812a80af0d140f7808b0192015c055407989e6035404388e480cb019403c8003000e07bc592804f0012022c2798af1043a45cc03d809d139602845039284814310e4068409d865e17ac547407b89e601ec4cb8da3134d01ee1978a8f05a2266a03cc04f0012022c03d80d500ca2802027c0030012001c0278071a48e02f2027c003000e291444c8079009e000c0038a4509e6148435080d9064201c4047c2d7169e1f0203cc003000e2914279821d06621b749d383f480e301e48e5807080f31cb43978eed1e7225c2027c003000e2914027807904da033c0278003000e291403c889d011e221c79087b306b209b4004808b013a2a5a03cc04f0006001c52280e700cb000c00381ef0141013e027807b04da000c0038a4509e6019405180788157043c11e81d72431028e0018007148a002404580e1013b015c086407986220cc49908a3d1125019604388b880af036c06b808b097a3da406489d306ea49f423483e702ba4a245a18736809f09b40018007148a1b7404f80e0804f1ea43d98ef306b2068c72c85f0800f002404584f30006001c289804f28321a3408a8113013e032c02b86eb0672068c95d86ed0de2128c37087bf004e2a5c91189a080af4c5c2f8404f800e015c027833d09e601e4279879b010e009c4df404f80ae001c19e80090116013c06f405780ca001c279805700f31fb401389a480af001c19e84f3013a0024003806500ae1bac00185e1064a066404584f3066601e404f82230442043c0f89173019603b49348499095205ca02bc6eb033213cc00193e30a121e9c02b809f134a01e61858a9f27b9015e2f083250116088c110810f03e203b4005912c809f0b4c54740078012000c045807900ae506408a809f009e001c27988b5152e1b843b59413004e21fa027c4f30be21b7c37086e91dda1dac3da94131e42488c027405780f213cc0018057000e1bac05580a301b3021c442405780f2015c44c8331264222d202bc07b0012000c04584f3022a044c04f80b7016203642f880570dc203e4397933d140101e6001868d000613cc032800700f202ae375887901470cec04e407980060194279833100f202763cd802680f3001c43f406580f6002403280030116045408980b70162015c50084bd0a1203e40bf87a700ce11841f0406585a6002404584f3022a027c9fe4057844e0672027c9ed1656224a022c51109e603fa004c00300ae013c52280092832491c9748341008a4c4c0a489b2808b028c43d400980ae013c04e807909e6000c52280650a220024055867b244619144fb81db06320112055c9d9010e271a004c4f300062914032833d04da0ccc004407989e6000c5228065067a01641a28eef00f207640eb800916ea45ec4d7409d80ae000c0278a4503de08745928ac309e602744ea867b0c8a1de49f7409d912a2b14444404f80ae000c02794190d1a027443684f30f36009c4d7886d09e61e6c05180ad1435028e453808f11110276001804f0d1a506402b80071436023c4ea400989e61e6c00480ad13ed002627980870012284a032c895010e229a027c0650a42028c35080570006013c2f180bb16ca02741f58f828147))))) (q (q (q (ReplayFast.packedGroup 6 0x8f631c80f1116107c60f8826683a3074428d8b7883a34dfc165863d03a2063644d818d111d06be027816f02f605d428e91d721b608f40d7921d04de0d2411f9021162a18f42678b79202a095c95880f11402262c41d838f121103c622380f084cf4dfc0e888b0831b0cac18591cb0e5e3be439a89590da222ba0c5c18d03161d4a0d1c0651bda068c6b4425d84ce373c6f482051b8107860f0821d044e376a0f0cdbf023636f2068c1e91bb901e6068807904ba05bc0bd81e11c3635dc04340d180f2097470d804f02de05ec0ba81e101a2021c133803504d6487426b865302e7060c29d82d707021a640b9909484d7060c1bf41e184ba0784501419d806a0672133c2670422089c6dd42679b9a08246df426585ae2de212ec079009e05bc0bd813083c301e4027816f02f604c40f04259a3e20916267873721222ed20f0c90f00f20b2c0bd816f1c36021c31f859080f3013c0f0890f048a0b2c03c4245838e1a644878a05048a272c05682d713490786027816f02f60784051851b0596006c80584cf0e6e18fc2c88b270dbe27e48dd8a0483c305d40bd816f009e022c12c851b0596006c80584cf0e6e18fc2c8882b140a2c9c0f0425b8b221f8212cc5012512095e28d83cf0286124212ac03503720df2127c24f04aa3a0c1028ebc84ab08341008e8c849f3a9c73a81e91d3906e628088de81d72a4c1048e8280a30144075820d037104c628d814306060382034c9d300d1043e098810e848f4e5435182dc847f05d40bd816f009e08f428e81af06924ae486d423d8a3a06bc17890db010a0db40a1812281a303446b342399aee0002025c3bf009508c61e0804a844f0ef40254223883e012a10fc3bb009508761dc804a84370f140254217894a012a10ac3b50095084e1d9804a84230ec4025420f875e012a106c3ab0095082e1d4804a84130e9c0254205874a012a100c3a3009507fe1e3804a82370f0c0254049893e0122070c4b50235008616b80e08007008400140ff85ae03fa0fed205009d06a60d4804e80fb0bbc03e40d58ad6035208cc319023107de0b88b6c83e7386ca0a804283e312e40a192cc83d715ac36d41e9876e012a011c023161d021e0438bba819b214c06688d680931edc024861f09ee0b7c3ad91fa83cf3dec7c890f908aa18cc1bf85b71e0904ae29e812a83c704dc8c4860683bb2b942be41db91ee04bc46d41d98a86012a0eac09b0221074e93f839a83a311146cb41cf87c2038e071804a838b30cc02541c3a3c6013a021c04307ce012a0ddc1bb0731036e0458d43097e0e2c06d81c324fa30e401d93850c05070e2ff907b028d0706321883c837741ec8f9839e83732e1c0dc8ced040e33f20dcc205041238620dbc7e90fd6011c3f041aba21208820d4c323032f1a64348414787ca051c02540dd81ba0e020cac58f1a2604de1f1877d0095042e04d86ae80b3141c27f83190dc23be43cb819515ae137c5a6404b80b227c40819239032e012c0858103236204da0cbc10326a2065a09bc63922b2380a081c69f009d0166081882f00b225442a081a880b306e450d805913aa13fc198804b05a2109445287a526fa145430d8125121e3bec50a4059861a04dc198804b036e0c8412f80590e5a1cbc77686e11df2480454b86ab15ae3c1c487809f024a16fc30d82c90536447c0d5405980b204dc10d80c711a506de46e8331264206a60dc8904826f20bc081c04b037204dc0dd81b7020612ec0d44103809606e409b81bb036e070429a833100f60c2c1368905035204f408141c1809614040d441b78096146c92d84b5099e2c9c0db41bb80960cc40dd925b096a40642678aeb114e228c9be916305960b440928c3113a906ee0e0804a826f012c09b81bb0383065c8eb884e8377496c25a84cf0a062bac44f4137809604dc28d925b096a40642678503164e284c0f08a0e826f240c28c8331240230a432187bf17321bc406581a1028223f446e81a9026e08fa0dcc04b20161a6490284bb00b62834025850524b60cc40dc8eed2402285a0dcc04b0d32402c90284bb00b6141492d81971bce1b7c03d84fd27ba0b5c7c883fb1b9106de36f872d0cf62b1c57689d5024a0b2c61841b58d3e46c20d8c519067a3bcc77692e10d2a487c0a0863f0052243a0d5d0d911f906a64828901008e240a0d1c4751ba9067e8b2940a833b0dfca1f837c8337044c63480bc832f275c11c41938d322cda0c8c69f038d054625a817e829b0b9c12141498c3e127c9204147828e05340a481511955062642a891511c6306448b41838a9251420becf35009d05ce5c4905a82db12fc1c5808b01ce044a0b3c64313890586282804e82ab2e248144151829a0eb4661414d828e05241e183ab195905261e383c50ab5051e4b493ad07920ecc74c4143899e4452098cf1b14a904ae80c801b0701049e03d87468243140c22e904f09b2484a08fc4d11c39046e39b925a821f140c979921c815b3064056410d86622a42085c51b096a0b92083d27d020b00ec08a410389fe10fc26b850d08ce0b0491641018c3e13dca0d40ff84be046c90b40e7821202ba070c07521d9037e34f91bc80e701cc51d82ff05da02042df821f16cd01f617e807d052503762b585710c1103669c3902881af4f349ca40d587b63ec2001c3bb000503466f484751b9d000e001842a819f) (ReplayFast.packedGroup 6 0x57e0af8e9d197a082c74141ef8b8e230a0f6c21f04363a2a0f3d2d505324e1c2d841e184a63da412a41d191f223cc47b88c31572236a0e6c55f0aca39fa016cd7d281e00b464d415f82be39d41078ca282bf087c0af41b5831231e20d5ca9d1b91053e2cb8a72829745dc12981148277074471a8e3b043e324209ac04f096a057416b8245030903460f080d081f7133426780fa815f02bc09a8dc10402373a09ac21d152636ea07dc2bb091d03a609980e9029e056435f811481d30b5c12f814b05ce0afa066ce5d1c96082472940af9b9636f41048ddc80f333041058ea0804f174c013406391ea0934464402f84ee3562014c02f00c6013c32980a300c600bc027865300f200a404f81e711ea02bc0da406396f200bc02780a30a36018c0f88c690286006c24780cd1cca3afa031c0e903ce03bc0318e2f005103a602784e301c2243a066c0cd23d603ec68c80ab19b903360f393a7015e23d202fc8f70c3e23ea014c1e7009e00a4077805f019a03a49b088f5049a19ec46040e98bc606ac3cc40cd83ce03bc04e405f83ce017c42980af920e029c20488ea80bf00a447a402f80be00bc0f380ef047d017e62b802f83ce03bc02f85cb01de017c0f39353005d01de3008042805f017c07781f1005e02bc02f81e701de07c40178e2f01d200a480281ef00c60b742f18076815302a442b402f805e408202fc04f03e2079c0778c69003600bc046805f00c2017409a80fb019a04ec0e68217121d073628d8436836b215c9d380a882770924475413580ba017c09d8d2d1a6204d4688413b80c203fc02e805f0276343c69a820508ea34cc48781cd01a904ee1068d0d1a5634bc09ac2a711d503fe07f81351a7a083469c41358236084469a40ff9a7634dc5498d4081ef4e1c02b4029809e04d4000802903e2079c0778f3d0d3e0b6c00d80e901fe29a48f180f7236218ba07bc6390cb603da09ac029009e079c0778f3d0d3e0b6c00d80e901fe478c32986e32362400c01b80f68053013c0148f3c8217000448586630cc237a207ecfc5027d00a6027834103da013c01481b516f100a6014801b009e0d049288ee90c7208d40f881e701de320407b80fd219a38bc67240298036013c1a092511dd203bc12b80290c72320407b80fd20f23392014c16b0036013c1a092511dd207c409a813b16f2146c01486e30602400c5a2810b01ed095e0278341046a40645bc4235809e4944774803683e307c40fac4bf009d07c602780311e7a12d40fa8030833f32941008cb0832f3a1474f820b197d06266ee82311b79057e6578201197903fe0778c571fea31a2018c189009e12d4132818901de013c25a815f0062079c62b8c69258640141908b7901fe03a20c4c04f096a12ec24d81e7121e062447188db032e011c472418983e2243c11a819f23c62ad40c44235956a23da0f8c037032e07c431188f683e3478c0cfc24d09f2232a0cbc8db049a478c45f415f809e03bc25a84bb0062079c0af87db16f2065c0cf938720b618ba0d9d35318c5067e12f82d723a603bc33a8323101601d48c28a56832f49fc31c90290d320e5c0cb86890c11065e34c8505032e08d409b415f8976057c8f1863882bf12d425d803123c64e1c5bc82d70642097c0cf9029072e04da018c0ef02ee05c40bd804f097612d412b807d03e206cc81893872052099c0188321011a408462d80c104e2057c17a826a84e3140c2f190fd0a5617e2135c2b516f1099e07787db16f2416c89541b381de0a6452c939f2746099c17383210365099e90b8b7884af013c25d81e701de07c431c803704ae3c8c690425781f6378a0f8c04f01de07c48f187da83e3013c25a81e701de07c45ec823f9e46316a0f8c0ef064a057c1a28b78835f3c440d741e783ce2cac47a81f10496235a11ec4b51e91042e280843123ea042c27441e783ce013a0facb7f0c5d07c6027834924ea079e8eb8b7883a3074410d81e919190746647804b1c65073628d84e68363146c7be41af8f5a0b120d1c00b0701067680c8ddb1bd2062c5498dcc81a337040688de8831b05b40f340d782f605c406b418b9c3616e4089417383621cb20b7cccf1d8e083c75740f1859640cc3dd408796a241946168f5a80f312cc0c9401d803a4712034d0731552166c81a4041896a01ea00dc01b009e05ec0e6401b809e05ec0ba801b0316010428d921d0339010600d818b006a01040468061009e05bc0bd8175121e021c135921d09ae05cc0784041831600d400d81af00f2013c0b7817b02ea01fc29d811f02860954123850300824acc35f925b1c362954034860119ae367c6ce82111b31062e00d81af00f2013c0b7817b02ea445c0fe823d05ae062c92d80f0831705d40bd8079035e08f416b801b009e05bc12280f1921e386c3298086803706bc03c804f02de05ec0ba82cb0116062c0e386990286091c3a981a303a207d4839823d05ae006c2698503031a03c430d92b105020a1c00080e1060a19940e0832912b22294457401b82ea05ec03c81af009e071c34c81a3028641cc11e82d700362de20d1c17b009e050c0e38699011206bc03c816f02ea0f3c12b890f010e060c329853d05ae0ae455481a283a3022c03c81af26fe05d40bd804f0286071c34c82cb03e2074416b823f0c7a14d4032863909d603c444d88b906621d7211fc4cd08ca)) (q (ReplayFast.packedGroup 6 0x10c300808b012a315c110809994a61fe204ac0c5012a3b9a045c38b0126044a034c10f05d9001e045807f00a60ab41cc80690132001c2f680e701d2058c00d82bb019103a6045858d0c05039e03480070bda006c04c80e700fe022c02982ad0732133426b808500f602bc2c780e9031a02ec05992b31cd204cc9ca92d9256e05640a6923e81d3006c02982ad00f601a403f808b07321334074818d015d03a600385ed00360264073824100a60ab403d807f017602cc074811080d3001c2f6801b0132039c029808b010a01fc0348b4127922d7c39c811184820ab40ee410f821e08340f4410f9c96081472940b184fa02c2064c21711f101a603f808b00a60ab41cc8069016336fc6e682011bb501a602982ad00fe022c1cc827c800f014c156828d000e022c2ff807f073209ca003c07f0116014c1568399021e0a3414a8053055a022c003808500fe0e6405783810306006c7808056800f0a34081809900a60ab426b808b010a001c03480b3037204f403d88f480d317d4045807f00a60ab41cc828d0bfa006c04c80e701fe136426b80ef0d7e0bd47b480c905c20ddc03481e5177e0bdc7f28b7300f638b476c82511c55001e045807f00a60ab41cc828d0206026414984dd09b6135c00d90431c1e42ec00386bf01920bdc5b98ebf1db22a4c75440078036022c04280b3016202540dc8169027a0b1419380068133022c0298085013207f4088828d09ae18048278d7b03720b3409e815482230264045807f00a60ab41cc819c821f043c0888ebb04223a6a088c11b15263a92087ced51d5a0834762409981160214087814b00fe014c1568399015e07f4146810301160214087814b0222078404c807f00a60ab41cc860101b2093c0938f0922360144026895683c30444146807f0116014c15683990526135c00d808501da040c0fe82f90c02413c0f082f301b2093c0938133224a079c96a91a085f3014c03f808b055a0e6426b808505ea067408742f78ca63afc08d820d0f010bd60f080ae85e73da40dc42ef83860c8c96540f7a05603dc1ce41b5836a23ca176ce551cb60804726416382c639ec7398a931d11058e0b18e9704123ae20b1c201043a3a8a027c163009d05ce0b9804e85d7438402741e183c2013a0a8c151009d01a6034804e808301040274087810e013a0c8c191009d0b965da804e837306e402742e3a0e6013a0d8c1b1009d08f611e804e831b063402740db81b6013a051c0a3009d0b86832804e821f043c02741938326013a0b6c16d009d0386070804e8243048402740df81be013a095c12b009d050e0a1804e823f047c02742df8aaa013a16ccb15009d071e0e3804e84df09bc02742d5a43a013a169cab3009d07de0fb804e859f295402742cd9546013a164c45d009d0b0e419804e85832cbc02742bfa3ae013a15dcf3d009d0ae680c804e856f14f402742b59fd6013a159c63d009d0ac67ad804e855b146c02742a38a5e013a150c4ad009d0a7e25d804e8537140402742958d32013a149c51d009d0a3629d804e850f14e402742838a6a013a140c533009d09fe298804e84f7140c02741e983d23922029c04f04f64874045827f1b9a014c6ed814b040236fa13fc04f04f64874045804f00a6052c13ec27d1b9608146de427d841a07a46dd427b9cca013c90e808b00a6052c068419d809e067413d8dcb0236373a13dc20d0422377213ac64304ad09ce6f08deb041a374a138c0ef1aea366c6cb8c71161a362a118c271046232fc10e8cd0846308c410f8ec884e33a4c65281ff1d0909ae5498215197d096e40c8a6c848718243038113022a023c1218147187212f42c64259a792041601a810483c715c40d3416382ba004c25b869902c60b1430190ab0ed9058e0ae82c50c9a50cc00984b702c617e42a38f5d0ed9058e28d84310a02058c2fc406597320192097c12f009507060328747103217544df86231451004e0098135a41a013a07dc0790e0e078a009c013017b12d402740458b62114c022401382ba004c05e818501f604c692d804e817b013c0ae813080270574009801b0879004e0ae8f6f00260b1416c8adb0e6e03840bf80bd0086165c09a40bd817a1a8495385d68337096c3e140138c9a0e6c0098135853a066a009c15d24b640640bf8135002504be10d81e9194502f6027851b00a6013c05e86390d3204ba05ec0bd009d01e611a8078825f013c8d8812f05ae0d3c31c412f825e12d4835412f896a057412c40bd826a496a01ec319106a13f405e869f1e7a0b6c097853b096a12ec01e883c825f02f479e82db05960644135869f106a13f405e812f107a070432982171dbe09f4920412f817a2cac8d887cb0f9204bc458426b9e6a02f2133c2210ff105ce0b9933c825f04bc38d40a5814e02944ab42578a2a0cc477292288097012c741425584aa36f2124c2491975082e1058e3280f301e4743401f803e4a543c9422d8b6608b42c585f284930924740404b997a012c75e420b991e082c71b425598f2082c6e5425398ea083c6dd424d843e31fa121c607011e04da0f7c2eb05ce44ec12190bb16a506d60f78a04831306d40c48c75043a31f20c4c1ff03110926105821f1d3506266e0821f0311091647b88f91596236a11fc8f911b63064426401d91f2076c00e88f6846b08d4100820f194d08d6659821f1cf1) (q (ReplayFast.packedGroup 6 0x11fc1568a5d167a10346328f6f004a322c02a87031ef206f4136865919aa412c0e940a9815211640608cd4818707fc6ef40c1a0265272054c39901520e5a05ac0bd053e0b041cc80a98a8a068a04dc29f017a08ca04ccd571526356a04bc26b196207fc74f4093832e067c10f820f1ced00ee01d8cfe806f001c01b408182060a3203ac601059d00de01b81128097012c03a8cb3041a330203ac21b04263a82025cec11996083c755403780960a3408281150126163403a82b5006e051c6bd83f30bfe020404b8dcd041e376a04bc0ef196a32446628cc7195616cc2c480cf0ea21e3411685f3190e08a457940818102012c08a8075006e31e41098dca8103012c08a8075006e086c1068c7680eb0a6c13d9176809703440a780b0806f0a0c156818a801b399405840058c0200140258069053e05c49d581370f1e29c4118400580960a8c13f81030c020a5403a8069000a243c04b8069053e00340bb817b053e02bc3d68f11274a0b1414c81b716e600dc0f88e46801b16fc040856f0c6a184c006925e812f012c0348005121e01d414a8601020604dc14f81b718ae02360608398809b194c5b98230800b01a40c5804b053e01a403a85fd052a1804081813702f605dc042804d00a602343a38299043228c414b865304c60012046c07f02ee05ec03485bf01020a54151827f011a194c0c180970c9e07dc2a68ba50d7e167c04d8614812f168c5238a3100f502360bb817b053e17f414a8601054609fc0468041000b021403f8299277208642e98f871462169c1788005166a3092046c07f00d22e9413486bf0b3e01ec04d82fb2765013614f85bf01020a54151827f0ade18d4026861280a7014c046821d04023aba046ce7515263a42041c18b026d01de0c580ae80eb012c14f93aa80a73b1c0758e9c809f3a7c76482091d09013604b81d524bd012e025860101a1012e3bf8601028e010c01993aa807733ec5498d04807335b4061811280670ae415281f280474f2406a803f030d0086156828302860f7c15b86e3091d004615680bd00a6006c01d8011004216a40118033043a494c01c8181091a042a019c0bd0b520f7c1c88089055a0a0c0b084d3051a0ae400d80bd02161db42468f5d0c7242040c08577051e00cc0274023804200ec00d80bd009a36aa010c03b0042008c6e04033817a006c0c085dd00ea44f2011c0bd00220ab4029804b0066008c046404b9cca02f4156828302c2050c01d82b90036123c24888bd02d239d414c8036804302f4156828302c200ec0a182b90036014c041808900420f542478c17092218fc45e816900460a6415d81c11ba9008e98c81910031008601080bd00360f7c08f806905c20ab40298023106a012c0c0848d1be60fe475f404b8036012a011c0bd00360f7c011804ba2f201da011c0bd00360aec61881810052123471640219bba02f4146801b05760f7c1c88089055a0a0c0b084d3023e01a417082b9004605a407080990c96013c89e80a90af6012c01086388153153c5df8116809f291c0278021165204fa04cc0bd00360ab4141816105724ac403b4023803602f4618802307f237ca041c0bd0076004c0418e6501a100be05a802e8107050c156848f210e0972008c03b017a017403080830026004412e404d8cd636fa025c28f0d0d00ee15c803b055a02f4029861d003636b201dc0d5055a02f4029861d1b9e19ac15680bd00a6187406a8ea305aa08ec3338ea6802312542ca82ad01e500360068011011900e60b18211044e39c2011c8f5121a23a40738908803302f4146813102c20ab402582d500760f541e68393087201a42ff80950266005c87a817f030e00647aa8157091a0b2c026809f007202640778113154204b40658229004603946cd4023804631fc6c684891bf1008e0da8285061602a40118d7e81cb09c46cb83f91b4102660728c69048200045728278809b045462b804d1069025605e828d0bfe012c2d782ad05aa00ec1ea83cd0b2e01a404581f90a9e0264064817f091a0f2c1458094813300ec2cb804b0b5e01a405e828d0bfe07e42a783d501160ab416a83cd030e061424683cb0522025604a805e809700ec2cb804b0b61017e110804d14a6255a025c03b017a0ab4025801b00c24b540299252809700ec2cb80130dc6026416580bd0ad215ac025856d03260ae40348131051a038427585ff02d604ec8e393972752318438a87db022a027c90a805e813302f48aa818480770ae403480bd055a050c098848f02c209ec45e80e901aa45cc08881050076089462b809881d30ab405e8143091e03a437182b9055a02f40a1848f0262058445e8595025603a432886170b620f8400d8299052e0c848d0412b817a0ab409c8143092205a40e781118ad604aa074c0bd02ba050c17240e7865608aa025c04b025e332410f8e8c80d302f4146860102620ae403480e7017a0a34021817502d203848558077817a1db2034c0bd051a180403480bd051a0ae403b801b2156042a034c077003602f40c0813104f60ae40f1828d0c0203a41ef806902c619a412740e9891a015a03bc0bd02620ae40bf818702ae057416580771872102c08280e905b6315c087d0c3033503a605e828d02060b7203bc0bd00ee0a32073c03f0815032616b8179028605ac1568491072604cc144813902ea038416a86e30256) (ReplayFast.packedGroup 6 0xbc0b3804f1cbe35bc1f485c4809f19746f1402b804a001401881f5052a0a7c0a5817b00fe05dc05e804500ee0a6401591a304c24862022c1f5053e02f40224005806207d40028295053e052c012817b057602140bb801d017a016c0278045a70e0364022404f8532296478481c92236060c0c5802d009e1974029405b853e007405e8639024e378a018c02502f60aec042807f02ee05c400e81f5053e02f45b28031052a016c3538d7d00e218e403d802f134901c6042817702e205ec0fa829f05323c0415884df07da4e5435f405b82ee07d405e818b010a01fc0b8817b003a0a7c08480b32566016c734939501ae137c21d82e7010e07bc0ef91a50532079c32982a916e6013a02dc09f053e02f4020c07b048900c600e81f5053e02f4164812109ae016c95986a3272a194c31c807b024e1994766402583ea0a7c018807103ea02f40c58115006202e40fa829f017a010412c838103060094041404183ea00c405e8137004a35dc049403183ea02f414f814b018600e4020803102bd010602081f5053e052c05e80c3007201e414a8103024d010605e81f5053e052c06181f5017a00e46bb80930cba071416b8b72806307d405e829f0296030c0c58031052a01e2018c1f5053e0362012c1f5017a062c00e829f012e00940af8e9d197a096410a816e804b0a7c0fa80bd0316044c08a80b900622d941f9801d0cba049c012825901820102012c13701f617fc3008195004900c606780ba80030a7c05e809b0002194c0be809d017a000432982bf121e07d414f8031014a281444c80a99e662802052c30b04ad02760db890e813702f4538409983ea02f405a94150311025e04b80bd121e0a7c9c38b62812f07d414f807184f60a54037c05b050d00f601e810311e900f60378071007a026404b89f881330264454819104450266149834306c242dc146403d8fa620a4991803c80e30c2c198806f00e2025c45482bf0586276c14681c703561914168849b043a19c204bc1c7044501c63e98293057e0b0c40f828d050e20ec32282d109360584080884080df1f9c03781c3014a4bba037c06f0fce025c19e80a700e2281486c838f12b2102436f898f05964c544f3407189fa0cf428c91bb04062c6456a86df0dd217041fb85c30f761ed426586970d2a3c1c3078070812f27e451085d51dea13fc33d8aab0c7e190c4c389db136a1bd4487406f8fce01bc0c88223144202b44da923b13b6406c09a890e80df1f9c0cc816100de0c7c06f809c807b00f442040919d2a3adc1008ece805f00bca1440418082024472981ff1cad024610a820f1cb9020e04b8ec919a2083c758406fa82e31540624041992a324c5498c96805b01040664025804a04dc6be820b005a09240e682070b0e14fc2e6860b0c1a1e2c0af86b30ad206fc31b405f84a60804048404d80c202a2020c0410402087472b402b852e0a6419091a2803f105402f401d83ea02f4015801d0cee2dda00ec02b003a0a7c05e81f5003e05dc042804d22ca3c041b18fb30532195403d82bb03b6199404c8d5c809b07d405e8076808b0b1c057401f83ea02f414f802b022603bc329804d22ca041478d8603004a46248c88b73012e38846448e45003e3342015c02b003a0a7c05e81f5008a01bc06a809a80df04141c040458056007414f80bd03ea011408a81130306020c0a5857102b2486c30140458a8e1514015801d03ea0a7c05e82c7015e052c2b886030bf2060c03740419c9e2a4c724402b803a0aec015829f03ea0964068817702e201142b492d50ada037402087471aaa3854728827711b503760b082950acd03460fa80bd00720a7c12c80d081ab05c40d780ae803b07d40bd829f003a052c05e80c30072034601582528187044c09b824323120014301401d82f6045414f81f50172007406180cf82060372061c01d02f6044c0fa80bb820603ea04dc1f5017a020a00ec17b022a02e405d829f017a07d404d93c9018201ec121829506be007450240c1817a099204dc17b03ea00ac05e818b04a500ae05e81f50402087c0c5802b02f631da015c365013600ac20a80b30b5607d405e818b043e080463b809f053e02f40bb81710d7e048c9ca82e905e201ec1ad8244805707d405e818b043a08046e780c103ea080404d80bd031602440b88d6302f605dc06185691a9237540158dac818707d40bd82bb02e20a7c05e85b108a601142c985990c0a0a5406180cf05560a9c71340cf987e388a061c6b113ba277c02389e0818307d405e809b031608041fc8dd0813707d405e818b013607d41b281370c0208d204dc09b02ee07d405e818b010a05c40bd821d0402177c2ed85e3057649246e7829f017a07d402280d908a6079c03d81270cca3ad2054cd6d2192181a04dc1f5000a02f404d818b043a0804759409b83ea001410080bd00723762048c21f18ed00960128c7f041e377a012c0251ba101560f58186804b00941268dde804b009402a8091013602d4769821b1d85026e04894151eea002c15c93c881230094747859700aa39fc16081ec80ab00946508ccd0ad6165c02a823706fd015613d85970ad6297459e94151eea3dbc14e82ad0016322c6368381054206c42038cb90502319407a85ff01222ccc6694025818632840128cc5023632e2012c09b01520a848b28c850ab2120c63784811bfa)))) (q (q (ReplayFast.packedGroup 5 0x3400081f50016064406981b6801b1fac005c001000b0a540e34001801e0004002828d0016006c07181470c020b3c62b8f7b0021002e00194151c36000c3d68001006e02040028043002609ec16782b50b720e641cb90c5235611ec631800b02fe3c6c09e800c802700cc1194011806e0144133400f8002000c00781f30032003e0078003121e004c0088001000a085c00a8b4100a9005601b8147007600d481080ff01ea1f9a008c0130002076400a80350021005600080050026051c03a804a8027000400191d120ce042a007c00300020a340a18295001e004c00a818105c6017400c8d6d01ed006600080b0802b00dc92980610161004e0718043030a01ac3d5400f8002003c7d0803f1fee0046000811f051a00140118d7b0c023e0a007c037030e00d47fc4005800200140ec80031aee000c317400d95ca20a43e381730ffd00160018005006e02fc1cc400580060014862941521f9001601b808c80070ab405e82d50006004c00282b906f61b8c002800305720f5c7c780bd14f1001600180bd000a003407191550006004c84380e0801b000c00280bd0019001605e8043000a02ba001c1f50572028c0018011030e061400a848d001e010c01f93fb00ad003e0fa80110006061c0c2811d0286003c05182b9032601a40c880190c7245fc0124015828e0f8401f8110802307d40a18003001e028c15c819300d20ab40c880890022001c1c282e5091e057415e815b0c7e4ac43718021012a069c0e5801f015603140fd81c11b8a34846d28d850ee63642007c23d182e00161c280108007028c15c81f5003600740708003057e001437180430eea0e0a001c1f503260ae400d801d02a2476414680c902860ab4248839301c218fc0518069004a45fc00a800f01de044c06580ed045201946f18c811bf636940018dc522e60abc6c24025822a0094631935301f9009640c883504b6378c1fe8ce4803b028c15c801b03ea05740028043028e123400e8aa527f629e200ec01b022a028c15c81f502ba00140218147091a055c165819114f24fec0d9810e800b064400c82dc8003007404c8005004a0a540004025804a00140fa829f00564eac1eb82eb000100ae00281f5053e09ec0378000804b00740fa805f04a9007600e81f5017a0a7c78881831f6602bc05e81f51aed007605e862e800b0a7c05e802502f605dc04282bb006200140e1801d00f6074200ec2ef04be2de2002c1f5017a0094002804d053e00c40a5817b003a01140158d771cc61ddc048402b805a3b2c029400583ea0a7c018814b004a05ec0bb8171003a02f414a8005021200ac31c8077007223b46bb8239028a) (ReplayFast.packedGroup 4 0x40c88063001a215c28a83310c864c3c917830d021a03c4424400d80020644004800701de00a4031824b001a236461483451dde23940eb80730835003632185d48007002400182bf147d0026001890e800f00040fa8191000600340fe816d0596003c00982d7000e0b6400a879d0f5200244588165140a19943374009800600040c881f503fa05b4007801305ae350c0658ef1001100567768009a43e22c409480472809001e00081f5001a001c6a1816d001e004c14681430716022c0c8800304f6036c00a812d016e1cec03380170266091c006800f002600040fa827b02da0b5c146800301b6002400ac38b03ea001c0458b7d020e06b2009c00103220e2c04f80030081003e00081f5051a047c0a1838b000e022c0fe8d430322000c14d82df00da2cfc00785af0b5a17fc013801300f608fc5024013853604f49d8400f853600040fa80070116350c036838b0286000c16f8b3f0566143404f80cb03fa010c9f48365070a117c033808f01f23da407681bb0282119c7a085bf0c360ca432192010f761ef43df87251df21d7c378847d034a1324261867d080622ba006c00b0fd6004c0cc800f001a20d427d800103222d1c37080a10c86066c55582cb20661f72009c00b000206440db82d30f85004603e80c6801f00040c88828801b)) (q (ReplayFast.packedGroup 3 0x1bc408c81a080170014005833d000600040c88009000e1454321833b066e21ac443800d113a160c44d80490c3e08bc0a481251f9621e4165801110bd003600081910012001c001827b01de0032005c009152a002a006c1c30bbe06a40a9887909ea226a005c005001e00140098009000207d40c8800b0019004e00180010322002400381f517e20c5457c889d1136063c137400f800600040c88009001e217c0e1889d2402160c3dd925d1135003e0048517000207d40c8800d04f6002400380ef000206440e185df035224a40a984f5129100363218b130f76281402c80a8800b00040028009061609d400480070006) (q (ReplayFast.packedGroup 1 0x2264005800500020644004800d13f200240008191000e03bc053803d140a0a540e180c51a05003627f85170c860cf460c8f33243e2e643dd87bf0dc2) (ReplayFast.packedGroup 0 0x40c88003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32638 : (runProg 6 (evenMask 217) (s32638,get4 s32638 0) p32638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h60 h63 h64 h76 h78 h80 h84 h88 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32638 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4814,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1105,(R (R Z5725 u39 39) u103 103),Z1105,Z1105⟩,⟨Z1946,(R Z6572 u104 104),Z1946,Z1946⟩,⟨(R u120 Z2877 120),(R (R Z7486 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z174,Z5240,Z174,Z174⟩,⟨Z1337,(R Z6056 u88 88),Z1337,Z1337⟩,⟨Z2223,(R (R Z6790 u16 16) u80 80),Z2223,Z2223⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7744 u104 104),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z369,(R (R Z5375 u20 20) u84 84),Z369,Z369⟩,⟨(R u93 Z1497 93),(R Z6230 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),(R Z7011 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3498⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z5542,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R Z1762 u97 97),Z6408,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2577 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4842,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1144 u88 88),(R (R Z5794 u39 39) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2045,(R Z6608 u104 104),Z2045,Z2045⟩,⟨(R u60 Z2959 60),Z7555,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u14 Z255 14),(R (R Z5269 u39 39) u103 103),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1362,Z6092,Z1362,Z1362⟩,⟨Z2247,Z6843,Z2247,Z2247⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7775 u64 64) u104 104),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5423 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1531 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,(R (R Z7079 u16 16) u80 80),Z2435,Z2435⟩,Z3575⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5596,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1818,Z6442,Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4881 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1197 u88 88),Z5980,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2138,(R Z6650 u64 64),Z2138,Z2138⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7668 u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z5315 u20 20) u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1408,Z6136,Z1408,Z1408⟩,⟨(R u45 Z2297 45),(R (R Z6862 u64 64) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3353,(R (R Z7802 u64 64) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z512,Z5452,Z512,Z512⟩,⟨(R u93 Z1581 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2491 49),Z7152,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3641⟩,⟨⟨Z926,Z5632,Z926,Z926⟩,⟨Z1834,(R Z6480 u88 88),Z1834,Z1834⟩,⟨Z2742,(R (R Z7447 u16 16) u80 80),Z2742,Z2742⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5213,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),Z6016,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2182,(R Z6710 u64 64),Z2182,Z2182⟩,⟨(R u60 Z3061 60),(R Z7710 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z343,(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103),Z343,Z343⟩,⟨(R u29 Z1473 29),Z6182,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,Z7840,Z3452,Z3452⟩⟩,⟨⟨Z555,(R (R Z5486 u39 39) u103 103),Z555,Z555⟩,⟨(R (R Z1657 u80 80) u88 88),Z6368,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3722⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z5678,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1866 u104 104),Z6536,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2775 120),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u120 Z2775 120),(R u120 Z2775 120)⟩,(R (R Z4788 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4819,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1111,Z5736,Z1111,Z1111⟩,⟨Z1960,Z6580,Z1960,Z1960⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z7503 u88 88),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u76 Z182 76),Z5248,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1347,Z6066,Z1347,Z1347⟩,⟨Z2232,Z6812,Z2232,Z2232⟩,⟨Z3202,Z7748,Z3202,Z3202⟩⟩,⟨⟨Z380,(R (R Z5383 u20 20) u84 84),Z380,Z380⟩,⟨(R u29 Z1502 29),Z6244,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),(R Z7021 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3505⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5552,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6416,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2587 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4851 u39 39) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,(R (R Z5821 u39 39) u103 103),Z1148,Z1148⟩,⟨(R (R Z2054 u39 39) u56 56),(R Z6618 u104 104),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z2979,(R Z7605 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u14 Z264 14),(R (R Z5277 u39 39) u103 103),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1369,(R Z6100 u64 64),Z1369,Z1369⟩,⟨(R u60 Z2254 60),(R Z6848 u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3320,Z7780,Z3320,Z3320⟩⟩,⟨⟨(R u14 Z466 14),Z5432,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1553,(R (R Z6308 u16 16) u80 80),Z1553,Z1553⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7083 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3596⟩,⟨⟨Z768,Z5602,Z768,Z768⟩,⟨Z1822,(R Z6454 u88 88),Z1822,Z1822⟩,⟨Z2628,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z2628,Z2628⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5195 u20 20) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1204,Z5990,Z1204,Z1204⟩,⟨Z2156,Z6664,Z2156,Z2156⟩,⟨(R u63 Z3018 63),Z7688,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1412,Z6144,Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z6866,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3375,(R Z7806 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z533 u12 12),Z5457,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1593 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3649⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5654,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1838,Z6496,Z1838,Z1838⟩,⟨(R Z2755 u56 56),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z4771⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5220,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1299 93),Z6024,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2186,(R (R Z6733 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u60 Z3068 60),Z7716,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z5354 u20 20) u84 84),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1485 93),Z6194,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3458⟩,⟨⟨(R u76 Z593 76),Z5511,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1733 u33 33),Z6380,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2550 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3758⟩,⟨⟨Z1042,Z5687,Z1042,Z1042⟩,⟨Z1871,Z6544,Z1871,Z1871⟩,⟨Z2780,(R (R Z7468 u16 16) u80 80),Z2780,Z2780⟩,(R (R Z4792 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1120,Z5755,Z1120,Z1120⟩,⟨(R Z1971 u104 104),Z6590,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2921 113),Z7524,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z195 1),Z5252,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1353,Z6074,Z1353,Z1353⟩,⟨Z2237,(R Z6822 u88 88),Z2237,Z2237⟩,⟨Z3208,Z7756,Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6260,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7061,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3545⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5566,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1799,Z6424,Z1799,Z1799⟩,⟨(R u49 Z2591 49),(R (R Z7420 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1167,Z5956,Z1167,Z1167⟩,⟨(R u109 Z2110 109),(R (R Z6626 u64 64) u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2991,(R Z7641 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z276,(R (R Z5285 u39 39) u103 103),Z276,Z276⟩,⟨Z1382,Z6114,Z1382,Z1382⟩,⟨(R u76 Z2272 76),Z6854,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3327,Z7785,Z3327,Z3327⟩⟩,⟨⟨(R Z483 u12 12),Z5436,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z6316 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2473,Z7121,Z2473,Z2473⟩,Z3618⟩,⟨⟨(R Z774 u80 80),Z5610,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1826,(R (R Z6462 u88 88) u104 104),Z1826,Z1826⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7437 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5199 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z5998 u104 104),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2162,Z6680,Z2162,Z2162⟩,⟨(R (R Z3047 u124 124) u127 127),Z7694,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z317,(R (R Z5329 u20 20) u84 84),Z317,Z317⟩,⟨(R u60 Z1420 60),Z6154,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2315 109),Z6872,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3408,(R (R Z7817 u64 64) u104 104),Z3408,Z3408⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z5465 u39 39) u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R Z1628 u64 64),Z6350,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2522,Z7206,Z2522,Z2522⟩,Z3689⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z5661,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1852,Z6512,Z1852,Z1852⟩,⟨(R u120 Z2763 120),(R (R Z7456 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z4775⟩⟩,⟨⟨⟨Z141,Z5228,Z141,Z141⟩,⟨Z1310,Z6036,Z1310,Z1310⟩,⟨Z2191,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2191,Z2191⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7733 u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z354,(R (R Z5363 u20 20) u84 84),Z354,Z354⟩,⟨(R u93 Z1489 93),(R Z6204 u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),Z6952,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3465⟩,⟨⟨(R u76 Z600 76),(R (R Z5524 u39 39) u103 103),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1737 u33 33),Z6388,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2554 113),(R Z7370 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3764⟩,⟨⟨(R u93 Z1076 93),(R (R Z5709 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6554,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u63 Z2805 63),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩,Z4801⟩⟩⟩,⟨⟨⟨⟨Z35,Z4831,Z35,Z35⟩,⟨Z1139,(R (R Z5763 u39 39) u103 103),Z1139,Z1139⟩,⟨Z1975,(R Z6600 u64 64),Z1975,Z1975⟩,⟨Z2942,Z7534,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5260 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1357,Z6084,Z1357,Z1357⟩,⟨Z2241,Z6839,Z2241,Z2241⟩,⟨(R u120 Z3304 120),(R Z7770 u104 104),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z5406 u20 20) u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6280,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7071 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3555⟩,⟨⟨Z724,Z5589,Z724,Z724⟩,⟨(R (R Z1813 u97 97) u103 103),Z6434,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2605 113),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4874,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,Z5968,Z1193,Z1193⟩,⟨(R u109 Z2122 109),Z6638,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2995 u124 124),(R Z7655 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z286,Z5296,Z286,Z286⟩,⟨Z1395,(R Z6122 u88 88),Z1395,Z1395⟩,⟨Z2279,(R Z6858 u104 104),Z2279,Z2279⟩,⟨Z3337,(R Z7797 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z499 76),Z5445,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1567 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7139,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3633⟩,⟨⟨Z901,Z5619,Z901,Z901⟩,⟨Z1830,(R Z6470 u88 88),Z1830,Z1830⟩,⟨(R u113 Z2713 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5208,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1260 29),Z6006,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2176,Z6696,Z2176,Z2176⟩,⟨(R u60 Z3054 60),Z7703,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z331,(R (R Z5338 u20 20) u84 84),Z331,Z331⟩,⟨(R u76 Z1445 76),Z6164,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2319 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3422,Z7821,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z546 76),Z5474,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6360,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R Z7269 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3708⟩,⟨⟨Z980,Z5670,Z980,Z980⟩,⟨Z1859,Z6522,Z1859,Z1859⟩,⟨(R u120 Z2771 120),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩,(R (R Z4784 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5236,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1322,Z6046,Z1322,Z1322⟩,⟨Z2209,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7740 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z360,(R (R Z5367 u20 20) u84 84),Z360,Z360⟩,⟨(R u93 Z1493 93),Z6218,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6991 u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3491⟩,⟨⟨(R u76 Z607 76),Z5532,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1756,Z6396,Z1756,Z1756⟩,⟨(R u113 Z2558 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3773⟩,⟨⟨(R u93 Z1088 93),(R (R Z5717 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1936,Z6562,Z1936,Z1936⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7479 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R (R Z4805 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4816,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1106,(R (R Z5726 u39 39) u103 103),Z1106,Z1106⟩,⟨Z1949,Z6574,Z1949,Z1949⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u76 Z176 76),Z5241,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1342,Z6060,Z1342,Z1342⟩,⟨Z2224,(R (R Z6791 u16 16) u80 80),Z2224,Z2224⟩,⟨(R Z3183 u61 61),(R Z7745 u104 104),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z372,(R (R Z5376 u20 20) u84 84),Z372,Z372⟩,⟨(R u93 Z1498 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),(R (R Z7015 u64 64) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3500⟩,⟨⟨(R u76 Z615 76),(R (R Z5543 u39 39) u103 103),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R Z1763 u97 97),Z6410,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2578 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4847,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1145 u88 88),Z5796,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2048,(R Z6612 u104 104),Z2048,Z2048⟩,⟨(R u60 Z2962 60),Z7579,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u14 Z256 14),Z5270,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1363,Z6094,Z1363,Z1363⟩,⟨(R u60 Z2248 60),Z6845,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3317,Z7776,Z3317,Z3317⟩⟩,⟨⟨Z455,Z5425,Z455,Z455⟩,⟨(R u93 Z1533 93),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2446,(R (R Z7080 u16 16) u80 80),Z2446,Z2446⟩,Z3589⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5598,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1819,Z6444,Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3864⟩⟩,⟨⟨⟨Z87,Z4887,Z87,Z87⟩,⟨(R Z1198 u88 88),(R Z5984 u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2150,Z6656,Z2150,Z2150⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7671 u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z296,(R (R Z5316 u20 20) u84 84),Z296,Z296⟩,⟨Z1409,(R Z6138 u104 104),Z1409,Z1409⟩,⟨(R u45 Z2298 45),Z6863,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3357,(R Z7803 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z524,Z5454,Z524,Z524⟩,⟨(R u93 Z1582 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7188 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3642⟩,⟨⟨Z927,Z5636,Z927,Z927⟩,⟨Z1835,(R Z6484 u88 88),Z1835,Z1835⟩,⟨Z2751,(R (R Z7448 u16 16) u80 80),Z2751,Z2751⟩,(R (R Z4768 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5214 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),Z6018,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2183,(R (R Z6716 u16 16) u80 80),Z2183,Z2183⟩,⟨(R u60 Z3062 60),(R (R Z7711 u64 64) u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z347,(R (R Z5345 u20 20) u84 84),Z347,Z347⟩,⟨(R u29 Z1474 29),Z6184,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3454⟩,⟨⟨Z556,Z5488,Z556,Z556⟩,⟨(R (R Z1658 u80 80) u88 88),Z6374,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3733⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R Z5680 u39 39) u103 103),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1867 u104 104),(R Z6538 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 Z2776 120),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u120 Z2776 120),(R u120 Z2776 120)⟩,(R (R Z4789 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4820,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,Z5741,Z1114,Z1114⟩,⟨Z1967,Z6584,Z1967,Z1967⟩,⟨Z2893,(R Z7505 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z185 76),Z5249,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1348,Z6068,Z1348,Z1348⟩,⟨Z2233,Z6813,Z2233,Z2233⟩,⟨Z3205,Z7749,Z3205,Z3205⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5384 u20 20) u84 84),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z6246 u88 88),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2363 109),(R Z7026 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3506⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5559 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6418 u104 104),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2588 49),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4852,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1154,(R (R Z5826 u39 39) u103 103),Z1154,Z1154⟩,⟨(R Z2056 u56 56),(R Z6620 u104 104),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2982,Z7616,Z2982,Z2982⟩⟩,⟨⟨(R u14 Z265 14),Z5278,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1370,Z6108,Z1370,Z1370⟩,⟨(R u60 Z2259 60),Z6849,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3321,(R Z7781 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u14 Z476 14),Z5433,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1554 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7098,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3613⟩,⟨⟨(R Z771 u80 80),Z5606,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1823,(R Z6456 u88 88),Z1823,Z1823⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7434 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5196 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1209,Z5992,Z1209,Z1209⟩,⟨Z2157,Z6668,Z2157,Z2157⟩,⟨Z3041,(R Z7689 u104 104),Z3041,Z3041⟩⟩,⟨⟨Z300,(R (R Z5320 u20 20) u84 84),Z300,Z300⟩,⟨Z1413,Z6146,Z1413,Z1413⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6868 u64 64),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3382,(R (R Z7807 u64 64) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z536 u12 12),Z5458,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1604 u127 127),(R (R Z6344 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2512 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3651⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5655 u39 39) u103 103),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1846,Z6500,Z1846,Z1846⟩,⟨(R Z2756 u56 56),(R (R (R Z7453 u16 16) u80 80) u104 104),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z4772⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5224,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1304 u81 81),(R Z6026 u64 64),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2187,Z6741,Z2187,Z2187⟩,⟨(R u60 Z3072 60),Z7720,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z351 u103 103),(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1486 93),Z6198,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R Z6947 u88 88),Z2329,Z2329⟩,Z3460⟩,⟨⟨(R u76 Z594 76),Z5512,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1734 u33 33),Z6382,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2551 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3759⟩,⟨⟨(R u29 Z1044 29),Z5691,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),Z6546,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2785,(R (R Z7470 u16 16) u80 80),Z2785,Z2785⟩,(R (R Z4797 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1127,Z5759,Z1127,Z1127⟩,⟨(R Z1972 u104 104),Z6592,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2927 113),Z7525,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z221 65),Z5256,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1354,Z6078,Z1354,Z1354⟩,⟨Z2238,Z6830,Z2238,Z2238⟩,⟨Z3209,Z7757,Z3209,Z3209⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R (R Z5395 u20 20) u39 39) u84 84) u103 103),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1507 29),(R Z6262 u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3546⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5570,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1800,Z6426,Z1800,Z1800⟩,⟨(R u113 Z2602 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4862,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1186,Z5958,Z1186,Z1186⟩,⟨(R u109 Z2115 109),(R (R Z6628 u64 64) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2992,(R (R Z7644 u88 88) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z277,(R (R Z5286 u39 39) u103 103),Z277,Z277⟩,⟨Z1383,Z6116,Z1383,Z1383⟩,⟨Z2273,(R Z6855 u64 64),Z2273,Z2273⟩,⟨Z3328,(R Z7786 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z488 76),Z5437,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1564 29),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2482 u104 104),(R Z7129 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3619⟩,⟨⟨Z776,Z5615,Z776,Z776⟩,⟨Z1827,(R (R Z6464 u88 88) u104 104),Z1827,Z1827⟩,⟨(R u49 Z2682 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z6000 u104 104),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2164,Z6690,Z2164,Z2164⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7697 u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z5330 u20 20) u84 84),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u60 Z1426 60),Z6156,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2316 109),Z6874,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3412,Z7818,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z543 76),Z5466,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6352,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R Z7240 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3690⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z5663,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1853,Z6516,Z1853,Z1853⟩,⟨(R u120 Z2764 120),(R (R Z7457 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩,(R (R Z4776 u39 39) u103 103)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5229,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1316,Z6038,Z1316,Z1316⟩,⟨Z2197,(R (R Z6782 u16 16) u80 80),Z2197,Z2197⟩,⟨(R (R u60 Z3078 60) u64 64),Z7734,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z356,(R (R Z5364 u20 20) u84 84),Z356,Z356⟩,⟨(R u93 Z1490 93),Z6210,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6973 u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3467⟩,⟨⟨(R u76 Z601 76),Z5525,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1749,Z6390,Z1749,Z1749⟩,⟨(R u113 Z2555 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3765⟩,⟨⟨(R u93 Z1077 93),Z5710,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,Z6556,Z1924,Z1924⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7474 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4836,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,(R (R Z5766 u39 39) u103 103),Z1140,Z1140⟩,⟨(R Z1976 u104 104),(R Z6602 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2946,Z7536,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z233 65),Z5261,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1358,Z6086,Z1358,Z1358⟩,⟨Z2242,(R Z6840 u104 104),Z2242,Z2242⟩,⟨(R u120 Z3305 120),(R Z7772 u104 104),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R Z429 u13 13),Z5419,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u93 Z1527 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3566⟩,⟨⟨Z741,(R (R Z5590 u39 39) u103 103),Z741,Z741⟩,⟨(R (R Z1814 u97 97) u103 103),Z6436,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2612 113),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4876 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1194,(R (R Z5970 u16 16) u80 80),Z1194,Z1194⟩,⟨(R u109 Z2128 109),Z6640,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2996 u124 124),(R (R Z7660 u88 88) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z289,Z5301,Z289,Z289⟩,⟨Z1396,Z6128,Z1396,Z1396⟩,⟨(R u76 Z2281 76),(R Z6859 u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3339,(R Z7799 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z5446 u39 39) u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6328 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7145 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3635⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5625 u39 39) u103 103),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1831,(R Z6472 u88 88),Z1831,Z1831⟩,⟨(R u113 Z2719 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5209,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1261 29),Z6008,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2177,(R Z6698 u64 64),Z2177,Z2177⟩,⟨(R u60 Z3055 60),(R Z7705 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z332,(R (R Z5341 u20 20) u84 84),Z332,Z332⟩,⟨(R u76 Z1451 76),(R (R Z6176 u16 16) u80 80),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2320 109),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3424,Z7830,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z547 76),Z5479,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6362,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),(R Z7270 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3710⟩,⟨⟨Z981,(R (R Z5672 u39 39) u103 103),Z981,Z981⟩,⟨Z1860,Z6524,Z1860,Z1860⟩,⟨(R u120 Z2772 120),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩,(R (R Z4785 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5237,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1323,Z6048,Z1323,Z1323⟩,⟨Z2212,(R (R Z6786 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3158,(R Z7741 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z363,(R (R Z5371 u20 20) u84 84),Z363,Z363⟩,⟨(R u93 Z1494 93),Z6220,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2337 45),Z7002,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3493⟩,⟨⟨(R u76 Z611 76),(R (R Z5534 u39 39) u103 103),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1759 u97 97),(R Z6398 u64 64),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2574,(R (R Z7402 u16 16) u80 80),Z2574,Z2574⟩,Z3774⟩,⟨⟨Z1095,Z5718,Z1095,Z1095⟩,⟨Z1937,Z6564,Z1937,Z1937⟩,⟨(R u120 Z2867 120),(R (R Z7480 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z4806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4817,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1107,(R (R Z5730 u39 39) u103 103),Z1107,Z1107⟩,⟨Z1956,Z6576,Z1956,Z1956⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u76 Z178 76),Z5245,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1344,Z6062,Z1344,Z1344⟩,⟨Z2225,Z6801,Z2225,Z2225⟩,⟨Z3195,(R Z7746 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z5380 u20 20) u84 84),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1499 93),Z6238,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),Z7016,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3501⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5544,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1765,Z6412,Z1765,Z1765⟩,⟨(R u49 Z2579 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4849,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1146,Z5809,Z1146,Z1146⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z6614 u104 104),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2965,Z7599,Z2965,Z2965⟩⟩,⟨⟨(R u14 Z261 14),Z5271,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1365,Z6096,Z1365,Z1365⟩,⟨(R u60 Z2250 60),Z6846,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3318,Z7778,Z3318,Z3318⟩⟩,⟨⟨Z459,Z5429,Z459,Z459⟩,⟨(R u93 Z1535 93),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2456 u64 64),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3591⟩,⟨⟨(R Z750 u13 13),(R (R Z5600 u39 39) u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1820,(R Z6446 u64 64),Z1820,Z1820⟩,⟨(R u113 Z2617 113),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3866⟩⟩,⟨⟨⟨Z88,(R (R Z5193 u20 20) u84 84),Z88,Z88⟩,⟨(R Z1199 u88 88),Z5986,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2151,Z6658,Z2151,Z2151⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7676 u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z5317 u20 20) u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1410,(R Z6140 u104 104),Z1410,Z1410⟩,⟨(R u45 Z2302 45),Z6864,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3359,(R Z7804 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z525,Z5455,Z525,Z525⟩,⟨(R u93 Z1590 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3644⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5641,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1836,(R Z6488 u88 88),Z1836,Z1836⟩,⟨Z2752,(R (R Z7450 u16 16) u80 80),Z2752,Z2752⟩,Z4769⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5215,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),Z6020,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2184,Z6726,Z2184,Z2184⟩,⟨(R u60 Z3066 60),Z7712,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z5350 u20 20) u84 84),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z6188 u88 88),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2325 109),(R (R Z6943 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3455⟩,⟨⟨Z557,Z5492,Z557,Z557⟩,⟨Z1712,Z6376,Z1712,Z1712⟩,⟨(R u49 Z2532 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3739⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z5681 u39 39) u103 103),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1869 u104 104),(R Z6540 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2777,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2777,Z2777⟩,(R (R Z4790 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4824,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1116,(R (R Z5753 u39 39) u103 103),Z1116,Z1116⟩,⟨Z1968,Z6586,Z1968,Z1968⟩,⟨(R u49 Z2895 49),(R Z7508 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z5250 u39 39) u103 103),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1349,(R Z6070 u104 104),Z1349,Z1349⟩,⟨Z2235,(R Z6819 u88 88),Z2235,Z2235⟩,⟨Z3206,Z7751,Z3206,Z3206⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5388 u20 20) u84 84),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u29 Z1504 29),(R Z6248 u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,Z7059,Z2382,Z2382⟩,Z3521⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5560 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1789 u33 33),(R Z6420 u104 104),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2589 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4857,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1155,Z5841,Z1155,Z1155⟩,⟨Z2083,(R Z6622 u104 104),Z2083,Z2083⟩,⟨Z2989,(R Z7636 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u14 Z267 14),Z5279,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1376,(R (R Z6110 u16 16) u80 80),Z1376,Z1376⟩,⟨Z2269,Z6850,Z2269,Z2269⟩,⟨Z3323,Z7783,Z3323,Z3323⟩⟩,⟨⟨(R u14 Z477 14),Z5434,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1555 29),(R (R Z6312 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7100,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3614⟩,⟨⟨(R Z772 u80 80),Z5608,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1824,(R Z6458 u88 88),Z1824,Z1824⟩,⟨(R u120 Z2660 120),(R (R Z7435 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5197 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1215,Z5994,Z1215,Z1215⟩,⟨Z2158,(R Z6670 u64 64),Z2158,Z2158⟩,⟨Z3045,Z7690,Z3045,Z3045⟩⟩,⟨⟨Z308,(R (R Z5325 u20 20) u84 84),Z308,Z308⟩,⟨Z1414,Z6148,Z1414,Z1414⟩,⟨(R u109 Z2313 109),Z6869,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3385,(R Z7815 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z539 76),Z5462,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1606,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1606,Z1606⟩,⟨(R u113 Z2515 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3672⟩,⟨⟨(R Z934 u81 81),Z5656,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1847,(R Z6504 u104 104),Z1847,Z1847⟩,⟨(R Z2757 u56 56),(R (R Z7454 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4773⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5225,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,Z6030,Z1307,Z1307⟩,⟨Z2188,Z6743,Z2188,Z2188⟩,⟨(R (R u60 Z3073 60) u64 64),Z7721,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z5357 u20 20) u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1487 93),Z6200,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),Z6950,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3462⟩,⟨⟨(R u76 Z595 76),(R (R Z5513 u39 39) u103 103),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1735 u33 33),Z6384,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2552 113),Z7318,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3762⟩,⟨⟨(R Z1065 u17 17),Z5696,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u109 Z1906 109),Z6548,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,(R (R Z7471 u16 16) u80 80),Z2787,Z2787⟩,Z4799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1128,(R (R Z5761 u39 39) u103 103),Z1128,Z1128⟩,⟨(R Z1973 u104 104),Z6594,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2933 113),Z7528,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z226 65),Z5258,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,Z6080,Z1355,Z1355⟩,⟨Z2239,(R Z6831 u104 104),Z2239,Z2239⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7767 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z5397 u20 20) u84 84),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z6264 u104 104),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7069 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3547⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5575,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1801,Z6428,Z1801,Z1801⟩,⟨(R u113 Z2603 113),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4868 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1187,Z5960,Z1187,Z1187⟩,⟨(R u109 Z2116 109),Z6632,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2993 u124 124),(R Z7645 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z283,(R (R Z5290 u39 39) u103 103),Z283,Z283⟩,⟨Z1388,Z6118,Z1388,Z1388⟩,⟨(R u76 Z2275 76),(R Z6856 u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3331,Z7794,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z489 76),Z5441,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1565 29),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7137 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3620⟩,⟨⟨Z883,(R (R Z5617 u39 39) u103 103),Z883,Z883⟩,⟨Z1828,(R Z6466 u88 88),Z1828,Z1828⟩,⟨(R u49 Z2694 49),(R (R Z7441 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5201 u20 20) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1254,Z6002,Z1254,Z1254⟩,⟨Z2170,Z6692,Z2170,Z2170⟩,⟨(R Z3049 u124 124),Z7698,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z328,(R (R Z5331 u20 20) u84 84),Z328,Z328⟩,⟨Z1440,Z6158,Z1440,Z1440⟩,⟨(R u109 Z2317 109),Z6875,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3413,Z7819,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z544 76),Z5471,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6354 u88 88),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),Z7254,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3691⟩,⟨⟨(R Z962 u17 17),(R (R Z5664 u39 39) u103 103),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1854,Z6518,Z1854,Z1854⟩,⟨Z2768,(R (R Z7458 u16 16) u80 80),Z2768,Z2768⟩,Z4777⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5233,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1317,(R (R Z6042 u16 16) u80 80),Z1317,Z1317⟩,⟨Z2198,(R (R Z6783 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7738,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z357,(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103),Z357,Z357⟩,⟨(R u93 Z1491 93),Z6212,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),(R (R Z6974 u88 88) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3488⟩,⟨⟨(R u76 Z605 76),Z5526,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1753,Z6392,Z1753,Z1753⟩,⟨(R u113 Z2556 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3767⟩,⟨⟨(R u93 Z1082 93),Z5711,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1925,Z6558,Z1925,Z1925⟩,⟨(R u120 Z2817 120),(R (R Z7476 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z4803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4838,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1142 u88 88),Z5772,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2041,(R Z6604 u104 104),Z2041,Z2041⟩,⟨Z2952,Z7546,Z2952,Z2952⟩⟩,⟨⟨Z244,Z5266,Z244,Z244⟩,⟨Z1359,Z6088,Z1359,Z1359⟩,⟨Z2243,Z6841,Z2243,Z2243⟩,⟨Z3306,(R Z7773 u104 104),Z3306,Z3306⟩⟩,⟨⟨(R u65 Z434 65),Z5421,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1528 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3570⟩,⟨⟨Z742,Z5591,Z742,Z742⟩,⟨(R Z1815 u97 97),Z6438,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2613 113),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4877 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1195 u88 88),Z5974,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2133 u97 97),Z6644,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2998 u124 124),(R (R Z7662 u88 88) u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z292,(R (R Z5313 u20 20) u84 84),Z292,Z292⟩,⟨Z1406,Z6130,Z1406,Z1406⟩,⟨(R u76 Z2283 76),(R Z6860 u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3351,(R Z7800 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z501 76),Z5447,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6330 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7146 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3637⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5626 u39 39) u103 103),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1832,(R Z6476 u88 88),Z1832,Z1832⟩,⟨Z2731,(R (R (R Z7445 u16 16) u80 80) u104 104),Z2731,Z2731⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5210,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1278 u17 17),Z6012,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2178,Z6704,Z2178,Z2178⟩,⟨(R u60 Z3056 60),(R Z7706 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z334,(R (R Z5342 u20 20) u84 84),Z334,Z334⟩,⟨(R (R Z1461 u84 84) u124 124),Z6178,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2321 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3427,(R Z7831 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z5481 u39 39) u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R Z1655 u80 80),Z6364,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2528 49),Z7281,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3715⟩,⟨⟨Z982,Z5673,Z982,Z982⟩,⟨Z1864,Z6528,Z1864,Z1864⟩,⟨(R u120 Z2773 120),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩,(R (R Z4786 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z5238,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1327,Z6050,Z1327,Z1327⟩,⟨Z2215,(R (R Z6787 u16 16) u80 80),Z2215,Z2215⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7742 u104 104),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z365,(R (R Z5373 u20 20) u84 84),Z365,Z365⟩,⟨(R u93 Z1495 93),Z6224,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7004,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3495⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5535,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R Z1760 u97 97),(R Z6402 u88 88),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2575,(R (R (R Z7403 u16 16) u80 80) u104 104),Z2575,Z2575⟩,Z3793⟩,⟨⟨Z1096,Z5719,Z1096,Z1096⟩,⟨Z1940,(R Z6566 u64 64),Z1940,Z1940⟩,⟨(R u120 Z2868 120),(R (R Z7481 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z4811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4818 u39 39) u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1108,Z5732,Z1108,Z1108⟩,⟨Z1957,Z6578,Z1957,Z1957⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z7489 u88 88),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z180,Z5247,Z180,Z180⟩,⟨Z1346,Z6064,Z1346,Z1346⟩,⟨Z2229,Z6811,Z2229,Z2229⟩,⟨Z3197,(R (R Z7747 u64 64) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R Z379 u16 16),(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1501 29),Z6240,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),Z7017,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3503⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R (R Z5551 u39 39) u103 103),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6414,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 Z2586 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4850,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1147 u88 88),(R (R Z5817 u39 39) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6616 u104 104),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2978,Z7603,Z2978,Z2978⟩⟩,⟨⟨(R u14 Z262 14),Z5275,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1368,(R Z6098 u64 64),Z1368,Z1368⟩,⟨Z2253,(R Z6847 u64 64),Z2253,Z2253⟩,⟨Z3319,Z7779,Z3319,Z3319⟩⟩,⟨⟨(R u14 Z465 14),Z5431,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R Z1552 u78 78),(R (R Z6306 u16 16) u80 80),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7082,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3595⟩,⟨⟨Z767,Z5601,Z767,Z767⟩,⟨Z1821,(R Z6452 u88 88),Z1821,Z1821⟩,⟨Z2626,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2626,Z2626⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5194 u20 20) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1203,Z5988,Z1203,Z1203⟩,⟨Z2152,Z6660,Z2152,Z2152⟩,⟨(R u60 Z3009 60),(R Z7685 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z5318 u20 20) u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1411,Z6142,Z1411,Z1411⟩,⟨(R u45 Z2303 45),Z6865,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3373,(R Z7805 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z531,(R (R Z5456 u39 39) u103 103),Z531,Z531⟩,⟨(R u93 Z1591 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3645⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z5653,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1837,Z6494,Z1837,Z1837⟩,⟨Z2754,(R (R Z7451 u16 16) u80 80),Z2754,Z2754⟩,Z4770⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5216,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1293 93),Z6022,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2185,Z6729,Z2185,Z2185⟩,⟨(R u60 Z3067 60),Z7715,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z5353 u20 20) u84 84),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1484 93),Z6192,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3456⟩,⟨⟨Z564,Z5497,Z564,Z564⟩,⟨Z1723,Z6378,Z1723,Z1723⟩,⟨(R u113 Z2549 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3756⟩,⟨⟨(R Z988 u81 81),(R (R Z5685 u39 39) u103 103),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1870 u104 104),Z6542,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2779,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z2779,Z2779⟩,(R (R (R (R Z4791 u20 20) u39 39) u84 84) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1119,Z5754,Z1119,Z1119⟩,⟨Z1969,Z6588,Z1969,Z1969⟩,⟨(R u49 Z2901 49),Z7522,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z194,Z5251,Z194,Z194⟩,⟨Z1352,(R Z6072 u104 104),Z1352,Z1352⟩,⟨Z2236,(R (R Z6821 u88 88) u104 104),Z2236,Z2236⟩,⟨Z3207,Z7754,Z3207,Z3207⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u29 Z1505 29),Z6254,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R Z7060 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3531⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z5564 u39 39) u103 103),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6422,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2590 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4860 u39 39) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1158,Z5954,Z1158,Z1158⟩,⟨(R u45 Z2084 45),(R Z6624 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2990,(R Z7637 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z270,Z5283,Z270,Z270⟩,⟨Z1380,(R (R Z6112 u16 16) u80 80),Z1380,Z1380⟩,⟨Z2270,Z6853,Z2270,Z2270⟩,⟨Z3325,Z7784,Z3325,Z3325⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z5435 u39 39) u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1556 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2467,Z7119,Z2467,Z2467⟩,Z3615⟩,⟨⟨(R Z773 u80 80),(R (R Z5609 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1825,(R Z6460 u88 88),Z1825,Z1825⟩,⟨(R u120 Z2666 120),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5198 u20 20) u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5996,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2159,Z6676,Z2159,Z2159⟩,⟨(R (R Z3046 u124 124) u127 127),Z7691,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z314,(R (R Z5328 u20 20) u84 84),Z314,Z314⟩,⟨(R u60 Z1417 60),Z6152,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2314 109),Z6871,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3399,(R (R Z7816 u64 64) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u76 Z541 76),Z5464,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1627 u16 16),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7200 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3674⟩,⟨⟨Z936,Z5657,Z936,Z936⟩,⟨Z1848,Z6508,Z1848,Z1848⟩,⟨(R u120 Z2762 120),(R (R Z7455 u16 16) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z4774⟩⟩,⟨⟨⟨Z139,(R (R Z5227 u39 39) u103 103),Z139,Z139⟩,⟨Z1309,Z6034,Z1309,Z1309⟩,⟨Z2189,Z6774,Z2189,Z2189⟩,⟨(R (R u60 Z3075 60) u64 64),Z7730,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z353,(R (R Z5361 u20 20) u84 84),Z353,Z353⟩,⟨(R u93 Z1488 93),(R Z6202 u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),(R Z6951 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3463⟩,⟨⟨(R u76 Z599 76),Z5521,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1736 u33 33),Z6386,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2553 113),(R Z7345 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3763⟩,⟨⟨(R u93 Z1070 93),Z5708,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),Z6552,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u63 Z2802 63),(R (R Z7472 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩,Z4800⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4830 u39 39) u103 103),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1138,(R (R Z5762 u39 39) u103 103),Z1138,Z1138⟩,⟨(R Z1974 u104 104),Z6596,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2934 113),Z7532,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z227 65),Z5259,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,Z6082,Z1356,Z1356⟩,⟨Z2240,Z6833,Z2240,Z2240⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7769 u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5401 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1509 29),Z6276,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3550⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5587,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6432,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2604 113),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4869,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1192,Z5964,Z1192,Z1192⟩,⟨(R u109 Z2121 109),Z6636,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2994 u124 124),(R (R Z7652 u88 88) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z285,Z5292,Z285,Z285⟩,⟨Z1394,Z6120,Z1394,Z1394⟩,⟨(R u76 Z2277 76),(R Z6857 u104 104),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3333,(R Z7795 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z495,Z5443,Z495,Z495⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6324 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R Z2484 u80 80),Z7138,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3632⟩,⟨⟨Z900,Z5618,Z900,Z900⟩,⟨Z1829,(R Z6468 u88 88),Z1829,Z1829⟩,⟨(R u113 Z2708 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5206 u20 20) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1255 29),Z6004,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2171,Z6694,Z2171,Z2171⟩,⟨(R (R Z3050 u124 124) u127 127),Z7699,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z329,(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103),Z329,Z329⟩,⟨(R u76 Z1442 76),Z6162,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2318 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3417,Z7820,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z5473 u39 39) u103 103),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6356 u88 88),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z7263,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3707⟩,⟨⟨Z979,Z5666,Z979,Z979⟩,⟨Z1858,Z6520,Z1858,Z1858⟩,⟨Z2770,(R (R Z7459 u16 16) u80 80),Z2770,Z2770⟩,Z4782⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5235,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1321,(R (R Z6044 u16 16) u80 80),Z1321,Z1321⟩,⟨Z2199,(R (R Z6784 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7739,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z359,(R (R Z5366 u20 20) u84 84),Z359,Z359⟩,⟨(R u93 Z1492 93),Z6216,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),(R Z6975 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3489⟩,⟨⟨(R u76 Z606 76),Z5530,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1755,Z6394,Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3769⟩,⟨⟨(R u93 Z1083 93),Z5715,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1927,Z6560,Z1927,Z1927⟩,⟨(R u120 Z2820 120),(R (R Z7477 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z4804⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4841 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1143 u88 88),(R (R Z5789 u39 39) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2043,(R Z6606 u104 104),Z2043,Z2043⟩,⟨(R u60 Z2958 60),Z7547,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z247,Z5268,Z247,Z247⟩,⟨Z1360,Z6090,Z1360,Z1360⟩,⟨(R u60 Z2245 60),Z6842,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u120 Z3310 120),(R Z7774 u104 104),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u65 Z440 65),Z5422,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1530 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2421 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3574⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5592,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6440,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2614 113),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4878 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1196 u88 88),Z5976,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2136,Z6648,Z2136,Z2136⟩,⟨Z2999,(R Z7667 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z5314 u20 20) u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1407,Z6134,Z1407,Z1407⟩,⟨(R u76 Z2286 76),(R Z6861 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3352,(R Z7801 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z510 u78 78),Z5448,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1580 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),(R (R Z7151 u64 64) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3639⟩,⟨⟨(R Z908 u17 17),(R (R Z5630 u39 39) u103 103),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1833,(R Z6478 u88 88),Z1833,Z1833⟩,⟨Z2734,(R (R Z7446 u16 16) u80 80),Z2734,Z2734⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5211,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1281 93),Z6014,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2180,(R Z6706 u64 64),Z2180,Z2180⟩,⟨(R u60 Z3060 60),(R Z7709 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z340,(R (R Z5343 u20 20) u84 84),Z340,Z340⟩,⟨(R u29 Z1468 29),Z6180,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3451,(R Z7832 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z551,(R (R Z5482 u39 39) u103 103),Z551,Z551⟩,⟨(R (R Z1656 u80 80) u88 88),Z6366,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3719⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z5674,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1865 u104 104),Z6534,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2774 120),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u120 Z2774 120),(R u120 Z2774 120)⟩,(R (R Z4787 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5239 u39 39) u103 103),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1330,Z6052,Z1330,Z1330⟩,⟨Z2217,(R (R Z6788 u16 16) u80 80),Z2217,Z2217⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7743 u104 104),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z366,(R (R (R (R Z5374 u20 20) u39 39) u84 84) u103 103),Z366,Z366⟩,⟨(R u93 Z1496 93),Z6228,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7009 u104 104),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3496⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z5536,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R Z1761 u97 97),(R Z6404 u88 88),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2576 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3794⟩,⟨⟨Z1098,Z5723,Z1098,Z1098⟩,⟨Z1943,(R Z6570 u104 104),Z1943,Z1943⟩,⟨(R u120 Z2871 120),(R (R Z7484 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z4813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32638 ok32638)
