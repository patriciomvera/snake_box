import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s17261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008889885857529880) (lf 57349) (lf 57349)) (node (lf 64325255864341) (lf 135252279214136) (lf 64325255864341) (lf 64325255864341)) (lf 1827019) (lf 3440987)) (node (node (lf 110511187370117) (lf 8264961087021922041886) (lf 110511187370117) (lf 110511187370117)) (node (lf 12685058205) (lf 8781713129760258621496) (lf 12685058205) (lf 12685058205)) (lf 1990851) (lf 83567380529176)) (node (node (lf 1237015) (lf 117653516156992) (lf 1237015) (lf 1237015)) (lf 128107668906183) (lf 16577896691) (lf 107214463926324)) (node (node (lf 105014031999119) (lf 9076734907762302648328) (lf 105014031999119) (lf 105014031999119)) (lf 12544308438262509879364) (lf 3277079) (lf 85767141687312))) (node (node (node (lf 872488965) (lf 963853888912982040) (lf 872488965) (lf 872488965)) (node (lf 65424633258023) (lf 17181491270) (lf 65424633258023) (lf 65424633258023)) (lf 14832803997) (lf 3375473)) (node (node (lf 10537246853) (lf 1008905279020367918) (lf 10537246853) (lf 10537246853)) (node (lf 175926223011896) (lf 8560226107782356140102) (lf 175926223011896) (lf 175926223011896)) (lf 16443547845) (lf 810733699330375708)) (node (node (lf 118209782145171) (lf 10403037198) (lf 118209782145171) (lf 118209782145171)) (lf 8560262142083443753096) (lf 134705476960436) (lf 10939367488)) (node (node (lf 1315106069256880132) (lf 14496677902) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 9003002018649834406084) (lf 3260709) (lf 123151745138704))) (node (node (node (lf 1105927) (lf 7822239228152575868956) (lf 1105927) (lf 1105927)) (node (lf 3825655833) (lf 17181769832) (lf 3825655833) (lf 3825655833)) (lf 1585320401457348688) (lf 3539325)) (node (node (lf 44531361882121) (lf 123151745400878) (lf 44531361882121) (lf 44531361882121)) (node (lf 1026937276696404162) (lf 1153051260938453072) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 15503777959) (lf 1008892084880957468)) (node (node (lf 1261038683667218452) (lf 127557845606504) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 100948774286038799349235726) (lf 206715971502136) (lf 1008916280780783688)) (node (node (lf 15637733513) (lf 134150351650836) (lf 15637733513) (lf 15637733513)) (lf 119311441649815) (lf 3350935) (lf 116553870213136))) (node (node (node (lf 11208417415) (lf 1008892084881047580) (lf 11208417415) (lf 11208417415)) (node (lf 11584834534455200006170) (lf 9076734924254977064998) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1153045214430691536) (lf 116559171977232)) (node (node (lf 83418980840614172431630340) (lf 8265096207105371308084) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 57729259987013) (lf 893029) (lf 10939269166)) (node (node (lf 1286299) (lf 7674728314962298044424) (lf 1286299) (lf 1286299)) (lf 6510223377) (lf 3219847) (lf 963886874261880899)) (node (node (lf 1941645) (lf 130852890460196) (lf 1941645) (lf 1941645)) (lf 123709622493385) (lf 3293515) (lf 702645107840745496)))) (node (node (node (node (lf 1204357) (lf 819738699360550936) (lf 1204357) (lf 1204357)) (node (lf 134702322573461) (lf 14497120324) (lf 134702322573461) (lf 134702322573461)) (lf 6510321749) (lf 3318163)) (node (node (lf 1006739467) (lf 963857187447767070) (lf 1006739467) (lf 1006739467)) (node (lf 4362592303) (lf 8560181070686570725444) (lf 4362592303) (lf 4362592303)) (lf 7047258181) (lf 83568118751256)) (node (node (lf 30238650327047) (lf 963886874261880896) (lf 30238650327047) (lf 30238650327047)) (lf 114912455598217) (lf 16577880243) (lf 1008905283517022260)) (node (node (lf 999903581552459918) (lf 9003056017858387312648) (lf 999903581552459918) (lf 999903581552459918)) (lf 134704738771155) (lf 3440925) (lf 810734797835190288))) (node (node (node (lf 1409392645) (lf 711654507326717980) (lf 1409392645) (lf 1409392645)) (node (lf 135802102669463) (lf 130855843250256) (lf 135802102669463) (lf 135802102669463)) (lf 6510338127) (lf 3375481)) (node (node (lf 43432789811215) (lf 109955995140142) (lf 43432789811215) (lf 43432789811215)) (node (lf 680003) (lf 9076734941847163109446) (lf 680003) (lf 680003)) (lf 7047274535) (lf 85766403784732)) (node (node (lf 118209782145159) (lf 13154607172) (lf 118209782145159) (lf 118209782145159)) (lf 128656485138570) (lf 16577880279) (lf 116553870237760)) (node (node (lf 12148056197) (lf 135249460641806) (lf 12148056197) (lf 12148056197)) (lf 9003002017000365523092) (lf 3260711) (lf 98961281417232))) (node (node (node (lf 4764803079) (lf 85767007764508) (lf 4764803079) (lf 4764803079)) (node (lf 4362543129) (lf 134156391448686) (lf 4362543129) (lf 4362543129)) (lf 193520556802128) (lf 86865915133968)) (node (node (lf 1543675923) (lf 98961281515572) (lf 1543675923) (lf 1543675923)) (node (lf 1026937276495052932) (lf 1062977069904658536) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 860233) (lf 810734798842003486)) (node (node (lf 119307280507029) (lf 114358336749576) (lf 119307280507029) (lf 119307280507029)) (lf 1712209) (lf 208914457788476) (lf 116553870311491)) (node (node (lf 15637717129) (lf 114359276273686) (lf 15637717129) (lf 15637717129)) (lf 9076798002144061571270) (lf 3473729) (lf 954873077803057168))) (node (node (node (lf 1122313) (lf 86865713938462) (lf 1122313) (lf 1122313)) (node (lf 1564851) (lf 7674737348549831868472) (lf 1564851) (lf 1564851)) (lf 1892581) (lf 123151745310736)) (node (node (lf 86321931657349) (lf 1008906378532094006) (lf 86321931657349) (lf 86321931657349)) (lf 57729259986953) (lf 7449960495) (lf 10939383854)) (node (node (lf 1286173) (lf 9076680864566774104072) (lf 1286173) (lf 1286173)) (lf 15034097864) (lf 3514795) (lf 83565970915344)) (node (node (lf 11142112669538808283150) (lf 108862791794726) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 8265118743802991411352) (lf 3490125) (lf 8264843990133075312664)))) (node (node (node (node (lf 1204359) (lf 83567984508952) (lf 1204359) (lf 1204359)) (node (lf 9002857885867424759956) (lf 135253084520516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6241820749) (lf 3473761)) (node (node (lf 13624270987) (lf 954849988058906654) (lf 13624270987) (lf 13624270987)) (node (lf 12819292319) (lf 8560226106682844512324) (lf 12819292319) (lf 12819292319)) (lf 7852564517) (lf 963853888912908312)) (node (node (lf 87421443301523) (lf 963880277192048712) (lf 87421443301523) (lf 87421443301523)) (lf 128107668971721) (lf 958517) (lf 100060054945846)) (node (node (lf 352291) (lf 127552744914956) (lf 352291) (lf 352291)) (lf 134705007239381) (lf 3359007) (lf 1008893184392282128))) (node (node (node (lf 4630683653) (lf 7822131141761518780444) (lf 4630683653) (lf 4630683653)) (node (lf 9076653869361651925142) (lf 15571026024) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6375989279) (lf 3187075)) (node (node (lf 86871016292486) (lf 117653516058670) (lf 86871016292486) (lf 86871016292486)) (node (lf 1728707) (lf 9076843028238220197958) (lf 1728707) (lf 1728707)) (lf 16040927463) (lf 107212853313564)) (node (node (lf 7896026202252887867526) (lf 1769499) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 59928551661581) (lf 1112522164304265398) (lf 123151745310784)) (node (node (lf 10847144912192639614982) (lf 8707800029585975410702) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 65427317907479) (lf 3408175) (lf 100059853537296))) (node (node (node (lf 2617434119) (lf 1008892084880932892) (lf 2617434119) (lf 2617434119)) (node (lf 12416622745) (lf 17181868148) (lf 12416622745) (lf 12416622745)) (lf 123709890961617) (lf 98966985670672)) (node (node (lf 14161207443) (lf 900818886621462580) (lf 14161207443) (lf 14161207443)) (lf 118210990497927) (lf 7449976939) (lf 89620801486878)) (node (node (lf 119309428007049) (lf 135249057988616) (lf 119309428007049) (lf 119309428007049)) (lf 5436465225) (lf 16577847487) (lf 123156241842252)) (node (node (lf 15637880969) (lf 135249997512726) (lf 15637880969) (lf 15637880969)) (lf 9076798002144061472918) (lf 3195205) (lf 117653516156944))) (node (node (node (lf 9740205138888510980100) (lf 963857187447619614) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 855787295240175770) (lf 8707800052675719594040) (lf 855787295240175770) (lf 855787295240175770)) (lf 1876131) (lf 711652308504789016)) (node (node (lf 117110136316053) (lf 963870381587398710) (lf 117110136316053) (lf 117110136316053)) (lf 57729796874249) (lf 7449976913) (lf 117658683621422)) (node (node (lf 990878240020267148) (lf 9002902895471056437256) (lf 990878240020267148) (lf 990878240020267148)) (lf 16309199059) (lf 3293449) (lf 963853888912556048)) (node (node (lf 7717953587) (lf 135251071254566) (lf 7717953587) (lf 7717953587)) (lf 761939) (lf 3391829) (lf 711652309108768792)))) (node (node (node (node (lf 1597579) (lf 1008889885857677336) (lf 1597579) (lf 1597579)) (node (lf 1499191) (lf 127556637229126) (lf 1499191) (lf 1499191)) (lf 6241755165) (lf 3195235)) (node (node (lf 15944059559947) (lf 1008893184392675358) (lf 15944059559947) (lf 15944059559947)) (node (lf 1441187619047702584) (lf 1153035866970128452) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638241477) (lf 711654507528044572)) (node (node (lf 118207768879239) (lf 963886874261880908) (lf 118207768879239) (lf 118207768879239)) (lf 7969930299079227113608) (lf 134706416615604) (lf 954863182198366262)) (node (node (lf 1400995) (lf 1062968268711362572) (lf 1400995) (lf 1400995)) (lf 134704738771093) (lf 3490079) (lf 109955994992656))) (node (node (node (lf 10000375941) (lf 1008892084880785436) (lf 10000375941) (lf 10000375941)) (node (lf 31339772813337) (lf 16510550134) (lf 31339772813337) (lf 31339772813337)) (lf 1827031) (lf 3416479)) (node (node (lf 86871016292486) (lf 1008916274136809518) (lf 86871016292486) (lf 86871016292486)) (node (lf 97926681115941660810297348) (lf 1071975472529522768) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040911047) (lf 954852741669879836)) (node (node (lf 13745439023113) (lf 16510050422) (lf 13745439023113) (lf 13745439023113)) (lf 52232238784583) (lf 7852597305) (lf 109956397858883)) (node (node (lf 1368229) (lf 1153052356020912142) (lf 1368229) (lf 1368229)) (lf 12618104422856248672278) (lf 3359031) (lf 1008906378532012048))) (node (node (node (lf 13355786375) (lf 8265042150715703230492) (lf 13355786375) (lf 13355786375)) (node (lf 499755) (lf 7674737338654227218470) (lf 499755) (lf 499755)) (lf 9445746397716005191888) (lf 10939367440)) (node (node (lf 29139004497941) (lf 963869282075770932) (lf 29139004497941) (lf 29139004497941)) (lf 8486466154191170060422) (lf 15772246187) (lf 954849988058832926)) (node (node (lf 972878684850667656) (lf 7305739390291907379208) (lf 972878684850667656) (lf 972878684850667656)) (lf 6510223437) (lf 135255903944894) (lf 117653516173379)) (node (node (lf 1925291) (lf 7674737329858134196246) (lf 1925291) (lf 1925291)) (lf 119311441764505) (lf 3211591) (lf 123151745400848))) (node (node (node (lf 10268778631) (lf 7822230222052832739358) (lf 10268778631) (lf 10268778631)) (node (lf 4094074909) (lf 1153035866164822072) (lf 4094074909) (lf 4094074909)) (lf 1892515) (lf 810731500307120152)) (node (node (lf 6641530511650192507012) (lf 109956397858880) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 119310502125765) (lf 202317522370640) (lf 98966985769012)) (node (node (lf 1302559) (lf 8560226073697495678984) (lf 1302559) (lf 1302559)) (lf 1744981) (lf 3490065) (lf 819740897712504848)) (node (node (lf 8929043885775664726162) (lf 114361557975096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 12765570287955020955674) (lf 3424599) (lf 83567179055128))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 810731500105793560) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987297813) (lf 17181376568) (lf 64324987297813) (lf 64324987297813)) (lf 1728715) (lf 3473755)) (node (node (lf 13490004101) (lf 86866519392286) (lf 13490004101) (lf 13490004101)) (node (lf 1548445) (lf 9076897063737167347768) (lf 1548445) (lf 1548445)) (lf 1990819) (lf 900827138058944536)) (node (node (lf 30238650343447) (lf 116553870327872) (lf 30238650343447) (lf 30238650343447)) (lf 119310502125705) (lf 16443662547) (lf 954862087988478004)) (node (node (lf 122606218043535) (lf 1153035862943596552) (lf 122606218043535) (lf 122606218043535)) (lf 12544200348022960848916) (lf 3424537) (lf 963856087935844368))) (node (node (node (lf 1409359877) (lf 1008889885857775640) (lf 1409359877) (lf 1409359877)) (node (lf 65424633159703) (lf 14497218640) (lf 65424633159703) (lf 65424633159703)) (lf 123160135106716) (lf 3408241)) (node (node (lf 85771370446980) (lf 900819985864507438) (lf 85771370446980) (lf 85771370446980)) (node (lf 565315) (lf 8707800060372300988486) (lf 565315) (lf 565315)) (lf 16443547813) (lf 819744752848519196)) (node (node (lf 100615985488007) (lf 9932333076) (lf 100615985488007) (lf 100615985488007)) (lf 5302231115) (lf 2023543) (lf 5100822592)) (node (node (lf 10773348927598900822020) (lf 127552879132686) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 8117540287063797563540) (lf 3309861) (lf 819754091852234768))) (node (node (node (lf 1006706695) (lf 7896026204447548293148) (lf 1006706695) (lf 1006706695)) (node (lf 35737953542169) (lf 134156257230956) (lf 35737953542169) (lf 35737953542169)) (lf 193520556818524) (lf 3383707)) (node (node (lf 1225023080250851340) (lf 819754093328646196) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 954873085387358340) (lf 9076870055333542608976) (lf 954873085387358340) (lf 954873085387358340)) (lf 1908841) (lf 1008913529384468508)) (node (node (lf 1261038683667218440) (lf 7674521149379438624776) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 100949364581849158054887438) (lf 208914994790492) (lf 5235114019)) (node (node (lf 1515685) (lf 135249863294996) (lf 1515685) (lf 1515685)) (lf 135804250415255) (lf 3375425) (lf 117653516058640))) (node (node (node (lf 13355901063) (lf 8265096193911231774748) (lf 13355901063) (lf 13355901063)) (node (lf 1564861) (lf 1153035864956862502) (lf 1564861) (lf 1564861)) (lf 843877) (lf 116553870237712)) (node (node (lf 86321931657363) (lf 900819985864589366) (lf 86321931657363) (lf 86321931657363)) (lf 40136939708425) (lf 893005) (lf 4496818222)) (node (node (lf 1302683) (lf 972885280778911752) (lf 1302683) (lf 1302683)) (lf 1712328) (lf 3260675) (lf 1008922871206674499)) (node (node (lf 1062952877562298508) (lf 134151425392676) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 123709622493337) (lf 3375437) (lf 702645109048705048)))) (node (node (node (node (lf 1335429) (lf 819738700165857304) (lf 1335429) (lf 1335429)) (node (lf 134702591025301) (lf 127556503011396) (lf 134702591025301) (lf 134702591025301)) (lf 6510321741) (lf 3375457)) (node (node (lf 9597722763) (lf 1008893184392560670) (lf 9597722763) (lf 9597722763)) (node (lf 4362592287) (lf 9002902928456405270596) (lf 4362592287) (lf 4362592287)) (lf 7047258149) (lf 107212584894488)) (node (node (lf 47832447049751) (lf 1008922871206674496) (lf 47832447049751) (lf 47832447049751)) (lf 128107668906181) (lf 2007157) (lf 1008905279020490804)) (node (node (lf 8191210140077751713934) (lf 9076842994153359736840) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 134704470319301) (lf 3473693) (lf 86865713807376))) (node (node (node (lf 2483134469) (lf 7379409283991684235292) (lf 2483134469) (lf 2483134469)) (node (lf 135801968320663) (lf 134154378182736) (lf 135801968320663) (lf 135801968320663)) (lf 6510338079) (lf 3408249)) (node (node (lf 43433863553039) (lf 5100797998) (lf 43433863553039) (lf 43433863553039)) (node (lf 1614019) (lf 1153035867104346182) (lf 1614019) (lf 1614019)) (lf 7449927719) (lf 107212853215260)) (node (node (lf 6715326495144419672198) (lf 13288128539) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 59928820162629) (lf 16577880247) (lf 117653516058659)) (node (node (lf 1368103) (lf 17181032462) (lf 1368103) (lf 1368103)) (lf 9003002018649834291348) (lf 3309863) (lf 954862082686615568))) (node (node (node (lf 1543626759) (lf 85767141982236) (lf 1543626759) (lf 1543626759)) (node (lf 12416639157) (lf 135255903092846) (lf 12416639157) (lf 12416639157)) (lf 123710025179345) (lf 107212987154448)) (node (node (lf 10134659219) (lf 954862082686713908) (lf 10134659219) (lf 10134659219)) (node (lf 98531217785703672605851654) (lf 1099008065946943596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15638257865) (lf 819744752982736926)) (node (node (lf 119307280507017) (lf 14496628744) (lf 119307280507017) (lf 119307280507017)) (lf 53331750412365) (lf 17249001711) (lf 116561319460940)) (node (node (lf 1515657) (lf 14496743446) (lf 1515657) (lf 1515657)) (lf 8191327264458147414166) (lf 3506497) (lf 1008916274136809488))) (node (node (node (lf 13745036271623) (lf 900806791724908574) (lf 13745036271623) (lf 13745036271623)) (node (lf 1564843) (lf 8560181064089500958776) (lf 1564843) (lf 1564843)) (lf 1925349) (lf 123158389325840)) (node (node (lf 99516339658901) (lf 900819986133090358) (lf 99516339658901) (lf 99516339658901)) (lf 57729796874309) (lf 7449731119) (lf 13086867502)) (node (node (lf 10478164998020038606868) (lf 7674737322161552801800) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1728595) (lf 3547567) (lf 819738698689216528)) (node (node (lf 11142328850567594852366) (lf 114360350015526) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1008925627905638552) (lf 3359055) (lf 711652307095502872)))) (node (node (node (node (lf 1335431) (lf 83568118726680) (lf 1335431) (lf 1335431)) (node (lf 9002839869819446395028) (lf 17181474884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 761941) (lf 3490145)) (node (node (lf 13624500363) (lf 963857187447865374) (lf 13624500363) (lf 13624500363)) (node (lf 1564855) (lf 8707800059272789360708) (lf 1564855) (lf 1564855)) (lf 6778560549) (lf 1008889885857701912)) (node (node (lf 87421443301511) (lf 116553870327884) (lf 87421443301511) (lf 87421443301511)) (lf 119311039013001) (lf 7852433461) (lf 100066497495094)) (node (node (lf 417827) (lf 135249326424076) (lf 417827) (lf 417827)) (lf 121510599237781) (lf 3408159) (lf 98959536537616))) (node (node (node (lf 4630814725) (lf 8264852999531353325596) (lf 4630814725) (lf 4630814725)) (node (lf 9076653868811560468630) (lf 15839461484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101321431) (lf 3219847)) (node (node (lf 9597698182) (lf 123151745286190) (lf 9597698182) (lf 9597698182)) (node (lf 1613893) (lf 1153049061244076102) (lf 1613893) (lf 1613893)) (lf 16577798375) (lf 89620667285532)) (node (node (lf 7896026205551489900678) (lf 1769627) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 100344827939109294114947140) (lf 7986913385) (lf 123158389325888)) (node (node (lf 88859811120685952352403462) (lf 8781587005880947834894) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 65426780905495) (lf 3457327) (lf 100060658843664))) (node (node (node (lf 4765048839) (lf 900805692481929244) (lf 4765048839) (lf 4765048839)) (node (lf 101717040857240) (lf 17181884534) (lf 101717040857240) (lf 101717040857240)) (lf 141302345474265) (lf 10939269136)) (node (node (lf 1220629) (lf 7822320306140008218676) (lf 1220629) (lf 1220629)) (lf 1035945575462789314) (lf 16040960235) (lf 86866519416862)) (node (node (lf 828746454143238280) (lf 17180983304) (lf 828746454143238280) (lf 828746454143238280)) (lf 6510223439) (lf 140753999085790) (lf 123151745384515)) (node (node (lf 1044936279761125512) (lf 17181098006) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 9076798001593970114710) (lf 3260741) (lf 123151745384464))) (node (node (node (lf 9740205143286557491204) (lf 1008893184392413214) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4362575925) (lf 8781587028970692018232) (lf 4362575925) (lf 4362575925)) (lf 1925351) (lf 878288798956634136)) (node (node (lf 99516339626117) (lf 1008906378532208694) (lf 99516339626117) (lf 99516339626117)) (lf 12101532530700077023300) (lf 7449944145) (lf 123156241842222)) (node (node (lf 990895282651873428) (lf 9076689871766028861448) (lf 990895282651873428) (lf 990895282651873428)) (lf 14295916691) (lf 3375377) (lf 1008889885857349648)) (node (node (lf 12282405043) (lf 17181229094) (lf 12282405043) (lf 12282405043)) (lf 778323) (lf 3424597) (lf 711652309242986520)))) (node (node (node (node (lf 1335443) (lf 900803493592891416) (lf 1335443) (lf 1335443)) (node (lf 31339772796967) (lf 129755660517446) (lf 31339772796967) (lf 31339772796967)) (lf 761885) (lf 3309923)) (node (node (lf 15944059559941) (lf 8265096195010743402526) (lf 15944059559941) (lf 15944059559941)) (node (lf 1441187619047702584) (lf 1044953873959944260) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638241445) (lf 878288799225069596)) (node (node (lf 118209782161559) (lf 1008922871206674510) (lf 118209782161559) (lf 118209782161559)) (lf 8560226109437932765320) (lf 134706416484532) (lf 1008906383028650038)) (node (node (lf 1466531) (lf 82472901722126) (lf 1466531) (lf 1466531)) (lf 134705007206597) (lf 3522847) (lf 5234868240))) (node (node (node (lf 13221601413) (lf 810733699934355484) (lf 13221601413) (lf 13221601413)) (node (lf 3825655861) (lf 2097368) (lf 3825655861) (lf 3825655861)) (lf 14967038111) (lf 3441021)) (node (node (lf 9346855575561) (lf 5235114030) (lf 9346855575561) (lf 9346855575561)) (node (lf 97926681115943859833552900) (lf 9003056057440805912656) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040911015) (lf 954848888547205148)) (node (node (lf 31337759301653) (lf 2097307) (lf 31337759301653) (lf 31337759301653)) (lf 61028331806791) (lf 206716105818216) (lf 109964249645128)) (node (node (lf 1515687) (lf 107762072190996) (lf 1515687) (lf 1515687)) (lf 12618104419007622332438) (lf 3424567) (lf 109955995140112))) (node (node (node (lf 10134610055) (lf 85767142080540) (lf 10134610055) (lf 10134610055)) (node (lf 516147) (lf 972891879862042662) (lf 516147) (lf 516147)) (lf 1013431976714764496) (lf 5100822544)) (node (node (lf 46731190542357) (lf 1008905279020564532) (lf 46731190542357) (lf 46731190542357)) (lf 1035945575395639430) (lf 1071986469458493610) (lf 1008893184392585246)) (node (node (lf 972878684850651272) (lf 7674674271766769500168) (lf 972878684850651272) (lf 972878684850651272)) (lf 53331750395921) (lf 2105568) (lf 117660831105102)) (node (node (lf 15771984011) (lf 140751985098774) (lf 15771984011) (lf 15771984011)) (lf 123709622509769) (lf 3342663) (lf 963886874261880848))) (node (node (node (lf 110511187370119) (lf 8264952079822667284510) (lf 110511187370119) (lf 110511187370119)) (node (lf 499765) (lf 140751985377336) (lf 499765) (lf 499765)) (lf 1990891) (lf 819744752580083736)) (node (node (lf 7822122132367603810436) (lf 1008916274136809536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 128106595147973) (lf 202317522337872) (lf 98960543318068)) (node (node (lf 10551816850382935736334) (lf 8707800026287440527368) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 64327135158341) (lf 3178773) (lf 85766202163216)) (node (node (lf 1482805) (lf 14497022008) (lf 1482805) (lf 1482805)) (lf 1827037) (lf 3473751) (lf 900803493190025240))))) (node (node (node (node (node (lf 1106053) (lf 810731500911099928) (lf 1106053) (lf 1106053)) (node (lf 93091568025198314593337364) (lf 108864805060676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 999920077649821850) (lf 3490139)) (node (node (lf 13490135177) (lf 86866653610014) (lf 13490135177) (lf 13490135177)) (node (lf 1564735) (lf 7674737355146901635140) (lf 1564735) (lf 1564735)) (lf 8929278100447367282850) (lf 83567984533528)) (node (node (lf 47830836387863) (lf 117653516173376) (lf 47830836387863) (lf 47830836387863)) (lf 119311039013061) (lf 16443662515) (lf 963869287243235380)) (node (node (lf 999886538786652302) (lf 1044953869933412360) (lf 999886538786652302) (lf 999886538786652302)) (lf 12544308438262509879316) (lf 3375389) (lf 1008892084880637968))) (node (node (node (lf 2483101701) (lf 8265096191712208519192) (lf 2483101701) (lf 2483101701)) (node (lf 93694038668630720082395158) (lf 127557308317776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1826911) (lf 3457393)) (node (node (lf 1171471) (lf 963870381587218478) (lf 1171471) (lf 1171471)) (node (lf 581699) (lf 8781587036667273412678) (lf 581699) (lf 581699)) (lf 15369543845) (lf 819740898585133084)) (node (node (lf 118208171532423) (lf 10403102742) (lf 118208171532423) (lf 118208171532423)) (lf 99740291179273090748661770) (lf 7986798679) (lf 10939383872)) (node (node (lf 10773348927598900822020) (lf 129751902421006) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 9003002018649834406036) (lf 3162407) (lf 98960341893136))) (node (node (node (lf 1543577607) (lf 8264961085922410414108) (lf 1543577607) (lf 1543577607)) (node (lf 4362543157) (lf 135255768875116) (lf 4362543157) (lf 4362543157)) (lf 1585320401457348688) (lf 89620666875920)) (node (node (lf 1225023080250851336) (lf 8264961099116549947444) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1026930679425286276) (lf 1153052360450097232) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 860263) (lf 89620801241118)) (node (node (lf 84122774184073) (lf 107761266884616) (lf 84122774184073) (lf 84122774184073)) (lf 100949364644900102929465358) (lf 208914994790460) (lf 5235114051)) (node (node (lf 1351817) (lf 91269531746326) (lf 1351817) (lf 1351817)) (lf 135804116164759) (lf 3408193) (lf 123151745286160))) (node (node (node (lf 13356032135) (lf 8265105201110486532124) (lf 13356032135) (lf 13356032135)) (node (lf 1548467) (lf 7305793459875714990136) (lf 1548467) (lf 1548467)) (lf 843843) (lf 116561319460880)) (node (node (lf 99516071190675) (lf 100060658925622) (lf 99516071190675) (lf 99516071190675)) (lf 57729796874311) (lf 15906717924) (lf 10939367470)) (node (node (lf 1269907) (lf 8560172030501967134728) (lf 1269907) (lf 1269907)) (lf 1835217) (lf 3449251) (lf 1008922877850550356)) (node (node (lf 25841409253391) (lf 135250937036836) (lf 25841409253391) (lf 25841409253391)) (lf 119311307448473) (lf 3391821) (lf 7379400274593406222360)))) (node (node (node (node (lf 1597573) (lf 819738700300075032) (lf 1597573) (lf 1597573)) (node (lf 6936804533563976614036) (lf 129755526299716) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 794717) (lf 3408225)) (node (node (lf 13624254603) (lf 900806791993557022) (lf 13624254603) (lf 13624254603)) (node (lf 4228309023) (lf 9076689904751377694788) (lf 4228309023) (lf 4228309023)) (lf 7315693605) (lf 954852741401444376)) (node (node (lf 84022336846697872777953286) (lf 1008923970718318656) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 119310502109321) (lf 958579) (lf 1008913530995081268)) (node (node (lf 303139) (lf 1153049057083326472) (lf 303139) (lf 303139)) (lf 117112149942421) (lf 3490077) (lf 86866519113744))) (node (node (node (lf 4630618117) (lf 711654508132024348) (lf 4630618117) (lf 4630618117)) (node (lf 7010591510958326464662) (lf 135253889826896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6376054863) (lf 3424633)) (node (node (lf 25840603750411) (lf 5235015726) (lf 25840603750411) (lf 25840603750411)) (node (lf 1630403) (lf 1044953874094161990) (lf 1630403) (lf 1630403)) (lf 7986798631) (lf 89620667269148)) (node (node (lf 7895918115861830975622) (lf 13288824902) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 44535388872717) (lf 16577781975) (lf 117653516083264)) (node (node (lf 10846928735012479320070) (lf 7674674275065304383502) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1761367) (lf 3326247) (lf 963869282075574288))) (node (node (node (lf 2617368583) (lf 954848888547180572) (lf 2617368583) (lf 2617368583)) (node (lf 101717107974297) (lf 17181818990) (lf 101717107974297) (lf 101717107974297)) (lf 141302345490649) (lf 10939121680)) (node (node (lf 12013707411) (lf 963869282075672628) (lf 12013707411) (lf 12013707411)) (lf 98531217821732469624815622) (lf 15638241481) (lf 89620801388574)) (node (node (lf 119309428007063) (lf 127552476479496) (lf 119309428007063) (lf 119309428007063)) (lf 5436465229) (lf 17249001695) (lf 117653516156963)) (node (node (lf 1908921) (lf 127553416003606) (lf 1908921) (lf 1908921)) (lf 9076798002144061571222) (lf 3522881) (lf 5235114000))) (node (node (node (lf 40133852274697) (lf 86866519244830) (lf 40133852274697) (lf 40133852274697)) (node (lf 1466539) (lf 972891881070002232) (lf 1466539) (lf 1466539)) (lf 1990885) (lf 734172511369134104)) (node (node (lf 117108525703317) (lf 100060793241654) (lf 117108525703317) (lf 117108525703317)) (lf 44535120437257) (lf 16040935654) (lf 116559171977262)) (node (node (lf 10478164998020038606860) (lf 972886380290555912) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 5839167571) (lf 3178761) (lf 83567178874896)) (node (node (lf 11142328850567594819598) (lf 14496874534) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1008925627905540248) (lf 3457359) (lf 711652308303462424)))) (node (node (node (node (lf 1597575) (lf 954846689523925016) (lf 1597575) (lf 1597575)) (node (lf 9002857884217955877012) (lf 114362497499206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6241820701) (lf 3514795)) (node (node (lf 7453250302387237781643) (lf 1008893184392658974) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564831) (lf 9002947964452679057476) (lf 1564831) (lf 1564831)) (lf 15906709733) (lf 1008913529116033048)) (node (node (lf 100615985504407) (lf 117653516173388) (lf 100615985504407) (lf 100615985504407)) (lf 128107132035209) (lf 7852433461) (lf 100060658950198)) (node (node (lf 1351843) (lf 972885281047347212) (lf 1351843) (lf 1351843)) (lf 134704738771141) (lf 3440927) (lf 100059182383120))) (node (node (node (lf 10000343173) (lf 85766202310684) (lf 10000343173) (lf 10000343173)) (node (lf 1515577) (lf 15973679214) (lf 1515577) (lf 1515577)) (lf 1843423) (lf 3375485)) (node (node (lf 10604372106) (lf 109956263641134) (lf 10604372106) (lf 10604372106)) (node (lf 46734412161093) (lf 1044953874765250640) (lf 46734412161093) (lf 46734412161093)) (lf 15638257863) (lf 85767142006812)) (node (node (lf 7896026205551422750854) (lf 15570526312) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 100344237589254090412032012) (lf 7986913337) (lf 109956263641155)) (node (node (lf 12282290311) (lf 1153035863346249742) (lf 12282290311) (lf 12282290311)) (lf 12618104422856248672326) (lf 3506479) (lf 954863182198259728))) (node (node (node (lf 9597689991) (lf 900805692616146972) (lf 9597689991) (lf 9597689991)) (node (lf 516157) (lf 7674674288259443916838) (lf 516157) (lf 516157)) (lf 141302345474257) (lf 4496818192)) (node (node (lf 15944596496403) (lf 98961281613876) (lf 15944596496403) (lf 15944596496403)) (lf 963880284776317062) (lf 15906726091) (lf 89620801503262)) (node (node (lf 972861642219094152) (lf 7674593206973476683784) (lf 972861642219094152) (lf 972861642219094152)) (lf 5436465169) (lf 140753998954686) (lf 123158389325900)) (node (node (lf 1400875) (lf 7674674279463350894614) (lf 1400875) (lf 1400875)) (lf 123709622509781) (lf 3293509) (lf 116553870327824))) (node (node (node (lf 9740205143287027277830) (lf 810734798640676894) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4362575901) (lf 9002947957855609290808) (lf 4362575901) (lf 4362575901)) (lf 1990887) (lf 89620398587928)) (node (node (lf 117108525670533) (lf 8265096208204882935862) (lf 117108525670533) (lf 117108525670533)) (lf 12101532530700077023240) (lf 7315726417) (lf 819754099167117364)) (node (node (lf 990895282651873420) (lf 1153030365385375752) (lf 990895282651873420) (lf 990895282651873420)) (lf 14430134419) (lf 3408145) (lf 711654505045000208)) (node (node (lf 12148170899) (lf 107764488110136) (lf 12148170899) (lf 12148170899)) (lf 778315) (lf 3359063) (lf 7822131139562495524888)))) (node (node (node (node (lf 1597587) (lf 83568118824984) (lf 1597587) (lf 1597587)) (node (lf 31339772698647) (lf 134153707094086) (lf 31339772698647) (lf 31339772698647)) (lf 15101305045) (lf 3342691)) (node (node (lf 42333143965709) (lf 98960341893166) (lf 42333143965709) (lf 42333143965709)) (node (lf 175926223028284) (lf 1062968272469459012) (lf 175926223028284) (lf 175926223028284)) (lf 16443613413) (lf 89620667023388)) (node (node (lf 100615985488019) (lf 118757658787848) (lf 100615985488019) (lf 100615985488019)) (lf 8560262138234951729288) (lf 1103514964915290292) (lf 1008913531129298998)) (node (node (lf 1315079680977813508) (lf 7674521152677973508110) (lf 1315079680977813508) (lf 1315079680977813508)) (lf 121510330671253) (lf 3178789) (lf 116553870065680))) (node (node (node (lf 13221666949) (lf 8264952078723155656732) (lf 13221666949) (lf 13221666949)) (node (lf 35737953558553) (lf 129757942218856) (lf 35737953558553) (lf 35737953558553)) (lf 1826975) (lf 3473789)) (node (node (lf 44531361898509) (lf 116553870311470) (lf 44531361898509) (lf 44531361898509)) (node (lf 125908377215173) (lf 9076843033735778336848) (lf 125908377215173) (lf 125908377215173)) (lf 16577781959) (lf 963859940924637212)) (node (node (lf 31337759301641) (lf 1098987168514752539) (lf 31337759301641) (lf 31337759301641)) (lf 44535523106831) (lf 206716105818168) (lf 954873085252239432)) (node (node (lf 1368201) (lf 14496727060) (lf 1368201) (lf 1368201)) (lf 12618104422856248573974) (lf 3522871) (lf 5100797968))) (node (node (node (lf 11208351879) (lf 954848888547278876) (lf 11208351879) (lf 11208351879)) (node (lf 516123) (lf 8707800042780114944038) (lf 516123) (lf 516123)) (lf 1153045214564942040) (lf 5235040272)) (node (node (lf 46732801155093) (lf 1008905279020580916) (lf 46732801155093) (lf 46732801155093)) (lf 1646665) (lf 1941613) (lf 98966985670702)) (node (node (lf 237595) (lf 8560117987306438590472) (lf 237595) (lf 237595)) (lf 5436448785) (lf 3162371) (lf 123151745400899)) (node (node (lf 11476967565) (lf 101166076067876) (lf 11476967565) (lf 11476967565)) (lf 123709622509721) (lf 3375433) (lf 1008922871206674448))) (node (node (node (lf 13490004103) (lf 819741997895434270) (lf 13490004103) (lf 13490004103)) (node (lf 499741) (lf 8707908139066776682552) (lf 499741) (lf 499741)) (lf 1925315) (lf 819738699561877528)) (node (node (lf 7822230218758660702340) (lf 5235114048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 110514274869385) (lf 202317388120144) (lf 98966985867316)) (node (node (lf 10551960982613777399830) (lf 8781587002582412951560) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 46734814781461) (lf 3277077) (lf 900805692213133328)) (node (node (lf 31339638464533) (lf 127555697705016) (lf 31339638464533) (lf 31339638464533)) (lf 1810643) (lf 3359067) (lf 83567984361496))))) (node (node (node (node (node (lf 1138821) (lf 8264952076524132401176) (lf 1138821) (lf 1138821)) (node (lf 99517816152213) (lf 114362363281476) (lf 99517816152213) (lf 99517816152213)) (lf 1810525) (lf 3539291)) (node (node (lf 900803497552822404) (lf 954849988058808350) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4362592311) (lf 972886384317087812) (lf 4362592311) (lf 4362592311)) (lf 1876069) (lf 107212584878104)) (node (node (lf 47832447000599) (lf 123151745400896) (lf 47832447000599) (lf 47832447000599)) (lf 128107132035269) (lf 16577880275) (lf 963869282075697204)) (node (node (lf 999903581552459926) (lf 140751984984072) (lf 999903581552459926) (lf 999903581552459926)) (lf 12544308438262509764628) (lf 3391773) (lf 86864505847824))) (node (node (node (lf 4630585349) (lf 711654506118758428) (lf 4630585349) (lf 4630585349)) (node (lf 93696104730989123407855638) (lf 129756331606096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510338135) (lf 3482023)) (node (node (lf 25840603766799) (lf 1008906378532012078) (lf 25840603766799) (lf 25840603766799)) (node (lf 614467) (lf 9002947965552190685254) (lf 614467) (lf 614467)) (lf 7047274567) (lf 89620667170844)) (node (node (lf 118209782210711) (lf 13153894427) (lf 118209782210711) (lf 118209782210711)) (lf 15772246155) (lf 7986667575) (lf 5235040320)) (node (node (lf 1482917) (lf 130851414065166) (lf 1482917) (lf 1482917)) (lf 9002984002601856041108) (lf 3211559) (lf 98961147199504))) (node (node (node (lf 2617319431) (lf 900805692213428252) (lf 2617319431) (lf 2617319431)) (node (lf 3825639449) (lf 17181802604) (lf 3825639449) (lf 3825639449)) (lf 193520556818512) (lf 89620801110032)) (node (node (lf 1225023080250834952) (lf 98961147297844) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8412670170696942895236) (lf 1153055658985029712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 860261) (lf 810737553727979550)) (node (node (lf 101715094462613) (lf 108860778528776) (lf 101715094462613) (lf 101715094462613)) (lf 100949364644899552838074382) (lf 208914994659388) (lf 13086867532)) (node (node (lf 1908901) (lf 108861718052886) (lf 1908901) (lf 1908901)) (lf 135804116066455) (lf 3440961) (lf 109956397858832))) (node (node (node (lf 7305658333200028598407) (lf 810734797835321374) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1548459) (lf 7674728341350577111096) (lf 1548459) (lf 1548459)) (lf 106994141370981130044981282) (lf 117653516083216)) (node (node (lf 117108525670547) (lf 100060793143350) (lf 117108525670547) (lf 117108525670547)) (lf 44535120453641) (lf 1957999) (lf 5100822574)) (node (node (lf 1269899) (lf 9002893888271801679880) (lf 1269899) (lf 1269899)) (lf 15034097864) (lf 3482023) (lf 1008923970718318659)) (node (node (lf 61026049777679) (lf 17181212708) (lf 61026049777679) (lf 61026049777679)) (lf 123709622395033) (lf 3457357) (lf 702645109854011416)))) (node (node (node (node (lf 1138823) (lf 8264961083723387158552) (lf 1138823) (lf 1138823)) (node (lf 9002857885867424759972) (lf 134153572876356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510321693) (lf 3440993)) (node (node (lf 11476787339) (lf 86866653708318) (lf 11476787339) (lf 11476787339)) (node (lf 4228243487) (lf 972891881875308612) (lf 4228243487) (lf 4228243487)) (lf 7852564549) (lf 954846689523949592)) (node (node (lf 84023517546404981246148614) (lf 954873077803089992) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 128106595131529) (lf 958549) (lf 100066497396790)) (node (node (lf 319523) (lf 107761535320076) (lf 319523) (lf 319523)) (lf 134704470319253) (lf 3522845) (lf 963857187447488528))) (node (node (node (lf 2483200005) (lf 711654508266242076) (lf 2483200005) (lf 2483200005)) (node (lf 9076653869361651925158) (lf 17181573200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6376054815) (lf 3449251)) (node (node (lf 43433863667727) (lf 116553870213166) (lf 43433863667727) (lf 43433863667727)) (node (lf 1663171) (lf 9003056051943247773766) (lf 1663171) (lf 1663171)) (lf 6912794663) (lf 85767007789084)) (node (node (lf 7896026205551489900690) (lf 13959913552) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 59928820162573) (lf 16577650871) (lf 123156241842240)) (node (node (lf 10847144907794593103878) (lf 1153022669206519822) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 65426781003847) (lf 3359023) (lf 1008905279020367888))) (node (node (node (lf 4764852231) (lf 963856087936139292) (lf 4764852231) (lf 4764852231)) (node (lf 12416639129) (lf 135256305746036) (lf 12416639129) (lf 12416639129)) (lf 141302345490641) (lf 13086605328)) (node (node (lf 14161191059) (lf 1008905279020466228) (lf 14161191059) (lf 14161191059)) (lf 127008023060679) (lf 128108541542600) (lf 86865915412510)) (node (node (lf 119307280490633) (lf 134149546344456) (lf 119307280490633) (lf 119307280490633)) (lf 44535523155985) (lf 17249001663) (lf 117653516156995)) (node (node (lf 1908873) (lf 130851950936086) (lf 1908873) (lf 1908873)) (lf 9076770979996205891734) (lf 3547567) (lf 116553870311440))) (node (node (node (lf 9739988966106397196292) (lf 954849988058660894) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400987) (lf 8560226100085774745656) (lf 1400987) (lf 1400987)) (lf 1876163) (lf 734173610880778264)) (node (node (lf 99516071190661) (lf 954863182198439990) (lf 99516071190661) (lf 99516071190661)) (lf 57729259970569) (lf 7449976937) (lf 116553870237742)) (node (node (lf 846763051944411276) (lf 8560181037701221892104) (lf 846763051944411276) (lf 846763051944411276)) (lf 14430150867) (lf 3211529) (lf 83567984181264)) (node (node (lf 3691421747) (lf 130853024677926) (lf 3691421747) (lf 3691421747)) (lf 778333) (lf 3375445) (lf 7379409281792660979736)))) (node (node (node (node (lf 1335435) (lf 963853888912883736) (lf 1335435) (lf 1335435)) (node (lf 9002857885867424645268) (lf 14497136710) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 761933) (lf 3539297)) (node (node (lf 1155085) (lf 954849988058923038) (lf 1155085) (lf 1155085)) (node (lf 1441187619047702584) (lf 9076734940747651481668) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443580645) (lf 734173611149213724)) (node (node (lf 118208171548823) (lf 123151745400908) (lf 118208171548823) (lf 118208171548823)) (lf 8560262142083443769540) (lf 134706416615636) (lf 100060793167926)) (node (node (lf 1368227) (lf 972891878117212172) (lf 1368227) (lf 1368227)) (lf 119311307415701) (lf 3473695) (lf 4295344144))) (node (node (node (lf 13221568645) (lf 963856087935991836) (lf 13221568645) (lf 13221568645)) (node (lf 35737953558581) (lf 16376332404) (lf 35737953558581) (lf 35737953558581)) (lf 15101321375) (lf 3391869)) (node (node (lf 10604372102) (lf 109956397858862) (lf 10604372102) (lf 10604372102)) (node (lf 97926681079912863791333380) (lf 1062968273274765392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577847527) (lf 107212853329948)) (node (node (lf 1253401) (lf 15838961772) (lf 1253401) (lf 1253401)) (lf 100344827939109294114947084) (lf 7986815033) (lf 109964249628744)) (node (node (lf 1035927981061849222) (lf 140751985033230) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 12617996332616565440534) (lf 3424565) (lf 963870381587218448))) (node (node (node (lf 10134560903) (lf 7896107269240841109532) (lf 10134560903) (lf 10134560903)) (node (lf 499763) (lf 7674728331454972461094) (lf 499763) (lf 499763)) (lf 141302345441489) (lf 13086752784)) (node (node (lf 15944596496389) (lf 954862082686812212) (lf 15944596496389) (lf 15944596496389)) (lf 1035937878814244998) (lf 16040943819) (lf 954852741804097566)) (node (node (lf 7969822186296669536392) (lf 7231952413996934955016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 5436448841) (lf 140753462083774) (lf 116553870327875)) (node (node (lf 1400971) (lf 7674728322658879438870) (lf 1400971) (lf 1400971)) (lf 119311441764553) (lf 3162439) (lf 117653516173328))) (node (node (node (lf 9740205143287027277828) (lf 810734799445983262) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 532541) (lf 9076734934150581715000) (lf 532541) (lf 532541)) (lf 1892547) (lf 810737553325326360)) (node (node (lf 117110136348821) (lf 109956263641152) (lf 117110136348821) (lf 117110136348821)) (lf 114912455614661) (lf 1657385143260479568) (lf 819754092724666420)) (node (node (lf 8117414155484147122316) (lf 972891877848776712) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8929188018558074372242) (lf 3457297) (lf 85764994203664)) (node (node (lf 16308936883) (lf 108863999754296) (lf 16308936883) (lf 16308936883)) (lf 680011) (lf 3408215) (lf 819738698689396760)))) (node (node (node (node (lf 7158066364012550996100) (lf 954846689524023320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 65424767508519) (lf 135253218738246) (lf 65424767508519) (lf 65424767508519)) (lf 15101304989) (lf 3285391)) (node (node (lf 10537246859) (lf 98961147199534) (lf 10537246859) (lf 10537246859)) (node (lf 175926223028280) (lf 972891882009526342) (lf 175926223028280) (lf 175926223028280)) (lf 15906676933) (lf 810737553593761820)) (node (node (lf 118208171532435) (lf 10403020812) (lf 118208171532435) (lf 118208171532435)) (lf 8560262142083443769480) (lf 1103514964915290292) (lf 109955995164736)) (node (node (lf 1315106070263537698) (lf 114358739402766) (lf 1315106070263537698) (lf 1315106070263537698)) (lf 134704470204565) (lf 3195173) (lf 117653515911184))) (node (node (node (lf 13221798021) (lf 819740898383806492) (lf 13221798021) (lf 13221798021)) (node (lf 4362543159) (lf 135255500439656) (lf 4362543159) (lf 4362543159)) (lf 1843297) (lf 3506557)) (node (node (lf 44531361898505) (lf 117653516156974) (lf 44531361898505) (lf 44531361898505)) (node (lf 117111478853765) (lf 9003074071839315427408) (lf 117111478853765) (lf 117111478853765)) (lf 16577781927) (lf 1008895937198424092)) (node (node (lf 31337759285257) (lf 118761215713360) (lf 31337759285257) (lf 31337759285257)) (lf 100949364644900102929465414) (lf 206716105719864) (lf 963880284506996808)) (node (node (lf 1908903) (lf 127553281785876) (lf 1908903) (lf 1908903)) (lf 135804250415303) (lf 3359035) (lf 5235015696))) (node (node (node (lf 13355835527) (lf 963856087936237596) (lf 13355835527) (lf 13355835527)) (node (lf 417835) (lf 9002947947960004640806) (lf 417835) (lf 417835)) (lf 1153045214564909264) (lf 13086867472)) (node (node (lf 46732801187861) (lf 7896161325630509187124) (lf 46732801187861) (lf 46732801187861)) (lf 44535120453701) (lf 893035) (lf 100066497314862)) (node (node (lf 253979) (lf 7305793433487435923464) (lf 253979) (lf 253979)) (lf 5436416017) (lf 3195139) (lf 123158389325902)) (node (node (lf 1351821) (lf 114360215797796) (lf 1351821) (lf 1351821)) (lf 119311441666201) (lf 3457353) (lf 1008923970718318608))) (node (node (node (lf 10268778629) (lf 819741998700740638) (lf 10268778629) (lf 10268778629)) (node (lf 1548469) (lf 8781695115361749106744) (lf 1548469) (lf 1548469)) (lf 1925283) (lf 89620398735384)) (node (node (lf 7822230220957683957892) (lf 116553870311488) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 119311039013063) (lf 7986913395) (lf 98961147322420)) (node (node (lf 10551960982613777399822) (lf 9002947931467330224136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 64327135043605) (lf 3162391) (lf 85767007469584)) (node (node (lf 64325255864357) (lf 130854232637496) (lf 64325255864357) (lf 64325255864357)) (lf 1827027) (lf 3391835) (lf 963853888912736280))))))
set_option maxRecDepth 524288 in
private def p17261 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5840b84b9f883e2dba5c0c3d517012e3e0298b8e842f0ab410b41a1891a06825b3c05316cd2d260b18b48924b0abc4924add88622b722b0c2ab0ac10e6e155839a93db01744f64ad582c22b52194c2af065105be0b0816e82ef05840bb42c385560b0a164c2ab05910b6615682d883f3066c0fc437785620dda0c2c1630309062e0b1818a95db09f457642c585560b12160c2ab05810f1e25e83c6967b0a4c59e4b2b80ca2caa5cec36f079117c6088801e8b8312e459a40fd83f603f22d6c5c10b590efe25e83be873b18e42f8438d873a0e325cdc18f03ce06ba15cc2a3057106c60c781b09723063c2548b9096c302ec03841b780c2065c11581b689ab1354202430180c60c021e3c2ad00c60f1c16c426580a2099216bc2ad00b20b5a2dfc499072e2d82130c6430b7e09825abc49916ad18ce25a8632973309fc10a4b9788f613b25cac21d171d0eae0a78035010d0e9e1d383fd07550b1e15582c682e310840b84b9388d613b22bfc6310afd2e4610e81b08b530aac01d82c480eb063c03a4301896a0ab418085a88c6712645c846198c6618642334b6b811602ca03bc18f008e01d62568b6a800301d4000807697230bec2674b8b89a613b25b0c2ab171517465b085d0971700f45c54b8f831e12bc0d84b8d852a10f42aa4b8b86160b1a5c4c295087a061a1e8c005002a12841ca82c6879f0f3c1ff83d08b2301942c843d987b22e1e1b783cc970b14042508484970712841ca8b5a95cb0aac5724b4b80e615c630485708c3f06345a54581831e16022d4c3c105b11606254805103610b4e15682d284cb063c064813b043a06c408785a90c3e160210bc05f05ad084e10b826504252e0620e8b7f8866116a1dfc3bf05a52df61838499099d04ce4fd813f137904be0998011025d2dee06580f88a4310741f0845a8a371484236851a871b0e342024b798a0214625bbc41f16eb10d422d4b73819604b2584c35516112dc65378a7309de29c2584c0ab09d626ca48bc35506c20d7448b41a1831a00ac0d044bf82c62c2420241b7897e06da560c0b303ae022c0f1446189c62b0222fc46107f6117a2ddc62f0b7505d60b0817496df10dc22d4b6d8332075c00f45d78092175a5b5c21f03612da6009848496cf12bc165c2a505952d96152805305992d8e288850f0f55167e2cf8b618c6615ba2ebc2a5059601c42eb86310ad92d7e1c08b5d8c7617ce31785f296b70aac1868037058d2d6624e84e496af0c2c26741a5831a17540d24b5585120a6a316c63b0a7a15962b2862c856f0a8c15b4b538c62175a5a8c18d03412d3e02b8086969b0a8c24482eb056d140e2818404969707f4245802f03452d2608b843b03152d1e21e82950aad2bae1488aea967b10e4297855495cf057c146810302f92b760af828f015e05fa4fcc28915cd1116222829d13d7184c30a85ca830f058c0c349e9882e138c56e49c58772266e2fc85948ac300f4161455f800615842af492589ae0ca216dc06305b5160e317858285b70ab41e384bd05b50e6e24c82c0816f01140238049008202dc4e389e9037e28641cd84bf143e14dc0dd89f6873706fc50c8197037606dc4fb822b0a6e287a16ac48b034102de02280470086010415682d5124a266c4e284c1016e0b6c595843b0522061a16ac0c1008e010416a89eb037e2cac0dd8a25045627e429b8a2c85ab011c021804105aa130459e839b13412cf61568b3c87372cac26082ad016e049c16d439987320faa1c5c38b073610124f6c08f01610b5602089ed055a0b525a2c2f716692d0e1b78404968318cc2cf42d587820bfc16a4b3f896a2cd259ec3c105fe0b6204ac16701292cee15682d4966b0ab416b4591855a2cd207ac0f50b212ce62b38596966f06dc25d84bf0ab12cd626082d69667065c0db4b31819604aa56ac41f15a92cbe141817281eb190c30540e781ea039c00f4173884205ca596c2ad05b52c9e59384449657065c26081b68bd7190c2f545d381c2174c2bec61f0af92ca628085168beb18cc2e845ed8c8617d22b3c5670bd92c9e31b860c8bf315942fc45d58baa18242d14b258a2209ec2a34b238966133a590ca310a7227ea58fc58d0c7d18962b38624963b18dc589c27916252c6e0cc819b04e12c6629a89fa962f14cc5184b15850e2be2589c41b0a22151a588c28715dd2c3e2b3857701852c362e285878c72161a585c5490af32bd414c45698ad215e2584c0d1030d2c1e15782b108092c161b683848c47188c27e4b038a8e034c28583a496032bd42a44aff81522b6a57ec28b15f7144457cc29b15ea151a57bc15d083605aa2a2c2450a220a642a28af58c6e1712579c28101d60a82451c289050e228a578c1eb04be089a577c1ef044d2bb620d854695d7058c08a818695d3125c2674ae784ee0a72572c4a1058d169631885a495c702a421885cd84ee2b6a05ac0b5001e02da2b5c56b0b9916ce31385b28c4307ac31085af8c8616ba570c0cb003d06260b1818895bf0dbc1d24add89f21524311c6230c6f18e431b4adb82be0a2c14e817f15b3170c56bc6430b21166630a859895ab0a0c0ba458d8ad21632569c353085211120b9c16101da05ca568c47b08e6058c0c38117022a14c2150c16102e50a7e1508255053d2b3e0ae840f04ea05aa224c08502b5111e22483ef088d2b3611e8287053d) (q (ReplayFast.packedGroup 6 0x9dc45089f90b8a18dc5ea854911c2106c597883c91bb108462a44618ab623741aa846091b70924501446191b60d94230434f869e303a57fc8cf04ee156c14f85c50b9218dc312854907de23741aa84f909ce2d1c57f887a98c72bb4069850b074d3186217817e98bf02940c44c5d814e316e081817a98b3139c5a34bbb85022eea61fc10b085e05f2311c4e306ba188c608c4e318212d2e13681e2840f081c0f1412585020a82056c051015900ae0b08124800300ac000449189222d2a61bc049187d30561498c1497d30a045f44bd784f22f5a5f3c27f17cd2c460158b10864b0a9c1924bcf84fa30da5ddc421179d18760318bba877f0ab41df454584ee1512066c20901990e7e250839e80cb019430e4c57886e0f8c22e4c55854205d404580e697c709f420d85870c6e05ac5f18aec985710646154bef85062fba629c55b168d314620784429773092414f49c5938a05f20b9c17f17720312044c28102e5000e04480290005313e217810502f9313608a82910459312e13b8bd4986f106c0b64c2b813a05b210dc25f050e0a5c10d81e8976f10b41b6850598560eda066c0cd0a0903f62fa8b4101f90e7e01e839e96d3015c065814502612d2e10181a28baf127c61b4493800a2cd215bc493056d0696249803303490ade01982b6834b175c10181a48bab00cc5db457f802a2da215bc2b70baa2d42018c031027e2d2c2d14031892600c2087c59d0afe043a624c489056d18be17b862e964f2c9c2a4416780ba059a623c52f0465311625d8b8a82cf059c0b180b0988712dc27642b98922080c15c459f8b3e187a620c4a1186d30fe17182ca987b106c13e854898772b6414d40038006038249ac935125130e62598558986f0c141ca82c0859b01241664001800206822e0c2ff0b8124d649682e1126900062d18571000130d613a8c3385160a6a618c49f093a0e82617c4d70809049621080910809047e08f8125003d30b6148843b024e061a28ec47508d21472615c3410ace17ea614c43b022e061a07ac17f01ea111a200c40308020f32548c0f5088525e6548897905c62a82613c2df05da2562612c0eb0425308e076817098270a046094c2186da17f25ffcbff0a9130562978c14983f04640ac4c1d883e2bca60dc43307ba116a60cc09702dd305e605863a982b046c1184c1381d605ba5f1c0d317c5304620b85488b6b141c1bb459983d616642da4bcb883a2f2a607c323066d3036287853c981717cc1c24c098c822f42603c1ef04760812602c27f180707cc600c1a704192ffe2f0863e97fb149c2e74bfb83de14541024bc9882614f45e4854697f3138c1918bf78a9217a62f4833297eb0c8c1994bef883e2fba5f9c4e306652fc6080815497df2b541508039013e038c00f420584f608125f6c5bb0b292fae25082c48b6f18dc2a34205840a16dc31d854697d303ac1084be7834e083a5f2c36f07952f8e285821097c30c8c1a24bdf81e208425eec35d13d1234e287851111a52f6e2098b2497b310dc5754bd781b205aa26cc4d906512f56209850f0a8d2f4e1fa833697a3143c5764bcf81ee0a825e6c5f307010e261c48404979710cc1ea845c9793159431d4bc7897a0b5a2f4c5e90c7d2f1631d85650a812f0e19484049783159c1a04bbf883e05d25dec06316752ee62bb859695c3016c5704b33819a07e205bc05d1665000603980b700012e5e21a8554970b017c2e045d786fe2e12232c025043b15bc0c6cb41031906b623a8b96821b0cf42eb40ad8ada15fc2d2856f031e2ebc10e80c908ca06b4056810c86d30c141b444a5894a2ee207ec49301f9141628281f8807f129401f82c896c300840218b6097770f0417c861c977300fc16342b98572068a2b0c3970ac12ede2498b508b53126418385a895cb00f45724bb383fe2eca5dac063167d2ece24881a29623124c5884bb183e608c215cc2b901c12d3e0a58b4e806300c40fe81a2975f014410e81b086cf115c1b345a187f60f321ffc3ff08b515f65a0823b03450ae62be85a081fb00cc15c81a306f203f2599c4bb16650436064813b02192eb622185630c190e7e1cf82c8975711cc2724ba989622e2a5a6c32b16992e9e1498270972301445c84ba589722cb25d1c41d07452e8614a8b95887a0622318c02d0c612e1624782b896b307cc1074b37869a2d323d4c7a9048a1efa0c2c43d03092b961cf8ae49643016459d4b11865a0ada492c4990589190e2e1829a811b02344924639894e0b2a318c32d169918be24f82c48c4f10dc0c440038afa000a30ec4c105b1186e25a82d8815b02b42af461589a62d62309c197166d18265908a368c0f0aac5c242d580a62e520c6c18d05a905ae0ae816a82f7057c0bd417f82be05fa0cfc18d033d06760c6819c834706340d1416d82ba05b215dc2a30575173e11b8b1082fb057c0be41b3831e06ca0d6c18f03590b3615282cc835f063c0d745bd8b9e16f22cdc5cf0b35163e2e7858e8bc318542f046058c2a184a2f4c6150bd10c9630483248bcf189c2f345df8c4e177a2bbc6270aed16de31785b68ac718e42b145e58c7217922fec6430bf916e632185b88abb18c42ae44678c3a119a301c61b08cd0fe630383f88c0318041fc45ff8c060fe22fec5fd07f1178630283f88ac717fc1fc43258bc20c92001c563000515762ae800282e3) (ReplayFast.packedGroup 6 0x2f52108c20d09460842117c291045d261e2998226868b10b42f585ed068a0fdc1dc492195ea0a72486caf515d923ee06d819e91eb04040a048b384921a52445c4b11871184e586829a8b33149c1b6842f138905ce20a8172856f105413a817381b605aa072c27d18550156072828500aa07ec14a82931166222c4748173046a31bc47d82511032317408182b682e7015407288b3052a222c149817289ef09f457b44d385c225aa1ccc1f304590ade2ca806d0b06050a0fbc27d0c2506de13e841b09a506d60c3805b031103ce13f80f3014205ba0d4c517041d03960728055039a156c52084c9056e23ea0cfc27d15ee163c6044167946628d42778a3082af034c0ab40ef84fe06a4079820c81cb015445980e5111607dc053827f01de07cc0b382710ab627b44d5416782ce2482077c173116503960fb80550e6606dc0b1819f180a07cc0da80e501dd06de0fb8055103206f40cf81f3180a2f9c2ad8b8d167a06dc1cc8a7b13b604f44c3417382e623a20fbc0551166069c13f81f71116029c27b88e903e608bc1168599041a14bc5b9855b00b626aa27bc05509ed07de0d3827f03ee07cc1168be7041a31342ad8127073228ea133c057026107de2ad80550e5e1ccc5c68b4703ee12dc21e81a704fe09b40eb81d904ce08342808531090a125c0e9803518e107de2ad8055168e2e3425b88e902c609fc13881f70a62280c6148241103103be13f8271137203bc5b648a788422bfa44cc417065e1522309caf715da034c63645518ab6280a0cfc43d052a184a02ac55b11ea156c02a81a713ce07ec2a882350376073412581cb053e27cc52088a712a6170c24584a9008e16bc2dc819f0b3a16940d781b1052a10f45a38b8d030e062427385230202029457845518ab624ec13f8a030aa222640f98291051209c40ea89f90b8616bc5a38b9509ce02940f548b984ee151a44ac52f0ab10a5e12c829691030d5463380a91219218e27880c290c313242a0483988c230aa419c42f15b517c61aa80c28b63029c56d456984ea30aa02ac25100a913ee1458c66879f0b441e744d38a922c7c5e7418b83b209c2089c5690189018608985f080bb09dc634829c80ab015402e886100ba07cc60a84bb04fe09dc14e85c30b8a2b5c31b8be300c22fa444a8c0080c320cc41c4055914e015443080b504ee156c44089ae80ab10f414a8c5f052a10f4629806109ce229c0fd818b04ee015445c835f053a17242bb8625018a13ec03484c318d501560fd818b18a60a5421e806109ce218c0b188a704fe156c5c68c43096e11ac26984cf0b622d240d3805503a526e613f8271041a06a45b645b18b6214c202ec27f03e60172486cb0f0b2d219656c817c906720cc6308864912b0fbc20b817f1129241e147817e90a318dc2a4459983e63054486842f1166029c147817f0b2607cc13f89b917c6214227bc88b116605ce0b9890683db106c13e8c2502d505ce053828d04fe0d5421884eb15ba05cc2cc859700d207542bb85b30c4a030c0f680970356069c0f181d309ba130c27b4c75835203bc1094c738ab62e32635c1a703a52f262878bc898c3029c1478c6080bb0a4c0b18c4d022a09c40c281d700ba02ca2dec5bd0c81309658f8aec91030a7411f85c315ae2202431cb93182516c613b81f70a0209c410881d501a603c40f585b10b0e18dc4314c018a16151a5c9c189011620924dcc27f03e623ce0758c0091c310f4575408f8312023c41248db8a2e0842440c88111e610c44408c6b02fd21ce56c817a901f02742f3834e8aa3092411f880e88c32c3414e42698516092461d8c4e84132b640bf418b84ee31bc230855b04122d1c25d818b053a155c2e2826904c618dc47044bb85120a2c43942098ab612ec5c98551127609fc4dc81a7096e09dc453829d0b8a18dc2c381f70a62236c04283df0412309410980d301e2218e57b8862841308240ad48db84ee229c14e85c50c6e236a638c11f030d2e4e25d85510ab607cc49d827f137309c40ec8c429133092440044bb8ab624ec13b8b8d097622642aa826904ee229c14e85c50c6e09fc470cbe3034e083446d80eb01e2218a46dc27711b6238244cc42510c202d456d8c71135d12ee0f98293045e12ec63946138c2601745ca418b968e109443080b515b626e443984eb113102de2348b9280c302dc3098061031531ce13f81f3052609c40ec84ec98e308fc440426784da099c10744bf830e12fc0984c6f856e11822cccadd051e1662636c50b042915a62b485ca90c7312c4314c6b91e602a444048a78512229a634c5c50c6e312a62ccb0d053d229e14388a6958307dc138446d88da11a4298491b9696085247ac0b510c226aa460c27116360764242486190c22304054887290c3029c0558898908b30ec5734825830e062402d80b280ab015456042b7856e156c48383550fd30d9451742b7846a09dc15b84dd0ab60a7c2e185c50b922b5c31b86250a920fbc20d8413049609444128bbb0fd221144308ae706aa31644194825904a23d448d8ae706aa226c62ccc5909f10ade2ad82b698cf02a4218817e856f09dc11a82dd053e171431b81a7039a304452389e714820adc27a8a13145e0c1451d4c65971a310c5a3491786ca245c5174c55887a0a542ac4aff81ee05da470cc111045118623084dd119e2bfc124880709ba))) (q (q (ReplayFast.packedGroup 6 0x109450282e51415109616f82eb1431108e1c881b687eb0ab41558a1305be28821c8c2dd08ee11bc267433985de134a18bc45109ed03d614780f48393106c2f48c3c836f0c5c0db83390eca072413e841b02d2057423e846f003a005400680190ea2108c3af84e50646304427186350c7e24dc2c68b0709ee10941be85fc836f06dc1c883e5889624bc3458a2e87230f9419c83910e950f96240833908de145c2878a36872323a4332433986720e441f0873687230c5c19c839107ca1a541f8893a8727007400a800d003230443a843918cd60c5e18b81c9072218342c38637179e0cc461e4391836e111a18bc1b7088e106c30685870c6e13dc5e78aed187a034c04b850b09ba2c9438041c9836e072418b87550e8e025c1fa81b702d20aac223873d0c1a108c31b873b16260e441c987008e8f06dc0e483170e8e2f3a1fac27d08362c9c60884e307ea17a23aac47d17d11c0648d87008e7b1cf406984f70e8f161c30684468e7b1cf4604863e8e7b09f415582b115da2f5428583a90e9507260e48c8d0556113c22a8929160d0c5e0db83168cd7106c2378481055619ac49d805515e22c9428c87650c7e0e9c2c6868781a613da18bc75f04fa106c00e8015001a00645fc875083930aac50341b7867206dc343873d062e072239ec7410d0e1d52345c453089a2c1a343c1d10c7e16345e7832f08fa11bc15584e51419074613e8c10836f0ce40db81d103921d043aa41c983920f843a541d1836e0ce41bf860d062e072420d88fb03a20f7c34a844308521a2a0e8c41b03a21d6c221431783920f9c47d868683a32bc449d41c98e7a0d2415582ad062e0c640b4846f003a0034240808503a207243a3866b00aa24ec28c80f915e20e9c3b2474782d211f4237801d001a120400c873701f6145c10984e501461d1c3a58af10e011d1e0db8746927719ac02a870c8e8f0aac3a3832f14191d1e155898e8e7b0aac39e8c510c1a18dc39d874715da2266287874a8e7b10a439e475b8852109c3ad474784fa161c31b8899179d1d061a9873d86b21d1a39dc5870c6e318c27b41b7865a0cac0db4451963e30f219cc451055a0aac5048a17067218342c38637179e31ec61e43398e7a1d0420d844708860ce439d437f8b0e18dc27b837f15d91cf622887370e7a143c228873708de120428b8a368e6f0aac158841d0e6e0e8c39fc50b01a607b239bc2ab05622b1a228c73708a209f423e846f09ca138c59389370e821a0c2298a468d0710d4583445192761cfc3418450927710b439d468387ba0f5434188fb0e79112e22b893b089511463a084290e75112e2258451160d32361558a12991702ec0374beb808602fc1788070827b0114012813d00e52da65188a2305ca285a2bcc3a317d60e9227fc41d08b50cf613e85791879013e027833d0c71119e10c83ad16d106ce0248023027e01ca0c7c18f09fe088c23385ad036532260138b4c804300840608070977b0f045de4b2786b2138c59340f586c2029c07a4445851610ac22240f5885603d2643c23f14f530c6012807096cb12bc5b24acf88c22b3a563c41d074129e64ef8ac703fe29e20bbc41f02ed2b7e20e83d515bd246e13f81a71235135661884d509c92f7e0f9824d17bd18b631688b8990b12d41694c83884e110a60bcbdb0a2a305a63ac25118e9315e20e8c56892300bc2484c81804a277a5ffc27717fd2c9e2068b2698e309d463842d987820b6263fc96305d62612638c61302d9241e1458c4e89b7029c48342d980c60b620edc1db09b531be637896318e2261263ec44713d60a7a067c0cf01f5229e14088a698f70cc439b4c7985de2a3a63bc27502d931be6378a9b05c62ab2638c2e112d931be17482ef150d0e6608d839898db12641634b0f84a203c4587422d852608b2635c28b05390e261c88388878f315414a83c7030d230613f88c098d32a7c55a82e912ed317e1498558952310ac548817c84130a2c1044ba783e62e9a594c46d165131762508516987f27b43d84c3995ea0a7a612c47508d2145a0d4c195033606a2490c277124222e20d4c48308e206a246dcc4b04ee15e2132c4ab04c9084610888da98131814223476b847e1daa089c113053d2fb621383b4877309043d841e5851e057c0f2422587722c920f2cad70b7209840bd81e504492f8e03c811902a500c6013803081632f8c058848497d311bc27249af814203a40b7457f800e26ba058c57f003202c2284c50903f1279e14689e68b9f04042e74be784ee15225ebc24318b22f5a587c3e508912bfe13c8b0e95ef2bfc57b4b1d963a1714122829e97c7005c00980b0946711ac28c43d98a5e0f62474c27d146521464748851119d23a6122823b11d12e5628a841301ba081241cc27510712dce13d8c1095e32bc458f8bda9693090c3098bd687e3106c1f8489585262252428c23f118916264fc8adb0b8a0fbc428414182821622587cb1d0b8a091414d4b0d84fa2c32407c80f0c790fc61f88b12961b161c31b8af704022bb257fc20315d92bc613c841501be05aa53dc287053528d601a80f89467039458f8c1093db0a3461f49e7821610bc1138bed02f90fc631f858d17ad0ee61f883b893b711ec23985308247048c08e801e938b0a3463349b9852a2e4a4d7c00501650dd61ba84048283160c0a047518ea21d5400f44a38c6a) (ReplayFast.packedGroup 6 0x6540cd873d0d6d1d5623884830a321a7c2888a828c5b104c287862c8ea308fc1438277190e19ec2e28adf0c6e30023a5c42b0cd51d063a08747882e1ab23a0c251022a1a8c13b869f164a1a56320856b190d045612781150d2a1af20d4c20d01e206a235cc40d084709dc1228afc822b065c0cd86b90d2e31345ec81150522093435f82330d3e103421146b9849e08b4080842f051609dc35c869f048a19aa35cc471090606543a086b90a2e104c1b68c4b0a1e084c31d80d318151d060cd81950e7b03c413f820c8d6f1a8c35e86b908f211c424185170a6208fc293850f1505096e35b825b17291cee20688b88e6f243414d424382c6090a2ccc10b0b3105ce13a81728e1b0a440cb819b024e311a365c28b050e1b2a381c42b0d631034221468d81a62b7a33dc8db0d71090e14a8b1a845f08bc386868c845f1ac41178702847308e437a870f048619ea399c5110d8d1bf628886fc8d171444345471d8a221942386c67701be19b2117c0d90d7104c60cb80130036066c096822f02611c0660886d08dd7161c31b8b0d15ee277236ec00b0036107420f80fe8be302a42f846c388f2004c5a246b797b6154e57a85528d63036c06e869e8cff23a437e427984f22d2211cc6b1047208dc33f46b18cee08f437c46ab8d8e029c36e469b8a2219da104c209053d1a560cd8c14845b065c0cd822c8d17143c3814683869a2f820a0c14109ed19ce085823b0a4e0a34577466b987605f2332c0f115bd197e2098562857710f415d452d95b22b72289c189036a144a294c52d0a521202133c26700122d3a32bc27716020a72327c0d30b0e13da325c27308362d2230bc24904ee113a309c5870c6e2c0c27b461184ea09240b9c61302e5147e28882450c590206040807b003d003604580390019140e281838b0a3d17a651689a9017e2542204c4090885000e27b8003179d17462198b9c8b572e9c298400d801a2b822bec00d1181048e006812280c300340304513801a2372245c00d17dd047e006811e81cf00340734485801a2db2240c00d0909007e006801e88e712a4023802508e606c4240824100e51206245857d0add11ce023848b004a169c2d58b410ae2068c123807287f72cd423983288403119410043cb9432287429c89f6866328f42788a24821b02fc086432f86da104c60b432b806e0b0a16cc0cb028a00d407e42ad978e0f2a155cb110ba20082100c0471861022626082d880330dbc1ea83a0802b005400c89970656265200cc32f06622a3a00acab713320cb454e400d8556003400c8014801b003404482ab0e82111c3058ad7055a0804145800d011210ac3a084470c162b5c1fd446f851609dc14d44458766285a1f2c275190d0aae1f284448403080400cc2ab001a156c00c42ab9776111423784810a320aaa222c513088a195c1b0c361087e156c3f4447786c231f2222c43f08ee1d0422386170ad62ee422286728ba70d84223455384e6090c14d454d886a154a289c00d011111de23b8c5289a710e45f2448f88720f2223ec9f11496079c4d443e588ee315421e83e487530b94178895e8563104c1b680dd182d0aae15582b101da0ea200cc47d08de13942408517148e0064528447788fa11dc2764453851609d414e445184ee3042227c90715b230ca222c40d04ee1112225c2e912c110962f386108847091428885230c5910864f5829a87cb2bac1f24015802a1a6a1fdc17f18ce029c3754393882a144c5824089811209dc3994211869a303a044c733002a1b0c24083fb0e1a0a041c986410ad6321c14f871d046a22cc0f980eb011208421fdc733048a0a7c2e286370725082e10583a2875310841d443f589da31521f2c477090214c41c8c29518510e2621e840486ff07bc11d852713cd0aee14a8824855f09dc57c42ad8c96197c56e864e8403005435541b789da269a051c439079500b61fd82a0803b12ac5d7401989c62262006c01508fa11bc00c800d083e139435884e3144e0d3435b400d802a00343414019802a003400c801d0d61006600a800d08fa11bc27284e30031007620f868280330804523400d88fa11bc00682ab0032058449480a30d62139448f8331126d005615681b7002a00740168933125a0b7c1f2402d805a0abc158820105761134229840485770ab41c88b6884030abc158844f08aa1012016c3f507ca28ea00ec2ab142624a43458a08802b06dc16e82ad0556108c1c8802d140a282c174894514120074223860d0c6e2bb400a81510a7227d200ac015001a021a00ec93b005a0aac1568a05036e0e445058a0905d225140b481fb003a26ec06c82010d2a05444fa401d803a00340a780f8840307ec23784810556080428c8a0e805b06dc211839105ba00541c482e305c228c44a6842513fa00b404b8bcf0756161c2c789bf0c1a19042238aed040224ea016c1b707120b84211839105ba28c4171894d084a27f400e8015001a00644c8802d08960eac5a78087137e273409b80c905761834223875085770dfc58685d30c6e0dfc576848f0575112e23e846f0662139451e4425802a00342124389836e0e4416e82ad002a003450c82ef128e285c1c489f7084b05440434389836e0ab41c88a191442285c155893508de0abc24084250a2e0e2429b854d143d10960db82ad0722286429c8a1c884706dc21182ad0556)) (q (ReplayFast.packedGroup 6 0x68452785d7148902fe3178a45000228fc05f84ef149502fe25c84ed08d60b12056c4f5145901be2798a2c808712a4014c1bb13e1008e2c889f08003098c4e18001147200a451689a9017e008c02181cd038e06fc50089e513e204fc0fe806f0ade02b45a089d103460c042318a1f05ce0432014c5a9039a264c5008029039e254409f81c713ca07f40ce4263839e25420cec9a9008616a44c98c8b0ade2d040ce40018002098c1324001800209960e389e4800300040df89f080030004516830706c5098e0e78951004a1264002805b13a228e418585bf07a20b1c4e18a4f06f204e406482b88003080451f81cf12a20734500800105ba0b9c50f8a390c362e142df83c1075a292c4e1826513a100061008a3f039e25440e68a01027e009402380730ade15b45a08b531766293c13189c315ca0bec50f80b316ce022c0004263840228fc0e68a01039e25440128047027e01cc2b68b530ade2d040fe81a3091a29143198a1f16ce0cec131413f827e28e42df89c280030cec4c98a4b00022ea452242018402264c0f0833989ea2912100c33912a20bc406082008673072c5008a3905b32e0c155c539149d098e5d48a4a845f12bc02982d90b4e17640d8846716c908b65a085d484470aac0188993001a270a110c0051675082e21c820a843f0a342cc40df81be0e4a10dc2eb0671082e08d83d884130f542e84019883a0062027c2e5009d07960da84be8353095c10d4197887a0f1a0a3c55b167904b621084428173105c5f34013825a05e40cb89f308fe11e4009801709da02e452681e7135504b623f847909da29342758b470da9006e142829505261b8436f82770036321c11f85cb11b618143768bcb0de6103456986e880371b7c3628013003604d4378810b13a504ae1048a4d0412065c4f782630026006c14a82930a9e292c09681a9043e088c4ff89cf0256051c150841f0ab506a6142870f04ee0a742e2863718221c4a096c20904c6153c5258293052a06544f0819713de0a140f289ff043e1c3c35180f90aa61c6c0d4812c83cb156c11a819713de004c00d80f90dc21b3438786a70442088c13e841b139e0794095863504a22c94096420988fe11e42764203814e08220d4c27d081a2b3c1018920825b1be407c8709022a04b433f871c825b103c13a873b0c7e1904302856b1906321c38286f50e1a1c0c36340fb8dd6171207cc00b003604b40d480f907aa03ec105822f07aa1a2c23884830a2e2702105c1a9025a03e41ea857c81f306a4096811508e2002c00d848301f2082c34a8114841706a4096811508e2002c00d848301f204b411685230866182420e836f0ba213fc361820b003118260d4857d88e2002c00d84830336065407d851717310e661428b1a845b06a4096811508e2002c00d848301f2045409681a907320a14116827f12722c6a1ccc23504ea066c0ca829b0e6e1714285858709ee034c56f8b990cf508e6285868c845b06a4096811508e2002c00d8483045a03e628c80f915be19ea116c23504ea066c0ca852f04fe090c365829b0e6e171428585870d0e08520d4c12d022a06a4128823508e2120c28c822d0d1609d411c8737050a0a2c61486d6847309d439b8af1050a0a2c61486c6845b0f74219841d00322b7c0a38be50d8613fa0d4c1a9025a0f7423884830a3210cc23c800b003608b426781cf02b603fc36e801916fa1482116c3dd08e2120c28c86088353065c09681a904c60e6461486cb022a065420d8275053a15f4490412d825a08b408a42338dca1b440538658845b08b420d827503320654119873718e20cf404b84dd09c6078c13f86fc846708b420d8275051608e4365829f0b8a18dc5e882330a8d08e6144828717b21b7a116c235047e091413a86950e0a1bd43288bd90d5620cc363412d822a04b4121822d0472091413f8676847308b408a812d048608e413f869a847309d439b82890ce908b608a812d04860fc413f865107e219fa096c01b002604b4336866f046a08b411c466f883609d433786410a8e1ccc34d828b089e2d24382466f84ea15ac2c78c3309ee19bc06c86c68cdb1a7427b80d30cda142c57686410ad61a5c14f469d98b21a5e11a869584fe154a33dc68b045e07b2336c19b032a2e62327c435002e20922bec50b0b8a193c109455383360654107c20f0e7e08320d4c19b032a06a2119c50b032a2f6436b873301e2093410941158aa61af42be870d0d460a1c0b18233086a0454336824908fe005c33d841d06de2f0a2bec5530d7a08cc21a81150cda092413b8697051619ec1ea836f0d2a30cc2e18ad7051619ac57381010d4614bc1e64553822a19b413b855304d21a5a2a9c29502c611e42388483033615f434e81150cda1a7c2a9827718221ab234ec2890d3908ce08a866d04ee11e4238848303361afc20682330d7a09a464186970c1a058c14a8637164a15f434f4233822a1afc336824904ee065c0cd86b30d461c34149852f0d2e08cc14581010e951ace08a866d0d7e103456685cb0c0a110c21486b28d2b10c43594115822a1a8c143823f0cf61adc1c886b7022a1a8c11f847109061a5c34a85190d3e14440f786b90d7e2b7c069874704091a5635b8741022a1a8c0ca80f10426142c34a86bf0e8e1d4234ac2770d2a1cea35bc1150d4608fc3a08479090614c435e85270eaa) (ReplayFast.packedGroup 6 0xa2c45c85350535045607c81150e52047e59786a8822b0a8c1528a17141213dc17e80d302a9043e20380f905460a9421a845b142e0bdc504410d821a105c342410d82be10bc15482a70bc218fc340827718221a1207cc15f07b60f841f380f90d221a3c07ec42f01eb104c07a40f987b60f8407c839d01fa10bc086810f082e1d22087c15f05520a9c32f410d885e057c05840fd85460aa43b080fb8a1e104c1c040f987c20f6c2fb80f907de039c209876081f30f841ed80f9086210bc3ac40f98bee057c073876101eb0a8c15482a70a1e2f3430040e785520a9408283b6819710ec5f240bf848a096a058c2a70552158a056c2771629022621b8065030d004e1418174801b004c006408180260202038c0130a5101be009851280cb004c091406180260182027c013023d012600980e68087004c245403f8026181a01dc0130901007e009801e8063149c000402f8a5a27e2013c4e30679008e566810310e5006e05485cc802f09fc5d340138036004c00b80f90ab5005e01180170dc2009c39780f505761b32013c0230dc211fc23c8471090600bc013864f0d9a02c405381b6804f009c370402f8dc204ac013c4eb0e49006e011847f08f211c4241828309ca006c39084e304861b3405886e1014e269200dc47108fe1394013809705060584011827704862c6c142812b053a17142e486370aee304438086e50466218c2c440138046004c48b80f908fe11e439286e109da13ac526401382c20a0c009801b1635008e3298023046a00bc144864c805f09dc14c85c50c6e09dc60886588047194c01780310076008c271865880770a2c12186468063066c0ca820d0aa619140b080f70cc20e6402e402f8ca609dc0ca828304fe193408a865101f627e2014c245055d009e0cc81950506078a011c5450ca100861b783d50799002e1ed8b7e8003002c51f80011422008417789510062009c500802105ba0004508800b147e0b8450f802305de254402c8a390b2227c41d589c30c3e16742d28baf0085009e0058a3f0002284401082ef021900860008a11001628fc0178951007628b4010856f0bea322431880488043002c000802f005200ec190831b145a28444a88027147e2fac4d4805f0042011c4f884c1007d00860058029000200bc01d831b145a28444a8802700e200842f4899300be2daa01dc00b007600040178029063a294c022c45706c900ee01d8028805b00b40c3403f808a2cb41e089d080770bfc51c402f801628fc0178a45015a00ec014402f805200fc0e289e500ca292c0de89f1005e002c51f8001142200a430a8a4f034a28e44e18303143e013c11789a9171202d2032c00b147e00a4279803f945a00ee1898a388047002c51f84a9004500a60058a3f000228440148951004e00ec2fa8c49007e28b41968b4d0093264c0f08a44807f068451c403b947215bc0008a11005225440138a53007604dc0398047008a01244f889d10112287a01dc56f001628fc262803b143e019452584f3007d01960008a1100522544013800b147e2e144d48beb007f0d9c516403b8bb215bc0008a11005225440138049186e0b3403883ad06aa0fb422b8a2c805300a40de89f0805300a4018c1c513c900a60058a3f0052287c01885a70396280451c8b91008500c60008a110066002c0c68a3e805f00045088033001628fc0c685d8805300045088033001628fc24481cb140200a42ec85db168216b40d1823b171d00a65b283ad001628fc02986390002284451c81cb140200cc01485a70bea2cdc0174029801628fc5c78b91043227440a582668017098c00581cd1401002e1328001142200a40df89f1008e0004508803b0062270c11a802700d204f403980711472274409b80cb0602287c01f8a2d0bd2088c005813101fa0eb42ec8b64807f0c441b1403b8002284416e82ed005f28e40d08a2c805308b42b74001800200a451f85bf147100a6014802f13e100a6014800114720e5c182803f145a08044f2402f805200bc5258a39060a28b427a8c45148900be51c803b005328e42b08001805228040008a3f055601940178a1f0052280451c8001147e270c5c1839512a2129417481b30b3e2792032c02f143e00a45008a39000228fc4e182dd061a0c144a88a2d009206cc2b68b530c7214e419d8a4f1496185419c402f8052280451c8001147e0be401789e5094a0e541554043977a2742017ca39005228040008a3f005e0b644a8402f805e00a45008001147e010c4f880bf08e5010e51c82f90b2100be0148a011472000451f89c3094e12a450f89f105f206e430e8065037a27944e883ad12a22cac30f80450272032410c810e8053000451f8043005e00a201dc30500dd00be4e181c313ca04fc0e58951033a001c002803b132600bc52784910b4615c45b080b3135100be0ce803b1326070c4f2813f039625440238a39005e00846208a2c805f000451f89c3005e08720cec1c313ca000451f813f039625440238a39033a264c0d58a4f09420e541638305145a119401041ab808e270c51c84910b4615c40108a2d060a06861b38a52833b000451f8a3914a6078452284f5145a115c1b4413f8386279405f810d8396254205fc2dd000228fc0d58a39008e0ba41788a1f145a02fc0038005007617044c9810d0b3a16940d780b308f9043651c89c30922)))) (q (q (q (ReplayFast.packedGroup 6 0x109419a41a98352089a0d7c0f5054a0aa421383b70bf2183c35840f581ea002c3608763032e1b6c0af842f020a002c10e8752832f10f414a806f850601ba08fc11f05f20bf417d8984823f047c4b6830b12dd047e186830f1559045600582a3054a24c44958197124d03d608a800b023e03d436d419785f20fa208fc41306f20eb400582a9054e0fac08f8931084e2eb208fc00b054a0a9c5c48ba10eba04043a980a5069a2eda07ac42701ea102207ec00b02461cc207ac1fd0c19039e0808b88801703d40738681023e002c1bc82a501fa05740af86a90d9e30740cb86fb0a2a146c49e40fd823e104c07a81af0e5a03f43678b890202088c05840fd823e06bc07a80fd0e59039e07a81af0e5a039c354815d023e105406d82a305520e0c2f782a7044617f2073c1cb023e06bc07a872d05460aa415280e70d9e2e240808413070617bc2f683b7044710b439341cb883e047c07a80d301ba049437d411f81ea1c9c07a81af0e5a002c38f82a9054a0a9c2168351023e1a0407386cf17122e8408080a50a09047e07a811e81cf06bc07a872d085e002c38f80e70bf6177c0e58726843b105c05841fd873a03ee15182a901f506be0d780f500161c7c1a88726835f03d439380f503fa1b3c0d7800b0e3e0a540cb8b8907862e34264821c83fb03d40d783dd0d02002c38f843308620a9415381cb0bba2b5c2f58ae7067e1c442738894835f03d4005871f099206ba08fc7290e4606cc08f41af85460a940d740b185520a9405840f5845a088c0fe80f5053e17142e386370aca09dc5ea874917761bfc2888860845b088c07a8249048a1a1460e86fe844703d4357822308a60f9414f86d30e2a09245ec8684844703d432d81fd06be132415182a50b92177c17942219116133a10ec43505460a9422b8a85043a2a820cbcba1170a065a10ec88b16ad083604b820181e2246a0fec00b01ea1cd20f1c6370b0e13dc11c8aec83970a8c15284c906a20bca010c4330041072608589ed13360eda0e3c2d3167611a400282c4838b0a8c1548bdb0a2a2d7a0d7ca09146218cc50b40f5835e0a8c15380f483870a5403741b9869a0cfa0dbc221058506be0058357035d06ce15182a7025506be1a68738830f09dc1a6813189d627a200dc1b7030d002e098834900160a8c153801b0cb603d613b84170365006e005801b035e1d1200dc00b0372006c35780f513f21b9a07ac41b02ba0aa415385c30b8a17f42c38637085a13dc576874f01a6142c56f80f48037006c0decba1036e2e220dcc1af001506de20f828315aa0034150401b8016006c32486d3035f09dc20b81b6826304c41f083e70016048c00582770d1e092414f85c50c6e30440d741b785460a9c1ae81b389c62fda0d5c0d3034b025c28584dd123505d60f9824d182904c609881ab034a006c0ba86d2834b10d40d241ab886e06ac0d2c521034906ae0058131035606bc2b485870b1e171432089f918961bba0d7c1230e9106ae21b8520834b002c00d81a5173e048c36c41a582461aea0d0c23f11b504c600d8649086e002c29081230cc502c605885f7076d002e32a800b0d5205d4391400b803604c4367841f173e002c1f083e717422e2439687290d020ac437d8281024a00345df419d8a1e2d7a0bac2a3054e0d74095413d87c21172098c34900360a8c15282a70e461c9c367841709c60ccc2f185eb174202941a184eb0dc50456217815f05520a9c32f8114821f03dc56f40f9849211ba00dc01b02be0aa415380f9083609f4087828b026217f42b185850b86164c27b8c33027605f2098c28b086210bc47d8757049209f439b829b067a142c2e2858709ee034c56f84e30e9d04562fb80e6821f09f420d815f05520a9c39384310bfa18d4608872281f3006c07c83ef086210bc39386b50516043c3ab8277053a195c49085c509c6142c31b874f15be2c9407b86fe821f092446d40f9803603e40ba8115021e2ddc354410f886a057c13b810f0a4204c208ac15f05520a9c1a4865b022a04f20bac175069204f4145819501521d140cdc4170333138c32b413d827a1c8a0bac175086a03e413b828b032a02a4124826911b619ac08081030eae1d6438b852f170d0656145827702fe2b5c124864282eb03e40af843508b61484394841f021e09f4354413f827e0d341aa865a827f1d141ae865c827b057c15182a9054e105c2fe85e317e504c615482a70e92045620b84e317fd043e15482a7082604362fe84a281eb2f9c28784e30e91006e08680f50246006c3b0810f0d761d5c20d828b02be0aa4153843107f2166c6338662821f107c0058349027d006e0868115003610c407c810f0eb1006e07a815f0262105c32d801b0e8904c613b82a9054e178431f88b9164a142c608874f0cca1bfa07ac15f05520a9415380f502ea04c41a487270e46195420b813c831b105c357413197021cb207ac15f0e5a04c41a4813f01ea05d62188726827f057c15482a5054e1d243ab8663082e10c409ec0a9178217fa098c72905460aa42878413070217cc31d8aed0016107c354412b89c6072208ac10d0d2203e4340811502470a8c154850f08262d7c62541158d1e043e15182a5142e282417b8b80821b0434217815f05520a94153810f0ac617dc1db83b50202057c15382a90bc218fc1fc858f0ac6171407a811504ee) (ReplayFast.packedGroup 6 0x70c26e850b0a1e08fc48c820d18e1010613b813703060a740cd85c30b8a217c45f874d0386224c56b85870c6e106c58e827f014e05ec63b816b1896151c06480990136246428580e117be15ec0c28109038900960728013827e002c60e841f026e072459780430026146c0e5804114a207840ef80791486278c4a7848d004a2d442d1857100e60b741618a0f05da28dc22b8a2a8397144428788de830b0614421412f851204ba0e4c283135d070e58e88d8835303cc0fc413b864a070a079c47508f60fd2062c0c502f6148c2cb8ad70a9a16cc2e184e701e50316145823d020605ec2cb859515ae16cc2dd85c30351008e1458022801704ec062800b10410666145819a80171ffc20b82890331000e0058002831f002c0c741c5801615720e1c00b0c0506ce005855e8277031409f8123027606cc21b81ae8367060c13b829d0b86171456b86371822217c45f889302c20a0c5ea80a70b6224640bd83ef0206248401488f10a16236400b81f301ee229c0ee821483070a2c14488708277106c091818311d227e45eb82890b8a236449086570492161c28584dd18e204ec27b41af835e09dc14e85c50c6e304442f828317aa070c48c41af85120a1c41b88a5031b0a0c01c4189815613ac0c040c5818a205a0c2c8e911e1060e47488be8303138c1ae89e909f2096412a8620818b0314072c84f0246240420d80e5013a138c2c585e7069e2412062c13f030203120bbca1308ae2822062c9011112048c458841706ba138c14180c3012e05dc069800b082e0d7427180c3012e0a3c053872b018a242445388cd04f6091c2888b250c462f741028635098a131c274825f03e207bc56b85af03d218640bd85a70b01030e05380c30ae615d456b85e517a6136a062c28f014e143c2a186350c7618f456b85f30aee136c0bd80c507e604e41c24181837a04fe0738122825f0a1c45240f3852e07aa045cac10b55022611e8844805314440144039883e2efc150803905220224045862680c303cc609808b00c104b621884eb015e2b7459c8682824704b43c787c302461dc4097813f0f0504be0c0812e82e309fc0d381f3041d04be09787df08521f5a097c12d0f1e04bc3ef8171037a1e0a0c0c12d037a1e3a0b8c12d0f1e1f0c0918771027f1e7c20d828913f209e432b89210b8a1eb426e850b0b0e13dc5e7813b81a6025c48d412d8f8604b43cf412f8f8609dc59387d0825b00bc3eb4123825a10f457587b71742048c5c4412d882e1f42091c18303022e4c09183e5190e1e0c1398c130f59048e143823f0b8a18dc13b88db015a152459287db0a16137410087ac823712f408d400b8276002c20782a9054e05745d6813b08521d1409d800b06b206ca08dcb2d05b6045602f8184821709d453d40fb84ea042c217866a81d30a4c2958558805731541b7843d030a00ac1e640e78ab6245a065c1850196017c04880b281630a0c1504049846e02b2005c1150162002a015c3d307ae2e12005c02b0e5a199c005876702461d840738bbb0e0d00ae09d812f0276046c3248b89174200ac04580a1009d00ae01580e902e2198a015c439052a06d45d080e90cc60dbc015804881d32e8405280fb0bde17ac32e813f01d1046e09d811b081a04b4592863f0c0a174a096c12d0df61ca44538727012e10a40e58722825b03ec1ce860d0ba5046e21c813b0246039c0968235047e09240c4852f0526046c5d886c915d619e208dc127023619c20c4c6f717761c62096c12d085206242e58605088e0d6c3a2418984ee10e4643829b050a062429787168313002c2ad855482770724005873104ee04ec36d828b0cd20154385824515f504ee005866900161cc402a870b0a3e148c6394115831a002c36081150d3210ac09d412f8856062208ac6b5022a002c1a986c0822b002c36084470c1617ac5d080a501d21ad207ec277190d03a615282a708520d02058c0b10d5202c400586c1084e04bc0d786a501d20a4c14582a9054a2a4422181150202182c11a85ed17da148c07e412f81621a6400580b10d82109c15482a5054e2e245d086b5020202941db85fb0ace0d4c1a040fd9762091435040e9831a02c605881c901d203f421381c50cb604bc15182a703f9071621381c905460a9c0e2872306b607f6220860d0bca0a0c60c8334838b109c15482a50d620454305860d0bda18dc5f685350e7503f600580fd165e1d8a097c34b0cb903a607580ed001604bc07680e903920a8c15482a5054e109c5d68931124e0714495412f825e1d8a0e4c00b081a105c3a9412f825e1c2a0e2c2f9058506260af8188835f0aa415281c883130a9c154840d175904be20981c481eb01845c440b181ea002c349840d0161039e12284768163002c34982a5055202c42918bed0bf2183c213844106a61a22058c3ad01ce19f40c48101025e0a54058418980161a4c21382a9054a06bc1db810b0311039e0058693084e0a4c05880e7027619c20d7c2a9054e17dc2b1815f03132e2433840b180161a4c21382a9054a0a9c1db80b10bf6057c2b38671087a31540c484e7014a0d1c344413b85520a9c0af8bac825b103408ac277025903d60d7810501ea109c1d681fd05460aa4153840d04ee2eb40968115124e24c409d8397124507f60808b890d9d04b615482a7025a09745d641cb85460a9c205835b0886)) (q (ReplayFast.packedGroup 6 0x304c0e480e4812b107c092405f80be2e92043c445000102065c485270b9d000e145841b04ea30d410780030b8501c62a581db00e101ee288808680d3039c0244067845e019c55a82ed1535019e1788c78809307bc3d782450f89010e21c823680230a0c014841f004a002c02181190022003c0e48c1b012a0d8c05a807b010206ec033402981ce07bc3d78511004a002c0a387b90f8a1f4c20b8048804b00a401280b1075a307444e806910ce0a2c60e819b113d02c601283ad00d2009401480b1018e09dc20f8c1d05062cbc15080d304b621e40308c4a818f009460e8029118e105c60e841f05062cbc15081af1196034c58285f309c618ec2a140b1804a307401487a504ee009460e8029083e0a0c59782a10f4e2d8c3d580d3082e151c030cb5d027d00960f78029004a06a402a87a0804b02c45d08b8900c20094058c029016207bc063405583de0152063c0c700aa03b60f78bbb0fb9031e0f788cf03de09dc3d7825b10f502c601480b103de0424467828900b902c605881ef00aa1e4410f87b8816307bc462821f10f500a60fd8025005101a65c48111052a2e8420f843702c22e4c4128c23012210142da80f306ed00a65978069026200a420f80b110de225c0c4889080d304c4130828b085e00a420f827b036a03b41f18c2316ea025c1a4829d0b86172456b857702fa01a406341b5826200a420f8261085e09ec21180b10b62105c45e4131965e0984014841f04f606d41f38b75069202c43ce87d502621f3a0dac511048a02c43e484c90a8215943ce85c7036900a60f78261097607bc2ad89170052105c3e9426184c6097c5978261115d098e597826304be098447f81891205098e12f8261165e1f02130c41f01630cbc06980b084bf039c12ec1ef0f89096e21785b084b318dc228424d987e1e2a121c4510f6508ee1ce862b0a7508e6228886c82ab138c4414117822e055211bc54b0799000e00185c480d301a45f8417f882605fa09fc413027d088e2098bfa80df10dc03741b584e6088a0d4c1ef114105660ac815a82ff14545ed8b5d070d000e2c38ad702be05fc0c88002830f0b9c556406380c6046a0b5c00302f90566006815882af18d431f8ad70b1a05f40ab84f68097061c41740038096000c0b5410983e6038204ac8e11712044414a843d036a2e840b1808f0afe09c404a81a8804b10f414a816303920a0c0128aeb036a26e4084809502de09c462a81ad1665046e08d8ba518a9089611f8224846708fc46142258a4e18b209ac5110a7a18a431585ed0c6e0892086c413021900260048005026908be63f8976844f00f4162420d841a1012044c287011102be1288448805b10c4057802c844709145aa41578202055a0c9c23f01f506460c8819304c107de432829c827f0db409f410d86da04320eec1dd18a906662168c20830310741d240c984fa184a061c001162e28da01cc80d047e204a00dc01b0072208c11786410ad627e440040398072006a001c0c9000500e613b80390ede030c3fe89f90512170c2e28ad70c6e2f5440f81990fe209dc31b8bd5103e0a4c21a806f0fce07dc0c04199814e31840bd8821031b0404297802083032c7440240c380721dbc06187f1052a09dc4058287053a171431b8587086a2f5440f806f0fce106c0b5816d187a2bb458e80d3012e1374285891b1009030e13b880b050e089c14e403984ee304431f86410b1a15ac4fc819900721fac3b48569031a1f8201cc277182219042b589f904461fda00dc8191022006c3f188e90ed9006e40884e3082e1db41ae8283003600e43f687f9014e030c0c0809709ce015c0058c610b2618dc5b985431006143c4538814803710d411987ed052a006c31342338eda2024146823315ae2714409423382be0d7427184170bc618d45b985431006204c218832318ce0d3c5fa8593012e158c453837b102908be228881881b3036441d80dd10b9036606c80db11ad07de0f981a704fe07da047c43d052a023a0fbc6370b0e07da032c065171108b625b808a844f170c56b84fb1039088e143819a831f144460340fb851a03ea028c051031d060e13f818281c30944070421d8942140a10ac2750e6d083e145866a831f12b40c7410b847a042a106c1d709b1081e10a84dd1695076e19381da8057049c297802a81c712d41e440958a12038a043c50f10f1015e21c8894806b0dbc01a8057010d01660eb8094806b00dc01a83a280af015c02c8be480cf0b440334205873e0c72099c133129508062348baa83fb02d44cf81f183fa07c444241fd815202ac43441f9850e0a243ca41ef86c210fc2ad843f06ca07bc51741f1814e22b20b2c16506e907be1a983590f9907a618f831909320b220f0c76b0ed9077e12483b883bb135c0e5c0910651062e0c58328838b310c2ab41218252048400f41c3848221f20d7c5110a1e232a0c2c3fd0b41060e1368206827f143c1c2412f92f2086c2258a84813f0fec2024079813e01e2084c26b036a1212072c09f17c6007a040c3df0101038e24282708103007c0408c1e81c30a0c47940d1978e2e1a050cc59056d026e124820280f3028400f40418a0e03441bb402d89d61a0a012c11101c600b2009c27d0836138c4078c108017004c09f800b004a01040914073847e2d52020c43500822f640d7812f030a106c47486571242) (ReplayFast.packedGroup 6 0x25020c5c94503162532137c1911415087e10f8aa712fe05c454a419d882e00441b6819c84d7254c50981711441024e049840484cf277c640803312c1087e10f8a8b030a259a10fc191043d096612c85c484cb2454030891284c711ac19441e183c21552116c22d1291056e5098a2f028e28820a1c15b0286282c0a38a188287062c0ba8a04823701b40a1411585022e9a031c063022a046a114c2290185056e50a8a0702b62892130c98302e22aaa12fc38b18b9097658c8a3684b700044fd853714610096012800a84a725a40a38972846f2a5c5548171130108b651281bb140d087e4b8814712fd086e23482d681cf039c001420f898a149429f420d93122aec0c28aae8407036c030416d910e05b43fa8249053e171431b8451112105b64378289046e031c418827508c221bc1448237018e20c420d827509ee05b4069809715fe21e40d381f680c301845ea41fb82122ad201fcba3030212dc01f419d833a312a0f5c78b1052220c009888483c308b42ab41df9462285c0ad8a0883b3066c42d41b5883a15e2097c433036a0ab409741d585ba0b2a010c2f5004106ee1778020832f0d44010419386be00820c8c2ed0041062e1758020830f0ba4010418585ce00820bac2e5004105c6171802082b70b84010414785be0082099c2f1004104c61228174825f0f740c2404d809a083a020c3c5008100de24c80368193106c0644087810e272a092c18b080901b603680208233056c099801a8213132401040f78492050a062c0c50041019e0338321004103ce1ab802081db127c5ad40c5841a309c4ab82e714c902fe0ef81e081370c7c0c38020805f0c6c0978020805331bc0104011856a0082001c02f0022026c0088003049600ba001c00300220a040178c030232000c00880f704b6034c017829300520974625862d0c76148c2c188f51761026e0848002805f0044001802f01d902061de83f3077500be12e8265050e00a446d40118376000c12e8011023200bc05f825a805f00bc0cb8002805f09740dd81fb0846105c1304021804223dc454802f031223e2017c0210f75008e1b784d4804305c4144802104ee0a742e28637024a30f426e8aed0a16161c27b80d3179e025c589819b12362342010c0f3018a00841b18b9e804303cc0638171051200bc0988249053e170c56b817115ba241c00587c704920a7c2e286370b8616bc56b8161051203cc04d80a707de008c0bd808102020a0c29780570042139c0f581d5174e234c45c402f805e05c2062c0f3018e05c414480c5037a04c2062c01b04920a7c2e18ad702e20a24079890700160f5406284570336051a062c24902e20a2407980c500ba1f220b8c79901e605c43fd80c7024a064443584530b862b5c27d88b683231e6407981710ff6031c0928bd9114620e445a41719772171431b8451116905ae14e85c302ba064420d8b1d0b8a161c56b861702d620ca0a3c0f31222236c5c0890e827f092c0b8413589ba13bc19840f381ce03ca062c203018a10bc005413183362232082c42f020a091c09a4125908e0494098828705160204616882a818b2cf40628080824b215c09287e5049204fc14f4125828e04944158bd901020a1c098c19b10a5049621782770efa2b6c05488548113034c103408191c623ac451819a8007156c04081fb026209740148003024609d4501844f0326046412782648007156c59e82650262097413a808103f60a2c0148aff11b6049421880890005020604080290aa1020612e81d904ca04c4040802907ca17142c38287042a0cf45e781ab09ed02060ec813104a60e4412e826503760f942e185b90102048a0ecc131049e092c08c83f10375016e5c4805b1741024e0498270830f31a40c381d912d9083e2558b9a841b299c53482e312b5081e1258c0483ef09fc49086570a16081a0f7cb7103de2a0427a8a7e83df2dc40f784f314f907be2788b70805f1fbc017881a83b30b944c2418785e2061a0e4c303164106d61fe83fe825f06d4097821b075107164de894b0272272a0dac12f036a0bb416f896e836b25941738a88835309bc1064185830a306a0bec43504d607640e28b9682eb144402ac27708de083c02a85c4801b0a045df8095174200345c4416b885e05aa09fc5c50c6e1144429413d81b6006a034c41d027901561f785b680932f142a1402982fa00a40da81c88053097c133804900aa00a409f405582ea015400580250261012612f826704ea0a44034852f009201540fd8263005e0492024c00b04be012410f842f0b6206a2034c29104be09d41338293046a07bc034817500aa2ec400581fb020210bc0fb421f848a087a148c8e104cf099c148805504b90a46133823f00aa09920dac119048a01540da41a9848a06a209fc245027d05f6124824702fa0154124825c850b138c18b427384ee2c2a01bc30f006e0b1a0f7c1ef0975006e0f7801a84cf07bc428426583de1ee2131c1ef0f4109860f787d284b707bc3ee423783de226a117c1ef1215087e0f7887a83f707bc3c841c983de20620ddc1ef0f5d06d60f7880682fb07bc467414783de216209fc1ef107904c60f78784824b07bc3ec411983de1dca079c1ef0f95031611e81030516029c06240eb984a2ba2072c3e1074d038618d84570639031e20f8af3002102c6008802504a20384075800b03ea))) (q (q (ReplayFast.packedGroup 6 0xce0a38032814f049c0b88239190a0612021c0b9044a000c1aa80f3069209dc05e81070162006c09d888f051631ac2e18ad7189e002c0a0810f04ee02c400d8c6b0b862b5c145805d12260dbc053817b00a6040402188ec817b000c1aa827710b604ec447828b18d617142c38bcf017a20cc00581e300ba244a09dc00306aa0d2407980e710b609dc09e813b003606ac470813111da0684489413b8836057400183550e862ee412488fb0b8617142e389130b0e18dc2c185650262078c5e78c3d15da032400580c1013213d427084df0a1a0dac10780f70a7e04ec1d885fc827b05cc0a08127122604f413240b9869a08941ae84e3017219042b5822513f21e6a0c0c3710a0206020c2c22d047a062a0bac9c7139a05d44e4410f83460504087413383220614534813314d506160c3818514dd09060848a25143206144a640bf817e2af44c58185156107760ee8ba0841b0424106402f977a00ba11ec22d026609ba0f0c0fb03c1089e113823d030a263211ec175044d06464ad895902ea25720a3c291028e06444a34239831a05c40db4237861a0caa05fc0bf12e604cc5544233846e094c0c881851519089e559813312e9086e51881751445071e124824111cd033e1b780ce837b068c0988b42812729044a981bb1425003e07d838c801b28f451381751435001e11c8868800b00140498b3e800b06f40e3836f034604c40068405001e0b141138005000d06f61cd82c106560b0c2348493013500d60d181310069034615080d112c6051c4b640d1854206140c88a8680ff0344042807f02e20b14161821b0379077e209854281a3073c04281df178e05c4068808505ae096c06182510a390346042817103460dbc10b814501a1077e0e7808502e2077a0edc0a9014f029c45d41b5848a08ca023c4b5008d027e61781da800f04c40da800d000e027a117c1e30b890896112800306aa23f2112c35d069a1efa011c1a30045038e0d1804700aa038a0d0c287034108861b78216804704c4011421981f615620dec4d306de05140da40e7837a039a01fc03f01cd06d60da80e6842f2e8c073412f825e039a0c0c18101cd05f60be80e680d301a40734095812a039a070c0e101cd039607280e682ef05dc07342158a9a039a0f1c1e301cd082633280e683ff082407340198032039a0f3cadf01cd070662b80e6837f2dd407341b19702039a0d5cb6f01cd069629080e6834710cc0734197889a039a0c9c3d501cd06361f180e682e70f84073417187ba039a0a0c3db01cd04c620e80e6824f0f9c073412588be039a087c45901cd042e22a80e6820f107c07340fb886a039a063c055009a315205fc175030e260203cc079015900a618e8028815b2b540734093800a249203ac22f11fe1f04063884d0026240a037c193032e1ea202ac01d16450036141891c80071ef4001806f0f4e015409f877e800701543bf800d0f1a1ecc11f80fb024601543bf8275001a1e3461985c50516000c46d81e30f9d015603787a70006307400d82490502107c0b0800d0f1a0a2c21a80550f6607cc149861711b6048c3e7836f00a101be3de800d0f1a000c037877f018e006c03a87cf00aa1ecc30b8131031a048a021c04300ad01d63de8245001a1e3414588da80df00343c680750f7900363de800301261ecc5ec801b00de1e9c00681070efd01be00180930f662f6400d8b89024e002c14a82b107e21f3c037877e81270a5414380bf08362e2408080930f4e09e400d8c2900162c4c2de8bfc81270a54056801b18520494049800a815b000c14380bf047a042c0b985c50f9e078c056800a817f000c3bf80bf037a1e3205fc77f00ab015400580250c2e006a02ac2870432000c06380bf11b6006c3e7810300aa04c4285810f0f4d02b608387b3050e08f432580ad0f4d041e1f8813f0f4d02b620d8107050e02b40a0833d035631c2092c00317761dfc20d8bd901e21ecc3de8287047e0cf410a81a518e1024e11287ce80ef0074110407585162bfa029c28d18b501460498124809b12c4023c4cf003b06fc00e4033852e281a00ec1c10936098c15189df039a126424a8497099a11a400e8a7115262afc52e8033176616742d2804705ae085c4bd89b100ee01342a58a44808f098c1518495003a126426681cf0531007605b849b04c60a8c4ef81cd0932125c2668469090e011c16b8217176a099c0288053009a26b44d9801d1339014e52a8a5f14b60efc130404d809a25f4539807715860efc55c40518b4e2d040d1805314ea295453989ad13aa13440f3805114da0efc53b405383fe28aa023c49b04c6073424c8497099a011c2d38b41039e0aa2023c1cd04c6126426681cf00a6011c1534053853a2552023c2a100a625ac552804700ee12ac0d88237175e086415289d880a70a8402982d5171e01d410c823708da0f0c4a1817113ad0a961e1846c84c314d453041c184c60a8c24c84cd054a07042c8826115310a9615181cd04c60a92154c9df04ce087c5d982a794ce29a40b8895a854b126c4ef8499092e121c54c8a6314f200cc0d1859d0b4a02dc5a38ac5016a01344da42a3899a0d8a150ca8f12ee05c454f429985322a4a14eca5702e2296214ccaa302e225ea14bc94902e22852148c945030a2812131c4cd01e7065c07981930f99003e2348263001e2cd2141c93f0266) (ReplayFast.packedGroup 6 0x1e6080852f0526041c05d80f50802043c03c40d9821a036401940bb80ee0d8c05d405d821203cc512402780ba006c075824904ea0a2c01382690c220a6c48a822f122503ae06f88fc80bb03ac14582750836041421188d500ba04ec4908913024e002a075c0df017902ee07981fa813f09d456d401f8b0e02ea002c1ff06de04c400282d10076027c00f40d984ee03aa05fc4e301b1000e05f800282372b8c00140a38146000a07dc11b000500ce01980028027004c001409f81f6027a095c0fb04bd01de07d807680a303ec028406d80da000a089c113000504a607d81a880d303ec03441238312000a08bc1fd0005043e07d8164821b07c400141059072000a07ec5f1000503c62b4800281d72f7400140df91d2000a06dc8810005034607d888a818303ec0f240bb9856000a057c0fb185d02b658480028133026400140ab81f60f32054c0a9000502760558002812b0274001406b8176000a030c06b000501060608002805b0d54001402981f62e8414a81dd15a2072a012c0fb001200a410280af02d6146c0e5838a8007018400187bf0646105c0688123085a009400d8041005a039c3bd815d01d617f43e0836b01f604c40b18405052a2e8404888248083000c030841709c6178c31a821103a2025c056877a805b01843c5815f004a006c3df80d1024610b40018417064617ac2dc81990bfa1f040168bbb0f4a19cc08287b10a460ebc04a8040805b000c0308ad700361dec1f88285049a02243d2402580c21efc0688123085a000c20b8323044a0024012877b02ba09f40e8812b021a18d415987c10bd617f41b5821701a603c43d2818f0f6223843c5802d0f2d03460018061082e1efc191822501be1dec0e8812b0c6a0a14159815d00060c8c03080d301a21f0406d837d0eda17f41c884310f15037e0018061082e138c3df80df0f82143c2a1863d0bce084404b80ac81bf000c030841709c61efc05680970422179c31e8b2517761e92030c06100360924001807384b20a7a01acac9148a14cc5654005859e12d401a800480c303f447081f9000601cc20c80fd02f2045c1c8812309c601840a3810f04e5018607e88e1048618ec2f9800300e609d43da80df033a01843d180d3015d045e11f8003004e01ce07e88e101621de413b807281fb02c400180fd022e1dd2093c50b041103f6001841908a219042b580fd13f2049c00184510c8215ac4fc878708461e4a093c13f0f2901ce00184510c8215ac05880730eed045e3bb812d0f01043e11f82450f1223843d140f5828204a41e740ed85022d62017c02f1711032609880c88047064c01140eb84fa080a01cc1c7007103a60048158815f002405740e380121122068c1930441033e00481aa818b04c41d040bf9096062441a408783ce00640c982bf05ee2dec04340bd8162212400480bf018a034407180bd001603a41d3850b15da18d456b88fd085a0214067802911ca018c4f6888281d302f400588fd085a033c05e800b017e2394074888306fe051c46340e9817a002c4728527018a23f405f82bf026203ec0b18ba1038203d40a380010a9622ac04888c7043a13ac2888a48817b034406280bf000602c442480090416078c0d8822111ca164c18488fd017a271444140e381a2031405f800901c606c4183822081c7038c47280d1018a02fc004800b0a4e132c00081810a61038e05f88e10416220c005842f019d034605f80b11092034c07881ed0a22231a067c8e1110603140588849001204fc042824f118e22ac589828f02ad031609e80bf8162212447f8af1118e067c0698009015e23fc2878009021228c40758a36814f0e840728373001b003451a40838f6a210447488ee800b0d8c002407d810601f400f40a386de064c09b806d021200d40718984812b139c19181b8812703ec0d24087819e028a03fc0fb080901be0698094808f06b407d80e8808303ec62f403786320342019c1db022d00be62a8ba1168e0104048810b071100360a28036801300cc093818d02e2021c006807f009a01546368c5500110036019812700de0114006814d031a00bc02a804701d608cc0628535043d00be019812700de0114006802e810f01bc0228197001a049c1498077030a0634019814d024e01bc0cb829300ee00340228149094a2ef40e98133045602fc10385350a360832037c087001a049c03781270321021e0198127177900ce03f800d006607340a9407f801a049c03f8045010e024c0938238810f01fc022800d024e01be037895280ff049c006818d02e209040db8184801b052c006406f9482061c5104033824e05c403780450066029c2df824080df049c4a9806f0ac205dc13581bb190a2902037c127006628bc05385bf044d00de042803700fe2c8201bc363001a04bc01b8055021d00de006812f010e002a006c12702e22c840ad8045001a073c0a1400d82e2049c590815b008a05440a7818d006e2e0c0768175164200dc005800d094a084c0c580010a9607bc09a806f1451062e1d983ca82b702141b1807f024a02140e4818b02b5064602a804d0429062e0c68236806700cc0238184821f2c84087416b88f628ca0a3cb0f0279004e41f88e70026239209ec36300cf04c40c681be806b064c01a400580ce001404d413b851601740b54117911e02ac436410f8436285a05ec171022d)) (q (ReplayFast.packedGroup 6 0x3c00180090002148c003829504320d8c04281dd171a042c03f8b89022207340d6811904ba0e3c1bb40018012003c0008147001600440028125010a152c00e40118026000c0078001028e002c5c481110b6a276c001801918c9002e0018001002e2e32000c00100160d8c002400b8006003c00980090022276c23684e516f2006c5c48111010a007c26184b3039a14c408c850701a6008407f800b007a006400780030012004c5d080e913f600540da4019801a000c00c800e8043003c0048067060e0312005c00f001602f403a81af082208ec582401f8012004c4ed846d09ca006c2a58166803b0024006800300b62e84031857f016600bc0f4401b8026000c5c689db18c90066085802900fd005e00980030012003c0a380170216001400380851652018c63a81e8802f000c007800d028e2e240888295005201fc2da8377035a0862009c00f11c2000a004c009001d0046058800e801b058c001c003003e00343f680b103d5003600180bb003e0034413801f001a012c00f882d001b007c008816d17a2067c32080d30ad60032008c01f001e037c58e814710ed003600f80df163a21dc1f282070019003e001801a801b007c06f887e800f0014067808502622e8462a805f013600dc0f4803d039a038a002c00501e6288a002c0390006007c0048055009a31543f980b5015a1faa001c00701ce001c5d08003003200340028309012500160018019001a0afc0028173000e058c0498b8900ca0c1c0238091001e04ac1148118801b001c00180050056018c0088019001a004c00e80e0802700640018007000a0034049831502e6058c098808f016e005c053849d02cd003600980050032001c0b1800317120474006808f002d00360b98131014e003428c8371042d004e0038003000a00ac031801100320a540b1813701c203445c4808f0afe011c00b803b16f605ac07240058006001c0988137000a0a545d080c10396276c0ee4005800600640038137000a024c0b181bd010e2e840b581ca800b001c0018019026e0012008c00300d20062003c01f000e221400f8883024621a2003c249053e000c00c81730b8a18dc09881bf003e0d2400380b50512004404e80448023007c0cd888e8007007c001816d0042007c008800302da004c41481550a1e104c0b081df0c7617cc0138235004607cc077802d160a00cc005402d8006009c01180890021009e00f800302da143c0aa81df0c76159400880131052104c09b8049181a0424291806f003e143c0aa81df0c7a179c31d85f3110602e4140810708262c141c2800b07ee0dac0a08337091e02ac04b82d1025205bc03c8b308023007c001816d0a3601ec010887511060554209824704f60374111817f056201245e4887d0022002c2618523028200d41008b8b00ad008e00f824903850066079806d0072073c00c402184920082001c01301ce000c124802100e62172010cc391895000e00980e70006212200cc04312a5004e0098249053e17142c384f701aa035c0698019004205cc0098249053e17142c380f10b8e159431b85c304ea106c5e785491172078c04c850b00160394107802300c2010409c806b004e28c41838092804f17b42778533068a02040ea85d90e8606ca011c01304920a7c2e28587003200840b9841b0c6e22e428580e503c6002c064837308062f3c04b82750a92171c2b2858301ee040401184f50226029402c807d0389008e29f83b3023d00860098249053e17142c3863704ea106c27b854901a6004c124829f0b8a161c0508169017e081c20d8bcf034e020c04b828703ed006600f80130492028407980390042013402a802c8027007c06f8883004e007c06f8883052a0fc4463827f02c623ec47f8137000a004c0be81e08027007c09b88fb01be23fc44183f1118e001414a817304fe058c009854b003209b404582010966059a00cc01f11060a5413f81630031004e00f80df11060fc4463829504fe058c0098019811e09c2009c01f026e23ec06f88ff11060fc44638005001605a40f980310025001614a817304fe058c098836f0056008c0de812900a22b040fa803f00320afc15e804f000900661b78217019a0062027c163037a05cc15f82bd019601c4027403f82c60a5413f813100a22d1c5c6808d015e060c01f402d98aa05b2013c0c700710086124829f0b8e15942c185c90bbe042403680fb0146008429f83b30015007e0168053004e02a4218809f003d011602289b6803f006c05e8053004e025407e80db0aea095400f405380a6006c02e8077000602f2029c05300ba009c41a812d109102ee058801a808b2684022899e80f3058408a40778236009a02ec0b1003600b6013802d02f2014c08b8027015201744d58045134101760bc80b480a7009c05484310329010e4a48045129500e60848a41021228c4022805c806707cc00b82930a5e075c0908230804f009c019884b05160762019c0b1003602c40bc807900ee00e4019810d11ce040c02985930b2e165431b86250b76010c47e84e31822105c27e854304ae261a019c0b1007201e40bc846f0336170c56b803300a623b203bc07900ee2b5c2e180f900f201dc2c9863711fa138c20b8b730a8623240d3850b049603b203cc28b051e22b203bc29302f202d4627800b00ae139c06c817b00f2050408480771345) (ReplayFast.packedGroup 1 0x40018391001d00060018009001e003414a8ba100b600042918219000e2e941b18085000a00940614005801a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17261 : (runProg 6 (evenMask 217) (s17261,get4 s17261 0) p17261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h16 h22 h44 h56 h60 h62 h64 h80 h84 h86 h88 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u88 (R u86 (R u84 Z1228 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1238 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1239 84) 86) 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s17261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4974 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1323,(R (R Z7442 u16 16) u80 80),Z1323,Z1323⟩,(R u109 Z2319 109),Z3737⟩,⟨⟨Z182,Z5253,Z182,Z182⟩,⟨(R u93 Z1532 93),Z7723,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2518 113),(R Z4079 u96 96)⟩,⟨⟨Z512,(R (R Z5719 u96 96) u102 102),Z512,Z512⟩,Z1852,(R u113 Z2921 113),(R Z4436 u102 102)⟩,⟨⟨Z767,Z6861,Z767,Z767⟩,(R Z2157 u44 44),Z3427,(R (R Z4760 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5023 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1375,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1375,Z1375⟩,(R u109 Z2362 109),Z3826⟩,⟨⟨(R u86 Z290 86),(R Z5516 u87 87),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z7770,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2556 113),Z4139⟩,⟨⟨Z554,(R (R Z6110 u16 16) u80 80),Z554,Z554⟩,Z1870,(R (R Z2998 u124 124) u126 126),(R (R Z4518 u96 96) u102 102)⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R (R Z7075 u16 16) u44 44) u80 80),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,Z2183,Z3493,(R (R Z4821 u72 72) u87 87)⟩⟩,⟨⟨⟨Z88,Z5131,Z88,Z88⟩,⟨(R u60 Z1423 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R (R Z2456 u44 44) u64 64),Z3879⟩,⟨⟨Z366,(R (R Z5561 u87 87) u103 103),Z366,Z366⟩,⟨(R Z1759 u102 102),(R Z7811 u64 64),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u113 Z2617 113),Z4171⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z6630 u44 44),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1999,(R (R u60 (R Z3078 u44 44) 60) u64 64),Z4572⟩,⟨⟨(R u84 Z1025 84),(R (R Z7199 u16 16) u80 80),(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z2224,Z3613,(R (R Z4852 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5167 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u29 Z1483 29) u61 61),Z7610,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R Z2487 u80 80),(R Z4022 u72 72)⟩,⟨⟨Z483,Z5633,Z483,Z483⟩,Z1821,(R u62 (R u56 Z2745 56) 62),(R (R Z4378 u87 87) u96 96)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6840,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u56 Z2050 56),Z3320,Z4651⟩,⟨⟨(R u88 (R u86 Z1137 86) 88),(R (R Z7407 u16 16) u80 80),(R u88 (R u86 Z1137 86) 88),(R u88 (R u86 Z1137 86) 88)⟩,Z2279,Z3668,(R Z4907 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4991 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1343,(R (R (R Z7446 u16 16) u44 44) u80 80),Z1343,Z1343⟩,(R u45 Z2330 45),Z3756⟩,⟨⟨(R u1 Z195 1),(R Z5262 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1555 29),Z7735,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2525 49),(R Z4091 u103 103)⟩,⟨⟨Z529,(R Z5732 u96 96),Z529,Z529⟩,Z1857,(R u113 Z2934 113),Z4450⟩,⟨⟨(R Z774 u80 80),Z6871,(R Z774 u80 80),(R Z774 u80 80)⟩,Z2165,Z3454,(R Z4771 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5062 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1396,(R (R Z7464 u16 16) u80 80),Z1396,Z1396⟩,(R u45 Z2384 45),Z3858⟩,⟨⟨Z309,(R (R Z5532 u87 87) u96 96),Z309,Z309⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7774,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2579 49),(R Z4147 u96 96)⟩,⟨⟨Z558,(R (R Z6310 u16 16) u80 80),Z558,Z558⟩,(R (R Z1920 u102 102) u103 103),(R u127 Z3037 127),(R Z4527 u96 96)⟩,⟨⟨(R u86 Z926 86),(R (R Z7080 u16 16) u80 80),(R u86 Z926 86),(R u86 Z926 86)⟩,Z2187,Z3503,(R (R Z4830 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5139 u96 96) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u60 Z1432 60),(R (R Z7483 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z3983 u72 72)⟩,⟨⟨(R u1 Z408 1),(R (R Z5600 u96 96) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1763 u102 102),(R Z7818 u44 44),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u60 (R u56 Z2645 56) 60),Z4203⟩,⟨⟨Z595,(R (R Z6785 u16 16) u80 80),Z595,Z595⟩,Z2030,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z4595 u102 102)⟩,⟨⟨(R u84 Z1031 84),(R (R Z7299 u16 16) u80 80),(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z2236,Z3617,(R Z4861 u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z5224 u87 87) u96 96),Z141,Z141⟩,⟨(R u93 Z1489 93),Z7697,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2506 113),(R Z4031 u72 72)⟩,⟨⟨Z496,(R Z5658 u96 96),Z496,Z496⟩,Z1828,(R u56 Z2791 56),(R (R Z4390 u87 87) u103 103)⟩,⟨⟨Z671,Z6846,Z671,Z671⟩,(R (R (R Z2082 u72 72) u102 102) u120 120),Z3337,(R (R Z4737 u72 72) u87 87)⟩,⟨⟨(R Z1169 u24 24),(R (R Z7414 u16 16) u80 80),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2290,Z3677,Z4916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5003 u96 96) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1356,(R (R Z7451 u16 16) u80 80),Z1356,Z1356⟩,(R u45 Z2334 45),Z3761⟩,⟨⟨(R u65 Z233 65),(R Z5278 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1591 93),Z7742,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2531 49),Z4099⟩,⟨⟨Z539,(R Z5755 u102 102),Z539,Z539⟩,Z1861,(R u62 (R u60 Z2959 60) 62),(R Z4471 u96 96)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6940 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2174,Z3460,(R Z4779 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5066,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1409,(R (R (R Z7468 u16 16) u44 44) u80 80),Z1409,Z1409⟩,(R u45 Z2397 45),Z3866⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z5536 u87 87) u96 96),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7785,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2602 113),(R Z4156 u102 102)⟩,⟨⟨Z562,(R (R (R Z6321 u16 16) u44 44) u80 80),Z562,Z562⟩,Z1943,(R Z3049 u124 124),(R Z4535 u96 96)⟩,⟨⟨(R Z960 u20 20),Z7147,(R Z960 u20 20),(R Z960 u20 20)⟩,Z2208,Z3538,(R (R Z4838 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5143 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1453 84),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,Z2472,(R Z3998 u72 72)⟩,⟨⟨(R u65 Z447 65),(R Z5608 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1800,(R u49 Z2682 49),(R Z4218 u102 102)⟩,⟨⟨Z611,(R (R Z6791 u16 16) u80 80),Z611,Z611⟩,(R u56 Z2036 56),(R u127 Z3255 127),(R Z4602 u102 102)⟩,⟨⟨(R u84 Z1035 84),(R (R Z7305 u16 16) u80 80),(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z2240,Z3633,(R (R Z4870 u72 72) u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5229 u87 87),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u93 Z1499 93) u125 125),Z7707,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2510 113),Z4055⟩,⟨⟨Z501,(R Z5674 u102 102),Z501,Z501⟩,Z1837,(R u56 Z2843 56),(R Z4398 u87 87)⟩,⟨⟨(R Z719 u80 80),Z6853,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u109 Z2115 109),Z3357,(R Z4745 u72 72)⟩,⟨⟨(R u29 Z1261 29),(R (R Z7421 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u45 Z2298 45),Z3708,(R Z4928 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5007 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1360,(R (R Z7455 u16 16) u80 80),Z1360,Z1360⟩,(R u45 Z2338 45),Z3767⟩,⟨⟨Z249,(R Z5287 u103 103),Z249,Z249⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z7747 u64 64),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2551 113),Z4123⟩,⟨⟨Z547,(R Z5796 u102 102),Z547,Z547⟩,Z1866,(R (R Z2994 u124 124) u126 126),Z4487⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7017 u44 44),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2178,Z3465,(R (R Z4816 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5110 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1416,(R (R (R Z7472 u16 16) u44 44) u80 80),Z1416,Z1416⟩,(R u127 (R u109 Z2420 109) 127),Z3875⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z5546 u87 87),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1736,(R Z7799 u44 44),Z1736,Z1736⟩,(R u113 Z2613 113),Z4162⟩,⟨⟨Z567,(R (R Z6342 u16 16) u80 80),Z567,Z567⟩,Z1982,(R u60 Z3067 60),(R Z4559 u103 103)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z7169 u64 64),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,(R Z2212 u44 44),Z3572,(R Z4844 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5152,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1470 29),Z7597,(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2482,(R (R Z4014 u72 72) u102 102)⟩,⟨⟨Z471,(R Z5619 u102 102),Z471,Z471⟩,Z1815,(R u113 Z2726 113),Z4227⟩,⟨⟨(R Z616 u80 80),Z6830,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u56 Z2044 56),(R u127 (R Z3263 u125 125) 127),(R Z4627 u103 103)⟩,⟨⟨(R u93 (R u86 Z1077 86) 93),Z7362,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,Z2272,Z3644,(R (R Z4878 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z5240,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u29 Z1506 29),(R Z7711 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2514 113),Z4071⟩,⟨⟨Z506,(R (R Z5709 u96 96) u103 103),Z506,Z506⟩,Z1846,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z4426 u96 96)⟩,⟨⟨Z724,Z6857,Z724,Z724⟩,Z2136,Z3397,(R Z4756 u72 72)⟩,⟨⟨Z1304,(R (R Z7436 u16 16) u80 80),Z1304,Z1304⟩,(R (R u45 Z2312 45) u61 61),Z3719,(R (R Z4968 u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4980 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1327,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1327,Z1327⟩,(R u109 Z2322 109),Z3738⟩,⟨⟨(R u84 Z183 84),(R (R Z5259 u96 96) u102 102),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 (R u86 Z1534 86) 93),Z7730,(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,(R u113 Z2519 113),Z4084⟩,⟨⟨Z518,(R (R Z5725 u96 96) u103 103),Z518,Z518⟩,Z1853,(R u113 Z2927 113),Z4442⟩,⟨⟨Z768,(R Z6862 u64 64),Z768,Z768⟩,(R Z2158 u44 44),Z3434,(R Z4762 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5024 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1380,(R (R (R Z7461 u16 16) u44 44) u80 80),Z1380,Z1380⟩,(R (R Z2381 u102 102) u126 126),Z3827⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z5522 u87 87),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7771,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2557 113),Z4142⟩,⟨⟨Z555,(R (R Z6173 u16 16) u80 80),Z555,Z555⟩,(R u45 Z1873 45),Z2999,(R (R Z4519 u96 96) u102 102)⟩,⟨⟨(R Z907 u20 20),(R (R Z7076 u16 16) u80 80),(R Z907 u20 20),(R Z907 u20 20)⟩,Z2184,Z3495,(R Z4826 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5132,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1425,(R (R Z7480 u16 16) u80 80),Z1425,Z1425⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3881⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5589 u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1760 u102 102),Z7813,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2628,Z4172⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z6771,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,Z2000,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z4589 u102 102) u103 103)⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R Z7200 u16 16) u80 80),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,Z2225,Z3614,(R (R Z4853 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5173,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1484 93),(R Z7611 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2490 49),(R Z4023 u72 72)⟩,⟨⟨Z486,(R Z5653 u96 96),Z486,Z486⟩,Z1822,(R u62 (R u56 Z2748 56) 62),(R (R Z4379 u87 87) u96 96)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6841 u44 44),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),Z3323,Z4655⟩,⟨⟨(R u86 Z1146 86),(R (R Z7408 u16 16) u80 80),(R u86 Z1146 86),(R u86 Z1146 86)⟩,Z2281,Z3671,(R Z4910 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4993 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1349,(R (R Z7447 u16 16) u80 80),Z1349,Z1349⟩,(R u45 Z2331 45),Z3758⟩,⟨⟨(R u65 Z221 65),(R Z5263 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1556 29),Z7738,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2526 49),(R Z4092 u103 103)⟩,⟨⟨Z531,(R Z5733 u96 96),Z531,Z531⟩,Z1858,Z2946,Z4451⟩,⟨⟨Z776,Z6872,Z776,Z776⟩,Z2170,Z3455,(R (R Z4773 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5063,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1406,(R (R Z7465 u16 16) u80 80),Z1406,Z1406⟩,(R u45 Z2386 45),Z3859⟩,⟨⟨Z310,(R (R (R Z5533 u87 87) u96 96) u102 102),Z310,Z310⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7775 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2588 49),(R Z4148 u96 96)⟩,⟨⟨Z559,(R (R Z6313 u16 16) u80 80),Z559,Z559⟩,Z1936,(R u127 Z3038 127),(R Z4529 u96 96)⟩,⟨⟨Z936,(R (R (R Z7081 u16 16) u64 64) u80 80),Z936,Z936⟩,Z2188,Z3505,(R Z4831 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5140 u96 96) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1441 84),(R (R Z7484 u16 16) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,Z2466,(R Z3984 u72 72)⟩,⟨⟨(R u65 Z434 65),(R Z5601 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1788,(R Z7824 u44 44),Z1788,Z1788⟩,(R u84 Z2664 84),Z4206⟩,⟨⟨Z600,(R (R (R Z6786 u16 16) u44 44) u80 80),Z600,Z600⟩,Z2032,(R u127 Z3242 127),(R Z4596 u102 102)⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,Z2237,Z3618,(R Z4863 u72 72)⟩⟩,⟨⟨⟨Z146,(R Z5225 u87 87),Z146,Z146⟩,⟨(R u93 Z1490 93),Z7699,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2507 113),(R Z4032 u72 72)⟩,⟨⟨Z497,(R Z5663 u102 102),Z497,Z497⟩,Z1830,(R u56 Z2797 56),(R (R Z4392 u87 87) u103 103)⟩,⟨⟨(R Z694 u16 16),Z6848,(R Z694 u16 16),(R Z694 u16 16)⟩,Z2083,Z3339,(R Z4739 u72 72)⟩,⟨⟨(R Z1172 u24 24),(R (R Z7415 u16 16) u80 80),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z2291 u124 124),Z3680,(R Z4923 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5004 u96 96) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1357,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1357,Z1357⟩,(R u62 (R u45 Z2335 45) 62),Z3762⟩,⟨⟨(R u65 Z239 65),(R Z5279 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z7743,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u49 Z2532 49),Z4103⟩,⟨⟨Z543,(R (R Z5789 u102 102) u103 103),Z543,Z543⟩,Z1862,(R u60 Z2962 60),(R Z4478 u102 102)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6944 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2175,Z3462,(R (R Z4813 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5068,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1412,(R (R (R Z7469 u16 16) u44 44) u80 80),Z1412,Z1412⟩,(R u109 Z2409 109),Z3868⟩,⟨⟨(R (R (R Z349 u72 72) u87 87) u103 103),(R (R Z5537 u87 87) u96 96),(R (R (R Z349 u72 72) u87 87) u103 103),(R (R (R Z349 u72 72) u87 87) u103 103)⟩,⟨Z1712,(R Z7786 u64 64),Z1712,Z1712⟩,(R u113 Z2603 113),(R Z4158 u103 103)⟩,⟨⟨Z563,(R (R (R Z6322 u16 16) u44 44) u80 80),Z563,Z563⟩,Z1945,(R u60 Z3054 60),(R Z4536 u96 96)⟩,⟨⟨Z962,Z7148,Z962,Z962⟩,Z2209,Z3540,(R (R Z4840 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5148 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,Z2473,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨Z459,Z5610,Z459,Z459⟩,(R Z1812 u103 103),(R u113 Z2708 113),(R Z4219 u102 102)⟩,⟨⟨(R Z612 u80 80),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u56 Z2038 56),(R u127 (R Z3258 u125 125) 127),(R Z4603 u102 102)⟩,⟨⟨(R u84 Z1039 84),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u84 Z1039 84),(R u84 Z1039 84)⟩,Z2241,Z3637,(R (R Z4871 u72 72) u102 102)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5230 u87 87),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u29 Z1501 29),Z7708,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2511 113),Z4056⟩,⟨⟨Z502,(R Z5682 u103 103),Z502,Z502⟩,(R Z1839 u44 44),(R u56 Z2846 56),(R Z4402 u87 87)⟩,⟨⟨(R Z720 u80 80),Z6854,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u109 Z2116 109),Z3392,(R Z4746 u72 72)⟩,⟨⟨(R u93 Z1281 93),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2302 45),Z3710,(R Z4929 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5013 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1362,(R (R Z7456 u16 16) u80 80),Z1362,Z1362⟩,(R u62 (R u45 Z2339 45) 62),Z3773⟩,⟨⟨Z258,Z5293,Z258,Z258⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7748 u44 44),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2552 113),Z4124⟩,⟨⟨Z548,(R Z5818 u103 103),Z548,Z548⟩,Z1867,(R (R Z2995 u124 124) u126 126),Z4494⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7053 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2179,Z3467,(R (R (R Z4818 u72 72) u87 87) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5118 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u60 Z1417 60),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2421 109),Z3876⟩,⟨⟨Z354,(R (R (R Z5551 u87 87) u102 102) u103 103),Z354,Z354⟩,⟨Z1737,Z7805,Z1737,Z1737⟩,(R u113 Z2614 113),Z4163⟩,⟨⟨Z568,(R (R (R Z6346 u16 16) u64 64) u80 80),Z568,Z568⟩,Z1983,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z4560 u103 103)⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z7192 u16 16) u80 80),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,(R Z2213 u44 44),Z3575,(R (R Z4849 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5157 u102 102) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1473 29),(R Z7605 u44 44),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R Z2483 u80 80),(R (R Z4015 u72 72) u102 102)⟩,⟨⟨Z472,(R Z5620 u102 102),Z472,Z472⟩,(R Z1817 u103 103),(R Z2731 u125 125),Z4235⟩,⟨⟨(R Z617 u80 80),Z6831,(R Z617 u80 80),(R Z617 u80 80)⟩,Z2045,(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R Z4628 u103 103)⟩,⟨⟨(R u93 Z1088 93),(R (R Z7382 u44 44) u64 64),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z2273,Z3651,(R Z4883 u72 72)⟩⟩,⟨⟨⟨Z176,Z5242,Z176,Z176⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7717 u44 44) u64 64),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2515 113),Z4074⟩,⟨⟨Z507,(R Z5712 u96 96),Z507,Z507⟩,Z1847,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z4427 u96 96)⟩,⟨⟨(R Z745 u16 16),Z6858,(R Z745 u16 16),(R Z745 u16 16)⟩,Z2144,Z3412,(R (R Z4757 u72 72) u96 96)⟩,⟨⟨Z1307,(R (R (R Z7437 u16 16) u44 44) u80 80),Z1307,Z1307⟩,(R u109 Z2313 109),Z3721,(R Z4969 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4982 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1330,(R (R Z7444 u16 16) u80 80),Z1330,Z1330⟩,(R (R u109 Z2328 109) u125 125),Z3739⟩,⟨⟨(R u84 Z187 84),(R (R Z5260 u96 96) u103 103),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1553,Z7733,Z1553,Z1553⟩,(R u113 Z2521 113),(R Z4087 u102 102)⟩,⟨⟨Z519,(R (R Z5726 u96 96) u103 103),Z519,Z519⟩,Z1855,(R u113 Z2928 113),Z4446⟩,⟨⟨(R Z772 u80 80),(R Z6863 u44 44),(R Z772 u80 80),(R Z772 u80 80)⟩,(R Z2159 u44 44),Z3451,(R Z4763 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5037,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1381,(R (R Z7462 u16 16) u80 80),Z1381,Z1381⟩,Z2382,Z3829⟩,⟨⟨Z300,(R Z5526 u87 87),Z300,Z300⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7772,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2558 113),Z4143⟩,⟨⟨Z556,(R (R Z6234 u16 16) u80 80),Z556,Z556⟩,Z1894,(R u60 Z3007 60),(R (R Z4522 u96 96) u103 103)⟩,⟨⟨(R Z908 u22 22),(R (R Z7077 u16 16) u80 80),(R Z908 u22 22),(R Z908 u22 22)⟩,Z2185,Z3498,(R (R Z4827 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5133,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u60 Z1426 60),(R (R Z7481 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R (R Z2459 u16 16) u64 64),(R Z3978 u72 72)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5593,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1761 u102 102),(R Z7814 u64 64),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u60 (R u56 Z2633 56) 60),(R Z4198 u87 87)⟩,⟨⟨Z593,(R (R Z6783 u16 16) u80 80),Z593,Z593⟩,Z2001,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z4591 u102 102) u103 103)⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R Z7294 u16 16) u80 80),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,Z2231,Z3615,(R (R Z4854 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5178,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1485 93),Z7688,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2497 49),(R Z4024 u72 72)⟩,⟨⟨Z488,(R (R Z5654 u96 96) u102 102),Z488,Z488⟩,Z1824,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z4386 u87 87) u102 102)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6842,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),Z3333,Z4656⟩,⟨⟨Z1160,(R (R Z7409 u16 16) u80 80),Z1160,Z1160⟩,Z2283,Z3672,Z4911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4994 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1354,(R (R Z7448 u16 16) u80 80),Z1354,Z1354⟩,(R u62 (R u45 Z2332 45) 62),Z3759⟩,⟨⟨(R u65 Z227 65),(R Z5268 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1565 29),Z7739,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2529 49),Z4094⟩,⟨⟨Z533,(R Z5738 u96 96),Z533,Z533⟩,Z1859,(R u62 (R u60 Z2947 60) 62),Z4452⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6873 u64 64),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2171,Z3456,(R (R Z4775 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5064 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1407,(R (R Z7466 u16 16) u80 80),Z1407,Z1407⟩,(R u45 Z2393 45),Z3860⟩,⟨⟨Z314,(R (R (R Z5534 u87 87) u96 96) u103 103),Z314,Z314⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7776 u44 44),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2590 49),(R Z4154 u102 102)⟩,⟨⟨Z560,(R (R Z6314 u16 16) u80 80),Z560,Z560⟩,Z1937,(R u127 Z3042 127),(R Z4531 u96 96)⟩,⟨⟨(R Z957 u20 20),Z7120,(R Z957 u20 20),(R Z957 u20 20)⟩,Z2189,Z3506,(R Z4832 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5141 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1442,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1442,Z1442⟩,Z2467,(R (R Z3994 u72 72) u87 87)⟩,⟨⟨(R u65 Z440 65),(R Z5602 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1789,(R u84 Z2670 84),(R Z4210 u96 96)⟩,⟨⟨Z601,(R (R Z6787 u16 16) u80 80),Z601,Z601⟩,(R u56 Z2033 56),(R u127 Z3243 127),(R Z4597 u102 102)⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R (R Z7301 u16 16) u80 80),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,Z2238,Z3619,(R (R (R Z4868 u72 72) u102 102) u103 103)⟩⟩,⟨⟨⟨Z159,(R (R Z5226 u87 87) u102 102),Z159,Z159⟩,⟨(R u93 Z1493 93),(R Z7705 u44 44),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2508 113),Z4050⟩,⟨⟨Z498,(R (R Z5672 u102 102) u103 103),Z498,Z498⟩,Z1831,(R (R (R Z2836 u87 87) u103 103) u120 120),(R Z4394 u87 87)⟩,⟨⟨(R Z695 u16 16),(R Z6849 u44 44),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u45 Z2084 45),Z3351,(R (R Z4740 u72 72) u96 96)⟩,⟨⟨(R Z1173 u24 24),(R (R (R Z7416 u16 16) u44 44) u80 80),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R Z2293 u124 124),Z3684,(R Z4926 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5005 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1358,(R (R Z7453 u16 16) u80 80),Z1358,Z1358⟩,(R u45 Z2336 45),Z3763⟩,⟨⟨Z244,(R Z5280 u102 102),Z244,Z244⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7745,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2549 113),Z4104⟩,⟨⟨Z544,(R (R Z5790 u102 102) u103 103),Z544,Z544⟩,Z1863,(R u62 Z2965 62),(R Z4479 u102 102)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6994 u44 44),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2176,Z3463,(R (R Z4814 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5104 u87 87) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1413,(R (R (R Z7470 u16 16) u44 44) u80 80),Z1413,Z1413⟩,(R u127 (R u109 Z2411 109) 127),Z3873⟩,⟨⟨(R (R (R Z350 u72 72) u87 87) u103 103),(R (R Z5542 u87 87) u102 102),(R (R (R Z350 u72 72) u87 87) u103 103),(R (R (R Z350 u72 72) u87 87) u103 103)⟩,⟨Z1723,(R Z7797 u44 44),Z1723,Z1723⟩,(R u113 Z2604 113),(R Z4159 u103 103)⟩,⟨⟨Z564,(R (R Z6326 u16 16) u80 80),Z564,Z564⟩,Z1946,(R u60 Z3056 60),(R Z4555 u102 102)⟩,⟨⟨(R u84 Z970 84),(R Z7151 u64 64),(R u84 Z970 84),(R u84 Z970 84)⟩,(R Z2210 u44 44),Z3542,(R Z4842 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5149 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1468 29),Z7580,(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2475,(R (R Z4007 u72 72) u96 96)⟩,⟨⟨Z460,(R (R Z5617 u102 102) u103 103),Z460,Z460⟩,(R Z1813 u103 103),(R u113 Z2713 113),(R Z4222 u103 103)⟩,⟨⟨(R Z613 u80 80),Z6810,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u56 Z2040 56),(R u127 (R Z3260 u125 125) 127),(R Z4604 u102 102)⟩,⟨⟨Z1042,Z7345,Z1042,Z1042⟩,Z2269,Z3639,(R (R Z4876 u72 72) u103 103)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5236 u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u29 Z1503 29),Z7709,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2512 113),(R Z4066 u87 87)⟩,⟨⟨Z503,Z5688,Z503,Z503⟩,(R Z1843 u44 44),(R u56 Z2852 56),Z4422⟩,⟨⟨(R Z721 u80 80),(R Z6855 u64 64),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u109 Z2122 109),Z3393,(R Z4751 u72 72)⟩,⟨⟨(R u93 Z1286 93),(R (R Z7434 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2303 45),Z3716,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5021 u102 102) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1368,(R (R Z7458 u16 16) u80 80),Z1368,Z1368⟩,(R u109 Z2356 109),Z3774⟩,⟨⟨Z262,(R (R Z5510 u87 87) u96 96),Z262,Z262⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z7749 u44 44),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2553 113),(R Z4134 u87 87)⟩,⟨⟨Z550,(R Z6002 u44 44),Z550,Z550⟩,Z1868,(R Z2996 u124 124),Z4496⟩,⟨⟨(R (R Z904 u20 20) u22 22),Z7060,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,Z2180,Z3488,(R (R Z4819 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5122,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1419,(R (R Z7474 u16 16) u80 80),Z1419,Z1419⟩,(R u127 (R u109 Z2424 109) 127),Z3877⟩,⟨⟨Z357,(R (R Z5552 u87 87) u102 102),Z357,Z357⟩,⟨Z1752,Z7806,Z1752,Z1752⟩,(R u113 Z2615 113),Z4166⟩,⟨⟨Z573,Z6589,Z573,Z573⟩,Z1984,(R (R u60 (R Z3075 u44 44) 60) u64 64),Z4564⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,(R Z2214 u44 44),Z3579,(R (R (R Z4850 u72 72) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5158 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1475 29),Z7607,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R Z2484 u80 80),(R (R Z4019 u72 72) u103 103)⟩,⟨⟨Z475,(R Z5627 u103 103),Z475,Z475⟩,Z1818,Z2734,(R Z4370 u87 87)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6833,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u56 Z2046 56),Z3317,(R Z4631 u103 103)⟩,⟨⟨(R u86 Z1127 86),(R (R Z7400 u16 16) u80 80),(R u86 Z1127 86),(R u86 Z1127 86)⟩,Z2275,Z3652,(R Z4884 u72 72)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z5247 u96 96),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z7718,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 Z2516 113),Z4075⟩,⟨⟨Z509,(R (R (R Z5717 u96 96) u102 102) u103 103),Z509,Z509⟩,Z1848,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z4434 u102 102)⟩,⟨⟨(R Z747 u16 16),Z6859,(R Z747 u16 16),(R Z747 u16 16)⟩,Z2145,Z3417,(R Z4758 u72 72)⟩,⟨⟨Z1321,(R (R Z7438 u16 16) u80 80),Z1321,Z1321⟩,(R u109 Z2314 109),Z3733,(R (R Z4970 u87 87) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4986,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1341,(R (R Z7445 u16 16) u80 80),Z1341,Z1341⟩,Z2329,Z3741⟩,⟨⟨(R Z189 u72 72),(R Z5261 u96 96),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u29 Z1554 29),(R Z7734 u44 44),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2522,(R Z4088 u102 102)⟩,⟨⟨Z522,(R (R Z5727 u96 96) u103 103),Z522,Z522⟩,Z1856,(R u113 Z2933 113),Z4447⟩,⟨⟨(R Z773 u80 80),(R (R Z6868 u44 44) u64 64),(R Z773 u80 80),(R Z773 u80 80)⟩,(R Z2162 u44 44),Z3452,(R (R Z4770 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5059 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1383,(R (R Z7463 u16 16) u80 80),Z1383,Z1383⟩,(R u45 Z2383 45),Z3830⟩,⟨⟨Z308,(R Z5527 u87 87),Z308,Z308⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7773,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2578 49),(R Z4146 u96 96)⟩,⟨⟨Z557,(R (R Z6309 u16 16) u80 80),Z557,Z557⟩,(R u109 Z1917 109),(R u60 Z3009 60),(R (R Z4523 u96 96) u103 103)⟩,⟨⟨(R u86 (R u84 Z920 84) 86),(R (R Z7078 u16 16) u80 80),(R u86 (R u84 Z920 84) 86),(R u86 (R u84 Z920 84) 86)⟩,Z2186,Z3500,(R (R Z4829 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5138 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u60 Z1429 60),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z3982 u72 72)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5599 u96 96) u102 102),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1762,(R Z7816 u64 64),Z1762,Z1762⟩,(R u60 (R u56 Z2639 56) 60),Z4202⟩,⟨⟨Z594,(R (R Z6784 u16 16) u80 80),Z594,Z594⟩,Z2003,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z4592 u102 102) u103 103)⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R Z7298 u16 16) u80 80),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,Z2235,Z3616,(R (R Z4860 u72 72) u103 103)⟩⟩,⟨⟨⟨Z139,(R Z5222 u87 87),Z139,Z139⟩,⟨(R u93 Z1486 93),Z7689,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2505 49),(R Z4027 u72 72)⟩,⟨⟨Z492,(R (R Z5655 u96 96) u103 103),Z492,Z492⟩,Z1825,Z2787,(R (R Z4387 u87 87) u102 102)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6845,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),Z3335,Z4675⟩,⟨⟨Z1167,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1167,Z1167⟩,Z2286,Z3675,(R Z4912 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4997,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1355,(R (R Z7450 u16 16) u80 80),Z1355,Z1355⟩,(R u45 Z2333 45),Z3760⟩,⟨⟨(R u65 Z232 65),(R (R Z5277 u102 102) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1567 29),(R Z7741 u44 44),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2530 49),Z4095⟩,⟨⟨Z536,(R Z5754 u102 102),Z536,Z536⟩,Z1860,(R u62 (R u60 Z2958 60) 62),(R Z4470 u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6936 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2172,Z3458,(R Z4778 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5065 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1408,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1408,Z1408⟩,(R u45 Z2395 45),Z3861⟩,⟨⟨Z320,(R (R Z5535 u87 87) u96 96),Z320,Z320⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7784,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2591 49),(R Z4155 u102 102)⟩,⟨⟨Z561,(R (R Z6318 u16 16) u80 80),Z561,Z561⟩,Z1940,(R u127 Z3044 127),(R Z4534 u96 96)⟩,⟨⟨(R Z959 u20 20),(R Z7127 u64 64),(R Z959 u20 20),(R Z959 u20 20)⟩,Z2203,Z3536,(R Z4833 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5142 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1447 84),(R (R Z7486 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,Z2469,(R (R Z3996 u72 72) u87 87)⟩,⟨⟨(R u65 Z441 65),(R Z5603 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1799,(R (R Z2675 u120 120) u124 124),(R Z4211 u96 96)⟩,⟨⟨Z606,(R (R Z6790 u16 16) u80 80),Z606,Z606⟩,Z2034,(R u127 Z3244 127),(R Z4599 u102 102)⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R Z7303 u16 16) u80 80),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,Z2239,Z3620,(R (R Z4869 u72 72) u102 102)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5228 u87 87),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1496 93),Z7706,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2509 113),Z4054⟩,⟨⟨Z499,(R Z5673 u102 102),Z499,Z499⟩,Z1834,(R u56 Z2841 56),(R Z4395 u87 87)⟩,⟨⟨(R Z718 u80 80),Z6850,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u109 Z2110 109),Z3352,(R (R Z4742 u72 72) u102 102)⟩,⟨⟨(R u29 Z1255 29),(R (R Z7419 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2297 45),Z3707,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5006 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1359,(R (R (R Z7454 u16 16) u44 44) u80 80),Z1359,Z1359⟩,(R u62 (R u45 Z2337 45) 62),Z3764⟩,⟨⟨Z247,(R Z5285 u103 103),Z247,Z247⟩,⟨(R (R Z1627 u16 16) u24 24),Z7746,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2550 113),Z4122⟩,⟨⟨Z545,(R (R Z5791 u102 102) u103 103),Z545,Z545⟩,Z1865,(R (R Z2993 u124 124) u126 126),(R Z4483 u103 103)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7009 u44 44),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2177,Z3464,(R (R (R Z4815 u72 72) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5109 u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1414,(R (R (R Z7471 u16 16) u44 44) u80 80),Z1414,Z1414⟩,(R u109 Z2412 109),Z3874⟩,⟨⟨(R (R (R Z351 u72 72) u87 87) u103 103),(R (R Z5543 u87 87) u103 103),(R (R (R Z351 u72 72) u87 87) u103 103),(R (R (R Z351 u72 72) u87 87) u103 103)⟩,⟨Z1735,(R Z7798 u44 44),Z1735,Z1735⟩,(R u113 Z2612 113),(R Z4160 u103 103)⟩,⟨⟨Z565,(R (R Z6330 u16 16) u80 80),Z565,Z565⟩,Z1948,(R u60 Z3061 60),(R Z4556 u102 102)⟩,⟨⟨(R Z988 u87 87),(R (R Z7157 u44 44) u64 64),(R Z988 u87 87),(R Z988 u87 87)⟩,(R Z2211 u44 44),Z3566,(R Z4843 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5151,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1469 29),Z7589,(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2478,(R (R Z4008 u72 72) u96 96)⟩,⟨⟨Z470,(R Z5618 u102 102),Z470,Z470⟩,(R Z1814 u103 103),(R u113 Z2719 113),Z4226⟩,⟨⟨Z615,Z6829,Z615,Z615⟩,(R u56 Z2042 56),(R u127 (R Z3261 u125 125) 127),(R Z4623 u103 103)⟩,⟨⟨(R u93 (R u86 Z1076 86) 93),Z7354,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,Z2270,Z3642,(R (R Z4877 u72 72) u103 103)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z5238 u102 102),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z7710,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2513 113),Z4070⟩,⟨⟨Z504,(R (R Z5708 u96 96) u102 102),Z504,Z504⟩,Z1845,(R u56 (R Z2863 u24 24) 56),Z4423⟩,⟨⟨Z722,(R Z6856 u44 44),Z722,Z722⟩,Z2133,Z3395,(R (R Z4754 u72 72) u87 87)⟩,⟨⟨(R u93 Z1287 93),(R (R Z7435 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2306 45),Z3718,(R Z4967 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5022 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1369,(R (R Z7459 u16 16) u80 80),Z1369,Z1369⟩,(R u109 Z2359 109),Z3823⟩,⟨⟨(R u86 Z281 86),(R (R Z5512 u87 87) u102 102),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z7769 u44 44),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2554 113),Z4138⟩,⟨⟨Z551,(R (R Z6042 u16 16) u80 80),Z551,Z551⟩,Z1869,(R Z2997 u126 126),(R Z4515 u96 96)⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R (R Z7074 u16 16) u80 80),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,Z2182,Z3489,(R (R Z4820 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5127 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u60 Z1420 60),(R (R Z7477 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,Z2435,Z3878⟩,⟨⟨Z360,(R (R Z5553 u87 87) u102 102),Z360,Z360⟩,⟨Z1753,Z7809,Z1753,Z1753⟩,(R u113 Z2616 113),Z4170⟩,⟨⟨Z579,(R Z6602 u44 44),Z579,Z579⟩,Z1998,(R (R u60 (R Z3077 u44 44) 60) u64 64),Z4568⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z7196 u16 16) u80 80),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,Z2223,Z3589,(R (R (R Z4851 u72 72) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5159 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1477 29),Z7609,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R Z2486 u80 80),(R (R Z4020 u72 72) u103 103)⟩,⟨⟨Z478,Z5632,Z478,Z478⟩,Z1819,(R u62 (R u56 Z2736 56) 62),(R Z4374 u87 87)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6839,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u56 Z2049 56),Z3319,(R Z4632 u103 103)⟩,⟨⟨(R u88 (R u86 Z1133 86) 88),(R (R Z7403 u16 16) u80 80),(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,Z2277,Z3656,(R Z4889 u72 72)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5249 u102 102),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 (R u86 Z1531 86) 93),Z7719,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,(R u113 Z2517 113),(R Z4078 u96 96)⟩,⟨⟨Z510,(R (R Z5718 u96 96) u102 102),Z510,Z510⟩,Z1849,(R u49 Z2895 49),(R Z4435 u102 102)⟩,⟨⟨(R Z748 u16 16),Z6860,(R Z748 u16 16),(R Z748 u16 16)⟩,Z2156,Z3422,(R (R Z4759 u72 72) u102 102)⟩,⟨⟨Z1322,(R (R Z7440 u16 16) u80 80),Z1322,Z1322⟩,(R u109 Z2318 109),Z3735,(R Z4973 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17261 ok17261)
