import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s34478 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 7305658340891777351716) (lf 57349)) (node (lf 92919941079177) (lf 1135043456478969976) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575395639430) (lf 7896071254737473241142) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 639588116658765836) (lf 1908841) (lf 1908841))) (node (node (lf 7305658333200028598407) (lf 3244397) (lf 1098969576328593446) (lf 7305658333200028598407)) (node (lf 105015240155303) (lf 1135017065582231568) (lf 105015240155303) (lf 105015240155303)) (node (lf 7449665551) (lf 114359612276744) (lf 7449665551) (lf 7449665551)) (node (lf 111830139851395719213236274) (lf 82472901722126) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 95667109314694) (lf 123158389325840) (lf 129756332163180) (lf 95667109314694)) (node (lf 93696104730989123407855638) (lf 7896161319033439420456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 96768164585510) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66528440393833) (lf 130851414065166) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 303139) (lf 1135006073083625524) (lf 8707908145663846449220) (lf 303139)) (node (lf 1564735) (lf 7822230230848925761582) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 639585917635510280) (lf 942181) (lf 942181)) (node (lf 3178765) (lf 8560027923010472411158) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3260743) (lf 882795691481956388) (lf 1204363)) (node (lf 3154485291) (lf 819749693805658128) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 9298276005921082507318) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425576) (lf 882802293383659532) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13490004101) (lf 3342711) (lf 9002902911963730853926) (lf 13490004101)) (node (lf 97318524526761) (lf 6641602578033813061672) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150867) (lf 85221547114508) (lf 14430150867) (lf 14430150867)) (node (lf 112434676557187077582389332) (lf 8560036925811680657422) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1220629) (lf 1008898686447255592) (lf 1108019660563857524) (lf 1220629)) (node (lf 66524279136309) (lf 9297942734051098345516) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900407449987498056) (lf 129754184507500) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905708437736) (lf 90169885884436) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88255274414894044026257412) (lf 900825483422752832) (lf 9003056051943247773766) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 8265006131814288850990) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 90169080578056) (lf 1990891) (lf 1990891)) (node (lf 3277079) (lf 114361021677590) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 9076689887159191650340) (lf 4630814725)) (node (lf 11068532857727317475340) (lf 1008901980485435408) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 630859) (lf 9150548936441364922432) (lf 630859) (lf 630859)) (node (lf 8389501005) (lf 1044949472155336716) (lf 8389501005) (lf 8389501005))) (node (node (lf 1140957189) (lf 94560953065488) (lf 9076843010646034153510) (lf 1140957189)) (node (lf 16308936883) (lf 8264925063722461151272) (lf 16308936883) (lf 16308936883)) (node (lf 117112149942421) (lf 1071941932995690510) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641074869) (lf 891790796243009550) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 5838659591) (lf 954857684640227372) (lf 13959364664) (lf 5838659591)) (node (lf 516139) (lf 9150404810258172526636) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 1071964473856475204) (lf 1663131) (lf 1663131)) (node (lf 139104597278908) (lf 882786895388934164) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 30239724199943) (lf 954873085252239432) (lf 15839395948) (lf 30239724199943)) (node (lf 1613893) (lf 9298122879135705120814) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 11812274184) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 936856484699471894) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543626759) (lf 3318163) (lf 882802295128490022) (lf 1543626759)) (node (lf 8707655931444491223180) (lf 963870381587218448) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 9150593979034708475980) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413527748780) (lf 666610816082149390) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1140973579) (lf 109962102112272) (lf 114362364067908) (lf 1140973579)) (node (lf 134702859460757) (lf 7527136365566029725736) (lf 134702859460757) (lf 134702859460757)) (node (lf 47834326425623) (lf 882790749182656534) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130803) (lf 8560181040999756775438) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269907) (lf 963865983540641827) (lf 1108019656671526968) (lf 1269907)) (node (lf 4362575925) (lf 8265060173910305767468) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 130852286480472) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 1098992668220751892) (lf 3285391) (lf 3285391))) (node (node (lf 8486322021408760414342) (lf 963886879429279828) (lf 134155988795496) (lf 8486322021408760414342)) (node (lf 8412634141899923931268) (lf 7527172400960118521908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 1044949471886901256) (lf 7986864231) (lf 7986864231)) (node (lf 3506477) (lf 1044917583902081046) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548871) (lf 3473729) (lf 8707610890496253411364) (lf 548871)) (node (lf 128104447402121) (lf 810740295393411088) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 7822320307239519846454) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032745) (lf 8707529812508821061644) (lf 8121032745) (lf 8121032745))) (node (node (lf 22541129293829) (lf 3457393) (lf 936856485773213734) (lf 22541129293829)) (node (lf 131404458762415) (lf 1117004865827602448) (lf 131404458762415) (lf 131404458762415)) (node (lf 183625824387086) (lf 1071941932593037320) (lf 183625824387086) (lf 183625824387086)) (node (lf 16577880275) (lf 7305649321597894688782) (lf 16577880275) (lf 16577880275))) (node (node (lf 149534722342924) (lf 138546786885648) (lf 1704112) (lf 149534722342924)) (node (lf 100617327796375) (lf 8265105207707556298792) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603593) (lf 114360350629926) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528440295481) (lf 7231799298206673846292) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1351843) (lf 864791188510081078) (lf 130855037943876) (lf 1351843)) (node (lf 4228309039) (lf 9297969756748374245422) (lf 4228309039) (lf 4228309039)) (node (lf 942187) (lf 81372987424776) (lf 942187) (lf 942187)) (node (lf 3408145) (lf 747680005273993238) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597587) (lf 3457353) (lf 1062939679261130788) (lf 1597587)) (node (lf 11745468587) (lf 954857684640038928) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 8265042170506912530496) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020815994978472) (lf 882782497342423052) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1006739467) (lf 3219847) (lf 1062963872409681958) (lf 1006739467)) (node (lf 864788446912544936) (lf 7527046293573482151976) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430134419) (lf 1107970729880502284) (lf 14430134419) (lf 14430134419)) (node (lf 112434676557187076642734132) (lf 91268994875406) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5704425477) (lf 783720904101576748) (lf 114362363183160) (lf 5704425477)) (node (lf 35737953542185) (lf 7527082324569524437036) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007709) (lf 13959913528) (lf 1007709) (lf 1007709)) (node (lf 16712106216) (lf 7305658332095684329492) (lf 16712106216) (lf 16712106216))) (node (node (lf 125906229502117) (lf 954868685058244672) (lf 134153707094086) (lf 125906229502117)) (node (lf 12953575601) (lf 9150485876150976970798) (lf 12953575601) (lf 12953575601)) (node (lf 1990819) (lf 747672310840082440) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 1071953478404653078) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 1062939679261392932) (lf 13221568645)) (node (lf 97318390292621) (lf 864790088797028368) (lf 97318390292621) (lf 97318390292621)) (node (lf 1053954476615417994) (lf 7822338331533634011208) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110016824868412175078228012) (lf 1062926485121859596) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3020005381) (lf 95660598910992) (lf 135251071254566) (lf 3020005381)) (node (lf 1482805) (lf 7084360464600666636328) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 738675560972320788) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 1098956382189060110) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14429642899) (lf 1008900880973791267) (lf 127550328864824) (lf 14429642899)) (node (lf 1564861) (lf 7822284272944942678060) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 1044943975603830854) (lf 6510321741) (lf 6510321741)) (node (lf 16577847487) (lf 1044916484390191124) (lf 16577847487) (lf 16577847487))) (node (node (lf 88859811084653856798556166) (lf 1117002671837872200) (lf 1062977062656868440) (lf 88859811084653856798556166)) (node (lf 97926090784102505085681668) (lf 7379517383576880857140) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 7305793433487435923464) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 107762206408726) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764917767) (lf 3473761) (lf 1044931881714122790) (lf 4764917767)) (node (lf 1433647) (lf 900825483422728208) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 9150593984532266614870) (lf 130306155323533) (lf 130306155323533)) (node (lf 909359) (lf 6124994650483552600078) (lf 909359) (lf 909359))) (node (node (lf 139279) (lf 112161125400592) (lf 1071964475265761348) (lf 139279)) (node (lf 1098981675319574676) (lf 9150449844055423057960) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12618104419557713788950) (lf 10403102742) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712130775) (lf 108861181181966) (lf 16712130775) (lf 16712130775))) (node (node (lf 156134677839884) (lf 819754099167117364) (lf 8560181070686570725444) (lf 156134677839884)) (node (lf 4094074925) (lf 8265096202707324796972) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 15570526312) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 9932832788) (lf 3350935) (lf 3350935))) (node (node (lf 22542605918217) (lf 1117009268907638868) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839069255) (lf 7822338320538517733428) (lf 5839069255) (lf 5839069255)) (node (lf 7986798631) (lf 1062924286098604040) (lf 7986798631) (lf 7986798631)) (node (lf 3522863) (lf 10067050518) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 96768029556772) (lf 1138821)) (node (lf 128104984289417) (lf 918826688060915728) (lf 128104984289417) (lf 128104984289417)) (node (lf 57730333745221) (lf 7822338321638029361206) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835915977) (lf 738667308461096972) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9740205138888510980100) (lf 3506547) (lf 8781532975879558823974) (lf 9740205138888510980100)) (node (lf 105015105872015) (lf 1117009263874179088) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027423944) (lf 698139315498287116) (lf 14027423944) (lf 14027423944)) (node (lf 66528306159701) (lf 9076536752677232869390) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5570224147) (lf 774711505823563816) (lf 134152230699096) (lf 5570224147)) (node (lf 135801968320663) (lf 6641611587432091074604) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882121) (lf 1071947981182058534) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528305946681) (lf 8559964871516177481748) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1351717) (lf 963870386754863158) (lf 1044949476047650886) (lf 1351717)) (node (lf 12953575599) (lf 7822239238048180518958) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 8707538817509052563464) (lf 1925349) (lf 1925349)) (node (lf 3358995) (lf 747680007421476886) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 8560172045895129923620) (lf 1409359877)) (node (lf 15772016811) (lf 1135001672419213328) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035209) (lf 7896125303430559924288) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 9395699724) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 3441021) (lf 13960003622) (lf 9597722763)) (node (lf 105564995961000) (lf 9297933724652820332584) (lf 105564995961000) (lf 105564995961000)) (node (lf 64327403610181) (lf 747682759824424974) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576213) (lf 114361021612046) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295408787) (lf 864785697394393132) (lf 1107993268392067128) (lf 14295408787)) (node (lf 11511308769138242404404) (lf 9150395803058917769260) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1810643) (lf 130852286480440) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347516) (lf 8781397857995132813332) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8412490009117514285188) (lf 963875879145463872) (lf 130855843250264) (lf 8412490009117514285188)) (node (lf 565315) (lf 8265060175009817395246) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 96766150508552) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 882787994900561942) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3277145) (lf 9003056033251550101540) (lf 11074183301)) (node (lf 130304007577765) (lf 963869282075574288) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124504285601153092) (lf 8265105225299742343240) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104127590605) (lf 129751768203276) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552835717) (lf 98966985670672) (lf 11811881016) (lf 112711552835717)) (node (lf 31339638464533) (lf 9150395800859894513704) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098995421161226388) (lf 891797948303196180) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9150688575524852891828) (lf 936856484162600974) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 118209782145171) (lf 1116987276527599660) (lf 720952) (lf 118209782145171)) (node (lf 1564851) (lf 9298023798844391161900) (lf 1564851) (lf 1564851)) (node (lf 761941) (lf 13288562758) (lf 761941) (lf 761941)) (node (lf 15973728446) (lf 936857584076898324) (lf 15973728446) (lf 15973728446))) (node (node (lf 127005338443943) (lf 963882483530252364) (lf 15570108504) (lf 127005338443943)) (node (lf 117111747322053) (lf 9297978767246163886132) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 8707745983091911983112) (lf 16443547813) (lf 16443547813)) (node (lf 3309863) (lf 8707754997987748134934) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 11812519974) (lf 11208302727)) (node (lf 61026049777679) (lf 1008911876090232848) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 698136016694919176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976937) (lf 7305586271203111387150) (lf 7449976937) (lf 7449976937))) (node (node (lf 3154239495) (lf 116553870237712) (lf 1044943977013116998) (lf 3154239495)) (node (lf 1499191) (lf 7896107275837910876200) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 882795697320525860) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775308983) (lf 1071971070053826574) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1279072875734794252) (lf 918833290969448500) (lf 1062963874422947908) (lf 1279072875734794252)) (node (lf 8389107757) (lf 9150548925446248644652) (lf 8389107757) (lf 8389107757)) (node (lf 193520556802136) (lf 15838699628) (lf 193520556802136) (lf 193520556802136)) (node (lf 3514795) (lf 129752305074196) (lf 3514795) (lf 3514795))) (node (node (lf 57727112241161) (lf 1117010366271782998) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 9298113875234985246772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 127552476479496) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 127553416003606) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1044931881579905060) (lf 1138823)) (node (lf 1044928033423917192) (lf 1116985074618007568) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12101532535098123534404) (lf 9150539923744552026166) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136904835899561) (lf 792724803277864972) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9740205152083120300036) (lf 3342709) (lf 891803991590617126) (lf 9740205152083120300036)) (node (lf 8781442908838841073806) (lf 1135024762163740688) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 85221546852364) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 7231871352502177021966) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013723795) (lf 864783498371137576) (lf 15570698344) (lf 12013723795)) (node (lf 1107986125593821334) (lf 7822203208151649861676) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769417) (lf 108863463579718) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543862660726840) (lf 7231862348601457147924) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88253503491431971867082756) (lf 1135007172595253302) (lf 13960265798) (lf 88253503491431971867082756)) (node (lf 1564847) (lf 9297978763947629002798) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 738665109437841416) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 91269531746326) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3408207) (lf 936857585150640164) (lf 2483134469)) (node (lf 24741897609229) (lf 900815587817930768) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044945627757707400) (lf 7896161332227578953792) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8389501035) (lf 107761535320076) (lf 8389501035) (lf 8389501035))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 1107976775717814310) (lf 7453250302387237781643)) (node (lf 3691405331) (lf 7379481348182792060968) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726248130400632900) (lf 891797947900542990) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104933028053) (lf 1071953477867782158) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 954862087049461892) (lf 918828892922937388) (lf 1044943972181000248) (lf 954862087049461892)) (node (lf 516157) (lf 7527091331768779194412) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 114362363895876) (lf 1827019) (lf 1827019)) (node (lf 139104664527069) (lf 1044931880506163220) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 30239724216359) (lf 1135012670153392192) (lf 1062977069367787624) (lf 30239724216359)) (node (lf 1614019) (lf 9150539919346505515054) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 96766150770696) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 1044917583901818902) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 129753378816036) (lf 1006706695)) (node (lf 130304812884133) (lf 864791188308672528) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323595) (lf 9298276015816687157320) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930598604) (lf 792714907807285262) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112161729912970) (lf 100060054863888) (lf 134152230699064) (lf 112161729912970)) (node (lf 93091568025198314593337380) (lf 8264961092519480180776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587207) (lf 738675561106538518) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440377399) (lf 9076680867865308987406) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 10134659209) (lf 810743601377476654) (lf 1108013059601662008) (lf 10134659209)) (node (lf 1466523) (lf 9150485875051465343020) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 1704091) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 108861583835156) (lf 3195139) (lf 3195139))) (node (node (lf 127005338427527) (lf 1117004870861127756) (lf 16375513176) (lf 127005338427527)) (node (lf 125908377247941) (lf 7896071253637961613364) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 891787498916200456) (lf 7449944167) (lf 7449944167)) (node (lf 3244331) (lf 108861718052886) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 91265371144230) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 954873077803057168) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854109071898083468) (lf 96767426232328) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 24696946792) (lf 8707538820807587446798) (lf 24696946792) (lf 24696946792))) (node (node (lf 9597698182) (lf 117653516083216) (lf 1107994371796418630) (lf 9597698182)) (node (lf 65424767508519) (lf 7896125290236420390952) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 1062939682415673380) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 1107963581578280974) (lf 16577781943) (lf 16577781943))) (node (node (lf 19193643022) (lf 963877534721294388) (lf 1044942872669519940) (lf 19193643022)) (node (lf 16980123837) (lf 6715425586424339398702) (lf 16980123837) (lf 16980123837)) (node (lf 15101321425) (lf 76974940848136) (lf 15101321425) (lf 15101321425)) (node (lf 3211529) (lf 738672806019235862) (lf 3211529) (lf 3211529))) (node (node (lf 57728185999369) (lf 1117015863829921888) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035945575462789314) (lf 9298167918430513791028) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911015) (lf 134149546344456) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 135249997512726) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 936839992964333604) (lf 155653)) (node (lf 128104447402149) (lf 1135043458626453624) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 8265006136212335362102) (lf 1646665) (lf 1646665)) (node (lf 8121032807) (lf 936826797213990924) (lf 8121032807) (lf 8121032807))) (node (node (lf 1122313) (lf 3285391) (lf 1107976775717552166) (lf 1122313)) (node (lf 97318524477583) (lf 954875276826345488) (lf 97318524477583) (lf 97318524477583)) (node (lf 183625824419910) (lf 85221278679048) (lf 183625824419910) (lf 183625824419910)) (node (lf 16577896691) (lf 792723703900438542) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 136350381572112) (lf 130855843790958) (lf 9346855575561)) (node (lf 93696104703966975552176150) (lf 8265096200508301541416) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108007568553853078) (lf 91269867438118) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440393817) (lf 134149948997646) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 319523) (lf 1135014320561684532) (lf 127556503011396) (lf 319523)) (node (lf 4362592311) (lf 7896017207143898185774) (lf 4362592311) (lf 4362592311)) (node (lf 827427) (lf 8559928836122088685576) (lf 827427) (lf 827427)) (node (lf 3195149) (lf 9076536757075279380502) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3293511) (lf 891802890870915108) (lf 1335435)) (node (lf 3154468875) (lf 864785690750451728) (lf 3154468875) (lf 3154468875)) (node (lf 110514274869385) (lf 7527172407557188288576) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 114361021595660) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13490266249) (lf 3424633) (lf 108862791794726) (lf 13490266249)) (node (lf 106114751783085) (lf 6715389554328785485864) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309199059) (lf 1044920335097200652) (lf 16309199059) (lf 16309199059)) (node (lf 112434676557187077582389300) (lf 8707610878401625505806) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3556941843) (lf 1008913530189774888) (lf 16376004724) (lf 3556941843)) (node (lf 35737953558569) (lf 6715425585324827770924) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691900407449987481672) (lf 1441947) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16712122612) (lf 792724803814735892) (lf 16712122612) (lf 16712122612))) (node (node (lf 99517413531813) (lf 900827140743299136) (lf 9076843028238220197958) (lf 99517413531813)) (node (lf 175926223028284) (lf 9150449847353957941294) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925315) (lf 792724803009429512) (lf 1925315) (lf 1925315)) (node (lf 3293463) (lf 96767090294806) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9463472261) (lf 3424597) (lf 108862657576996) (lf 9463472261)) (node (lf 11068532865973856059404) (lf 1116988373152940048) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 876619) (lf 9298122889031309770816) (lf 876619) (lf 876619)) (node (lf 8389500973) (lf 1062963870664851468) (lf 8389500973) (lf 8389500973))) (node (node (lf 3020038157) (lf 94568939094032) (lf 127554489745446) (lf 3020038157)) (node (lf 12282388627) (lf 9150368779262130241576) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319253) (lf 1107970730014720014) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461525) (lf 114358739206158) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5838921751) (lf 954870334929666092) (lf 127557308317752) (lf 5838921751)) (node (lf 1007679) (lf 9297978762848117375020) (lf 1007679) (lf 1007679)) (node (lf 999920077649821850) (lf 13154607172) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 139104060407996) (lf 891794094777892884) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 56628540203047) (lf 963880284506996808) (lf 15973613678) (lf 56628540203047)) (node (lf 46734412161093) (lf 9150593962542034059310) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 1044909887320424456) (lf 16443580645) (lf 16443580645)) (node (lf 3227941) (lf 8707745990788493377558) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 891809494383247398) (lf 2617368583)) (node (lf 8707709976289488486540) (lf 1008906378532012048) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 8265105231896812109908) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 8559955861018387841038) (lf 1957999) (lf 1957999))) (node (node (lf 1140973575) (lf 109955995164688) (lf 107763951403076) (lf 1140973575)) (node (lf 134702322458773) (lf 7822284270745919422504) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 85222218203158) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775538391) (lf 8707754993589701623822) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1269899) (lf 963877534318641198) (lf 16375513144) (lf 1269899)) (node (lf 4362575917) (lf 9150503889449974857772) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 1269848) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 13959856148) (lf 3293443) (lf 3293443))) (node (node (lf 8486322024707295297670) (lf 963886881576763476) (lf 135255500439656) (lf 8486322024707295297670)) (node (lf 8412670170696942895236) (lf 7822320306140008218676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 1062963870396416008) (lf 7449927751) (lf 7449927751)) (node (lf 3359023) (lf 1062931982679998486) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155659) (lf 3506497) (lf 8781397866791225835556) (lf 155659)) (node (lf 97318121808009) (lf 819747494782369808) (lf 97318121808009) (lf 97318121808009)) (node (lf 57730333745223) (lf 7896107283534492270646) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047028777) (lf 7231799293808627335180) (lf 7047028777) (lf 7047028777))) (node (node (lf 40133315338245) (lf 3482023) (lf 882796792335859750) (lf 40133315338245)) (node (lf 131403519221903) (lf 1135019264605519888) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085556937) (lf 10402988040) (lf 123709085556937) (lf 123709085556937)) (node (lf 1108019665060905138) (lf 936838891976294414) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 149534722342920) (lf 138549404860432) (lf 127555160834136) (lf 149534722342920)) (node (lf 135801968418983) (lf 9298122875837170237480) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426882133) (lf 91269867700262) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440164409) (lf 7305586274501646270484) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1368227) (lf 918834390481076278) (lf 134153572876356) (lf 1368227)) (node (lf 516151) (lf 7084369475098456277038) (lf 516151) (lf 516151)) (node (lf 942147) (lf 7231799291609604079624) (lf 942147) (lf 942147)) (node (lf 3457297) (lf 7231871356900223533078) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3539273) (lf 1098968476816965668) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 963864884028997648) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 9150485886046581620800) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 76971719983116) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 3375485) (lf 1071971071664439334) (lf 2885787659)) (node (lf 864788446912544936) (lf 7822194198753371848744) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8929188018558074372242) (lf 10403020812) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028083) (lf 96766553161742) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5704687637) (lf 810742494416699427) (lf 107758045659192) (lf 5704687637)) (node (lf 66524816023605) (lf 7822230229749414133804) (lf 66524816023605) (lf 66524816023605)) (node (lf 680011) (lf 10402594872) (lf 680011) (lf 680011)) (node (lf 1024123) (lf 936839991890591764) (lf 1024123) (lf 1024123))) (node (node (lf 125905692565637) (lf 954868679756505152) (lf 135253218738246) (lf 125905692565637)) (node (lf 12953559217) (lf 9298059828740921819182) (lf 12953559217) (lf 12953559217)) (node (lf 8929278100447367282850) (lf 8560036922513145774088) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 1098975076168925206) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3539287) (lf 1107975676206186532) (lf 10000375941)) (node (lf 130303739125925) (lf 900818886352863248) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 9150503904843137646664) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 9395961868) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5167751181) (lf 95668450738192) (lf 107763951239224) (lf 5167751181)) (node (lf 31339638579237) (lf 7379508369780556333096) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364932) (lf 747682760227078164) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618513108) (lf 1107963581578018830) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12282159239) (lf 1008900885470511148) (lf 129749620555832) (lf 12282159239)) (node (lf 1548467) (lf 7896071249239915102252) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 1062958374113345606) (lf 8389402717) (lf 8389402717)) (node (lf 16510730462) (lf 9932570644) (lf 16510730462) (lf 16510730462))) (node (node (lf 88859811120682653817520134) (lf 1135017068199903304) (lf 1071984262045827160) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 7527091336166825705524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 936856483759947784) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 936857584211116054) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 1062946280223637542) (lf 4765048839)) (node (lf 25841409253391) (lf 918839882200645648) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629957) (lf 9298167937122211463254) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943791) (lf 792716007318929422) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 112155286855696) (lf 13154779204) (lf 3154255887)) (node (lf 1098977826827436180) (lf 9298023796645367906344) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12618104419007622332438) (lf 747687708499165220) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712130743) (lf 114358739468302) (lf 16712130743) (lf 16712130743))) (node (node (lf 156136825323532) (lf 864790095440904244) (lf 108864805060676) (lf 156136825323532)) (node (lf 499765) (lf 9150539918246993887276) (lf 499765) (lf 499765)) (node (lf 1827031) (lf 1071986464089030764) (lf 1827031) (lf 1827031)) (node (lf 3416479) (lf 8707908119275567382548) (lf 3416479) (lf 3416479))) (node (node (lf 57727112241189) (lf 1135023665269669972) (lf 57727112241189) (lf 57727112241189)) (node (lf 6912925767) (lf 8265060178308352278580) (lf 6912925767) (lf 6912925767)) (node (lf 6912794663) (lf 9127526408) (lf 6912794663) (lf 6912794663)) (node (lf 3391797) (lf 8707908120375079010326) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 891809494249029668) (lf 1204357)) (node (lf 792726454291169416) (lf 954855485616750608) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 48933166948361) (lf 8265060179407863906358) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835915945) (lf 7231862344203410636812) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 79791760605864921497911300) (lf 3195253) (lf 9002893904764476096550) (lf 79791760605864921497911300)) (node (lf 131403384938639) (lf 1135023662652096528) (lf 131403384938639) (lf 131403384938639)) (node (lf 15034097868) (lf 738675560435449868) (lf 15034097868) (lf 15034097868)) (node (lf 68727329415253) (lf 90169483231246) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10109185075051545919507) (lf 878296496611885096) (lf 135251742343256) (lf 10109185075051545919507)) (node (lf 855784546461073558) (lf 6715398563727063498796) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287332425) (lf 11141341222) (lf 53332287332425) (lf 53332287332425)) (node (lf 66527500640313) (lf 82473304375316) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 29140078370853) (lf 963877534855512118) (lf 1062963874557165638) (lf 29140078370853)) (node (lf 1581247) (lf 7896026214343152943150) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 82472499068936) (lf 1990885) (lf 1990885)) (node (lf 3391763) (lf 8560036930209727168534) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 8707745998485074772004) (lf 2483101701)) (node (lf 15771984011) (lf 810743593928343568) (lf 15771984011) (lf 15771984011)) (node (lf 1044949476249747652) (lf 8265060184905422045248) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943787) (lf 936856484028383244) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3473789) (lf 1044926379995103270) (lf 11476770955)) (node (lf 105564995944616) (lf 6641611585233067819048) (lf 105564995944616) (lf 105564995944616)) (node (lf 48933972254741) (lf 96767426281486) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576181) (lf 96766553423886) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147925125) (lf 900814494413422636) (lf 13153894456) (lf 12147925125)) (node (lf 11511308765289750364200) (lf 9297969755648862617644) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1810635) (lf 135250333057080) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675216444) (lf 891809493175287828) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8412526037914533249156) (lf 963877535526600768) (lf 134154378182744) (lf 8412526037914533249156)) (node (lf 581699) (lf 9150503890549486485550) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 882802293115224072) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 891795194289520662) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3293529) (lf 9076843009546522525732) (lf 13221666949)) (node (lf 103915728511117) (lf 1008905279020367888) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249052438445024641036) (lf 9298122893429356281928) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104127590573) (lf 134149814779916) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 94567463469188) (lf 107214463729680) (lf 127555160834104) (lf 94567463469188)) (node (lf 64325255864357) (lf 7084369471799921393704) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 1044920335634071572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298262528114529304756) (lf 882783598196326414) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118209782145159) (lf 1116999921515298860) (lf 1062977062656868408) (lf 118209782145159)) (node (lf 1564843) (lf 7527172396562072010796) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 13959913560) (lf 8389369933) (lf 8389369933)) (node (lf 135255903944894) (lf 891794095985967124) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 100616656707719) (lf 1008918477656555596) (lf 15838576728) (lf 100616656707719)) (node (lf 125907840344261) (lf 7379562419573154644020) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 9076680864566774104072) (lf 15369543845) (lf 15369543845)) (node (lf 3326247) (lf 8781541974282720559126) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 882796790993584166) (lf 13355786375)) (node (lf 11142112669538808283150) (lf 1116998268757737488) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707800064226900869260) (lf 698139315229851656) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 202317522370664) (lf 936831195394785294) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 122887) (lf 116561319460880) (lf 1062958375522631750) (lf 122887)) (node (lf 31339772796967) (lf 8265042157312772997160) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653068487) (lf 891802896575283236) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880279) (lf 13959806990) (lf 16577880279) (lf 16577880279))) (node (node (lf 157234323701774) (lf 954862087988478004) (lf 1071971073677705284) (lf 157234323701774)) (node (lf 1024061) (lf 9298122878036193493036) (lf 1024061) (lf 1024061)) (node (lf 193520556802136) (lf 1108016360619688046) (lf 193520556802136) (lf 193520556802136)) (node (lf 3547567) (lf 134150351650836) (lf 3547567) (lf 3547567))) (node (node (lf 31338833158153) (lf 1117010368419266646) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023060679) (lf 8265105214304626065460) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 9003074032256896827400) (lf 15638257831) (lf 15638257831)) (node (lf 3178809) (lf 129752439291926) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1062946280089419812) (lf 1204359)) (node (lf 1044931881915957384) (lf 1134999473395925008) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12101532535098123534344) (lf 9298122883533751631926) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 128108474212521) (lf 7231871351402665394188) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11342520455) (lf 3252619) (lf 8560181054193896308774) (lf 11342520455)) (node (lf 8781505959783715651726) (lf 1117015860944044048) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 882790748511567884) (lf 5839167571) (lf 5839167571)) (node (lf 66528305913909) (lf 7305658328797149446158) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161207443) (lf 918826693899681832) (lf 15839133804) (lf 14161207443)) (node (lf 1107989974220062870) (lf 7895990184446622285868) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12691792317210438565960) (lf 13960085659) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 13872496542763149099064) (lf 7305649324896429572116) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88255274414894044227608610) (lf 1135014320695902262) (lf 1044943972181147718) (lf 88255274414894044227608610)) (node (lf 1581121) (lf 7379562416274619760686) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 738665111585325064) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 96767090032662) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630618117) (lf 3440975) (lf 891802892078989348) (lf 4630618117)) (node (lf 59926403964941) (lf 918829986595848208) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044949476249747592) (lf 9150539929242110165056) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7315742765) (lf 8560181039900245147660) (lf 7315742765) (lf 7315742765))) (node (node (lf 1155085) (lf 116561319460899) (lf 11140792358) (lf 1155085)) (node (lf 7717969971) (lf 7527055300772736909352) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726248130400632852) (lf 114359612325902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028021) (lf 1107982274886811662) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1237015) (lf 918841537910636588) (lf 1098987168514752568) (lf 1237015)) (node (lf 499755) (lf 7822239236948668891180) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 107762542116932) (lf 1826971) (lf 1826971)) (node (lf 139104664527037) (lf 1071953478270435348) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 25841275035655) (lf 1135012667535679552) (lf 1071984268622545000) (lf 25841275035655)) (node (lf 1630403) (lf 9298113871936450363438) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1044931879700856840) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 1107967979624529942) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543577607) (lf 3473755) (lf 130852890460196) (lf 1543577607)) (node (lf 130303739076749) (lf 900819985864507408) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 8265096220299510841420) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135037413930598572) (lf 7231790287708884205582) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 918828891447050372) (lf 105564055535632) (lf 135251742343224) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 9150404808059149271080) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 747682760361295894) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440148023) (lf 107761669537806) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1237129) (lf 864786796906020910) (lf 15570108472) (lf 1237129)) (node (lf 1400987) (lf 9298059827641410191404) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 1704059) (lf 15101305037) (lf 15101305037)) (node (lf 3219847) (lf 114359142121492) (lf 3219847) (lf 3219847))) (node (node (lf 6715398561535624495238) (lf 1135019267223158860) (lf 16509747288) (lf 6715398561535624495238)) (node (lf 117111747289221) (lf 8265006135112823734324) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986815079) (lf 8560181037701221892104) (lf 7986815079) (lf 7986815079)) (node (lf 3375405) (lf 114359276339222) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208417415) (lf 3260777) (lf 1044926379994841126) (lf 11208417415)) (node (lf 97318524510375) (lf 963880277192015888) (lf 97318524510375) (lf 97318524510375)) (node (lf 7449698375) (lf 85221278416904) (lf 7449698375) (lf 7449698375)) (node (lf 7986913395) (lf 8781325797102559870990) (lf 7986913395) (lf 7986913395))) (node (node (lf 95667109314694) (lf 117660831105040) (lf 13288996934) (lf 95667109314694)) (node (lf 65424767508503) (lf 8265060171711282511912) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951430) (lf 1071946881670430756) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 9530179598) (lf 16577650871) (lf 16577650871))) (node (node (lf 157234323701774) (lf 1008905283517022260) (lf 1062957271447437380) (lf 157234323701774)) (node (lf 12685058221) (lf 7084360467899201519662) (lf 12685058221) (lf 12685058221)) (node (lf 15101305041) (lf 6051171642093026263048) (lf 15101305041) (lf 15101305041)) (node (lf 3260681) (lf 7231862349700968775702) (lf 3260681) (lf 3260681))) (node (node (lf 10920940896786378440740) (lf 1117015865977405536) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 963880284776317062) (lf 7379562420672666271798) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781959) (lf 135249057988616) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 792724804888477732) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 747687704002871332) (lf 155655)) (node (lf 97318121824393) (lf 774711497837576208) (lf 97318121824393) (lf 97318121824393)) (node (lf 48933166964805) (lf 9150449851752004452406) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274537) (lf 78074720927756) (lf 7047274537) (lf 7047274537))) (node (node (lf 22541129293831) (lf 3375473) (lf 11140530214) (lf 22541129293831)) (node (lf 131403519221927) (lf 963882476215304208) (lf 131403519221927) (lf 131403519221927)) (node (lf 183623408467982) (lf 1044920334828765192) (lf 183623408467982) (lf 183623408467982)) (node (lf 16443662547) (lf 738668407972724750) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224988445433233416) (lf 136347495456784) (lf 134154378674292) (lf 1224988445433233416)) (node (lf 93696104730989123407757334) (lf 9150539916047970631720) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 882796796832153638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393785) (lf 6124994653782087483412) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 352291) (lf 864791188308672547) (lf 9003074065242245660740) (lf 352291)) (node (lf 4362592303) (lf 8264952088618760306734) (lf 4362592303) (lf 4362592303)) (node (lf 942183) (lf 78074452492296) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 90170020102166) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3342663) (lf 90165859516452) (lf 1597579)) (node (lf 7181033515) (lf 900814488306286608) (lf 7181033515) (lf 7181033515)) (node (lf 128107132035271) (lf 7822320312737077985344) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150634525732254580904) (lf 1098975075497836556) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 900812293645844612) (lf 3449251) (lf 114360350081062) (lf 900812293645844612)) (node (lf 106114751783081) (lf 7084324435803647606824) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916691) (lf 1062934733606715404) (lf 14295916691) (lf 14295916691)) (node (lf 112434676557187077582258228) (lf 8781397854696597929998) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 5704425491) (lf 1134999476013858856) (lf 16510222454) (lf 5704425491)) (node (lf 66524816023607) (lf 7084360466799689891884) (lf 66524816023607) (lf 66524816023607)) (node (lf 761939) (lf 107762541953080) (lf 761939) (lf 761939)) (node (lf 136905708437736) (lf 747678905762365460) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 99517145063557) (lf 918839888039215168) (lf 127556637229126) (lf 99517145063557)) (node (lf 175926223028280) (lf 9298023799943902789678) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925283) (lf 747672308692598792) (lf 1925283) (lf 1925283)) (node (lf 3326231) (lf 1044931880640380950) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 13959987236) (lf 10000343173)) (node (lf 11068532865973856010252) (lf 1135002771930857488) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15772262603) (lf 9298167925027583557696) (lf 15772262603) (lf 15772262603)) (node (lf 7315497005) (lf 13959790604) (lf 7315497005) (lf 7315497005))) (node (node (lf 5167521805) (lf 94562496643088) (lf 129753513033766) (lf 5167521805)) (node (lf 16308953267) (lf 9297942731852075089960) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 10403037198) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461493) (lf 78071231610894) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10256777044238822162438) (lf 963864884028997667) (lf 134154378182712) (lf 10256777044238822162438)) (node (lf 417835) (lf 7379562415175108132908) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 13154345028) (lf 1810525) (lf 1810525)) (node (lf 1139544861982818492) (lf 114359141859348) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 56628003266567) (lf 1008916280780783688) (lf 16376266868) (lf 56628003266567)) (node (lf 42336097181701) (lf 9298167915131978907694) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638241477) (lf 1062924286098341896) (lf 15638241477) (lf 15638241477)) (node (lf 3260709) (lf 8781532967083465801750) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764852231) (lf 3408225) (lf 114361021808678) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 1116992771199516688) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960662733) (lf 9298122900026426048596) (lf 130306960662733) (lf 130306960662733)) (node (lf 909415) (lf 81373390077966) (lf 909415) (lf 909415))) (node (node (lf 1140973575) (lf 109964249595920) (lf 1044942877501489220) (lf 1140973575)) (node (lf 846776247694688404) (lf 7896071247040891846696) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12618104419557713788998) (lf 1044920335768289302) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 136905775538359) (lf 8781541969884674048014) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 4093812749) (lf 1008913530592428078) (lf 936857587298123844) (lf 4093812749)) (node (lf 532541) (lf 9298077842039919706156) (lf 532541) (lf 532541)) (node (lf 1135030266232471756) (lf 1007704) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3318163) (lf 1044916484390453268) (lf 3318163) (lf 3318163))) (node (node (lf 1384489) (lf 1008922877850550356) (lf 134156257230956) (lf 1384489)) (node (lf 8412670172895966150788) (lf 9150485879449511854132) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 13959757832) (lf 7449927719) (lf 7449927719)) (node (lf 3457327) (lf 1098960780235833366) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 9002758795676143108132) (lf 77978150488493595035746308)) (node (lf 128104984289445) (lf 864783491727163408) (lf 128104984289445) (lf 128104984289445)) (node (lf 48933166964745) (lf 8265042165009354391606) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500509225) (lf 82472767504396) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 40134926016521) (lf 3506545) (lf 8560172046994641551398) (lf 40134926016521)) (node (lf 96218744414351) (lf 963886874261880848) (lf 96218744414351) (lf 96218744414351)) (node (lf 123159329734856) (lf 9127813128) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007157) (lf 738668410120208398) (lf 2007157) (lf 2007157))) (node (node (lf 149534722326536) (lf 138546787147792) (lf 129754184122456) (lf 149534722326536)) (node (lf 105015642742935) (lf 9150593959243499175976) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348809) (lf 1044926383417786406) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528306077785) (lf 936831195797438484) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1400995) (lf 954863187500105782) (lf 135253084520516) (lf 1400995)) (node (lf 516143) (lf 7379517380278345973806) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 675614716802023432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490065) (lf 7305658333195195957270) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3375437) (lf 11006312484) (lf 1089541)) (node (lf 15772000427) (lf 1008900880973791248) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 9298059838636526469184) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 1044912086343680012) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033271307) (lf 3391869) (lf 1098992669428711462) (lf 5033271307)) (node (lf 97318457409704) (lf 8264916056523206393896) (lf 97318457409704) (lf 97318457409704)) (node (lf 1744981) (lf 698139315632504846) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 882802293517877262) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182981059645083369476) (lf 810742501865848876) (lf 1044942872669356088) (lf 10182981059645083369476)) (node (lf 66524279119913) (lf 7896017206044386557996) (lf 66524279119913) (lf 66524279119913)) (node (lf 1558312547454173258) (lf 127553751547960) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 1007731) (lf 747678907909849108) (lf 1007731) (lf 1007731))) (node (node (lf 6641602578041397330052) (lf 954870336271843392) (lf 127557308317784) (lf 6641602578041397330052)) (node (lf 106115624304816) (lf 7822338317239982850094) (lf 106115624304816) (lf 106115624304816)) (node (lf 1876069) (lf 8707610875103090622472) (lf 1876069) (lf 1876069)) (node (lf 3473693) (lf 1107982275423682582) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3178841) (lf 11006574628) (lf 11074117765)) (node (lf 103915728511141) (lf 918833285130780688) (lf 103915728511141) (lf 103915728511141)) (node (lf 42336231399437) (lf 7896161336625625464904) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639725) (lf 8707908114877520871436) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 81000834017446539126980612) (lf 95662008287248) (lf 108863462883384) (lf 81000834017446539126980612)) (node (lf 29140480991253) (lf 7822230227550390878248) (lf 29140480991253) (lf 29140480991253)) (node (lf 990909030104334484) (lf 96767426330644) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040563618513076) (lf 9529917454) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429642887) (lf 1008900880973979692) (lf 134148203937848) (lf 14429642887)) (node (lf 1548459) (lf 8265006130714777223212) (lf 1548459) (lf 1548459)) (node (lf 794717) (lf 1071965573368102982) (lf 794717) (lf 794717)) (node (lf 16510730430) (lf 936856484565254164) (lf 16510730430) (lf 16510730430))) (node (node (lf 88859811120685952352403462) (lf 1135017070347386952) (lf 1099005860212703320) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 7822239241346715402292) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 882780299661443080) (lf 15906676901) (lf 15906676901)) (node (lf 3211559) (lf 891795195497594902) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 1071953479478394918) (lf 9597689991)) (node (lf 61026049810471) (lf 954868679756480528) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 9298276029010826690656) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 675618013189423118) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154239499) (lf 112163272884240) (lf 114362498285638) (lf 3154239499)) (node (lf 9002857884217955877012) (lf 7527172394363048755240) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164807) (lf 96768030367780) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775440087) (lf 1044949472289554446) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 156136825651220) (lf 900818892459933748) (lf 114362363347012) (lf 156136825651220)) (node (lf 8389107765) (lf 9298113870836938735660) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 1099008061853302892) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 9003056024455457079316) (lf 3449251) (lf 3449251))) (node (node (lf 31338833174537) (lf 1135023667417153620) (lf 31338833174537) (lf 31338833174537)) (node (lf 5839052807) (lf 9150503893848021368884) (lf 5839052807) (lf 5839052807)) (node (lf 16040927463) (lf 8707908112678497615880) (lf 16040927463) (lf 16040927463)) (node (lf 3424565) (lf 9003056025554968707094) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 114361021792292) (lf 1335429)) (node (lf 1044931881915957412) (lf 963862685005709328) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729259970569) (lf 9150503894947532996662) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 8707601870102859120652) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9740205152082650513412) (lf 3277173) (lf 107763280150566) (lf 9740205152082650513412)) (node (lf 7010555477762724118670) (lf 1008923970718318608) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15034097864) (lf 747682759690207244) (lf 15034097864) (lf 15034097864)) (node (lf 68727329415221) (lf 792724803412082702) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12013707411) (lf 783718705078321192) (lf 1441880) (lf 12013707411)) (node (lf 1107989974220161190) (lf 7379481350381815316524) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769429) (lf 11812429880) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466164312) (lf 6125057704176870785044) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 24741763391493) (lf 1008913531129298998) (lf 1071971073811923014) (lf 24741763391493)) (node (lf 12819292335) (lf 8264961095818015064110) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 6125057697579801018376) (lf 1876163) (lf 1876163)) (node (lf 3178773) (lf 8707610882799672016918) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3539277) (lf 8781532974780047196196) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 819750793317302288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 936859236700815496) (lf 9150503900445091135552) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071986469458493610) (lf 8560172032700990390284) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 13624254603) (lf 3506557) (lf 1062940778773020710) (lf 13624254603)) (node (lf 1466419) (lf 6715398561528040243240) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 85221681070094) (lf 64327403610133) (lf 64327403610133)) (node (lf 134706483601589) (lf 1044931880103510030) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14295408773) (lf 900814488306475052) (lf 114362497417272) (lf 14295408773)) (node (lf 11511308769138242404392) (lf 7084369473998944649260) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1810587) (lf 1269816) (lf 1810587) (lf 1810587)) (node (lf 14020088513050138345532) (lf 114361021661204) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8412526040113556504708) (lf 1116998271643877440) (lf 135253889826904) (lf 8412526040113556504708)) (node (lf 614467) (lf 9298077843139431333934) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 891809492369981448) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 114359276077078) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3342681) (lf 127554355527716) (lf 13221798021)) (node (lf 130304812916909) (lf 1116991671687872528) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124504285601153036) (lf 9150593976835685220424) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 130307497500845) (lf 5534689832924518449166) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112159649513604) (lf 100059182293008) (lf 129754184122424) (lf 112159649513604)) (node (lf 64325255864341) (lf 7379517376979811090472) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653250196) (lf 1062934734143586324) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298276040562678857908) (lf 8560172033800502018062) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 963870385950048390) (lf 1135001675037114412) (lf 1071984262045827128) (lf 963870385950048390)) (node (lf 1564827) (lf 7822320301741961707564) (lf 1564827) (lf 1564827)) (node (lf 761933) (lf 127557308735592) (lf 761933) (lf 761933)) (node (lf 3162371) (lf 8560181044298291658772) (lf 3162371) (lf 3162371))) (node (node (lf 100617059360903) (lf 1008918479804039244) (lf 15972810840) (lf 100617059360903)) (node (lf 112713432342661) (lf 7527136372163099492404) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 107761266884616) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457321) (lf 9002902903167637831702) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10134610055) (lf 3342691) (lf 891803990382542886) (lf 10134610055)) (node (lf 11142328842320922066958) (lf 1135012667535654928) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854109071898132620) (lf 738675560167014408) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 24696963180) (lf 675618015336906766) (lf 24696963180) (lf 24696963180))) (node (node (lf 385039) (lf 117653515821072) (lf 1071965574777389126) (lf 385039)) (node (lf 34638441930791) (lf 9298059825442386935848) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976533143) (lf 90170356072484) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880247) (lf 1044913185855569934) (lf 16577880247) (lf 16577880247))) (node (node (lf 19193315342) (lf 954870335466537012) (lf 1098992671441977412) (lf 19193315342)) (node (lf 12953559221) (lf 9150593961442522431532) (lf 12953559221) (lf 12953559221)) (node (lf 23623114844) (lf 16375832692) (lf 23623114844) (lf 23623114844)) (node (lf 3383707) (lf 6125057705276382412822) (lf 3383707) (lf 3383707))) (node (node (lf 57728185999397) (lf 1135024764781297750) (lf 57728185999397) (lf 57728185999397)) (node (lf 118210990497927) (lf 9298122882434240004148) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 129751499767816) (lf 16577847527) (lf 16577847527)) (node (lf 3211577) (lf 130851950936086) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1098975077108449316) (lf 1335431)) (node (lf 1044931881915941000) (lf 783720896249823248) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12101532535098123517960) (lf 9150593966940080570422) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 136904835670185) (lf 91268860657676) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13490004103) (lf 3277175) (lf 8707755006783841157158) (lf 13490004103)) (node (lf 8781505959783715618958) (lf 1135030259721961488) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7718215763) (lf 891797947766325260) (lf 7718215763) (lf 7718215763)) (node (lf 68727329300533) (lf 936839991487938574) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14161436819) (lf 918841537642201128) (lf 1108016362028974190) (lf 14161436819)) (node (lf 35737953558581) (lf 8264925065921484406828) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691900407449987498068) (lf 11812429912) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905775554793) (lf 8560027921910960783380) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88255274378863047984037892) (lf 900825483422728227) (lf 1098987168514900038) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 7527136368864564609070) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 8560027915313891016712) (lf 1892547) (lf 1892547)) (node (lf 3162391) (lf 882802294054748182) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 8560181053094384680996) (lf 2483200005)) (node (lf 59926403915789) (lf 954858784151683088) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249731208) (lf 9298113881832055013440) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8389501029) (lf 108861046964236) (lf 8389501029) (lf 8389501029))) (node (node (lf 1140957195) (lf 92369915805712) (lf 8707908129171172032550) (lf 1140957195)) (node (lf 12282405043) (lf 7822203205952626606120) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726246480931749908) (lf 85221681332238) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641205973) (lf 11812323342) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3691175955) (lf 954857684640038947) (lf 1107994367903711288) (lf 3691175955)) (node (lf 1007677) (lf 7896026213243641315372) (lf 1007677) (lf 1007677)) (node (lf 1728715) (lf 1044942876092203076) (lf 1728715) (lf 1728715)) (node (lf 139104597410012) (lf 1107982275289464852) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 56628003282983) (lf 1135014321366990912) (lf 1099005866386817128) (lf 56628003282983)) (node (lf 1663171) (lf 8265105211006091182126) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1062946278210371592) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 10066788374) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 134151425392676) (lf 2617319431)) (node (lf 6936768500368374268044) (lf 918834384642424848) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 9150539935839179931724) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 7305577264003856629774) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112161729912964) (lf 105557613084688) (lf 1441848) (lf 112161729912964)) (node (lf 134702322573477) (lf 9297978760649094119464) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106488855) (lf 96767426347030) (lf 48934106488855) (lf 48934106488855)) (node (lf 65428660084791) (lf 936857583674245134) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1220745) (lf 954858784151683107) (lf 15838576696) (lf 1220745)) (node (lf 855787295240175770) (lf 7822338316140471222316) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16980386013) (lf 127553751547992) (lf 16980386013) (lf 16980386013)) (node (lf 3227907) (lf 1044949472692207636) (lf 3227907) (lf 3227907))) (node (node (lf 8486322024707362447522) (lf 1135019264605519939) (lf 9003074085033454960744) (lf 8486322024707362447522)) (node (lf 8412670172896167502018) (lf 9150449850652492824628) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274567) (lf 108860778528776) (lf 7047274567) (lf 7047274567)) (node (lf 3391789) (lf 1107999867609726998) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 1062940778772758566) (lf 13355901063)) (node (lf 97318524510351) (lf 1008916274136809488) (lf 97318524510351) (lf 97318524510351)) (node (lf 5033746447) (lf 882790748243132424) (lf 5033746447) (lf 5033746447)) (node (lf 7852679251) (lf 9002686725987477143566) (lf 7852679251) (lf 7852679251))) (node (node (lf 11678113930) (lf 123156241842192) (lf 13960085592) (lf 11678113930)) (node (lf 65424633159703) (lf 9150503887250951602216) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 11007123492) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150697582724241866934) (lf 127552879132686) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1843393) (lf 1008913530995081268) (lf 1098986069003272260) (lf 1843393)) (node (lf 16980091061) (lf 7379508373079091216430) (lf 16980091061) (lf 16980091061)) (node (lf 123709958095056) (lf 6124958618387998687240) (lf 123709958095056) (lf 123709958095056)) (node (lf 3293449) (lf 7305649325995941199894) (lf 3293449) (lf 3293449))) (node (node (lf 10920940896786378424328) (lf 1135030262339436640) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1035937878814244998) (lf 7527136373262611120182) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781927) (lf 6051171644292049518604) (lf 16577781927) (lf 16577781927)) (node (lf 3506491) (lf 747687701855387684) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286727) (lf 3440961) (lf 8560036937906308562980) (lf 286727)) (node (lf 128104984289447) (lf 783718697226534928) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259987013) (lf 9298023804341949300790) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032777) (lf 936830095748923404) (lf 8121032777) (lf 8121032777))) (node (node (lf 40133315338247) (lf 3408241) (lf 7305793449980110340134) (lf 40133315338247)) (node (lf 105015240155279) (lf 1008918473160097808) (lf 105015240155279) (lf 105015240155279)) (node (lf 183625824419854) (lf 1062934733338279944) (lf 183625824419854) (lf 183625824419854)) (node (lf 16443662515) (lf 7231862345302922264590) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224988445433233416) (lf 136352529055760) (lf 135253890302070) (lf 1224988445433233416)) (node (lf 93696104730988573316399126) (lf 9298113868637915480104) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 891803996086911014) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440295513) (lf 792716007721582612) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 417827) (lf 864791194952532022) (lf 129755526299716) (lf 417827)) (node (lf 532543) (lf 9150395804158429397038) (lf 532543) (lf 532543)) (node (lf 843843) (lf 8707529810309797806088) (lf 843843) (lf 843843)) (node (lf 3375377) (lf 792724803948953622) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1335443) (lf 3424585) (lf 1044925280483213348) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 918828887084204048) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614601) (lf 7896107289032050409536) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117020816129196200) (lf 11812306956) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1138699) (lf 3187075) (lf 1044949473900167206) (lf 1138699)) (node (lf 106114751766697) (lf 7379472340983537303592) (lf 106114751766697) (lf 106114751766697)) (node (lf 16309215443) (lf 1071941932861472780) (lf 16309215443) (lf 16309215443)) (node (lf 112434528969722038816768052) (lf 9076545759876487626766) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3556941829) (lf 783720896249823267) (lf 891820483057057848) (lf 3556941829)) (node (lf 66524279136297) (lf 7379508371979579588652) (lf 66524279136297) (lf 66524279136297)) (node (lf 761931) (lf 108862053597240) (lf 761931) (lf 761931)) (node (lf 16712122600) (lf 7231871355800711905300) (lf 16712122600) (lf 16712122600))) (node (node (lf 99517413499013) (lf 918839882200670272) (lf 129755660517446) (lf 99517413499013)) (node (lf 175926223011896) (lf 7822320302841473335342) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990851) (lf 936839991085285384) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 1062946279149895702) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 1044925280483475492) (lf 11074084997)) (node (lf 97318390292645) (lf 819754091852234768) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 9298276011418640646208) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 1044912086343942156) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217707533) (lf 107213926793232) (lf 134151559610406) (lf 42334217707533)) (node (lf 8929043885775664726162) (lf 6715425583125804515368) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510330671253) (lf 698140415546802196) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664330421) (lf 1044913185855307790) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282159251) (lf 963864889196724268) (lf 1703992) (lf 12282159251)) (node (lf 11585104751533025017898) (lf 7527136367765052981292) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510321749) (lf 108862053744710) (lf 6510321749) (lf 6510321749)) (node (lf 16577847519) (lf 81369766494228) (lf 16577847519) (lf 16577847519))) (node (node (lf 88858040197222780681601030) (lf 1117002669690388552) (lf 16510484598) (lf 88858040197222780681601030)) (node (lf 97926681115943860034904130) (lf 9298276001523035996206) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241445) (lf 9127264264) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 9076680872263355498518) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617434119) (lf 3440993) (lf 96768164036646) (lf 2617434119)) (node (lf 8707709976289488437388) (lf 1135007169977434128) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301325) (lf 9298167936022699835476) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927727) (lf 6051207674188580175886) (lf 7449927727) (lf 7449927727))) (node (node (lf 3154255887) (lf 112155286593552) (lf 1062957276011003972) (lf 3154255887)) (node (lf 1098981675319574692) (lf 8265006128515753967656) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12617969311018801217558) (lf 1062934734277804054) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16712130791) (lf 9076689875064563744782) (lf 16712130791) (lf 16712130791))) (node (node (lf 6241296397) (lf 1135014320159031342) (lf 891820484265033796) (lf 6241296397)) (node (lf 8389140541) (lf 7896161321232462676012) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 1062977065811017832) (lf 15101321431) (lf 15101321431)) (node (lf 3326211) (lf 1062930883168370708) (lf 3326211) (lf 3326211))) (node (node (lf 31338833174565) (lf 1117009266760155220) (lf 135255768875116) (lf 31338833174565)) (node (lf 1630279) (lf 9298059832039456702516) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1044909887320686600) (lf 7986798663) (lf 7986798663)) (node (lf 3506479) (lf 1107967979624792086) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 91270471270436) (lf 1106053)) (node (lf 128104447385737) (lf 900812289282998288) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 9298059833138968330294) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 792723703766220812) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9740061023700435124228) (lf 3391859) (lf 8707745999584586399782) (lf 9740061023700435124228)) (node (lf 131403384971407) (lf 1008922871206674448) (lf 131403384971407) (lf 131403384971407)) (node (lf 123159329734856) (lf 698136016963354636) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727597867123) (lf 8560027918612425900046) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1543675923) (lf 138551552344080) (lf 130853695766616) (lf 1543675923)) (node (lf 135802505322663) (lf 9298167911833444024360) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769431) (lf 1062940781927301158) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077753) (lf 675621313871790100) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1466531) (lf 954870335600754742) (lf 114362497564742) (lf 1466531)) (node (lf 12953575607) (lf 7527091332868290822190) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 8559964864919107715080) (lf 1892581) (lf 1892581)) (node (lf 3522833) (lf 936839992024809494) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3391821) (lf 882795692824231972) (lf 872488965)) (node (lf 11745452171) (lf 1116987273641295888) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 7822338327135587500096) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 1098955282677432332) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033287691) (lf 3416479) (lf 1107999868683468838) (lf 5033287691)) (node (lf 105564995961004) (lf 9150359772062875484200) (lf 105564995961004) (lf 105564995961004)) (node (lf 46734814781461) (lf 738675560569667598) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641320629) (lf 891809492772634638) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12147925139) (lf 819749701120606252) (lf 1071964470836232248) (lf 12147925139)) (node (lf 66524816023593) (lf 8264952087519248678956) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827037) (lf 129752774836280) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 8560036929110215540756) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113757855906) (lf 963875884313002048) (lf 129756331606104) (lf 8412526040113757855906)) (node (lf 1597507) (lf 7896125293534955274286) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 91268592222216) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 11812388886) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3211609) (lf 8707908128071660404772) (lf 13221601413)) (node (lf 97318390243469) (lf 954862082686615568) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 8265096218100487585864) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 127552744914956) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552835723) (lf 107214061027344) (lf 13960085560) (lf 112711552835723)) (node (lf 64324987412501) (lf 8264952085320225423400) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364884) (lf 85222083723284) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040563618382004) (lf 7305793436785970806798) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14429905047) (lf 1008913530458210348) (lf 135247849783352) (lf 14429905047)) (node (lf 1548443) (lf 9150449846254446313516) (lf 1548443) (lf 1548443)) (node (lf 8389369941) (lf 13288824902) (lf 8389369941) (lf 8389369941)) (node (lf 16510599358) (lf 107762072190996) (lf 16510599358) (lf 16510599358))) (node (node (lf 100617059377319) (lf 954875284275494988) (lf 1108013059601662040) (lf 100617059377319)) (node (lf 97926681115943859833552900) (lf 8264961099116549947444) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 8560172030501967134728) (lf 16443547845) (lf 16443547845)) (node (lf 3260711) (lf 8560181045397803286550) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 1098975077242667046) (lf 10134560903)) (node (lf 34637770711055) (lf 963875879145439248) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132676) (lf 129752774959212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407344877742) (lf 7231799294908138962958) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 122891) (lf 116559171977232) (lf 108863463030854) (lf 122891)) (node (lf 1098981675319459988) (lf 7822320299542938452008) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 118211661586583) (lf 90170355810340) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775440055) (lf 1062963870799069198) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 156136825651212) (lf 900827139937992756) (lf 1044949475913433156) (lf 156136825651212)) (node (lf 499757) (lf 8265105209906579554348) (lf 499757) (lf 499757)) (node (lf 193520556802136) (lf 1108015261108060268) (lf 193520556802136) (lf 193520556802136)) (node (lf 3482023) (lf 127553281785876) (lf 3482023) (lf 3482023))) (node (node (lf 57728185999399) (lf 1008923977362178134) (lf 57728185999399) (lf 57728185999399)) (node (lf 6912794631) (lf 9150539922645040398388) (lf 6912794631) (lf 6912794631)) (node (lf 16577798375) (lf 9076842994153359736840) (lf 16577798375) (lf 16577798375)) (node (lf 3522869) (lf 9076843001849941131286) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 96768029818916) (lf 1597573)) (node (lf 8560081976655523119240) (lf 1008898681950502928) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57730333745161) (lf 8265096208204882935862) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835899593) (lf 90169349013516) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9740205152083120300038) (lf 3309941) (lf 936857585284857894) (lf 9740205152083120300038)) (node (lf 8781505959783715651750) (lf 1117010363385823248) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123159329734856) (lf 96767426265100) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727597867093) (lf 747675607227482126) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161191059) (lf 810740302842593320) (lf 1108013063494090856) (lf 14161191059)) (node (lf 1107989974220161174) (lf 7527055302971760164908) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426865737) (lf 107763951951940) (lf 66526426865737) (lf 66526426865737)) (node (lf 13872496543863466164280) (lf 738671706507608084) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 29139809902597) (lf 1116992774085738550) (lf 1107999870830952518) (lf 29139809902597)) (node (lf 1564855) (lf 9150404811357684154414) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 792723703497785352) (lf 1876131) (lf 1876131)) (node (lf 3195157) (lf 8781397859094644441110) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3359055) (lf 107763145932836) (lf 1409392645)) (node (lf 1417261) (lf 864786790262095888) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 9298077853035035983936) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 8707745985290935238668) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3539325) (lf 1071947978161979430) (lf 13624270987)) (node (lf 3691421747) (lf 7084333443002902364200) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 882790748645785614) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 1062946278613024782) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14295670933) (lf 900827139401121836) (lf 108857557303352) (lf 14295670933)) (node (lf 11511308769138242388008) (lf 7379517379178834346028) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1827027) (lf 891820488761327684) (lf 1827027) (lf 1827027)) (node (lf 114852565098911132447113276) (lf 96766956077076) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1368103) (lf 1116998268757762112) (lf 1704024) (lf 1368103)) (node (lf 680003) (lf 8265096203806836424750) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 114361021562888) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 82469278122006) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3359067) (lf 9003074047650059616292) (lf 1105927)) (node (lf 130304007577741) (lf 1135006070465789968) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 9298167929425630068808) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127393965) (lf 6124985643284297842702) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891447050372) (lf 100066497314832) (lf 130853695766584) (lf 918828891447050372)) (node (lf 64324987297813) (lf 7822239234749645635624) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 1071941933398343700) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 8781532962685419290638) (lf 2023543) (lf 2023543))) (node (node (lf 1237141) (lf 1135014320024813612) (lf 1099005860212703288) (lf 1237141)) (node (lf 1466539) (lf 8265042159511796252716) (lf 1466539) (lf 1466539)) (node (lf 1024093) (lf 129756331991148) (lf 1024093) (lf 1024093)) (node (lf 3187075) (lf 9002902902068126203924) (lf 3187075) (lf 3187075))) (node (node (lf 127005875364007) (lf 1117004868713644108) (lf 1108019656671527000) (lf 127005875364007)) (node (lf 125908377215173) (lf 7822284277342989189172) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 936857583271591944) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 9076689879462610255894) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 114360349818918) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 918844280247222288) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854107422429315212) (lf 747682759421771784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 24696963176) (lf 8559964868217642598414) (lf 24696963176) (lf 24696963176))) (node (node (lf 95667109314694) (lf 117658683621392) (lf 1098987172541661254) (lf 95667109314694)) (node (lf 31339772698647) (lf 7822338313941447966760) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068439) (lf 1044925283906158628) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 1062927584633487374) (lf 16577781975) (lf 16577781975))) (node (node (lf 19193643030) (lf 963869287243235380) (lf 13960249412) (lf 19193643030)) (node (lf 12953559213) (lf 9298167914032467279916) (lf 12953559213) (lf 12953559213)) (node (lf 23623114840) (lf 792710509358055432) (lf 23623114840) (lf 23623114840)) (node (lf 3178761) (lf 792723704437309462) (lf 3178761) (lf 3178761))) (node (node (lf 57727112224777) (lf 1135024766928781398) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023044231) (lf 9150593965840568942644) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911047) (lf 130851011411976) (lf 16040911047) (lf 16040911047)) (node (lf 3277113) (lf 134150485868566) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 11812503588) (lf 1597575)) (node (lf 1400875) (lf 810742494416699408) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 9298167919530025418806) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117020816129425608) (lf 96766418944012) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11342520453) (lf 3309943) (lf 8781541983078813581350) (lf 11342520453)) (node (lf 8781505959233624260750) (lf 1135043453861691408) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7718232147) (lf 114359612309516) (lf 7718232147) (lf 7718232147)) (node (lf 68727329169461) (lf 747675609374965774) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7748434236364146507923) (lf 954870334661230632) (lf 15973351534) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 9150368781461153497132) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691900403601495457864) (lf 127555161251944) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905708437736) (lf 8707601874500905631764) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88255274414891845003001860) (lf 900825489529700416) (lf 13288276038) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 7896071250339426730030) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 8707601867903835865096) (lf 1892515) (lf 1892515)) (node (lf 3211543) (lf 891809493309505558) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 9002902910864219226148) (lf 4630683653)) (node (lf 11068316684945203691532) (lf 963865983540641808) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1663051) (lf 8265105220901695832128) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 114358605250572) (lf 7315693613) (lf 7315693613))) (node (node (lf 3020005387) (lf 107213658325008) (lf 9003056034351061729318) (lf 3020005387)) (node (lf 12148170899) (lf 7895990182247599030312) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319301) (lf 1062934733740933134) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641205941) (lf 882783596854050830) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3691175943) (lf 954857689941966892) (lf 13288128568) (lf 3691175943)) (node (lf 516147) (lf 8264961094718503436332) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 1062957274601717828) (lf 1728667) (lf 1728667)) (node (lf 139104597409980) (lf 11812372500) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 56628540153895) (lf 918844288233209928) (lf 15570960488) (lf 56628540153895)) (node (lf 1728707) (lf 9150548926545760272430) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1098975075229401096) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 7305793441184017317910) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3539291) (lf 96768163774502) (lf 4764803079)) (node (lf 8707709976289488486564) (lf 954863182198259728) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301381) (lf 8265105227498765598796) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413930401964) (lf 936830095883141134) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1171471) (lf 109955994902544) (lf 891820490170613828) (lf 1171471)) (node (lf 134702322573461) (lf 7379562412976084877352) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254295) (lf 85222217941014) (lf 65426915254295) (lf 65426915254295)) (node (lf 113038991888536552793096246) (lf 891790797451083790) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10067542152) (lf 954870335063883822) (lf 15972810808) (lf 10067542152)) (node (lf 1548349) (lf 7896125292435443646508) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 129752774836312) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 1062963871201722388) (lf 3260675) (lf 3260675))) (node (node (lf 8486285992611741450374) (lf 1135019269370642508) (lf 9076897090125446414440) (lf 8486285992611741450374)) (node (lf 7822338331541218279556) (lf 9298023803242437673012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 114358336815112) (lf 7047274535) (lf 7047274535)) (node (lf 3457325) (lf 13959872534) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 1071947978161717286) (lf 13356032135)) (node (lf 131403519221931) (lf 1117002666804314128) (lf 131403519221931) (lf 131403519221931)) (node (lf 7449698319) (lf 891797947497889800) (lf 7449698319) (lf 7449698319)) (node (lf 7852679219) (lf 9076473702282449567758) (lf 7852679219) (lf 7852679219))) (node (node (lf 11678113926) (lf 123151745310736) (lf 127557308907624) (lf 11678113926)) (node (lf 93694038668630720082395158) (lf 9298077839840896450600) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951382) (lf 11006861348) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 9076870019049658892302) (lf 2039929) (lf 2039929))) (node (node (lf 1835200) (lf 1116991674574110772) (lf 13154058308) (lf 1835200)) (node (lf 16980091053) (lf 7527082325669036064814) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 792711608869699592) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 738672808166719510) (lf 3326217) (lf 3326217))) (node (node (lf 97318121824421) (lf 1135030264486920288) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466154191170060422) (lf 7822284278442500816950) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 792711609138135052) (lf 15503777959) (lf 15503777959)) (node (lf 3522875) (lf 7231871364596804927524) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p34478 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x78205cc16301714ae6752927d89663bfa934c28104f60d72912c5bf05a249f41e64eff801200042d985d90e2649a20e8c2f103a20214043805b00ba017c02c8eff2582055c91292b91dba0a0c84b52b980ae002400083bb07f6116427c85d70bfe17c479590af214a429c2598707255716cc934c60f24aa0f32912c3c1010e01740418057087a10d42f883bb0802135c27c92251e5641dc85790a524bf12cc3859015818a497a77fc3c100b6017402f808300ae002400090ed1f4241941dd8157031617fc79a90cf21fa116420081e1096610f426b84f90406441c80a870b0b7e147c92d83cc83a34afc0e8805900b63a0402d805d05063e620e8d2bf03a2055c249857b0af212441e082f100ba017c02c808300ae3bfc21c9269244a3a6a934c05d00be0a0c8514eff85e2015c1dd84251dfe0554200802102c2046c2cc84490a853bfe02b805d05e24b3c042808700b213e477f8e9f1d423a9c06292a69dff0f041788085010e0164041805725723a3606281ff050a4aac77f8ec51cc249a474652aba57a3b1c9348e629dff4a9c77f92ab1d954b3e92980f9259200849618154a57f0744042808700b6017402f805900ae4afc2478f870af615e40ab90fb00ae0eec1fd84590be24ab295fc05b257e3eba966c87b2597220c42852c78d0e0b1a95fc2f100be055c95f857b0af243ec042808700ba016402b83bb084a4ab40aa8401004217fc07c8e94a55b135c27c84ef018a015c95d92c70a864ab4964c0b701f149b616a8bee8f6749b43d952ada55a3aca963cf3921a6442c88b84b30e16497a962c3bb07f54b0673982831f1d4a663898f9a83a3030c0e8445987760ff20e8c1d105e202ec22c92bea44b081c95c44598ab60f04042808700ba017c02c808300ae11649128471077a111c07c8edd1d3a062c2ff81e107fa081c21e5225891648941508adf06ca480a22cc3c100ba017c02c80572532116487692a320c9116602b805f00ba016c02c83c125323e1c95d855b0af24894962822908b24b0491e4f879f3e0eec7c352c580be015c87d83bb07f64b0e2778542a583017c02b8349245643ec1fe85f70bfe0a5a912cb4506ca489295fc1d102fd4ae60c592b8a5470eec95152bd850607fc1038e8e83a302141c580c303a149a61689268a577494c65952b385ba174434386d283a3016402d817d25660e4494081d0a57307842f985ff0871074602c805f00b605f4959839100ba015c0e88eb121da3e848328293077617fc95bc40109ea13e43a941d180b601640be92b31f5e05f40e88494a55300840aa41d185e2017402f805703a22444838927521f507461c8805d00be020c02b92a903a243ec1dd840109ea13e43a752b587220eb294ad2950f654ace15182a5155a05cc2a68774a5631214957c76f0f711dd63ba87b2a5334a0c2459298a55b4a9c75d52ab8e2649ca954c21b084a418a953c7070bb6495a952c2831cdd3e1e7cf8f87254717fc1fe52a18bfa078294fc18b03c54a761bb82a707594a6e1ba83aca5333ac422380f8a52f08a4150829aa52b22e44315293826204d401552918b421b32947c55f09994a361dd8400a51749bc2ba5289877617fc2005287831617fc0f15285902622a43fa52838ab6122c238528186ee0eb293fc6370ce91e1644d8784906f22e441b527d825a205c3ccc8830f31220644d8880a4f71a0c36552598ab611c23f7d2590f2d1dce3b987eea4f315741be8742a4ef22a440952758bfe0782939c66524ad211e45c8846a4e31f5c432483d89121dbe3b7883c8fbb22bc3ee47758eea218c2ba526fa40e2192936c8b9115521263b68848a4d70a941d652698012001c00085bf0796067c933c81910c21f1a932c56308ed498e1bb923ca4c318dc33c525f801200041e4925d8a3e496e40992599152213a3d4c7ed114a1eaa3b5c8650ed61ea40b65257801200042d983cb0c1e495640988a910f1494e0b180f8a4a31a641b68732a49f18b432d524d8fda2294458524b84520a5a314c5ef0c3d189e313858f0c5149268fa88b4a48f02ec31b923ca48b488432188b3248719d4444c76f111148861b79220a4670dac919524186ae0a7a91fc18d031e0d7291ec22904c548ee3e588a7102148e62238542a46f182433b52158e56485291ac06d014a004407c52338e56155c34c8732a4631dbc3c58108a45f20143ebc8af0f511e368fc839e8ee31dc43c647578eae1f5c113522d83460dec12e47eb915e1faa915c3bd077e150a470c8e511c200aa914c50b093612ea913c0d1034e0992912d21d144948269048678a447048434684cea443155c3218734a43f0af490d521d81d2480a90dc22906f60d7290cc55702d947e69038804915b1cac1b886430cea221444387750ed620dc45691f90e69485e15b8300a42b155c39952138b9e0f8a908c7bf241f229c3e540fd81fa006407f480d8ee620323f4c7730fd121c63ab88710b191f9644587e48fc722e43f1520d8942133a905c6750e6a48264439207915e22b2902c06d01f1480e1c383a3240305e48ffc80323fb22e43d947bb90da1eea8fdc34b062947e62938486a3ef0dec12f51f58ee21eba8f9c0c302de47c60848b638f5222bc3c443a7874e2d8c0628a2e874f030c0658a88874b0e9c19c83a4a3df15341b2816ca3db0e1c0bb51eb8cd219da8f4c44508dd) (ReplayFast.packedGroup 6 0x11946598e591d4a3ab272cc05908ca17fc04383bb00ae4b442008eb51d66135c27c8ebb0e0e055c80a8e5888cb17fc1dd805900ae03f496492bb08b21004149841f09ea13bc23290e90a8615ec96892d321c939c61cd817e8baf220c3fb446580ae17fc1dd840101fa0a4c27c84f509ae015c9688085010e01640ab92ad0af6175c23290d7221e3cec88e87092029175e79c90d32216497c88b44658bb2119486891130e12175c92b446588ca4a9c2ebc44b0925119686d927d1e7907461788085010e016c02e805f00b2015c003800103a2119474d8fcb1ce23efc7cf8f8d0506062c0f181db0b1e16642eb85fd0be607fc7eb8fcf1efa3ecc2da87090c1e21e43ad87c1033a08dc11e92e31fa13a6e178805b00ba016402b8e9b1f423e3c96092869d370bc402d805d00ae123c7c5841f08b217dc7cb92e51f2a017402d805725a219c47c9448f80b6016402b85ff250e4b7c9528f9c88cb0bc4042808700ba017c02c805708ca123c76e90ed212e0a0c0c581e303b617e42f981ff02ae46548c89039226a3d4487a918e891f119402e805f00b23b8c74d80fd00ba017c2328ee320c6074424790869da70ee40c480550055123e02e805f00b23a6c145909f091e15e4974909d0ce2426c2158494891f0bc402b805d00be016474d80f90042055400892c90516427c1dc8d07091e426c76984a10ce242a484e448f877210ac2e2848f07c6404e25085429dc711940e882f1010a021c02f805900ae001c000818b2026078c0ed858f0b32175c2fe85f301fa3b3c7578ee71dc207fc7448ec10b6a1c2430788790eb61f040ce8237047a3b8c971c4610cb9404e23281d100be01648098ecf1d5e016402f828525c63b92975c085010e017c02c805500a63a2487a8e5ca5c7062c1788085010e017c02c805702ae39747608edf25ce07842c785990be63b843388ee308c2197412892e2a5cf0214043805f00b2081c0ff8ee125c73a2487ac2d121e9404e1418293051a404a87ac0070002176438985b525c5404e02f8465219a055c79981d121be0ee487a818b05e2021c05d805701f24b24008802102aa4b9c21585c50be6123c1f083e303c2118425084cf040643cc31a901304c216ac168823d0d6a2c9a973c05f1a3243c49738ed30af219c487992e988c2124a769ced30a854b9e1dc84a10ce243cc854c5cb08c20f92769c57b08be124a232c1d105e2017402c805708ca4a1c76980fd1d393b4e178928701fa3a646588ea5883e0eec22c83fb0b1e166427a84ef091e150c22b844900220f82247c57b08be123a232ced303a2021c02e805902ae119484490651d3a3cac83b90a5051642ac68483bb05e2015c07c92c9002200840aa84d709ea13e427790af0a861c2c3f7c7ef08d642a433890a71d471084967446b8b9611ac1f247ef895a13143f782d52159119602e805900ae441c2328e99083e017402c805725a2116475085f71d4a19c475192e588c21242232c3bb05e2015c14580f925924b4492980110042055427a84ef08ca107c22c858f07c2117c2a14465a12242342a186710af611948475107877641846808e95083e03e4964845907f600442c784f509de0f841f1855f0a853b5620f8ed49da70bc402b818b0bfe07840e88085010e016404180070002055c76991071d62397c7758ec3050a081c0ff8ef11dda3a2c38985d925c9441e02b85ff0506438479a90fd220e43fc21084588fdf001400087ee8f2f22a43cb510785060a4c88190cf05e2015c0c585ff03c2180410e85d300aa441a96bc37502fd441e3898d1b0776015c20092c909ae13d427c84ef220e150c338910108d60f9425684c50a3e441442982d50b6219ec35388978eca225a769c2f100ae062c2ff81e103a2016496b8283040e3b4c96f8ed49da70bc402b818b0bfe0784043808503a24b5c0ff8283050a055c02c8e5a998333042a14e5b8776015c003800108b2100420f84f91cb63b4c76b8ebf1d0e3b642f0871325cb16d416892e38c1e067c970d2db10f14b5e02b85ff00b24b5c75692df883e116296cc5d300aa0f8296bc0570bfe0eec02c829325764b4496484590802107c27a84ef21d243942a1857b25a719c4873846588ca124a7e9c861103139a62fb840083a30744178805b00ba017c02b8e691fa63f2c9438f8e9fa70214043805d00be015c0ab8fd321da425c89a918f0316078c0ed85f90be607fc8ca92d723213f4e043805d00b2015c9438e9d214a3cac83b80f70042055426b84f9202a1c2c8574e6983a20bc4042808700b6017402f805725a639a47cf8f8d0316078c0ed85fd0bf217cc0ff8fd71fa63f3c7be92d91f6539a617881d125a6016c02e805900ae4a1c07e8e68a5ab020c0af52d382ae4b4c07e92d4a02b12cc80a47ef825a1fbc28f52dd909e4b6e45487c0a5b31c243e452d78e263bfc3e484b31e354b56042808700ba017c02c80571d363b7c72e8ec10316078c25985f90be63b9477f8ee0a5a7015c94383bb010a021c02e805900ae002400092d101fa3a7c72b8e971d4212cc2d987131dfe0f3475288130bee1d6c200884f09ae147a968c425259f17c422c52bf89663bfc7cd52738e2639d23e4c5d90b66001c00092730c1e031c43f819d0ed31da43e452bd810a021c02f805900ae062c14282831dca39747608edf09663bfc77085f3040e)) (q (ReplayFast.packedGroup 6 0x1c1c86d428787321d4a0f1c5c507b907462e382030c4503fe2da819c800f078c02d800700be3f62043c3970e99001e0f1805b00ba016402b80071f4239cc96080fe80131d943cd400783c6016c02e8f99000e17fc1dd81e3010a021c02d805900ae00240e892871d4a0a1c73d8e770802116433786fb083e18b473f8e751cde39e422792a6850f00240f1800700ae016402d80ff03a30a0c1428e7a8013001c0f1805b1f52078c02d80591cd6015c14980fe800f17fc0f1805b00ae0a1c00492871d4a001c1dd840103a23ee47f0870b0df63fba0e8c1d11f6e1c1c37d8fba83a31c4c38486fb1fcd001e1438057031617fc00481df03fe3a940f181d1010a021c02d8059000e00041488e771cce39b42ec83348523015c07f8009850e078c02d805900ae0a0c00486ff091e073c14884250c4d123e2ff818b03c2081c148ce7724e639b2004c28705060a440e781e30bfe062c042808700b60164041805725a2116473b841f0bb239d40af8e6f00121f242588e671cfa01442e882e303650a4614385ff0316078c042808700b6016402b848f03c2081c0ff8e770f92399a143c5ff0776078c02d805d00be016402b8e6b1f0e4b44200841f1f4a135c7d18f9d050e03ec00880212532078c02d8087010a3e9495f8f070bb200243e484ad09623ddc7d5828d85c604e2143c1e300b601647358085010e0a3414892990bb233740c5925700121f2480a844f09623ddc7838fa71f56014417185c9036606d40e7825906ba045496341e380ba017c02c8057050e078c76e90ed1cae425a0f1c28700ba017c0f190a2897f12fc2628542850315b40bf41e3850e017c02c8057031639a475782811dca0a142fc8ea503c6077c77083111d823b9c2ed87090ec10a06140828700be016473487f706223b04773870b1dbd1fde140828700be01647348eaf0316017c02c805702ae39747608edf0e164b9c9508ee685030a1c02f80591cd23abc0c5805705023a9477085d90ec2077c0ed858f061a0c24760805f00b232e4042808702ae397476f927d1cbe43d4767835d1d124bac12381b08ec3017c02c80571d5e3a9477081d1010a021c003800103fe3a2476083358b6a183c43c887b0eb61d843e087f7033a0cd411b839b055d0a0602f828700b239a465c8eaf031607441408ea70612073c76092690756017c02c8cb9010a021c0ab8e5d1dbe397c77082b3243e09347448e9b05a23a2c7674e5f810a021c02f805924fa43d47678e8925d6174c72f4ea7850e017c02c8e691d5e07440c58085010e017c02c805702ae397495e8ec11dbe4b9c7678ad515b6078421585fd0e4d3a960c585f3040e077a745c42b159539a602b8e57050e017c87d4e57850603fa27ac579092911962e1862087f7008407c400980120004955428788ca0eec042808700ba016402b8009000a00040ab8e6907f63a747959077214a0a1c37f870b0e261c4485790a7215a13e42fd85c307fe1884210820d2112400c2599224850f42940ab8f2b09ea0a1a684c2c506b91fbe2af8474850f41dc1dd805701fa100407c82870516163c2cf85fb0be2004401090ab214e055487a831520060af40d982a1036913d6852907702ae3cac26b9015211213bc27a84d71a120eec02b80fd01f24b2414580110a861fbc85543fb88ca017402c805707f63a5c74f8e570e161c4c7538ea109f23b5272bc46500b201741fd8e9f1d2e055c72b8e8b1d493c5636087249dab0eec21285f107fd3a9602c805d19620eec042808700ae4b4475284011d423a642fb92b89d17119402c805d07f63a7c0ab8e571962021c02b84d7202a3a9474c43fb9cd211941dd81d1010a016c02e80590106015c07e80f925924b4492982870022008401183fb1d163b5420085fb1e2a41ec83c870721053c5678a90b30e16430278ac7130e1242e276ac14f1daa15142bd8ad91dc71dd40ba4e8ba5a20eec10c82a505423a2c76a84011e4605521fdc05701f2008c01080111cd203f4145828725a2055c23283bb03a20214043805d1dc63cec20083fb02aa163c2fd841f062a0af40d98f1520e641ec83f87c91ff93c567988f15211a42cc7978e9b200d3cc684890b71e623a6c8054f159e2a3cf484587c920093c5679387c91e293cf687a927d1ffd3cee02b92d109f2053c3938ada9dc7015c07c8023002239a407e828725a211941dd808304320a941508e8b1dc6053c2008f238b1e17ec0da8eff857a0c52771c05701f2008492992c902aa3b5627a92c29d1715ec0bf4e6982ae11941dd8085010e017402c805720ca417c7919067220e12cc96890690e263bfc80a906d09ae39a272cc3670745119623285ff1cb1397e12681b09cb74b6c3fa44659cb611942ff818b010a021c02c8057250e07841418285040e07fc7618ef11dda3a2c0ab8e5f21ea3baa72dc5ff1cb2119402c8eb10bfe015c943829305220eec95b48518ec2214428f446588ca396a746c237055d396e2ff8057250e39661dd80571cb1119602b84650bfe0eec72cc14f0801119623285ff00ae062c0f081ff040e0a147468e59010a021c02c815700ae116472d8ed49d1b17fc1dd80571d1a100274dc5bf0012000425982d1079a4a141994e8d89f2119472c85ff00ae4b44746814f250d3a36042808700b2053c0c5805703c2055c7464e59850603f2232c05900ae) (ReplayFast.packedGroup 6 0x8d60c6823483bf062c0ef41dd83160772224c3bd089106d60c481b4836706240d941af831206ba0d8c1890361076e0c581da87bf0ee41ef43e587720f921ffc3bb07fd0b1e0c782c689570efc25541ad831206b290ac37324290f861dc83e087bb0ee41ee431180f60c42985c5fb26153a9603b8ea49d170e5c745528780fe4a1a96cc3b925b14d062ef8876a67f118c1f0533d86ae0d4c18a533b805616740ef5339894213ea950c205014921de20892a08397177c0c1887703954cde16f835ca66b1e5c096426780e2062c102828303bd0986130834d04cd4ca6912925b0a45445e296834726522172883c06703064b7c8839116a37b10448de533380e61162998c03f23794cbe039932d8bee1162995c62d0cb1487e1ca921e8f5f1ebc1a3932990da1ff23e9c8010fa54ba60f792e8a64f111c23a53258ad60a1a991c5f50c5a16aa950c03f1d9e49548de425383de094a43bc8770c1d0c460c5831125414c863ac881e8f4b1e940a2484190ca22bc42051bd876216cc8de531f806a025298ed22f07394c461d99310898f045c2a144c1898e130298dc18304e207221e6c3b107994c660c181caa5d3060c2ef92e8a62f0df41ae53158206024a2d8c5b10e1a42a2989c03101294c4626e83f0a61f18bc2a1530d80fe4a2243fc87f0efd13b627984eca6170eec03e84f907fd443e033910ea613157c26753078422188a982c5bb096e1a9a981c2f90f963f5a3fcc8b90ff20d1a95bc5f1256d4c0608792ff896600fc09652fd84fe0d7297dc5c125714be62d0866ea5ef0df4172510385ee4a12409c3b11025228603385e9221d0ff61dd85f108520ff244fc18b2205135636f88a10fa51346268853109a9204e259803f0a3e213c42988a910c2204c44f83cd0b021b7a97ac37704b91e963d2880110a94bce378850087c70ee41f152f18b2219ba977c53d0a7213ea976c269055918962e186248f3b229c3ce52a9a55203da975c04b0271160e2c1857f25d30bdc0e552e78be61882972c4b50d4d3f5e0c18fd6a5c7204c25988a9109e148a96fc10f02893a961418ea4a4e716742cf802a904749cc41152d380ba025295bc5c5256d13b62768542a58f012c06a52c38dc216aa960c05f0bcd4afe185830f06b94af621086229143200445048978bde18820f0c18b03c1206644b8818a577008406d4fd78bd23f5a95cc62d0cb902661cc835c812f025c0008098a56f108430f52ad8c5a19ba955c5ed0cdd495e92b8658a54f1f5c3da4f3d9e7a204a952c2c902714a8e01a9224a533060c2f482fd03954a160c185eb039549f61d981830bd6072c1f882f109ae1bf22f3c3b30bce136c1f85275850a3a928a2c05302bd094e17b870f05aa1f2c8a2424984a609241ae527390c21f4292fc53908dd495e2d086caa44b0ec42dd84b10799140e33585aa8a03140429b8502a42701fc951520b894213fa8ebc6830b9e16aa8dec4b3079946561dc9212a2c342a402f887d012a1df6430877c863717ec03983fe86330c641a8831a9dab060476a51458306445a88ec18303da07247c38094a22f177c03381ca87f30eec1fc510f8306043c17b81cb028a441e3e787a191061e82177c07907f90bae177834b05d5440e03f9274a1eb10ac2e2861ea1b7436c5ef83711649436e1b3836106c62cca86bc52f21730e5c3a750b78dd6021a36ac189009a06b2367c3871ced198636a85930d9d197e33085910cbd42be245855b08f142b645987df91161f7a855c6990d3630f2854c5dd0c1d427e1108276a13b174c0da44c18982150a84bc6830d99424634185cf0d99031e0638e42a1170e541895083a106424484591aca123420c8a1508b8e2246f2843c0eb0cd23bc243fc80110fd06760c08039047a0672841d08323661c3c8a050838e261c348a2507f8d061b42836d101220619c487f4e69872239a2832c0fb045602c41325063877215642ad83e48fff0d1c40787fe8fe322943f850398162035280ac16301a9402e251868a912722a44494335816203e2148c2910669400e0c6822b00553f5e17c81ca9f7f00742d54fab9f561c3c386914e9f57458438991d69f530ecc03583f09f4f1f1444ac88311293e5e15e835c8e0b1c1438191489f2b062c2fc85aa9f0f483c3bb4f77869e150a7a8cf5114ae1a5c5274f518d321a6c54947c18f823cf6454877890ef483c43b481d903a229c3bb44b989723cee4588843914a210a798c72b24153c8e2f686209dcf060493381a091470d941d0476d8eda228a1e5c3b107953b96453881c9dc314d42a084709dbf06040ce47318e561cc276ec5ed0c3d1a1634285429dab0b442da803d033d3b3e2d984110c1d1f2e19987cb114e1fca753c6c70e810376220854908a5036606c801101b939de73b85729d37157c1e884709d1715ac37d874e9d130e3407a81789cb30e1472c4e7d8d861ac42d54e7b86ce152c73cc5751cef0e8c739c86b10da202a737c3930ad21d3c2fa83790aba1d0c31687649cd715a472f4e6984520a8c14d4e678aa619049054e5f87261d4272bc4e90fef21243db47c98ae612d40b6479b8ac61d0a3b2c7410e861a0c2e485aa8ec3014c1ef475b8ef21d66006875b0eb113163188448880301f4200448f8dc21d3c29b868a88030eec27c85fb08010cd688590d30e16445a148c29121a21c2488942918e26))) (q (q (ReplayFast.packedGroup 6 0x15a41cb87430e9e1d443269440a8b3068c1725457857a0ba2a2ac53908e91f663ec88b48ee71dcc422439f873e514e8fc8734a8a314f423a544f86fe20062ae874088a32004228544d88821142a25c137099d493615b836d249a1ccaa24c38b02861b6c0bd8301288f1fc43db54458b9e0f82a21c5f903b951062fa8764a87f129408f543d83d241a2a1dc7b1108950e607a817aa86f17340d954358c1219e2a19c3730aae18dc39a543183460b9aa17c8890ced50b625084fca8571a3417454298882121aa02c5932809509e9578486a84b17ec1fc542382860fa4958817aa49b493416d54218942132aa0fc35304bd50762a786970e65506e34b9214a83350442295417825605c2a0ac7e9107d504e3b688b0a82320c43d6540f8bf64cca400c801116950362e881aea81711242a1540990621152a03c25d045a1962a02c5a10cb1500e02881aca803073c14a53ff8ede12129fec5c7035d4fee03e92c4a7f31e2c3dc481d80ba10342f58095103a0fc292ec4b3007e49741e653f78b8e4fd602381b0914b10a445252bd8b8a4af29f9d3c105a6396a9f8c5eb03914c5e36886cb057a4c5a954c07525514fbe3e3877d27a74f4c04a53ed8ad21d3a989c07926593cf601893131e7a46f29a8c4b726a122be03b88aea7d7177c3898ecea5f3166c97c53e98062104c9cb53e78ff24f9640183a283330b440cc53d18ba64f429f1c7c1033d4f8634382c6a7bf174c02a9390a7bb077c90f81e0a7b701442e882e303654f6602783dea7af174c02a83e4a6c30af49b04117822e12aa9eac28305594c56017805926294f4e0038096a7a301541f153cf88ae150a9bfd37f033d4f2620f93c8a79b01d407c53cb8b8a10ac9e4533180a64cc29e4c04f10e94ece2e293b2a78f1ddc0474ea380fe3a8a9e0c2d327814f1603e92cea78716fc1e553b78be24eda9e0c5bd033d4efe3bf8094a77b10ac3114635888a18d29ddc2bd062d396e72d8332a6ff4dfc09653b99f0e07229dbc42505dd4ed62f88622a76710841f053b18bfe077a9d7c81d01214eb63aa93ab8f0203329d4c03f05a2067a9d3c06705ee4c629d2c5d103654b860208407033e4b8485453a38a5e13fa9d0c58f08b14e7e09b920ca73b052408f539b8b8e06c29ccc0410b7e4e5c168881b0ed2067a9cbc4b307994e5672d8336a72716fc76f926707994e460f081df0366487c0d8538f8ba606ca9c6c049085a02929c5c5d3036147ee08791fb02894e2612781b087fb01cc1fe5387a6221374428c85110414c8608780a9006e0ecc9909310a70b00fc1d8810f11524c029c1c073259d4e06039842901494dfe3cc87c4a6fb012421780a488f301740f8931288e711cc2998478a0972a5c54d8507152122be14988ae9f073e0c26e904aa62301a4988537b8d5616aa409c70b10253de626e8f78a6f30e3c1d653778ae61e4c4325375857a0b929b9c5fd03bd4dc611885aaa6df172439446df89be1b7a9b6c4c907c94dae2cc8658a08341047be53698bda4d9e2e086209eeb13747ba53658766018c0c1810f007e03843ac43c98a46496c1e453638b8617bc38e8620a6c30e5c1ae535fa59620829adc5e709b64d6a9aec55d0e794d6e41092cb0a414d662fb928ca5d3019c97452e3a5c6203a9abc55909994d5692d83c6a6a7156c23741cb8b661c4c0e553518b760f329a7c049269b17141f0504b89c6412a7c1cf7f09b63e0a9a5c20900e202929a4c2c3023d399e7339010a68f133429e8470a67f081403888b8a083137426f9040a66313248ca527d80e64b12452c073114949462f68622a48b111c05c522199e6150a8fdc7a1001947ce3b187d0a3af49dc1e451618b82188a88ec7551021440e8fd83ac9cdf1f4c0e44e67a03207bc7fd48b9850a22be2fc81de91531e6400648a78bfe0ffa452c5f107fd2276035927c8f9315343e445038bea140a44dc05d223922462079160911f1cac733488b8e564912441c36f23e521d61dc933e8b63102c2d848738bda4c1a2c1c0670b0521b61dc91d690d701ac88147058e021c1207fc18101fd21867378e6a8e6f1cac39b419b8302066a0d0c181034106660c08198833f06040cf43c787620f1a1e4c3b107910f3e1d883ce839b060c0e641c78306071a1f8c3b307e107260c181c890bf1cac910485d8e564942399c72b0e651cd63958734901f104499847bd901e1ef23d8c80f0f611e3e407878e8fb321b43ec483390da21aa400c86d10651d9e40087668eff20043bf476390c21d8a429c86110a51e8e43087a29063222c4184829911620a23eac88b0fa91e2e445878a904f229441347ed914a1fb242cc8af10b11e4e45787928f2322bc3c8475f915e1d7a417c8af105d1fee45c87fa822722e4089485b91062272113c89b044d1e0e45487828eab229c3aa468191221a0242cc88f0d01163643a858c90af21cc2c6452d90be14b23fec85b0a591fee42b852c8fb32174296479390b214b21a3c7fd068d1e463fd8346844f1f6411341138f22044a3afc793022500363af800c8ebb1d7400647558eaa00323b1c76300191d9e3b3800ca68b168432d53438bee0fe2942c06b25090c6e1dd831aa583103496042ef87760bba84ec189213906762dc819c898b0ef42624ed583ea3b523b0c3b90ec111ae1dc846a83c70ee40f141d18be6074208fc161023d) (ReplayFast.packedGroup 6 0x4efea988d572a5634fc2d9802d008601341e58c8719f2206c02f81f7277d54d6a988d572a5634fc0b180d5008601340258c8719f2335402f81f71e7a357aa95c04f2a5554c66ab840f080e321c69f80432a57118c80a55299aae4b44a958d4b190e54a4a9893cb1a7e102401a8491089634846ab93cb1a7e07941068cf91a5e4f0c9339532aa6354a40f28d572a56321c9688d4b00be329410b82071a1e17ac9298cbf2a624ee607a93b8aa53355c9688d4b02c654d4a948d3f0b8a4ef42f68d6b090203e465f55299aae150429a83c12a5154d66ab952b190e4b446a585350a7e4f2c69f840924a632fc2408d6b0bda188c2e185c71ada33e46af84cb096234bc0f98aeeaa6716fc0b18edf275208dc66a804b01a554c6a978c872a4a4df4a748d3eaa5f10346af552d853e0ab2a95c5410a6a5494a93937d2a5311dc248552780860292a92c2111a45548e0b08163031601fc01554ffa9fe3b7aa90c28b01f9547e1068d20aa3b494c65f55178506545aa8dc163240932860b0816319414ee69dc93148b0f343c0f68d2e838f060c90781c9038e161c09e8754aa33343c0f88d66aa2f058c080c077020154562ab83730e69544e03f93b0aa23155c39a439f8aae0e7a64fccbb193e040c640550f9a0207c468f48a9915204b27cac62d06aa0d642e093691f2a1b9418b550d8dd213ea40ec4dd103954162f5910e9a2b340466e835506b2345418982f701ce2e4a69dcd3b2a0a101c2088d469a7734dc69e840b1a755416a828d48a9bf172c024842d29bd542e1dd853b0a6a14fc0ae815b099a333c27e8cdf1a4a349c69584b32a1313744f1550781d2323aa82c4051ab94aae31692aaaa0305840b183b9009200aa654ca7701962892650c189008e00aa64ec6ab0d15080e10186209937326c64e8ca11952324402f84b30bcd4a46948865aa9c70d3c1ac93fd2a02538aa81c34f06b217cc101862127fa538c35d950180a20ba2a7fd211039153f6a7e840d081234eaa7ecd370826351aa7dc033005e324aa55c051295553e647d850711e553de0658a1ca9eb1de404754f38efe53c295cc5cb08c24ae2a78c02f27a553be02f83f0a9db172ca6f54e58c5a1d42a6fc46107c14fbe02f81f301294fa60f68094a75f1ae43a052738806188a676c16102c649ca64bd3af2581085e10b8d21192e4fa468b804918f234746768403081a105ca724ced809231e402a8ced005a537c9f7819ca9bf07cc68a53e9992e348410b802d0a8214d429f83c10b6e113c23b94df047a33b4023805118f2333468e84cd08264fa4259881b18921dfc06193d30122079402f805d00b634646808cdd25120fcc0a781e0a9cb53b468f54df8a6a15041e08477192e34842278217069e0d6c13194e500a233341e085350a7e537c68e54e58a6a15041e08477192e34842278217005a0d3c1ad826329ca31e4676844f0b6e34540f9819d15521f1c10e8fd30796100c20494eda59e3462a72cced008a3334a7282d11a2953961a7835929c953ae77383ca96a728940628b52a9d310146af54e780b6023aa72c2e51651537e26684b316b90a6e07c829a9d4f3a9c02a804918e93a9e63e804719e1346e02d92de842f0d3c1ad82630a82058429a81631a42325ca728ced047a085c23a8477077200ac0c5859f1a02346c0f28ea7033a34643df85eb00d6483c0e48269020203d46594d1b831634042cf8597122207ac9de8d1e842f33b411e816102c6537c2278d1b1a2e0ee4015818b0b2e34041f0842d085631e410b81e91221539664b8d21069e0d6c131854102c214d40b181891da600ac23b8d17089e24ec06188eca9c705840b181b10312165401554e1870e0e82a6fc16102c624e449d802a9a73327c2278d389d4f11642118421042d21462b0837d1d4d179e26d88510bcd4f7e2ff807f27bd5376065816ea9b7073c10d54d98a26145453f54d1877e0eec27e54118a92032c0b7941129a1535e2e585c9099553563188542a9570b8ca5554d387720ef423754d18a92519aa67c6b30d8a16aaa66c59b0b1e1b42a65c43d086a17c494654c98a9a52d2a63c54d298b52d4a61d2710ae553062a694b5297f49c42ba54bd81d205e494a8576a9771e3c43754b98a7a14e427f54b782f2091694a85728483091419d8240a96b0dbc061816ea967125423954b1a19643442098db0a9431caca5054af8c5e1122a56cd9f209e07c480454ab8ba206d2a54c399294f1ba414ec56b0e9d0a6614e83530531529624d87faa947073c18c54a18fb21cd2a43c6fb290d527e2b4949d87321d42a4dc6d7050d52662ae8742a92f064411f54958bfa0772a49c4a9023d52460c9948f865a1824813548d86f21d0aa45c07703b5522611080f504ed210e42188b0a90f053c18b47ed8fda0b62a42c56b1cbd520e2e681b0a82b09dca0a8486a8570484a1554818aa61cd2a3fc6bb05cd51f6a3a8276a8f7407c88d94798b9a06baa3bc6eb0e9d51d63dd87e6a8e7073c14b50ad8c860dc442f80c3215951c63f091f502e151be45987df28d151b62a385150add51ae0d785d10b9a1d12a34c221048542b68568244a8cf110422a54658276126c28584e8a8c71aec3a04843908612ea0eac1d5211551863469214a8bf18b42e48658a8bb22dca0d515585e206e4193907b28864552a2dc36d0d3e1ccaa20c55d06fe)) (q (ReplayFast.packedGroup 6 0x137413741598312059469f808b1aae058429d85350a7e058c0b38c87084e357c6a581d11ada132c258828d013a05640158ce729a25422146cd570116059c6438d5f03a235b438681651a7e109c6a585dd0b6606242018161069e0d640b18cd5007e4e5c43b881103ca3b949888ce700de00ac2ca82e9036507460458d5702ce321c2138d4b0bba357c0b28d3f0b66100c697871303a2335443b925d03ca07bc26d84dd1a1e35bc137c31119cd074605193da82cf059469f85b30c020624045840302c2058c01a81671a960eeca91802b1abe546402b8f3d19aa02543bc9277079a4a8c256828d1ad9059e0b280830c02022c1f3843882cb355c6908d57011610b4643842b1ace22746ab808b085a321c6af84c919aa074467c816302c23b4c017841f1a96017c1d9842b1ace17742018c6f012a1de43bb920f1dca53bc98884d919ce01d403d8cbf1a1e02a423e8183250a07243ac82b904de09ac0b38165222d13260e88cf900aa355c045842d190e00bc20f8d4b00be357c2158d67080605842c380950efa21f42d88d6d09920a322c3cd57011610b4643842b113a359a0e8cd57011610b4643802f1aae022c2168c870856359c0fb85b5083e352c6af8891038f1c4c697408b91c2161c0458cbf00f201b40e341cb8b7a0b5c9bf408b8b0e23840458ce700de01f40e3cc872a5e352a045c1cb1a7e23840078d57038e022c6438033005e33e465285d310e9022e0e38e6f0b0e072c69f8d57011654ac6438ca5006e07420e3c587039634fc4708d5714f6071ca958ca51a46040c64380730422352c6af840b1acd071e53d88e10136355c0e58d3f2a5632940548a7b03ca04ec06f881d1a1e161c47080570a7614fc6438081223a1ddc0e382711ad617dc1fc8d5f09fe105c37490f51acd44764708057011d39be4708073103a352c09d8d0f0a760d541ac853f1abe13f4697831309ba0bdc5304a7b91c229ec64380731a960ecc40e8d0f0306072c69f80571aae54ac65280a902ba357c6978cd509ba0bdc8fd4a7b839634fc6ab8a7b02063486a958ca494f7207409d88e101be020c04081cb1a7e29eca8c8b558be24af253dc81d11c2343c0e58d3f00ae355ca958ca5015203d40e393c6903b161c0e58d3f11c2355c03f80711a96321c2078d670b8a17cc9de82071a41161e470881d00fe352c1d9807b19ce01dc65f8a7b190e161c0e58d3f00ae355ca958ca5005e040c98a80a911be283c3bc81d30eb204f452d481d94f6321c2c381cb1a7e23846ab8d0f16aa32fc03c80752a56352c6738ca5005e20746af4b559a1e29ec6438587039634fc47080571aae2d54673807d1a9617aca9593b919492d566878a7b190e161c0e58d3f11c2015c6ab952b194a00bc98a80a90eee03d40e34a7b8b0e238402b853b0a7e01b4038807300de32fc6878d4b19ce357c27e85eb09ba4c4453d882501ce39ba2c3c1cb1a7e238402b8d570b0e321c036807100e601bc65f8d0f1a96339ca958d5f02ba060c2f58ca5264233522c3c89d0b0e359a44ec1f91a5d161e0f281cb1a7e355c2e293bd0be6161a0e5cd2116aa238429d853f0396321c036807100e601bc65f8d0f1a96339c6af84fd0bd613749888a7b103e4d940e8c15d19a9072e69781cb1a1e22740fc81f31ace074467c489d91c2072c687803516aa015c04a87771dca357c470807b19ce01fc6a5853b0a7e137498884fd0bba2bc41038d66839700d45aa88e100ae357c69781cb03da4fa467387790eee1df403e9277241e3b9443e8d4b25463f5c9f58d6d1ade359c2f786830e3a22720e5c13b16aa357c88e81b711c2015c1aa83591a5e0c4c0f682f715aa072c1068d66a23b2d544708cf903d216fc01a8057001e05846af80950ef249dc96d83cd272e067c25692a519a92d565aa8c870826357a624c5c7041a188a5aac8e100e653a46a548e1aa52359ca998d3f11c210446af48e1a77e3294a948d672a6634fc4709253197e02a42d9803b076214d42a0847706b60d3c5aa8c87020632a446f826500a2069c66a8a4b0256048c1e6805922392d5647095331a7e14d42a093bf08ee32941ad834f0a7e01140238d5f099a335413284b31892032c5aa48e1a4a654cc69f93bf194a54a46b3835b02c20d3c0b18cbf11c2101c20a8d4b190e0eec996802b19420994a9a48e1aa6634fc9df8217194a05840b188e10206321c05281e5041605746af8d2f19f24e6466a5533a77e3294a948d6706b605841a7816307723b4c13295330056494c6af9535265a352c20588e1018624caa9accbf0316343c1ad83551ad60a7c13888cb018624a2a99d3bf194a058c0b08ed319f254a46b3804900a6321c66a81f72a6a0f6c9298cbf2a66016408180a90072060498a88e314f21de40928758aa6b0124643835b277e0d3c0b181611da6099465295291ace494c65f8103195254ce20b8d5ea9ff287c0658a4ca77f54a46b38d572a5634fc9df802d008601340258c8719f233540fb94ff237a357aa7fcd572a5634fc40d87692a6634ba9dfd5291ace355c9df8d4b265a35ac2ec83bb2a5634fc2d9816102c633b4069952300560bbc11b8d0f031232fc67c806304e201040f594feaa63484476f53bfaa52359c6ab952b1a7e16cc0b18d212a6254d422593bf01a608dc1278cf900824f0c40d87691dbe07940fb9527190d) (q (ReplayFast.packedGroup 6 0x32d46618cbd197232dc65685e109b6204a43bc059020612040488d4719a234dc3bc84b323ad20762e081e50be61884a8b85e7103a21dc03f889f0de24a3243bc5410a7614d429f8876903b33f429d81e50be614fc40e807f113e4a3444bc14f09fd20762f381f32a2e20720b3c25702ce03640278469086921e62f385f303ca0bc40ee828503c2003c04b88750a7614fc44f95170a8214d443bc81d03e632bc240922090eb33ec0f98d30903b349c2408cb48bcf002464544c980aa025a15cc08b0012179c12dc2b904b6132215ccc7b057232122f3c00908f207940c8809704a2014400788b927aa179c7538c7118f631cc6448c85190616cc389841124ba135c240928918fd179e6b481f91a6911e623c8c8518ee07bc63d45d984a21734a81865e89b3136463a8c7703ce31ea0b3c16302cd161e40c930488fb17e414292ac88f311e423e44d989b207cc0f68cea89b3340c0f48cee899334b40fb8cee84b707e412d447d9a5a07c4681447983f207b468642b983ea07e463a425b990a07cc67b41c78be645820b3c25701a505962e6825b036100260ad815d001205940f281610a7614fc0b181c708fa10c4217842909fa0ae40c58071005611e4264853f0a6a13340f28cc719c633842598cdd069e0d640b344798a7e14d426681e5069e0d646688d471a6e12cc68c816782ce11e417282d112e9132629f8535099a132468e933f1d4a35842408cbc8993058c0b08071031600ac26e89e311f6132475280e91975132666684b31a2d11e60b39044857314ec29f84fd03ca0d541ac831308f20ae417b81e709b2161c26e809d0991161e2a0853b0a6a14fc68c81672441136668e816719e913260b081631322264c01542b98a7e14d4266816102c6332c6858d070572341223ec1e502ca071c2e0934b014a01b4039847d1962341c68088730902344223ec4790a7614fc27e835906aa0c4c0f2835b05ee079c23e82951a3a346465984dd1a2a298223ec5c102ce21cc6798caf090233ea23cc1e519b6079c66e816719b1071e0e38d2b199e337c0b0853b0a6a14fc0b1842f0852133469284fd1a4e0ae625984dd13c6278404e802a838f337c695853b0a7e029403984fd1a4e13740e394df1a51071e6958ccf0a6a14fc2668d2509661014626416583ca012415c81c719be333c6928d031a56019c25980a102ca45843138d270bde1bfc20285e71a650ae62e085f30142188a0e3c53f0a6a01242668043069e0d6402382e5010607942a0853b06aa0c4c0e38cf519b233246758ea709660bdc05081651812101491041c78a7e14d4266818103ce336c6658d05192a0b4468584b3179a293c09f80bd270900260e3804700120744146cd2d19ee079c68641d183a207d40f78cea83a333bc0f58d028013010c0238049005a079400481d119be333c695800f1a464cfc69885d90092349401691bd08222044772879d2622349c9d8889f25120a0c17884d7196a085e03092de83a3003c023808303ea33646648ea70b6633d4389841124ba135c26e928919e500261a7835905ca33946698d2d19ee328c08782d11a7a16fc66985350a7e13346ae92ff0966002452787c7018606820e3c1e502c20d3c29a83590a7e058c0e38cd31a5a347c0b382e519ee079c1688d0d031601c4a80802b1a7a13346ae84b312e9071e69181e502c2058c0b381c703ea07ac681818b00e25404a85802a838f15040b0853b0a6a14fc0b18cd9199233bc0f78ceb031601c4a80802b099a33c41dd94d119ea12cca84922082cf011c04b41658b824ed20acc16102c6168c2d2802a81ff17d4337409784a2520a045cd570116025c67c80ff190e10c46b3815903ea34ba0acc08b1aae03fc64384271a9610c46b38d5f02ca34fc04b8cf90b7e100c0ac927710f2071c85441598116355c07f8c87084e352c2188d671abe059469f809719f216fc020840302c20f349cb84ad19aa011409c82c91a5e1c4c97040ff9abe03fc6a581651a7e025c67c80410116100c0ac93ef1a5d0566045808301fe059421c8d4b1a7e025c67c85bf0082100c1a785350ef21ddc93b8ee525460f349608d6d095a35bc2e186830e3a1d0c36540ff82ca34fc04b8cf90082022c2018d57084a359c0fb8159012a059c66a809719f2355c04584251ace07dc0b28d3f0b7e010420181610ef249dc96d83cd0796067c07f84ad05924bac0658ca482cf025c67c8d57011610946b381f71abe059469f84031e7a056602b80592a39025e0b28d3f0116100c6ab8159001e00b4026804700a2085c6438cd502ce352c2128d5f1ace203c0e8881b0efe11e404880971a1e01640f293b1050632fa0b3c1671abd07460ac8047190e003c02681d11949059e0ac8047190e017c007804d194a00b4045840302ce02440e8c1032a39059e0ac800f009a085c045804707ce059421c820d0b8e34fc0288cd50966321c02f802d08061de43bb92771dca4d449608d6d1ade074444b415982b2359c0b3828d2a3e4f6a146c1591ace547c045840302b2359c6ab8d5f084a352c2188c8700be059c66a81651a7e12cc0e885c71a5e09bc44b8d6e84df1c2c2f341d18dfe1c742f391e682cf05646b3808b1aae357c2128d4b0862321c20181651a7e35b495188111dca4b046b7881b0efe205c96584b100be00d4697871127d2025428f8d0f03ca) (ReplayFast.packedGroup 6 0xb9a88bd11702154fde1b39310a7e301b405253efa62a48629f5c15d05d54fa640283a2a7cb0dec1ae82e5034e400a9edc1a90d7e0baa918d2310f714f5668f8b1ca7a7347c59f53c787d212129e1c143277f0e749ded1ff02ed4bae5d080e7071a05e43da82bd25d54ee60b082bf24354ec61838301037e226a9d4c55706e64dfc0b6434584e60d14183539981ce0e2c1bd86691d1232d48eb87b90106087c3c587e51112042413c80bb036e06e457381a304ca08649cbc6370c0219ca9c9d0b11fbe0bdc8a3538b9d56522c82f51bd81d246f29c4c0eb0aae220a9c2c0e7071a05e29bfd24924294dc63ef87aca6db47f46b75365992e304a9a8cc9717614d3e3468732a64b33243da532380f6077a990c6cb05d14c5691783a2a62347f49f2530585d6338426852f18276057a975c37b19914b8e8fe8e88a5c3163c97852c39a322c72960d2c106ae3322960cd4b04c54af615e8cc8a57734645ba52a5967e34cc5b7435b86ae0d341ad90a8a5470d5c1a682e68e4b1a343608724a5431874394468b85821a2a392c7310e66190c2a78b688e13185c39245878b0e1c22944c2e705d201440d852759296253c2d5525d9a7a22da92bc6e92649488615f802aa41350bc40447258d7e1c928fdc55f07a234bc26551d79d120e34a3e51bd9a3e0e2c65187a6a29b481c39b511d9062519a323c3710aa6191c39a88b523ea33326b3c6f91acd445e3b8880aa1eb08bc14f50b987321be437a90a9a47e4dc41ae509d809a4e6a7dfc3851f7d422e03b81e09f7f0e0c5ca4fab85820d727cac14302e5316e64b8c5a9e7b039c5e14f018b26163c37e4ea79a2e0bb273ace89158139be64b8afa88d311a42494e5780e2076a6b9c493221135be07481789adb19b42d54d6b82421b0468e4d678dea16aa6b0c2a1039e028c10d4d5f845a18d26abcd19165d353690a81210d1a13426a5c0bb0e9135061c381789a7f19ac31a4d3d901a0e8a69bc04d271134ce0a181769a6319049048d289a5f14f42374d298c825202693c3d11a4304dc2684d1f8aae52d268ec3d109a1346642f8557249252d268bc35704c93456130826504520ac2377c6e50dde16aa688c38b2845334e2b18cd298ef00f463b4d0f86de5042686c40d27dd342e2088f3c9a0f104497149918b7a2642682c397290d00c601894e69a0307bc9f54cfb86f650c20ccc03d033133e62e293bc8e5b01049c946818e5a1a0242cc72d10b11d5e0c28756844f06141134cf786de3332643c37d190d1d261b9874898e701cc6394cf580824f0a679c06b27e133c62a7945a99cf104c9514709807e4d4216fcfab0e021c24383914c822b0b7c08a4c718b9e31c2672c3bb2a45338602a938a99bf0de4a4c4cdd841e4fda66dc42f269d229e03f88a699af015484e4cd58726397c991874e99a7118422b8f770e8533462a48574999b1554a6e4cc986e6155c3eb920702da50ac90a4cc3839e422a660c569217132fe1b1839c997b1544a5a4c978aaa325a65dc54d0ae532e672b8176996b05e49fc810a915302a401b88a899630e54a004c9f8a5e14dc64dc6c12895321e35d873e8ebf0d9ca0e47498aae05ba056c39307322e6c5348c9f18523a243da87d7015a15142ad855d193502b61c98a69193e30a41cc80fd17363a243dc876f0fca1e2c3da856901ce0e5c5fd838106aa0d241a886690212042c243848904f209dc003843f0a4e14ac0568c8703860cec1a282210a8632b43a48b4507ce00bc3eb899d134232c426b84a10a020fc4612813b103e1d64092875e99632fec6138143196239fc26d8e7499632b7c017899d1342055c9e9877902da1d64091945917a532b63348f00994f0314652c1090f0e328e8fe8178993f0e4c14046578cae1e6a64dcc2d18460dcc64bc0c502dd32563a7874b0702198ca13817899131b9c9614c87973606e45fd433f80e24a82182c0470416025a181c305067e0c0a63dc39901f9224695881748b6b00cc2da889098ef12d416b812c98eb012c95d92ea822b04549f04c73884e549a638c05326d931be2179382989b3a0c74a81e91afd30261a783590b56188435782e894f7172492b49e182c603dc64f499185ae067a470c00f08b1227607488e4903b16fc40e487982b613fa40ec041103921de02085bf1dbd21d600f8fbe903b0f2c9338ede902710aca7645e78a760d543a845e18b7e4ea2282c6fb0a09176620f94ec857317dc33741c7a5161cd20b3c1671a450596026816482cf022c15c8167038e09be00484d8838f071c331816703ca094404b800f06b60d54929952c838f059c00481e5038e13642f6862d0b820d3c1ac8189012e09440288017035e196ca6782e8838f059c2f38d1103da34c20b3c5e703ca150429a81c70bc220741378167077601fc21084252a4634c40f98cfb009a11c42ec426f83ca20742f085c10be618842f3871d10ea025c128800f29c5059e2f081e5103a353400481c702ce35842a095170a6a14ec29f8cc10806179c13794fb102520762f988b9050a007c03d8f9503b9204e02c8ca71ae6040c64b426f838e100ca8b85410a7614d429f809700a213240079275198235846a68d7319ae35046988059096609ba2f0c8790b8207942f986210dfe071c20195170bce207404b825100a20134264800f005a17642258ee129c6109438e8c9b10ee))))) (q (q (q (ReplayFast.packedGroup 6 0xd4c1c782e5245a195c10e815d0425507ea0f83acaa33370483881e9203d365e6cb81eb1b4527be1bd89ef1ceb0e44a9e49ef82020dec32b89ef01d22bec06281090f0e32ce8fe8e7493df0e4c080837b0cae0eb4a1589ef2b02559ca9580e72a32182407e8cb2aa333184abd9518aa572f0c30480fd01d232ce2498eec93df0dec1c983ad05e25584080942b06f6195c4f795672afa06e465983270c1241ea659c0e70716318465980c50286042463487870ad61f8ca958750aafb0dec32b8bc3064e18242499142a8570dec36286530e7d27be080837b0d76529cabf8741031e14bcabe896513de039c0dc814328555606abf818f057a2654abe557f86f61aec643825105cd55f61bd86bb190e194c326825105ce0b0439485ab0bde1c8aabdc0c5246155e6062816aaaef0dcc64b410182020e4c0bf5575916e1ccaab9c2e52ae355bc3d888b728c155be090956d86e64862963c1b901d63a5210ed2c700324a7c0ae85f304391abe25386e30d5e1a2aab1c2270eb955760ad8faeaab715aca4e55438716550c6b74101820205faaa1c7b90f163ad6074810a820304041518eb4aa7b0a8c1d65517857a0c4a9ccc0bb2731509e1b98557284d53ee45b8736a5d7550c6e04101820205fa75ac37b075936066bf8d811d55360e36582e69b0307e475a410186f604041d64d7b9e461884609c5ef0ea530266bf81ed1d5509ce09d955e84b717042e18ea682034bacab181010316304c15e827318120c5c2fe81df003e01dc038825a8ddf35ec6c081f51b05096e15e837b04b61bbc31081a90b860b9a377c25b057a0dec377871d28220b9c1279325a64a331212dc2bd06f6096ca0886ef04da0d7479e82470c1237c48ad81f320a91bbe15e86ee84b7096c127826d264b322c0818caa98134bac0808c13057a01ec0ef837b02ae0b940d3824719da0d72139c2bd036e0dec56080e9071a545c3dc87e504f209cc331821f1812397a609d2eb2ac20402136cd851dfa07e47664101a5d609b40809523182534c6a9e8e3098270af4189837b02b6055c17281a9048e559c23c835c820309b415e831302764bac080837b158203a41c6932502e52bce0dc908484db2bccaae92eb020253ec60e860906e634c4609826d2186189cab385c3218e349c34b8c1684db18245ca838d06f635bc1b9872b0f6a1ee46648889056a09b43c854fbaab62f0c193860906e64214698915b1762189cab385c322c6349c34b94faaacf188479185ef0e9932ce1c48cb302e5556e0dc9085064e3cf4aad545d86e648643d8945caa5301b4052801101ed50ae1c581730f721edc3f287f104f20d14331952895e70404975955d15b22b041c4837b1cea2c34a1583730e561ed43dc87d7240e33244449219242a506c15a81210d1a2c0c3c88d1d0c4e2bcc303826d218555963038676aabb559ca53955d172a2ef41c5814302ee1ee43c580fd01d23b34ab28ea8aabb557407393850f721e2c07e95651d9955ae3a48b63020955a625a88a8aacf040497594a72acd3b0626d8ec0aacf0dcc5608ad9071203a4395837b2a2e2c243da87b90f76050c9038cc91112518415a82bf068e559c07e8e80aacf055439480750c023aa4136c26d0ced55960f6810aa8570dcc73792492855558e97582b0aabf04840af5555a10a36bc0f9900ea73347d43a446efa8021bba975c1011ce20a9c5d092eb2732300aa91c2bd0dd60c529f2c0e707163af6a918cb38f721f94334827882b303f474b41019ce231141bd8ebd057a05649f281011a46487a080c38f178a039c080838d036e0d7410f82730fce1eec9c2410182c6040465953e59d7a0af47388c45071e0c4c0ac89ff028e052c69193e482b339c46228ebd071e0af4aaa81590dd642dc18b831500f622e20acc15918d94f961bd835d27ca04cc80141599ce231141518bc5071a039c75e838f057a55541bd93850f721f940ac81b704f209cc331821f0ea2302629d835c82b32c3c30482bd13fe27f41bd831506261be40ab814702960b949f281a9034e35a40ac8c089d7b55547388c4506f6557c95a8ebca9171eec6b74ebd978a5264073907129163af2aafd5551ce2311415183932932557cab0d443292a1d32aafcbc52abb039caadc0fd1d5155660389372aaaf01c40f04307a88e0c1aaaace71188a0a9c1bd955387260eb2aa8c7d702d5553e201860ea50f12c489941dba92a4a1c0ed807b0a0155367d386a6a933526460f554b86ce1ccaaa4c6fb0ea5551e64b94b516c1551604680c316ad550e71381031d7955063609304aa7f1b0409b82ea9a2f0dec68b82e4aa7b040c6e3553ba5f61ca2a9cc66d050d54de35d837d2a6b1bac86b8740aa6718dc12154e585d60ba42e6835129ca1972a97c74d0ad61bf2a96cd6f01d248c2a95c66304f154a636b8752aa4f03a4766552381ce05e2a8fd315192d54769538c96aa334e145e15517a70a2b02a85d22b0ec954269538d6eaa07048409b816d02d215440618b68a9f72edc0dc8c16a9df03148f854ed85624372a74c35304c9538e9718802a9bb04cc17254db86ca325aa4ccb0f03722f12a43c1cf0629520636b8722a8fb05540af545b86ce4872a2ac15b29b54db69b68802a89714c429e8476a86308fc0c882eaa85734a457d54278e6a49243a454238a5e5152a08c22d06b950061bd81a90d7e) (ReplayFast.packedGroup 6 0xdb42ab8737196622aa08ac5c90c6e04040b39561247e0d74343811527c2047408c86d3004200a400d80f719aa03a40af852f099a20f4a6f8ec31dda07bc74e50f58d1a040405d90f5159e53ec58750f593c202ec87a92fd27cb307ca4c93e4a5fb558405d868d02024bf4a3e8bcf29f70db42ab87490f6255d2a3ec1b92aa94bf605d808301d255aa87ad231172935b635e85aa93c3040412793a500aa011c1288013001e4f844f0835d0a6a150423b49e186ba124c4f049958aae0dcca7d8748809b098c12f804d274920f60ae937d09991aa6011801501a91a9629c84708b030efc1dc84ca8a071aa42c086a4886f19ac6b64101820205fa13bc33500f201b421b426d86fa20f43a2410184ee0e44136837d02020eb41528503057a4bf4a4687410d8a26549349517062a055c85c80172b51265631b853b02ce179c3a78921124619ac6b3450384da0df408090f5031e0ad41ab82c10a0626543a0852f0ac6397cacb849325f61ca484192311839265613b839104da0df41d682a504ee09b428186bb0d8a51f4080952f0cda533c93a95c1132954be13b826d10a20e440808e5f2b5a15ac14f80df2a5e571460b855111055716080952f2b83030c918552f967e2dd4ae0944916dd51f61c885a30b3219aca978cd48a0709dc136839106fa040439f948d0f361b1429795971cbe1d3c2819231132943d613b839104da0df41d692fd0e820404136837d04ee0e441d682a525fa5234adf86bb0d661b14ae2923f06ba49a413f827d1cbe1d342b586fd21ea004c007813328f943d62fd95bf2b52055c097808121e9571631b853b02ce179c3a789211246140a97ec3910a5e14d497e8e5ea9bb009400b80d2834b0694a6e55c386fa1b1c2b08744ab832cfc556832716e956fe0ae9496ab7b010c19f55bb8abe11dc29e84d2a92f56a402382e498cf100c67a407b80f60a7a392cd1916dd09b60bf826d0e4a0dd40808b77057a36941b780e9110604242a887870f12319c8fe87dd026e35bc1728341292d43d62ce85f521ea00aaacfc1ef1b5d09b6136817eab0b03a477d426d84ee567c152872506ea0e5415e95bb1a3209b26d5c13b02e909b608092bb155a3324ac280e90f1256a4ac38dab0022003c050956701f209b2addc2772b070e54a918285216d46f61c1839c8e4b05fc8de959f04ee04041ba8391054a1c94adc8d1902022cfc5ba8aad064e1824ac2915b2a07559c9d8c5c70b860baa392c1012b72346413b94a704d2040459f8aad16de0dcc1c58089011a56740a187b50f6e1f5c90387f12a061c9439182e90dae0ad49d851bd820256e408095b7237a560aadccc1f1b4a48c2adbd543167d56d62d085990df956ce25095b187a24a3aad7c5c90cb556b6a4e874d0ad617f437e55ab8ad61d4a17fd44705fd56a617295870361569e0368334ab3f567c0bf55a58942157c1e884caa46303a4918959cab47166432d55a1915647f4ace559f84ee0e4494d559d871635baacdcaad26fe2c3aaccc37d28c5404e2af9012ab2f030c0628b60ab2b1f5ca5a55938952150aac5c36307454d3e9a782ea93a7274c4ea802aa8ef0e5ca3b558785ca174417454e58cc6397aa18c2212b214a262a986410e6d20f617385cd251109de0809587107a0df413b88510e7e1d0431b852f0a8a158ca188b61018a539409095790f5a1e2c6cb4ca581ce3292ac3c101163a030c41e837d04ee214439f8741176e18dc2a28563197a2e845d8543186de030c1109587223b4dc41214ba1a23a1eb241ece71020220f45d052c38dd60c5a41ec101107a4b0c1c9837504ee0eb4a188101055a4b0c5bb8b7501ce5614175820d01fa3b34781870f1df95616090813728ba2da241ec37504ee04041c983ad055a5614950883d28630884ac59430907b529c5b78b5701ce3a243dc866907d220f2961d2c31789561613b8101178a2c749ea957f0f4e0af48fe95852b1f0d046b7543181860dbc08087a70fb6540ca18558581860dbc08082e705d20644ac2950284ef09dc0bf5547a3f248525d0cc4517424e245a64ca38c0e19e213bcca304ee551c11086c706ea039ca9e958eab2319a48eb558f8fb61e9c1b780c32b0e090cac6c6370f35561e1b78cbd18b5551e13b86c7176e030c65e87ad0f165516074810884ef1b1435986c70d760dd4080894f12962c745ba8b6901ce0e342a8839302f21ed43dc87b70fae1f9442482770a7615ac5b784e90cd2475c59f821f262d09de1c9875119aa198c3cd82770676551a274c6db0936142c0a184e88f2b1e540964ca38d1a0404aa28ca302021a34aa280e72b0e3694ac4d5892b1747f49c24d05857a3412ac4c7870211561e346937e994704045bb838d01ce1a34651475b8eb60252651d215194622aa9bfd37f1a3d56169b8823eab07346459f558183ea41a2aa2cbc5163a4f542ab83730c8653ee3d894fa9d57030cab54e839afe3aac0f98e829b570424aa2810a9b4b030c5bb4d959b4a36540fa8daaaaff2f145ca93d507165422abec52f099955ee60f93d30f4e54f61c68ca2aa57030ca1ec7ad0fbe0902609c5ed1825406636d8ffb893632e26cbc0eb021127be4f79019287a36ea4f7cd9703e207dc7fd42958e2e12d438c421d80da01c414a41d582960752080c17f06f627bc15392b506f604044f782a7075a068c153837b06a2)) (q (ReplayFast.packedGroup 6 0x50c3eb87910ede1d2490c80bd0182048c00381591f7a056c6e34007800e1d643ae8779044e53c422193c6838334645608b1d02fe04045978b750726039c0808b2f167e0adc1c5894d12920dcc2ab872b0cd2529c9528b6f0f6a1ee43dd87d7240e1e443f287492432088c11282750182048c0e181c10ec6127c34e869510ad127e39b863d10ae1b7424f8680958339c468c827915822d3415281cf02022cbc6ab83470f6a0a941c783ad069603a46d58cc29aaf0e3c3759102958334645608b1c96eb0d1c581c7b51d112b061c680e705e225344a48101165e0dcc33493850f6a1ee4ac88cb50fae1f943b782230e92486413a84890182001c09191f32509228ea2a8cc282b30dcc0ac47318246049c3b346bd8ffe22dc39842a98b924a4213cc17f011309e40448b0f05520404567836d071e4aec1518ac1270a1ed43eb92071cde48645ca81211606228c37590b70e9e1c9c2f687230a6e1af4ad886228527171c0d9427984f204041498bf906d62dd41518b771b4a064c07481090f0e1e248fe87dd1d9131b613d933c96eb04045fc8089071e0eb41bb8b771b4a064c36ace270daa407a149c27901120e3c080829305460eac5ba8bf79aae064c8564b75965e252c4a78bf718da3b2c5ba4bf78dd642dc3a7827f0a760d7416284370e46170c393429384f202241c783ad06960ddc86e8089020203a4747808303e62fdc14990ad18d90a4e37590b705260c525fbcbf71d053a3e0808eab18da1bac85b8315062e0a4c0ad8d7e9b0307dc8694c6d965e0cb45ba4bf7a7fa360213cc089020209e45fc8bc501ce4e143dc878b0fca3ad4747832d03da31b413a8bc38cc642da13cc089071e2fdc5e1827901fa549a13cc55706da3a243da87d7240e486416a873284eb09e41a0827497872fdc77c8ec117863b2e34c860922c6456c2e195669d833a2c5de86eb01fa03a47658ec3092a1c9c76284251d813be67458bbd17ee0db41968bc30dd642dc3a786630a6e03f40748ef926a248645ca8121176e1c8c39395b10d7a494277cc7a723fa20dc0ba848909c6137477c4e8f81fa3b325fbc101170a039c7458bf3270a1ee43b78e8f17ee1bac85b92fd0cc603f4765848909b63b1297ed3850f721f943c5838d01ce42dc331827903da3ad26abc1011aad4aee1c79280a48f171c1304e8f9d1219a43dc8889246d347e8f8874895b307cc7474089811205fa451d233161902264518b0f01120ddc5568d1f0f4e47f4ace8ad89147228c0bf5011892a41127dfc5c509a13af635e86ad086d387e2e186d29147022408083770756228c044837706be387c75e8b3f27a6064c06187a70f5a47f43ef8ec9ab1e08fa75ec08906ee0eac70f831f21b9387e0808b2f1a3e1e9c8fe81012b3a2f3a699d219205a335616b921498071af439448a397f2307c18f88a2972b0dac2a8812b02d90d1e3eb9207068d2b9e40291bc86030dcc2ab87d7240e0c02451cbf916ee36940c98e1f0daa40423f6d577249234a23d4c38b1a650d1e68f923316e90c063a492470e690456a4a94430ea5022608a8b0f011205fc1c883ad05460aa668c8aac811304540808acf15b20224573831d29d90226154811515822b645878101159e0224aa983a906022c3434c916286030e240808acf056e529c584830127090aa608a8ac1161e155c0808acf06da2b640448321161a4e143da87d7240e39bc90c874902420b5409580bb0e6e2c0c31b8d1d2b761c8c39483d90dce188a08ac17f022a0e441d682a32b7204541c883ad054602241a387a905520adc8b1869907164aeca5387252b3a0c060a187b70fe2520418042a982020aa21a3c3470f5304045e78b3f27a6190c0c9952a868f040418f82a9ab822cba08ac101022a0ac43d4411d80aa4e3a08ac11d011204540808bcf06da2e5415483470d3e1a6460b8c1d0e461ca437393850f6a1f5c9b292190242347426883d90c450d1e5ca80e701fa3b22154c101179e0db49c287b502b31f5c903921905aa485208ac089055204541a38699056e43741d495610fda06e407481588fdb2f0ca53838b0e462ef436b87ab82860c04a238176868f04045c281b9068e0ea40808b850372039cab08158868f2e14073938a855302248b1811582020c7c5c283890372039c75e40898d1a0454acd81150d1a022459f937f183d02260808115281a0aa43468347063e02243d78b7681131a341a3826906da0c7c15b87ab0aae0db439582b7129a2524adb838b1ade48c400380890f6a02f43eb92070f22486439b81230c72558a3d7c19320591eae0c987ab1a3d0d1e0808bf926fe2cba154c1150d1a04043d792fd05520d1c66a905f29321fb49e98c030fae3efc40288a28fdb04040dc8b85056e1fb23d7c101159e2ab45608b0f15b20adc11083711a3e0e2439587aea5fb0454aa983a925fa558407e957f01d23a5c0dc957a8fdb0db458e93d503261eae3f687aaa5fb0404abf80e92af60c7c5fc9389165d045608a817ea1eb0a1489f8ecd0902457a66ad49503ba17cc2cd858f0e4e1b324f0c367107b551c1ce47a9a1ba0d1e1a38bcf0652300a1a3c31f06462f6a08ace75022904663d482da822b045408c811da7ca2f1208cc21f0232039cac841198e5604045c28b9506da0adc1c5948b068d04561c983ad0d1a04044f090f504ca18dc08a8acf161e) (q (ReplayFast.packedGroup 6 0x1de16c82a301f90136163800703ca0b641bb80890546040437a80fd167e01342c8862d291a08fc39f404d85b20a8c1c9800703ca0ddc04482c70cae151437c807701fa2cfc3a3826f0a6a48fc082873f009a25944ea86ef871a039c65341058726001c0f282d906ee022437c82c70546195c2a2807701fa2cfc3a3826f0ac204043f0873915b2001c08086ef0106056c189835704ca02ec08287870f121f5c58e953d170909bea46826f0c6e059c91f47e18fc23cf4304902720f634b40f4923f2a16370c436856102ba44b48a4897b0966039c5db4b3f8cae0ddc1c987510a5e14eca46923f01d2124c0268ef10cd2259243ac875004a03da137d50b04de523203bc00703ca04040ef8019001e01c403b80d5167e1bbc56ccf3d065a039c5c246ef8dde07e456c4b3f967e3cf43048e2d0206370a59fce851d8e07dc377497b9e4a3d240f58f168fc33a5c74281eb1d8d0b1e0bf82d906ee0e4c00381e5020202243f0894f12f6094412381b3291a1cfc00985350d560b1c1ae49f989261f6c3f5497b85b20e4c00381e501121f8415195610cae03f44bd80e909261f6a4bdc2d9000e079404486570fd5253e32986b70e7d1fae07484931d851f8632b82a30dd642dc86b948d01d203f4249847d04a23b0c3edd04503ce3a7210ac215199a084a3aec2b321b90b6616c817e8d7b5034a3c873c8d0f030c1c3952c85b30e4c35e837905b20eb22a2c39306f2559c2e185c10e7d0b6600381e50a8a04041c986bd06f21a1c5978b3f01d20dac18f82b72b3a550c3ae87b50ac61e6c32887d70fd61d045ca868d16d20b643ee81f72ace456a343c0070a8a079415687e107261f6c3a8828b000e15143f0819302021af41bc81e525fa030c343856301b2253a3f0c1012b822f3a3edc52f0d0f001c0c986bd291a0de43a085c90c6e151408081e525fa0e4c06182410fb61f848fe91f5172a1a1c3ee9567291e3072343d231182d15161c986bd06f20eb400381e5055a040435e837925fa0e4c2a280870e9e435c33682850cd60a2c29d948d0e820c5491f85c90d0e49d421b94dd12fa030c0c9894f81d237f22a2c6bd06f21be42a2894f129603a43ae85630f36192c3b245458df2001c0f282ad02020e4c35e837916ee1d4433589f912fa25ec2a249f987262ddc3a8866b0df21bac35e8379000e064c08081e525fa030c5fb832d13f227ec2a2c76501d215144414bf799de384491f80d90ac6542a5bbc6bd0a5e52341bc87410b920e4c29d923f02022ddc4be8d6701d2192c441855517d52dde1b780c30726001c0f286eb0d7a14bca4683790e821724ab386370a7648fc08092fd032609043f091f5192e523c37589fb18c2192c6b346bda62e4a441598101000e2fdc5bb86bd17f12fde98b8101000e4a441598bf7169a2cbc19490dc97ef2fdc00347ab87161eaa9a8c36b0aa2505a99ec56109954c5e94880889b4b07ac6f046d5a5e205da35ec19328f61b543218da485970da411c82d305961af297ed40d28f21cfa95dc2b719654a961bc87dca5230794003526b86ce1cd2928c36d0e6d0b6e3da87eb05b5490e9038d28a4330d9490e465786fe195a003c00702fd47cea8e8d6ea3e30dfc3558740a23f47fc8de4cd599aa4862881c5cf0da142b612e862d0b9a1962659c36b19653be62e79316996704645ca4acf8046007407b46038c0619da026c64d0ca6359a003c00702020ddc659822905463be432b8ecb159e2bec1b58555018a325c3d6883128ce18dc0264c1dab3a3072659c393000e0ddc0808ef90cae4a745678afb06d61554062816f19661e9a77cc089000e3b2e1bb82a72aa53b2631b82609d831a1c3664eab86ee0a9c9bc4e8f8df6482a3f6c3730fd93a0e1c38e6fa6da0e82026c04d0e7d36ae16283149aaf0a840e7839524953336051861e98b74464338911e983f008400980d4978b1a1c11f4bb186ca0e8a58ec36b16392dd61b2951e96df2e549248cf0963b2e5462d4ac186d60e8a556c189031608523eec561275d046609581188383010c06a40078fba001c0e08aad02022b04597836b01d2480c5a64ac186f21b724ffc32b074127f6051815e8fbb1f740bf489b881a17ac44d494d880612524a4c023002a034a340c5630d011f7600380c306de14a41a080e9110604242a28789291a1f74a9947918aaa519a3b8c63729191b761c8926a8383001c0e08b1d01ce1d7436e817e8ebb0404597836b2b2e2d848f88c968dbb19a41bc879b0c6e3a2492187b8838307040bf46818ca21adc39e4227872e55220e1c5630f361d04325865126f50706061836f000e0de408081c1170a039ca9e81c30fb651a20e0c1c101860dbc00383790a520d0411382430fc21dc4aa24529818654b224fc12b0d360b6a0e0c38d01d208840e087b502f1110e1a58316868f1ae439442cd8d721cf20e0c0c30fae070429494b484f351a49b88ccc847f158436842278c6e19143cd8bb0838718dc322879b17d507061b787d70fba1e440b482cd047d001e0bf80071b4a09e40e18da503822f144ff89fd039e0a941c883ad06960d3466188a3062a0a5c0ad86f5086e171c10941c3a462307a0e0c0e72b11001e68c8ac1167e0404597838b000e0d1c3da8d6e800f070468c8ac1167e0e641348101165e0adc1c5894d12920dcc39594a701d24a945b787b50f72) (ReplayFast.packedGroup 6 0x17042e28af906164314a508b010546112c37f94ed29f64d5425884b320ba458c7b981f302ba37e29aad3550a3d53ee57c85c50b8e40dc89981e703e642544218dd4a9db001c28380070a9615d443191fd29da4e145d354ed800e152c2ba88650fae55bc26854a18c8605f4a50854b296602eca6cc373297e05baa50c007145952662af84ca9dcf010425882d31dcd523ea478413283f40dc0f99132a18b0c2c2e285c70c2e16b438e941f2189523e6ea8da11b8e10140f38ddd2a2636baa0fc6430c8205f424b9395a08a45dc8e29373008212c4773cee7079d4dce82291c505a6451a862c617218a05f424b50c58b82470282cd15d20b2079c8625329a0b207cc8ae52678de2227a8a5c4b126512c2e8a88b0b20990c2e1858af90b8e454482681f303ce37ac85d9115108717142e086172b7a11cc0be849486172be42e3830b0c82190c8a8904d03ce42ec88a8843161707cc6f548438c32171430b871d0bde01c49a581e126e6011437882a3276213445af8b5d1652155c24d812b10850c2e57c86190b82171c2f781672092452c58581e71bd642d4886807103c24dcc1d5830a961741240f9914a95f305f457c4b0186ee507a57cc6010e3a185c2e385c10b8a18645858af90b5a1bfc9339395160212b43748af096034e542a594b301762c042af84d10996048429b837302e21eb444494e50ced2c0657786e916014e560038a16a4cf112c8bf91d924ce45fc34f9151209a0e6c0209395033d499e82691d922a201049e08afba4ce0f3a57cc17d15f219041cd86ff23ca457482c918705a601049ca93c095f32bb457d947b0a1a1ba457c548b8a2651ee24b91b6a367474c2589186961f144c8bf4b0b8e3a170430c85c50b8e185ca3d817d28aa2bd458791b30a1a1ba458551b3a8aa2bfc57a86ff091a41148d791b322da450432282d3078621dca40cfa70a0551ee30c86170e3a1704a2a8af50b8a05f4587947b29022c1c2af84d10996048429e847701761534a61816aa9035154587854715ea51ec24a8473236645b42b880bb096e5544432547d8ab6497c2be547b8a1a144c5858b070abe5082a34d043080a40daa2ac3790e7d514e2ac920ca88f0dec0d18ea6a87b155c2b7926f24294c3ea6b930f0cb14a9eab692a702ed505e30483270e354f961b3864328a6562a9f0c5750cea222443453d587321d329e9c5f107f14f1e325863493ff0d844ff53af8a1e15ca9d2c0f52b21210e678869f10854e761b5816ca71f1554abc45b583ee16d2686c0331a19253e1bf894e9f2b0e2c7ca4d3f846234fa4c8c03d13214e2e1b394a0a2ab09a48aa41c78a96071a98ec36526394e261b88732a6ff0dbc0b752f3829e4bca9bdc1372a813196286851318c94dc69b889c30a0e27029b8c50d0a26278a99dc18b26754c7698e816e9ffb04bc7fe524f8b8a493a9b2c5cf07c94c864328574a62f006400780d29c2338442ba52919776141c5e04de783ee07a48534af196022bbc2838af09603144c2868b009bb31afc0d485d49b9b459c6e68dd91bcd4a061be8744a4eb0d441a482e6a4bb1534441524f809e0f8a8bcc36502dd459e8b391790812466a6ecc4071bb1459e207841522cd3ff62548ffca45f053ca8b52218b86171c17352018b8a0f8a896d26f0e6541fe7db914f05fa41e2833c37d299e1d1280bd01720ce07a46dc4ec983123b224d7c7a9135d41a615e9039872e0c4a813c5cd27e93ff615f939c9e9309140ba4f3d870e0e8a792ca350f5228fa07bc011001e03da174c2eb05d20dec0d84f17980e1ea46214ec98316084a763c7d719ed3a768c791ad081e377a74bc5cb07b936ae1cb86f51b5538b603980470149384694a81769b8709140bb4da9870e48026cecd670ea5366659a94c714b136566ce8da91b3207ac0fb8d949b5336740fc81ef1b2936666cc81f11ff936766ce8da903ce07cc6ca4da9a0f607a46e14d9da04e401c0f68d9c9b3738446cd81eb03ee36a26cdcd9b03e24012708d0471bce07a48594da39c22417c83481f91b4538467088dbb03de36c2708c1f103da434a6fed23f24420d726c1d1f9074935b6a6c8a910a3229e2698c59b0b1e1b2a659c189031e32ca03ac07500da057a677c68d199b0d9c92e954a996716a42cb8d82994f1d7c1b3878c98c30e1c60ec575252a05e260bd06705ee3e8a5fcc387296d2fde174868317b7561c9904bcf86c60d9c5184bb78b4e167437e4b85972a2dde95387a88d5b1ab46b64b6999ee48bcac542cd8ac20b3259fc0cb0c8a50f467b42798196191413c47718a6a1dc40b34b1d8326407a56cc5611cfa1d024fcd40d22c5275632280cb048125ee1b987d7240e1d24a8880bb1d91259634d8cb290eb064c5ed430b861649a23f5c5c10b921c823f0c5c1249d1f6e1b392028e8f19b437e47399df63b343888f0288fb3bec77e87131d990fee56788750b550b663098726858f18cc132426f9a623b32003c00702fd093603a83fb02a908fe9d281b30b9a1cfa082c0432071001e00382d901130e4c94040778022003c07c404d8b8e559a003c2c705b20134126825102fe001c0f2810107260224a46873f0a5e15842e8907f0e9d01360bf800703ca0b641c980890cae01343a7874d0a5e5234074952109261fac23e87da809b0e4c16c800703ca022432b82a3009a558403b80e913f1)))) (q (q (ReplayFast.packedGroup 6 0x79c18580452696319485d430b82e2171438e93b117a21bc45fa850922fe47640dfc4b71ed1065638e85c70b8a05c40ca85ad0dfe0c2c38e861702e2065c0ca86ff0b1217142e385ad037e51a43508045269653b4632840503ce44ca350c5c70b8a51a49d884d117e20ca458e91328b13185c9c141bfa09a45fc8ec915100820b4c0df430ba0522c2c2098da11b8e37e40208329037f140c7d381a0832b077c30c85c7046e06fc2c482b302e218642e285c10b8e185c2d6871d0dfe065488690e721aa0c2c20281e71b7a43cc8359267114906560ca81930c8a08f440a86a1220a1d748704815a96207cc6d98dbf0ebb0f3c40c85028d431d741e786a1102e444444a85028ebb432c71081e700864d2c83046a1880a0f3c40b88950a0643dc6398e248b130acc80f448d80e64b4223fd03720ba12c482641bf83be18642e2871d037e445489184b121d506fe11b82b2832f05c40ef86190b8a17042e386170e3a321c166894f0d021cf42ae8197037e11fca45848d0652210a246cbeb0786191415990e688ff11fc5f486450566446a23fc3290f5d06fe0df8b2b06521d720dfc1bf16c22ca4289832922a106fe1e181bf06522c3c59741bf878612348944197832e2c945a48b4d168e144c1e1917d22560b4c8174197832e2f5c6178193167d065e0cb864517aa064c2469044832f065c1e18bd51866064c2899048832f45ec819851310e905c60ef86190b82171c30b8171032e30b456f8c87059a253c3408bd3184a2d14611812b0326032c3228f1f18ea38520cbc1710c3217142e086170e3a065c57a82cd129e1a045778aa708fe2bb20cbc71d0c2e171c2e085c502e218640df8329205a1bfc38e85ad0c2e171c2e085c502e218640df8589065245440cb85c50e3a1bfc8b1914b22651626194856d22a2458c899915d205a4a1c0208193079a205440b8881112a1a842c486490896125c9b94843832640ac81084b1204906fe2d686ff1086321c5658af506461bac0df4acba2a2458c899902d250e010428188190799210e5f382cd129e1a045f18b2717c211fe3228842837f303c6438bc882e3077c30c85c50b82171c30b85ad0e3a18040b8847f0dd606fc565941f06462f220dfc6eb0e3a185c2e385c10b8a18640ef860102e211fc0df8ad5063a44cc8ae902d0c82190c40e41bf8dd617bc38e86170b8e17042e2861903be18040b8847f0b5a0ca486e913322c6457481683b10d2a190431c818119ea2044438908b210a06fc5ab84d71815422e845889f21ea52525abc1e90bd6371c452913e88ff1bac56f8bd30dae2fec18f82b722a245749438641184a308c2af84cb09421eac613417196ae0bac09092a30e5654fc612855706e6210c3218b4506f6099405d817114d21e9c3d6878b11121ba4613849b0cee1fec23f8108a83f44cc8ae902d0c82190c02094ea96af0bac09092752a7e2d5c1c1836727dd4e06943915096af4e045ab854b280352fc8f74c0b8dd61ba46054c4f8a0e32ea5abcc0d189e0af442194010c862d5a9c0c5690ea2198cab6942f0f594d56aab90baa653467c985889f1fd20bdc85d5287a50e458a808c6170b8a40428d9c7d72ad940468a885ef15f244ca60dc5c50b8e413481b9469082622946d04af9880a104c6e39333227d0f1e2ac84ca83bf077c30b817d1601077e60d871d0c2e171c2e08af903be0f1ca2a9011236605f454e51b38a2614345498a992a7e1bc452b831f14cd404660d871d0c2e171c2e08af903be51540be901103e637ac9f591d905a6295a60dc17d18352c76202913b1e8612c458e4c65a146101484a4c539b6610146da4c1b8e3a185c2e385c115f2077c1e39455000e1bac3748c5318ae14346328c1b2a7e0c7c5fa4c57892a46da629c61716012c7616b8bf0960312548a343c7a8aa314c58083c716b62c745f34c53a8aa2a0436b817d18ae1bac3748c0f18a60e2c0a187a90f6a1ee43db87d70fca1fc4a648b5b05462eac07381b9068943165859029096237e482e81f322c540a6a0f8dd4a037406c6d081e71b8d406eaaa8dd5114e10146ee45338a7a14cc2654f218a6e15f2421d1b323c90f1e1ba927507590cc61988d9f1b8a079c6d64331866207cc0f69008866340a40f4907c861707cc80d41df8b82077c88d85c70b822be40ef93291bea4314421905883bf4d542e385c10bde1c742d686170b8a186457c830b218a190ca508b010546112c1cd86ff29f60f1ca478331205a371c0208cf503d2206c0ef908486633c84a888cf503e6525440b8df905e2175c16983309e43368482e8ce7006a07b440d900f03bf1dfc0ef805701210f1e862871d0b5a185c2e385c10b8a186457c830b0c86528458094fb26aa0a8c22593eb10865474a88900f20ba12c479083c7079e51a401693809e430e6c37f88170bae549c16a815d1e41549e51981b90661544602081e72a22431c3e384b12a3f3f4c1e7551da05a458c02084b1079e206c3b481a105ae05747a55355a18a1c742d686170b8e17042e2861915f20c2c32194a1160205f4151844b000e4d54289948f29f64e5442183b1080a05740ad94ed276e31cc9c0802d079e206c3b4951d205a458c7a582d703415476a888f851d26403c70b905d1e42019c0c182d5021e55a2a88c1a103ce0b4c86354eda8d2428c0f3913ea6ab185c38e85ad0b8e) (ReplayFast.packedGroup 6 0x1f1417982f505ee175c44a83370a061a9c39583670b1619f41d1880302261d5405587f88ed312b4017871d102a178c0f280310dfe48343cc82d510ea15fc2c286a711321da440c4875805e01740f293a7039209a44c8840d1fb221d4047810325523ba24c8c02f03ca3fa443a808f02064aa477d4875805e07943bc8843a5b620669e0875d041a1dfa3cccf69081a3d623c2ce4b081a38f227bc403092109ae85d840d2145002e38e88150dfe011401885e30f064f2c0f284030bde37ac6bc8daf1bba3704624875d05a616f401c87cb033e0bc417982f505ee1efc3e187c51b26483c3c287990bae2254679833709223234005826b06ca4f9a005c4611bea08f422b844b04d2322c6c2800b1b12014c1f184c109ee4aa2005c039096a31dc281800b1cb2445c06647cb8f964a123c1c209040e1e0a40ad1d91bf210348d447839b821dfe87d840d22291dde6f291b7081a46623aecda1209a1034821472daaaa07b40f38da0832f065c8cc46f185a20b4c7b946a385a61a8625a8acc833744540cd90fa8bc701142f792728a3f104c88a4481a2d6104c8cf4311862237ac204917e862310142068dd4833710148754197a36e0f9c3514195a8d24132048c44508e9016e0f39070809f3bcc24091c28063065401885ef0bc500c602d8403032a1c748b19151008a07940cb805300aa013c0248f4b205a371c4c8840d0f8e44fc3be930b012200c47de419783ca100c2f781971b8e10348a3913f279217649db8e3101224574766802f00b2023c3bc92db033a1cb20cbc21121b9016e02d8dc7032e065402d8dc718de44fc02291510e3a458c21783110bde1bfc3118209210a17ac9c3405b832a17bc3788e3100b61a84a78405ba2a2066c7de805b227e13740ca871d22c6011437f877b2596147c188842b228d1bc6378819480b7065402d86f10123020c13793b7228d016e0ca808303363ef421091452766112c02d80450bde451c9e485d9276e38c48ae8ecd005e02a404887790f06033411e872da05a312486e4589a41a0fe2188c4ad096a0f8c0298f4a833706540cd913f08424c2a0cdc31103364212188c311040e43720cdc1950bde16243bc877725b6483c772819b1c621bc69e59146833743740ca85ef03361a860f285e399f2451a0cdc19b09ae4a1467982f104d24aa47668481228e457c21592ab189245740ce902c8b13017c8a393cb1c6200bc67c81e501290c2e106830a8793093c6704195a1ba06548a3430b849e42720cad13322a21c748b1830b1b8e339c40d877f006a065402285ef0792188c0f2820725a642121e4d13322a21c748b1830b1b8e339c40b92cb032a4a1c02286ff084a187489f851f1b8e017c673881b0efe205c9658811241e13747de8311210a17ac2c4902d0bc6371c01a83c9012215b4350909d036209bc00893cc8d43093c13780fd054605fa2f1c44b0a4615b4249458983d21cb40e4823725d90c2e02285ef21ba451c0efc431260d066e2f58fa8832f056c7de4195a26645442f7840315f101162e28171032a065c022913f080a44ca022c1970b12178c0ca807f008a05c40ef86190b8a171c2d6871d0bde1bfca3482b1056609a411b819b080a010443b830b2351066e8b5918b05a6066c3df87c5241e175c67983330d424252351d177080a4662350c2f12aad16260ca807f02e217142e085890d41178e0ca81710b8a17040cb85e30d43461c20291a68bc7065c0ca804502e217142e385ad0e3a1bfca3490eb080a010489f91a927820c2e18584b10f8e1904a8f447f8d4e16149d341978bde01fc30b9332832b01fc2c4919f22a21c748ec85c70c32077c022807f0bde17148bf81950f7e483c37f9115209a0104158826927e633cc1789354832b1c742e385c5008a45fc0ca904d008243749e09110832b171c2e2861903be01148bf82b3046e21dc826407f8b8a01fc8bf807f1bd6185c0b8807f22a2011430c85c70e3a00d420486ff209a47649f982f1265101fe02281710c3217142e085c70c2e16b438e86ff00fe06540cb8df91b42371c185c04109620b4ca4093c0832f1c742d686170b8e171430c8171008a170403f8dd5032b10342099037231644cc37f803305a6067c9f987bf0f8a0bc490788950d4616148b5930b113e42549d38fc880ff01fc6fa8413230d01fe37f807f081a104c899916b231640dc98580331f924fcc17882f7113e425203fc6430c8236846fc8dd5096221dc0208afa808b05c430c85c50b8e185c2f78195008a40a45858413080a406c6d086f103ce55546ee807f03c1011638e85c10b8a01140cb917f0762065430c85c70b5a17bc82691d923a606040f3804105a6190431c8643222a42ec0d0933f2aae1efc3e391d50de23f4c45283cf233e1a4c2f18870832f065430c85c50b8e17bc0cb903703ce43ac84a8ea5267e555c76d91890de22294240916a832f01140cb86430c8206540b886190b8a171c30b85ad0e3a17bc202939506161bc4aab94ed2a22403c985807318e64edc996847f1c2e3a4c7c2806720b600ec17b82710bca0f3c91d81cc861710142d688a518363b9c8d4419782e218642e285c10b8e17bc8c39059080a01c40f091a70de222920cad01102e10116022819702e2077c3758a75011a550c60340458e3a185c2e385c502e2065c0ca90c50b124e0423f83290646)) (q (ReplayFast.packedGroup 6 0x21cc1b985570052007c00b83b9004a134c2b2884310ca15d44e989010882325c2c0c0c52831159626989fb10e615944f244d393f621cc40c8557077e134c90a88b523ea20ccab681212b6215d44f244d395da20644fd84d310e60dcc2ab859d0b2a007c1de83b90d1a16044f288f30aea34640e3886512861f5c3a480bb0c6e11dc29a8aef123e43ac899872902b2077c4ba8dd527ba07b484a45818abe1602577c3bb07721874051843893f721cc2ab8b6f12fa15d443287d7240e55b490a84b5077245fa2b2caef139d134e439855713f6536443989fb09a602ec57c856507720dcc2ab857510ca481ca8a941d0c6e11cc4ecc843139d15962ab83b913b215942394af990e627ec577c37309e527a634b943c8acb18dc945951489a721cc4fd83730aae0ef41dc85650aea21943eb920709a61d24a8a80bb0c6e11dc577941d11e6325c4e7456590e627ec2ab872f0b2a169c1dc917f0aca2bbc2af86cb13d2462c25a857524e255b2577c907002e0ee401280d513b2031471c4565877221cc4fd85570e5e159442193208acb0ee48bf85150a5e16542d380250d9615944c888f32316119ca68871102b64f34137487395da15ec4394aed877245da4fdc9fb0aae1cbc2ca85a7077224044be810116de217436689e5116a13448fa956e912b122c44a4ad58146188244ac55b112927163f6890092fb2404080897c9323278c28789e890871f5c9038d4d2ad9206642189c50aae15d442183b910ca1f5c90388192ada4854090868d09a22704565849522d9132e4c884ca959b4924a8a4acb8fae481cab684b724290f1e1dc83bf0ab20f1c4c8d5710999210e1dc83bf132226fc2ad88431382132cab8928e9087156c44a887310ea358c42149918fda23921e3c3b9077e0f1a44cc5692455134e1dc83bf0fae481cab6921502421a342694895877a0ee4a6984710c6e224e05d942690eb12c425993a890e70ee46a188438af248aa40cd2070fae0ee490a956d0d1a048425a84d1138120561dd83b9081a45923fac4b7079d1fce88984e31f451f262188626811f040c0474799894255f4a16478586e2190c2a5873486230a8c18845898b6e16223c1c4cd288a133a3bfc70f27e51dde87f81f5219d1da621785c510e51d762fd886c8d4f040450b439f86e60e7a307c42324f9047e0ad811e8baf489492a85d68b1300ec2c445e381d2282a2ebc70d1d9d162e3d8816a8b13113c1e54585882a4c7a2c1d3d109164f5a28fd21110ed140e03880470402029227bc5cf28a513ce32081c6892f19143218a8a891b177c307448181ce0cca23fc3871cf1117e07a9430866f0dc432181c68667152c60e431186ee0c0217ac3951b3905c631381710bde188a179c37d0aba518a0d0c80510161f5c903883303371f2490a4113864a46f207bc03d0b7a0682005c0310e3a1bfc20185e303ca002c07b8113041e08248589095218e42ec80785bb0962319402093c1114a1f143e384d725963f4c28e83cf0ada112c24b411380160bcc07b85e30226066c10390bb082636ba179c311090237720cdc5e30806002c07b81130a3e06569098dae8227425410390ea81ef1bfc38e80310bc6002c0f284030bde03dc8c590eb042231241888dd5206e45ac019930b27e60bdc7e440f78dfe1c7401885e3001603dc2018413080a044c9858ddd0422066a089c6ff0e3a00c42f1800b01ee104c0ca8113041e08346e041958dfe1c7401885e3001603dc2028413235247142468df882271bfc38e80310bc6002c07b840503ca12c408981951fb209ae16981c882271bfc38e80310bc6002c07b84b10826079408982d30392364c1088fae8227100c2f793331b4103de0f284030bde45fc8ec80f7062237ac8cf803526163fa417b851f27e6312482640f784224452005c5e3001603dc85882091d461dda07bc00b0bc607942018031008a1c7407b87770092083c1f19373238a12b437f81c902b63f7a07bc00b1ab21c7400591c501ee100c9858fdf0bc6079401880450bde1bfc822818927a24b6425681c905aa3d8c1fc83b90dc613cc08985aa83930bdc19987f30392483c2c140f78062002c201930b1fbe0bdc2f181e5008a1bfc16985bd01ee0f8c256833303931fd43f98893241e11fa089c445098103de01693f28017044c00584032616178c0f280310e3a17bc37f80f71aea33a47518d130392549464541c985ee00bc9f98d23189233f207bc403001603dc00584030bde2382089c00b2796044c7518e1c82274f2c018840300164c2c7068cab0e3a394c2f181e50dfe0bdc07b802d00aa4fcc70b40f78072011438e85ef07c60f8422f84570982162201cc4f32849002e9e585e300160844713800b0bc608443c190710016178c107821101ee00e480f40f78016178c108871d0062079407b91230dfe4fcc17b955c81ef178c1078211203d002e38e80310bc64f2c0f2881500161e1401780f710861f3207bc00b27961e1437f871d008a00c42f181e50f0603dc375811281ef00bc135805d102a100c1f193d100a61d743cc82d30b7a4f043e287c7112a1df4047810301ee09a40e48cf30b0a4b948cf40f785e6103407b8ee885e703dc77d411380164f2c3c286ff0e3a00c42f181e50f0609ac27b845f102a17bc2568769024200bc02e818308061dfc624875d05a616f49e093f30f7e) (q (ReplayFast.packedGroup 6 0x54d44e8865d13260314151838b194a258a4a1d4c9270a250c151895e896f1b3c2c4854d096e11fc4d644b78d9e16242a6845106220ee44ab9371134615d48bf88650fae2e548f784b712dd255e367854d0622259c4d98957297e0ee45ca91ef12f212d425986bb2315259e2838956896f12dc35d91d892af2bbc367856d222a0acc32b8493236d1b3e072831113ee260c28389570d9e26f24abc393062203944fb85070a9a243c2b8886310ca47f43eb8b5729920dd44ab83ad270a0a8c4b3498381ca114418889f70a9a1bfc2b683b9077e27b42b28983121e277c9478121273a1e9c3eb91fd106e21943d48571133642dc33180e9091205d41f5938693bf03944ef8b610f5a1e2c07289df08a227341dd83b9121e0314086808315992d861b58c97121d1b3e1b2854d0d9d2d5e5ca898288ff0d9423f4b4d81ca259a597ce7307412c9648794c912ad2c761bf8742961f0c941d2450587760efc4fb899b0ad6053c2824a0381ca280a57dc8370cc6121a122c2451d112be62b58bb695db07ac77e4443872e1bac2219378959b124c21a4acb8aa21a6c91449fb972a50ec25d4221844203d48eb49e5a3f253824ecc37528ad274e2b19598939f0af41cb92c2931f0adc19086db0f5525f626886cd12eb0ee41df8561099925368bb844f1c89247e1c78312923b068c1754901a85220dc3d3481590ca481c6784799872e548a1e3c9bd078e27b428a8a030a0e0c444fb43c787720f1c50185658d8234821e3c3bb0772143c4fb81370f32053c09d899b06ca47b48ff8112801324742288901102a0f1c2ae80090b4616542b2834f1a461d0c31b865d02ce22fc15092ab0bcd15962b28900923b2404004891d0862240448e848b003e247c2b292532649247e00b90150ac9247648083c70aba0024228859d0b2a00a400b84910c3e16241798657138225bc49b88990272537409580c31921240644e83c691773ad447d489d8aba20762b4857c878f207422883c7121d20762288009103a15a42d18595002e00942be855b0cb2035444e89cd137e19040628e42913b005c0128451001220742b4857d0ab603542ac83bb077210d41e389df13da03147198e3f09660574703481d8ad2168c2ce801f0aca0d5492987510cde0d3c2ce8595103a188c4e686dd06e603a490189a2903b005c01284310916035499243058546498a004c3b907762274219857b0872122c22885a30b2a00940e088bb0aca0d3ca8d8d230e8619741828009046e028c45f9507077203140748cb7103a32ba45dc3b907762274219848b087200940e080e513be243c0628cab0ac92276228889d1176240466285649203007c01280f8917711442b4857d0aba03944e64815891623923f9c7f321dd1a3e2b384fc8c0703944de44518d1e180c48f88bb0772100c228890121c1180e34784030b3a16541dd84050822247c40a8602920316742ca930691770eec1dc9165081645ba347c4510772240448e891f0d1e22ea491c5670af9247e48089230806247a491c45107760ee4a928d3a923b0eec2288901123a426410290ee923b0eec89b83bb123a40ec480845121de08448cd815b02ba3f347a992e924223b5248fc565092924761dd890108a2082c8774901802e007c20180a508a122ee8b684072359161e871840921dd114620184510b0d22568b3840d082e104c8b448758ad6150a439c4050816373a2c4c6b910e5161e2c3858890e70ee41df933c9087158c3a043118ad60c42228c451092919fe003890088a30ee422885870cfe10142068c7d0ac920662088dda8cff11442c383bb0cfe31fc2b2467f88a2161c1dc83bb29fa1592228c4510b1215961de83bf0ac916266ef83bb077245b4204918e88a30eec1dc94fd1905065e1c58e1081cb039422888730776065c6b184051a9d065e1dd83bd07720efc0cb85658af615e42a1445188a2159433f858901ca20562c383bb077245942089191042243b22c4c0e50b0e0ee4202840b22de084487045878b120eec1dc85868cff19fc2b2845101ca0eec8c78409080e377c8d6868f842243f233fc3b908a245b22b2c0e50806007c00b80a50ac9180e31191908acb114407283bb077215946ef85879b9610146eb456588a203942c3856510ca15dc2c4c4131029159607283b90fae481c2b287492a2a02ec31b8473123a0234476458781ca248c04689008acb03941dc89d3102a45b2269cacd2ad9132e15e837b28b112061c6848088a3253407243af8aae1144a8a40e581ca0ebc1e389e516de25f21f7c4af0ff50f1e40c8895075e134c1f784cb10ea0f1a265c57b236d0fbe26983ef10ea358c44c43ef903222541d783c7939e1fb447943af878e0ebc072855f0ac90ebe1dc83bf09950c461dd83bf2a1903962ab857513b2210c26983af077a0ee4431886510d221bc3f188370fae481c565878b111255b43a492152a2a048405d85890d1a16ec31b8811103656ec23b88bb0a6a23cc68c8639017a250c30180e50d2a19fc4ba9447123e0c44075866904ea042c0f886768623250c1b9872b12be1d5c188921f0ffe26b41c1898e81cb16ec2c388710e62199407283ef0911180e45d83af0d1e21c4332860293b3134c4e2886513a71f5c9038749089e54524e2c5570ae9210e2ab857509a60ee44328acb13b11596014801f002e00944e289d289a7) (ReplayFast.packedGroup 6 0x4c62124c24b04b20d72036c2550ed217b43318211004606240c780150b2e3c8c0ef828900da11bc12483ab08e60d7c159837f0fb623a4447890a8fb711cc074887f13b61f6c4d2487f9dde3b442278e0284930d3c12480d288df06340c7802301060d7429a853b0a82022ca3b846f038234e44749543131518b600388fc84ab1da42f682110b82077c12a428985120e4c15845858142027401542558c5a4aac1cc93690b8209542c286a50e3a1aac3a784370a7648fa352c7410a5e14d43a7923f118d095632c865b04aa095c770923f118e1d3c29786a48b0b09541bc82b280db0844036828b25560ab4158837720c912362d9805d03e2161443f848c935b0bac67095ba93470dfc8f8894f0e8619342d5499b8bea1d0c316860293231bac66049838bda458203cc079258925f631685f70b5525e634284bf0da5023e02c802f011d25d62398cd72089257e375872692af0d9c79e48a9aada22a43a4495381d21104448494d8ace4ce217ad3610df9002600482f4926f00248334913801237f2487c00915b11ab600486ac838700240e14437801210da483c0091d7923b600490a886b700241ad48e58012359a467c0092171231e0048c88917f0024650489980124a4a446c009299d218600494408ecb0024801467f801239f233cc00910c1180e00487648b5700242d5402b801200aa2d3c4590b3211222d1c56b0dd21d2a2cec1ff27bd165602483de8a0b177c88743c7854202921dfc5f30412555a1dec05f081a4d6a1ddcac715920c9456843b9a62a05ba188c229072a0866691835c836b0e4cad540e586ae0d34172407f8c4e17bc03f8622809f2c3455788d315f900a60048dab086d005e8d78e3f089e45b2004c0090cfe00a41c380170a9a0ee200bc0090cfe0c4402781b50052153407280170242500200bc0090cfe0c4400b821912ea0f1a027c0090cfe00a41dd83bf0ad613f409d91ed23fa218c027857487730d9473b40c7865e0e92027c0090a9a19fa014c01702fe00a400b8602805314142f38898804b15a43a5401f872e1d4200bc17d004a007c07c80170a0a031c7348983119e19a4778849301ca195c487401782fa19fc188817d0052280c0638505003e005c012865701aa03e42498957210e013a14dc38f277500a6063859d0052007c00b802507720a6c94f8eab26750ee628280c707721bfc2d1859d0b2a169c1fd83bd054e18844c1847c877b141406383b9077a013a228c39312bd0ef62ce85a30b4e165428280c707720fec33489831d710ee61c882a32495013e063817d169a195c249804e8537031c282801f004a03e473440c782fa19fc2a6829b29ba031c0be867f077a0ee422888c7120e22fc072890f0c1215d443288690fae222467b867911da18dc9324451818e05f433f888d297e1142446c29b02fa19fc44686092982254a446c29b0b3a16540638621003e009407c847181d23bf2228d4b512250a6e0be83110cfd08d6733897903ce560210cc5950b4e0ee44be41b59322145428389f2818f031c0be88e508e20de401285a3053608d4063817d0cfe14142ca801707261d4406d84510a5e14ec27a92bf26c21d0c05181b50c6e08643008679111a20cc479447182fa11c433f48e595de1252238c54d01ca52fc592429b803e0a941c88505004a1b741a6829a88a314141c9875115f2036e1c9874c818f11c406340d788124662063c0db0b3a165406b862308a2239406b80c704224402063c3b908a223948b883bb2326036c6f18409018d23962d185950cb9035e2d185950cba114406d83bb0772464c8b891b9080e031e4df8937002e009406b80c711c9114606d8451126e19144df40db87720eec21983b9077610d466e90450b46165432e80da927708f488040db802e0ee401291c101b6253449d8e4481f70314711404f804a007c07d85050776013c8cc49939bca07a4858493b847a24ea4c1c0f501d2233a4bcd05f03d6434a4b7c37526f1259e0c98e0e92c70e1cac548998aba22624abc2290732168c2ca83770546098c4af86588a0b1414004817e917752fc67b4505801219fc2a680e5117615d443191fd106e002433f890f0cc6007c01280f901d256742448ee30a0a137477d48bb801219fc2a688bb0cc60de43cd863727c109e61b782789177002424980090cfe0c4445d895692bf0de41d64957801219fc18884511392255c07289cd1ab246dc91585150ac227024abc0090cfe0c4422889c90ad6270c4a1c50f236d23ce2a6857491770eec1dc88ba91a7191468744718b4616541de83b929ba11c423985630cb522ee21a859d0b2a0eec1dc8ad508651b3e1c38bb08ce70d9c6944589863a0d8488f87a888ff153423f44b7a4862012188c3110ada007c01286cf0b1212dc3399371092a03e40748eea896f12dc36785890a9a0c44a7c858911e615c443288690fae22245ca895f0d76234a339c8bb096e0e4c3678379075a16242a686730f5a1ee443485710a0e250a339c6cf096e22244af878b07260de42b683bb07723ad40418439086a180438e84930e9a1e6c33186370ce523ee28394c3172922ee25b83930d9e0de41d68589062200a400b89e311f6255c09c8979172a1e9c3d691fd0f1623ec45d80e901064bc40ba495f86f21ca4a2a87410c0218dc29794e50ce5255e1bc85a30b2a566435d8c870ac6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x188448c82b30c12195c4d280c51c9d24ce0738e04925353bca6d49178c0e393a477c2f302d121fe0c6818906f2097410c483d9d1203d48fe880307460cecac8465986ca15540b643ff86f60b920d0c365070e06841d142158d1a2ab2013c215004e0ffc41e8659140120f610a83ff004e20f432cc3870cb120f61b2898112160cac74146598aae165c2d486cd06ca0e8c666880513521f5c57343ff870e06241ff855706ca0e8c43f8ccc87ff0854564837b16c1085601385670dd223ba013c027042a19621d0c3652621085610a83a1070e155c1b2859f0b2e007441e839f27ca1a343208951128e2b3449c8ca7127e4a34693861f125224ca1d0c215122e155c1b2859f0b2e063400e8189070e329c41e931d073e0e843468699017618dc320880504ca1f5c1bd956d12ee25cc4b881211a3a0ffc4b6861f1253144430383e92335245e1c389f10aae0d942cf818d003a062441e931d073e0e8405d86370c82201413289d70fae0decab6897f13524a3409082d7138225a44e34215842a245c4a889f512fe056418e87b5132e2b6409d91ec922f346448142158aae0c94197832b122e24a411b8215122a0e149f242158736167c2cb818b03120abc10a4929922e062c4ed8929125a24bc1c28e5920d2200c09d91fd02ed276e1b289f511a2256490149179332276c4f5891713eb0dec4a549eb8b3e165c0c58189054208524edc18b125a24bc834813b070e4ef436749998aae0e1c9f240278ad219640b48027003a51dc0aa838706ca26640af812127dd26662ab818902ba33bc175465986ca19640b4898114020cac4fa8387131e4efc4cc813b15b1272e24d824a8cb327d40c58b6106f60e1c4e586590f4e47f43d48177133204ec3cc89ea8cb3276c2aa83650b4a165c0c6818902de02ec32c49cb96c20dec485855b0ad2167c00e818f03122b244c889990afa0b9c1729543251a23bc245871d266222544e54b6192aa1a1c485487f8d1a201443f82ea96af04dc17249eb8316063c0c49517069227aa4f2c3670656279442e4b4da4de4eba592d31102ed27260a189c895cf55b4556c12128a5261e7878fe505ae3dfa450c59f0b2e062c0c48215155a187476481e502ba056c0c589870e3a43747d7911520e2449479f84df1141261e0c482eb0e460624018800b12da1bc480f405b8316062480f805b21b908661c9821892e3261c4b84ac9831e06244f5c2e5026e32ca4a5c18f03122526ab982e6843306340c7894906f208624a4c9eb129225542ab8375125a0624564895102d2252c4b59320959325541ba85970b521bfc56486cd06ea24b40c493a922c6417409086f0930f1a644eb4949930e25247138189047a407a560ce191aee07a470749eb831a063c10c49a9935228044c0869b13d526a64d489730d2e25fa4f3d01d20de07a46df49a98d321a7c4f349878b4a165c32d911a8cb3196413248ef8b4a167c3a788ef0e9525a61f4904282d326a40be812112d205a44c3890b1582236a4c3c9a902ae05f4090896902d22b9c4c34b0d863a0e92560c387158246cc40249878316063c4dc956d0f4e47f46b7959d07020c4c4c349a982fa25a40b489a91372242c573c38726da2b024bdc31d12f62b9a4d4c96913520e1c1b68189074620144b5d2070fae0db44b549a9803a062401188db01f203a47668e6505a23a4a4b5c1591a6525a60b488d1130205f4a2d896a923f062c0c7891e91df0e6433744cf891615f20b4c4cf02d225a44d488ee91ef005401180d30cae1aa2477c36111ee230ca2788ef1322235a47bc38708be0e74465880323fa26441cc817711ae529c0a188f6935305a426789a8935f0e1c1b091f291df1a3435c89f311dd26a64b4838706c239ba4b4c17d11b6005400e802301f203a44b4865701aa26940628e0092d3236c00a802301a624c40618e0090273e0c820903a899f05a4409817d0ad22644a5387510cc625a44d4831d070e133a4b4c99102fa1ed43dc87d7111225a41669397068d263664882d11925204e0b483490fba0e040be898d11b65424409498d82d20d841a487dd07024c544c649a9935e261a4c6c99112d3204c18e8b951319204e5ca89a8899f35bc46b416982d225cc0be896b11a20e1ca8488d1197a536c4094169831600540c787dd099e0d241af837f024224b40ab88d10bb20c4c061897712d22ddc0b44af98d724832409c92d0cae25c2267c55d059a1ae42688729099e204c7904aef8316062457782d119b20bdc6754aef99960bdc663431185420c4256cc18b031e40e256ac2d11cb63b524acc0e712b12b364a88ac9925a1a644aa4ac79b520e92501c349062527ee0618910810f239404349f78dee1f6a4f9c31d257527b6363939e93d3073c77f4497892e289c3208a3093c714544f449df90e637224e8c019001e03524e6c14306421b6c1c592169393142c80c49c38aca4b64a9f49c18ab20f44941853d099926fe09b94529203240464b49bd87d212224d9cf371e0e1374799498b84624f1a0b9c13b02e523a62e1927a821752ec085488f93361d3a420c6f70de616aa2b8c507093615c442084ba90ff04848d947db8ad61d2a2ecc55d0ace15f416686b928a65084a1680530bb111be3eb92072ada488c399428986fa1d0212cc5690aba1d3c4cd87508497154409589fa80bb00cc0f4805d2a62) (ReplayFast.packedGroup 6 0x139c42587bd0f51242e36d838b028632e2483c17d121a48644dd4903872e096247ec0f507660ed4242883f0f7a3a2247bc3751f2d017617e805c91df040454e48e5a2b637c40f690c291b749c449948d1876a0edc3c948cb86e6071a463c55f2752485409088b527324d1a461c2a1196122f62308e9690db0e4c1bc856310d922b66e081ed20e1228626f84db1f650a4e08e86c127a101460288292913308a414f488f86a2490241ec387107922367d98fbb09b63eda381c5ef03be01143e442d785ae223236fc67b0e061b7a446d54d033d21fe2e4862f00b5005600a89ea90db00544474861802a24ba420c0151271202e00a893e8ebb00544a34087802a021a2c2c0150b091cb600a897c8da3005442046ad802a266a354c0151345096600a825880530054014467f802a1d72004c015001119e600a89368cb70054487462d802a1ab20e1c015038510de00a84368c07005448345ab802a23922d4c0152a15169600a88c68b3f0054a804597802a226226cc01511190fee00a88608757005443642cb802a19fa10cc0150cf1063600a860280b700542d5402b802a00aa00ec0672531005600e801500b5062625a8027807a26d200ec0151142009c00e88bc804f062448c8387124a009c73d89208313249400a818d0312086416583770176097c31b9426859700540c6818925ea0862146d4ad051a42f40f48dec851b07dc0f58dac83a30df4368418fa2ee46fc20a8de483171cb4842902d03d2371a0b4c1e7218501b68ad908503d640b2011cd79047a37d200ac169050200540c7806d054625540b494c112150056146806d002a236c1d582a510fe0a8c16586a911790056146816900da005415082a5066e24c200ac1690ada05fc036818f0b4a165c0c580150312008c1d5887f0546074467e8d130cb6034c0f3880a851b11fc0b4c62d02fa01b4a4f828b0cc60e64036818f0b3e165c0c58189004e236c4dc80e9115a23dc7498ea912620dec15081691232188457641d19a6a23ba036c06d031e009c0be895b031e01b4013817d11b616942cf85970b520fec07385a50b3e19bc656406d82fe230c0c7818b03120ea41d582a710fe18b429d8751119613640e8806d0519232e45e892509022452461c18f055e0eac47e890b11960e3443f82cb8e56230c00a8189004633f469a80d31956252c16588d091fb16a42cb85a50b3e0fec15783a9075603a447bccc5247d23be1d483ab247d235e1bd9360901724444fd86431ca11aa60c7890b10fe059c321838d11860a8c465418f803a063c354839711ad1aa60c783a90d5200741c088db06ca240c192839d100647f41cc8e8911951aa60c783a911de05fa0c7c18f003a00540c480230d520eac1bf88db11860abc06983a51012202c444883311ee15a4a4e902d1c62198c11e867491ef23cc47e46a9831e34d491f418f803a245c0c788db054a0a9c465845f1185063e00e818b031e0e6c4fa88f70d52055c4818313064a235a4fac8db11a20cac481816902fd245e00e859f0b2e062c0c488bd13ea245c46d8a0111de240c1978aad247e07443108d2c955b007445e89f5122e0e641584a01803a22f44fa891702fd27d61d5837f056527c6670805109a127ae1bc81c28e8b158c3a249dba88652543a549d78c16023420e430d80e2011c2e8939086130c34184835c9393043c0308754938f0b0ca4940338b7a00cc68682d303e64f8a4dac10f039526a60228c0280171c8c0058728934b15844cfc5c30b821cf24c0c56b130124ee49d8e22932f0e2c4e4498d82562b2a3fac03f0fe921ce20688729303053c74746a986fa1aa2491c559124525fe2b08af892f70ddc73a4977871e3bfa4b9c55928411f2610887c881ef0b5c07b435b86a60d6a4b8c64f1abd25b6213932e859708f4165434587120d124b4c36b19a925661cc95ac92a307948aa49478ad60a1c4c58840927f15ac420874e927315ac497c3790726223e4478e5e925b0e4ca53491f965e15ca48dd2e310c521fe0c6818f07260d723b8c36512f51aa60c7818928fd1156331949a803b00741bf84550726195c94e923f0d521dc465580c51235007600a802301a600723c7c2af1c4d007622a837910fe0ea400e923f0ee21e3c15294c112211e3e43f83a906f248fc3b8878f0ac61d0400e859703160054156893902ba056c10880a311ee247c49f89470dfe4a941f1892f12a22bbc496895924b925466818ccf1a5a34949a08d2a925f030c497494791ee14ec29f85970b521b449478cd31ab124fe56781891932323c4c6895892732b3c992478f8b4a165c3c7845506f20ea491f85350cba523200ec01d0c5924ce1b58c96922f0ea43b8923e91ef063c0c492f68f1f086422ac17f003b05f490c88f708aa391490c817d08aa23dc00e8e2688ab030c06289310cae269200ed21902fa23bc2ae85a50b3e165c49c801d0c3e122c4d28441018a155448b87430c6e197422a82a1106a256c3c78d96922f1554062835f06fe325c49887ad0c8a502200ed21911de05f44da88f70aba00743a1837f1262030c7288645134a122c48b899e803b24e490c88ef02fa26d447b801d0cae24ca00ec5a50b3e165c00e865d1262122c23080c3133e11643038e3b1c8e101471a49338b4a165c32e89a5054203144ad8acf126524e690c88ef02fa26d447b859f0b2e)) (q (ReplayFast.packedGroup 6 0x215a221c54b0aea03a44318ee3298247f409d959d167a1bac85b8949088526ae4dd857492cb15d44b0d2952b3925063eb92c0922f26ac4b289b90766245c0808bbd17e631a43d9d2330f663a2249ac609065a1c6a48bc3b312820ecc1bb89350a9612042ba8865240e4af448b493586e6152c49a848111ba15d44b08b9310ca0e2c0cb87d7240e0ccc09f813d246622a24e2c11d08ed26e61d98393000e250476580fd01d2347c05d89c513710d160dc8275068a198c36b80da938b3bcc24a89c52ac2257ca3b90b70c2233e42978539255a11da4e2cea91d9a27140f684311b0927260fc959e938b3b3475481ef1df925961d98965187d26ee43287d72aed1dd63ba938493570ecc4d587ed18bd26e65848481157d26ae24089aa936f1d543df48ff91fe0f8a1a1c343139122a61a188a88eb70d0c3ad473186861cc2006c34300191d9e1a187668eab0d0c3aa48578686215a2c6c3430b1921c61a188708ec70d0c3b1475986861d624dac6070e3126c6074890093571fb45d749a78a9e1a7c92849a38ab6122c40e49a1891611d24cdc8651389262668c8b7085eb3eac17a497d86da13ca4b2c481173d252614283189283120419b8b1a926b12045df4917922e2efa11cc2392059245e42e8b82921b0dfc12c49058cd203d474492af285123fe00984aa91f30dec0d182bd129123c631b895a91bb5074937946c876723c45378365070e0ecc46e837f11f223ac51f94e3074523e60bf88f1876623c44bd8a3e91e30ecc46e8219152a195c542891b19a1237654c88dd11e22a5247ac80512ad23c60be8a6f070e4fdc1d9838706e608dc47a817902ee03bc07988d127d1237646e8a9881db018407688d18fae481c46848dd8a960ecc11b88f5076a28fc2ba88cb10c6219431b91fd0fae481c3a480bb060a29bc63091ed01e602a446843b5871a03d419943b3876629bc1c383b51456562c40288090fae222446e8a3f08fe2a54475949f06fa198c335866d14a22e54546927f12b5237622f8a2a87670ed4515837904322a542a688d3150a158c3cd864b0ca2117c2ba8a3f10ca219c3eb876d11ba29445ca8a8d0fba0ecc54b48dd86f21d043468219152a566442886b3152e2a3421b8515010e298436e941714290ed65158a99076a266453743b594562a6419b83b491a30d0c1b985572ada05bc694810f006e4eb20d6c1ad281a27c21dac17d15290ece515837914a21e6c36e9479142a0ec619687ae86870ec41d9872b0686245c48643b1876a0ec42d4c4a10ac215ac3fe94d7076e1d0435888d10fb627dc2d448d18d5a1cb427d43b78ad60eda3fec56b0942158439e87430d860ede1a4834f101653543a843b191fe153446e83b1076723fc2a688d126410ec647f854d07620ecc19e8d451aa215d46ad8865083e1f5c45e93d102de35c467f823d076e0dfc32b873f08a7173c1ee43b791fe25042898934876b23fc4b283b50ffa23c21dac3b510de25f21dac45311f223fc2a683b7076a1ef44be88630ff60d0c0bc80e9120925f647988fe88a74a94229817e92cb23fc2a688dc8ffb23fc2a687fc91f323fc2a687fd11fe153447c850f11bb359446e495b8ac20b2c39e42c5858a32724aac5610e821cf41a586510c9616ac043900b086d252e1bc8740928f0d949e1493f872e1bd43a94939837207ea345c4a70d1516a63a885e7069216a42a1862f0e8524c615b832112c923fe229800711fd2446334838d29110ae6368880b0fb60e6415c48f191f2141c47848dd876e0ed49bb48cd86ce044a430c54b169a21722c0c56110c11216217919a860706e418144538b0205f448889b108a6268446e84850a2226dc4c888cc890b16040be88dd122226c422989a107660ed40748d11090a262441d8991104e24e44db491182fa160446e8911135615443fec3b707660ed448b80e906861ff2488c981119b23344c448e385fa441a0c6c3790c96063246cc44500b523361c589169057304c30f458188a6160490c88e2842b481c3eb956d042a48522c0c8cd1056144428b89310b0223341d888f1122223e4250890d0ace260444e88d919a60c94899493987620ecc30384189233159c905482b86ca23341c383b10766181c20c8d3d1055165e2cb802b07b61332466c8cd12622412466c3b3076a24c41c388cd0ad251dc1cc949d11b2529c331891911f124de1fc92c50b1e003c1f0490787c225ca466c907119924c61c38916925f0f7c1ee800f2741245e0748916924b0f7474b85cf0e79246624192af0f51241e07a89168b03244448c89070b0124861aa834f04b116062c0890c923324444ee890788a623f6248889c91d70e6412c48c7a4660cac6c1424b8d36092a449c7d71a9514ce1e888c70d1a47ec299863711263a6a462c325194d12e634b84b888a7241c46288eb11fa122c10c89a701d2245c1a1845291fb227448348eb84322372462c90707660ed444e848b123203a447588fd119a0e64a4f82590cc60dfc24188c51d8e20e248cc387122d16061d883b529b615542c0491787660ed49588178921f4c5ca65445387620edc1da8555018a1fec4168452920f241c488890e899f156c267490f82fa1cac1db83b3076a23742ab890e922b1bec2804911870e0d9c39583b7076a155c69e852c921f03a43fed3ff0ff9212e3209514875f19041d744e78286) (ReplayFast.packedGroup 6 0x5743b289bb0759076e07e81b5047e022414083770ada4bac88480d1019e116c2339379135212540ed8b610eca05842548874836b0d74140823f0112195c58481b501fa028404e87651ffa0524240815d0952020cad989c70a9a15d43308e5710d21e2c08680bb0a0a109c3e484fd00da14bc29c89c48a0b3d8c8db9147272647141d4c2d5096a2f320dac35d050208fc0448657161212041d4804d9d1606d4472804d031512062a68ac30ad60e4c3a7875101fe16447918481159a425cad24481890249ec28a91d923a21c3c8a8435d8ada1254584823f0c4e022432b91bf01fa3bcc55c86090c1603ac5d442dd83de141211fcecb050102261408089290906ae153837704a2091c11f948d0e7e0d740d581a7178908fe128824705ba08fa5dbc5c905d90b7616e873e81130a045db808890170e4c4054bc9871e34225dec0e301c21d8a5dbcb09050215b4153849307263a2c0da829d0b223c8c85891bf228e07bc2a68ac30e2646da14ec0ff05392ec62548a94975f544c0ed8915829e24525cfc5c1248d2e4e297925e844f15ac1134af583f236da55cc54d1586181c55c83b515e92b0e3ba8ac29707068c072922c96ef01bc039942c96e715aca164b678be6084a5b0c3f501012a562b584fc8437086c54a82129327264c82249c9939212c4259815d1ec127268ba815d096a3d32376c6ed008a188a0b4c04926c901b6036816903de07d480748e591ca27246e381f121092d365a681f503ce429a5a6d14303d641da16ec2dd06b905a60b49054965f4f1427d4ad98caa2b62584c92d05012bee297853908ed2be62c7936a8b37164c2cd862283371ed48fe87d7240e218c0cd4aefa76a1402576d40704c12b9e3428e1e95cb24c4524471b888203d464a40d7831e37948bb861f0be2035a17dc71505f61c6a48dc91b0ae927b62b089ec95b30dec9134acf8a6234ba566c1372b652b2e1c1838514692b262b68d6d18ad1f6e36887da93831b244e04ac7894213ec03e920a957f17c428046798ac619e219ed4bf172903762a68c97018a11049c7833d07de0372556c4370eb92a66ad295712b652a5e27f84fb029a4cb254ac5c70c3d28067a88a0115212a365b78a9e950b15b4a3d4a6f82c2564a3b2c765019e00aa530ce89146d27fe85282f722810266114809892030e1c4ff432986522404504432986520c8c5234a51940e24145084481957a1204583415381fe1d420a8c15302a200aa51fca3f17ba311c34f8c3a947f42ac5ef869717ad28ae532851514bd285629893a294032a7c34f8a548cab1954327805a8ecb1d9401549c5a86e27124fdc229054209724e4c9c911c9042e085857689771a5c25d49f78c22185c02d49f5894e13fa4f8c577297604324f5c5a70a8527766f28ef3020639124e8d4d512e127061ec94988ecb1d949224021804212a4a0549a9829a26a24ddc351292506d6a219495036926e6250855f193526a60a4802a92030c7450545278ada0c0432b835f0a4e0a8c6b94887818a48c2293c56d0602195c24983b301d203f4779435f876648641af817f06020ecc2b486571696030ca9680e92a8a0e0444187870ea2149c57d435f910e0d7a476c1d711d90d7e0bf8301076630c44d480e90ad223aca4e835f0cc624024d4cb9f120a30c24d0c32b197d266e4a785a4931314545b343b986ca0ee242cc97100b51d9e1928ac68db316949ea4691821e00322c6c1a31a2d127609287670b1a1a4424e86d910b125164a786a923e210dc37393d4801b05143d0800c8d131b8421b44ab8cd2427a08dc689023612aa329c6530c9a016a48bc6692851235e4d485a48603235c1248301076631aca608b7286030c0446bc17d0492310c443d21907651ece1b5816e86030c041bb8e75049231ac1d9854d0eea2f02180c24918d611fc6214249849205f418047258b264d122a0c7230e521c0c03f41718e46002c0b887288667274419a43118c6e512a180c24906020ecc199945b188203a41888bd9088748cc34c88ab11664ea48fe878b024205d475a813b25a90c4668c8b4b0fda30c4221838b180203a468f80bb0ab608a41bd88d7057a150466483110f12221c5728eb5286a023431b89a1184d110e0748d1f01761fb46188d19169635bc65a87b50fae481cab692152a2a506c91981210d1a18dc61c8bd9288e2704572808d184d0cce1cc83b3293e4fb433585a5008a0ccc1c38557199a1a34394433387324fb4a4f866b0b4a011433189911802155c1b9838b23e603a4aa18d6f110630c43dc8b4b13461dbc6138489011a103c2068ae50542442a180c30128b60eca180c3b3173e0dcc1808b4b0186217c321946e860309241808c41173e0ccc3d98bd886670ecc62083730aae2e7c1bd838d1d1219a49d2952d0f723cc410f80bb111218dc91b826503462b92180c99118022e7c1d987ed1862039c4d18c2701fa3a2433495431df61ee420b942e849305fc1cd891702fe0ecc22183330e4a31a40808bf30d320e441bb822905460c043f6923316de4ea44438c5f116a318c09091f50e9202ec182825d1a4618dc32a82491d8234746518c508667110c4cd83b30a9615d44328373131253043eb92070e66237442e89452ada1a34596812113b22cf41c58197027a04fc454833293370ddc15183011335110e1d98007076625ec22149498ec6))) (q (q (ReplayFast.packedGroup 6 0x1f5c47a406180c222a40b640e18c124742043c281010e2f1c070850f0a3214545e08bab17762b345da88d30a4e2c82070c08706ea29142bb886323fa531c59085270f522e6415e80e10ae2068c0bd8bba81c329145e38375158a19f430480fd08e1021e043885101c2290c5dc8507177e149c745856b163e2e5c436836f071647cc5d940e18a1e14542938a3d29822c62043c0e10a9a15cc43191fd01c60dd41c9822308a20a9c29381ab2856559c3d4814b057a504407f8086829755840368ab481c715342b9886323fa0e4c1ba822308a20ab407182bd061a06940e981570296051c9ba9587005607fc11985ab12ed074e1ba839304460c3415e8451053641a437c81d303fe4dd4173812f04661362071cf25298e2c6c3d48b1281c327b42a6857310d2222443287d70ad63a2c228886d1cbe198c02682ad03ca18ec50e8b17124e2c6458980c5271e0e2c60e867713e2049409480e301c21d6c3038b1e8c77531c67b8a3a801b05b401b800c8577181c65186770c7618fc33282bb10ad07160e28274927f03140618b289127152c46585750c6e2194449944a86231d24a8a80bb062123666028b350a2a531a43ac9ff1fb51fde90387d706e61d24ab687350176048431b89ac8fdf0c945e5422b845649123f4d4c114651f76a648b1e88330fa420c4773a98633da3aed4c1164115c60d1837b05ca33ec090868d0ae11d361c694388e3f0d6c14b45978abe165a17fc2b703721ea40a182fe81db0e1c72c8803100a47f40bc80ed02ed12ae07a84aa8db303bc03088d08da711cc3f783d911b1004e009800f02a91ae635c81f503ce42f235cd04f03de40220f6c6b903da07bc0fc8dac83db42f40f68dec8d73454c6e281f120f91ac66f08e9d0816375a356c05307c11aae6f491c903e242d2345d2f925c21b4a29ac5f500b5088e29a853b0446179a340c21f27490b0e1a58a0282630b0c098943e8cfb0af4910862125ce17bc4bb449d894221d2183c143060e1ea2136c49d12aa192c32886b1086e021a0ebc563057a075c940826d067626ea0ebc37d07321b140eb449f931a1dcc24f46798a2226d224ecd3f12aa256c361866d010d0aee15d849c891f4be449f42cd8d021f7435c82cd06960d24247864b0b4a016c3a685ed0e3d13a6274864b0ca22ab436886b30d1513a62b192811a7e19e4362866d0eb90036092800c877351d484f41d78d660ee421b8eff1316075c26c43b98ac61ab44c585aa83870e6434083b903860d2c27484371316016a274c6ab091d0ee62cc866d0db10cee32586510b550896328867884471ab43a741bd89d21fdc7ca41bb888252920bdc2bd16ad04462aa83b8807719a422086410aa61cac1c69429282a20e441f833b0446089441792070f261ef43f49467289a4a240bd8275007616ec33e8111037606f44a4449f86d6127a08cc36b26a21a6c08c4bcda6a250ec4c6478da4d60c8c3c64bc58a0228543968742922f03d448b4bb78832017c3ac94f4825f04bc099802a93d342dc37586030e45266e64386bb0c9a266c391494587322514297949d0e9e19ac4cd47eb894227a2162d4770dd642dc29b852f0cda19ac162805b0d6e1fac39e4baf8da21a2a125c32511ed061e24d850b049506160c281870ff112ee24d84ba8fb3126c3ec941c834f069c0154ba986fa0962237c37308dd2e862aa864501962e8467b4b6987c2004400785a693bf373444a89de96731ea41d942ed8b8e0bb2576caed06ae2eda454c10f115127ee34c832b13c1273e37480248b7b0dec4fd42d78b7a0b5a319c6eb26f242dc636863301fd0fae1f583ed1291271652e80c3167121165b294b5151517e685b8799138a273a2c5c58b108903fe07f866f0bf225da5b0c339192d253e3d48b34848f091c07246a586f61aec643894f0c9a1a9217ac5f505e92ae61178ab893f7068c4fd4ad599ee288a3c2d2070f0927a62b094d70ff90d06322834086c70d8c1b08a1e86830d8c5b4834113d12b262538c9c958703a4a144ab9872a3e5a537c8330fcd2946537802a93d333dc065911c938f0dc446e49c58bf24c8a4a3c6410c8a2d0a4a0c0c529ed06362b1818c91ef0e2c4a346ed8dda189a242c42309090c361c788f68403080418646e58e262502124c72f0491149e0268526858b1b9416248c38452230a474c71d11d126ee1ca89e88feb16ec3fa49798b9e25e22b8c5470ae125461c393be928307d456a41cb807a072a3bfc1f50efd175e20885d6870b0e141c18b8e922715341b2891e917f0df426c8740915b2e644e78b888e1f032c511450586f606d2246c60912a112061c183851731119e1b590da88b71054246404d85020ddc73a804c836b481c0da43198be213ea14ec2df239908fe07a8a4281733a2452140898c822a4a026c319050208fc0448377125a15ac1c98baf0ea203f414e8591045a18c4ab383ad08b601340368b77008e093c45f81b30172244a22dc0fd140e286407a847c863308fc5d7831886bb22b486e431985020ddc1c9823f0ad61d4414e8591045a0eb449695670c6203f40448319009a01b41278047159202e40d98ffd0b090c6652886571432286c4f18a1283b73d940f78f2c836b50cc4a0414f8df6053c18c405d8bd20172044c28112f6022204ec55f07b21332044c0fd01120d7414081b503b60ddc050809d02b6) (ReplayFast.packedGroup 6 0x518498246c9a40e1f5c3a492150d92232229dc54d0a76531c2b98865240e1f5cabb9215168e1b2634687f686af531c23f83570a7600241ba95bf06ae15342b9886323fa0af4319d59d168514eea638b5086af15342b98865240e11fc00483570a76179e2a689610ae514ee1ba854d0ae6219490394c70a7615de15e804f292d14ee59d941b16810d5ea638b4928362d3a14cc2bd2b7d09f6287904a83171a34982415592ca2cd2097c12f0a9a15cc43191fd0f522ffc46c8a58825f0e1c48940f98716050c48585251b8502060748c1c80f71a348964075913e21cc0f0404f857a07544bb812e80130e642b692d7001201ec0bf845110ae013c0998157031601d4274948501b2124ca9089dd2726282a03ac1570732088c4cd8f012b6a09fc72f852f129622fc17085fb045e09f4040404f80f615b4004817f07324b5c11184511336057c29d950300ea13a4249804f237e46dc389914680eb0e640098f012b5209fc1ab82bf00ea055203dc0f9026604dc004856d25ae0e6403d829910ae062a03dc9590aee278c03d40f9850200242b692d701f20a6429dc39911c90a66140856d25ae4ad207cc56d12b201ec4f1857701f20c042508299290a19ac40542998d924ec44e08493210503e6287898a80f72864a608aae80eb01d403d40098ada4b5c15e81d512ee04bca2b958700121acc21b817f1cbe266c29d88ce801315b415e81d525ae25dc097958728ae0a0433e80090d6a10dc07c86330532179c4a44299886e0e6469188ed053118ce2a686332641002633e8d05057a07544bb812f26ea3384a2b80091a624a3421c87e912aa15b448f48e590ae540c472499b8722036c3a7866d0cd614bc45f4857850a09ec42b85e71f55247e24a891e931715342b9886310ca47f4903898a923f247c8a3498d94ca278c52f498b8f522b7442f8aa280130af41ba9587072a2fdc5ed8eff18da16845e482850a7600224bbc163157108ce539823314e9256655894c1143525565788a0f298e2a9a170c2e1266d252693488e49273454482681f503ce47441df90ba924f2b54535491f95ea43fa47acaa515462c3c55748dd969214545a7408182ba020409748c9818a2712456ca6729822d0a454cb41298229920ecc6eb137502060ec8080912b227caab88738bfa140213fc399086e09fc7d542258b1e16441124857850a2562419c6071431206632094668fd337344ef889510e620623c9d1b71fbe13748cc47858a6251423add37f0e922db2390cfdb09c6463a0c5c8e52736062a36ac36f0a9a05b2332c56d0806315a31fc6150c36016a31dc7d70a9a17e2319ccc914361f5ca648cc9156117e63a4937f146115de5838337155515c61ba86dc8acb08bc92244d98c8e33dc54f8249152511c622584970fae481c67b9515146110665498515153d0e3e0308176861311bc432429b95162a2446e8a8284e70dcca5b8dc30ae649c40304249a4e251b2119ca23138e29b20ffc1911271066e1b9819a836b28a428a8a2e835722ac45a91fd23ea05dc139956c81db2664076417181c603ce2a6891a81c7021c51980f316fe3344431886523fa1f5c07187ed1711038e043847f16f605c407192a51702141c0628c97271e27c419c812101061b52079c08702e203cc2a6857510ca195c5c4872b03561e4c24c849b1702157c23741ab810e03cc2a6857510ca481c07186571712485434687d70e9202ec465863702e2218c8fe87a916f210fca3b86eb0a5e508c3908477085613d20b8c52701e7021c3f48b10801b0d942a683870a2a51b45fc891f1b86219407980ef064a1f5c006816e81c7021c5c38a3329822c44293850f01c62dec2a693af10c6219443491fd0fae481c41488890f522de41c78171171250f43f687492ada506ca8a868d16fe02ec0908b810c6e56ec68e83c116fa181c20c4171810e4a7455994350c1218dc33b948d0cc614bc72f40e3810e2e1c51994c11622149c28783872979021e140808701c608dc76585270bf206d41b98171119228d40bd84f30716050c283850d14764a9c51e8d6b147105c62fc852703fe06ac5c887ed0aca1b045c783d102e107fe293850701fa56120dac281010e038c293899b125a06d4522838b0f52050c2a687b91b861dbc2869291175604dc64f86c11a3a397c5da86631585038e14080e3010d074e52292a5147906d61ba8b99115a51dc3cc86330a760c22071c393253624b40718249055a06ac0da86eb0f32081c39341b59626346451a41ab8a96065a071c92d01c606ac0da81d30eba29120e9d2a52a6e2e420dac54d032f050c0cb40e38a8e24b40d58507189e038c4328a452b2a2c820d5c3b329822c6a07fd3f723da03fc0bc417b8716152c2b98dc3296e219409f87d711a202a43a440878502021c0bd8375036a2c7c293854b035615d20dad4c1148506ae431886523fa33243d482bd172d05ee043828102f606ac09b85270a964ebc43191fd0f5221a44148865240e1f5c287837506e606d4664816f2a2a485415382bd017618dc3468ab5146a1fb45c78d272b762e341e089d68357149c2a593af10c647f43d4886506ea481ca0d8cc9057a2e420bdc08705020dd42a5817b095a0cdc49383730aea218c43291fd0fae332415e8b130716065c0308178834b15cc3c2886482f70cdc4f18b18829720cc66840ff80c2)) (q (ReplayFast.packedGroup 6 0x12220a5c547002a0cf40a5415586d60b620a5c28106f2002450f87750aea038c43486dd0f164bf455081c3143e2ca406c80c51c2e04340f98e30802b53040048281032e00544698a8302962a4452783790ac621044a5879b076653342e4898f08be063452f8a3d01b64de41428028802b065c00a94c102950056a608281032e15340aa88d3150600540d084c714f106864698a830a1a070c1228a3c832f53040cb80090342069452b89c714a90686a608197050200240d08369125a0c0428382d883430cdc52b4197a982068420c828106f2151c0048a550a2a51b420d886911121e6c31b819704fa1b7407141a18342530414080090832234c5268015098f1844156c6e70e4d06860d08009055a144c28a841917c90ab63328009055a151ca6242ad8a8e292c1b782ac83430a040d085072982055220dc4c7149906860d0836905b3151c156c12b09b10236046860b083506861568b0900120c046278865240e531c0d042ada22a0a045428015055a1b9c16c42ad83860ab226cc76b0ae5131e2a4877289570024595946d1661127e01f8181136e178223fc815189d113e1cc86eb290d027604e9097261110662a6833c86af46e48b7844f1c8104c60a38130857f032c51042bb952627ec54841a5834a2a3214dc2b70642512214cc45f173901ee0b1807a84fb0e342b98a6f095509ce617812b17a9092609c8161098d08ee06c91b71c8a143c1d34233a8964a3a03dc55f0a86111c2cb400b8a961434005807b0add0896287850d14fd07667d090fd09ba43b20dacfdd236a13748cb41a584922e5208cc0cb056e0c8408c41a194ae217c50f419794aa50d4504417b856e0c8424f41718d061d1a07fd5990a5e274c64386bb0e524bec72f4009859200240b840c987162ff2030c8ab116a47f48fa817723fa1cac0bc818500c100366218143180d0026479856d1ce20034004937b03b203fc2b6800d00124dec0cb830110c647f43d4886502f615c40644197826e26e44e1861d01463c540af84f9092610ea0c5c299145d03e628780f882f7481c42f88ac827b152c2a38b6c825f08cc4c482ba801b003407fc0ff0013002414040ff87321aecacc81c3190e14bca9d87508193253c5a5400d825e03242a682c906e600341c381a1127a03fa006c0c9001a04f451481b51446141c0aac92d076504f60978373019200342a6857310ca1f5c903816d0e66048434688c1144605ec4ec8a20825f03240068a3082172ce453340c9825e042c2a6857310de203443191fd001a258c53a8375027a1b74064413d87220dd458483ad0ae20ecc3d488ad057a1e640ea88b9216d04be085854d0349042e006810b02aa0cdc09e85070a2611fc621812f1859055649683b30a0e052e19b8a92821709f4682810a827b11fc61e410b9ada28ac09e80a3071610640d5885e801b1534006857310ca1f5ca5e80e906723d24085816d0276020caaf400d8a9a052c13994c104660a6c1808391001a062a0a5c54d298211fc0a583010a0e2d245b683750aea0204432838b257a2cea0a5c92d1a0a0552097c6af0dd2495c3848436801b073c91740098ae2002409e800d026e570c363902705d5003609e856d032e00340da812f2096234c112412f827a065c00681b50a1e14541d988d309d22a0a006c197001204f41be85770a9a00342b9886310ca47f43eb812f0766052c5178cf7044b13a4544414b8a9a0df42bb857310ce1db411288650fae33dc11d814b09d2284211dc4e914b908965028a21064e182438c86d7133504be3d48a0b144233dc52e822527ea24e2006c1970a9a002409e837d0aee15cc437880d025e135c11d800d12c629ca006c4d70ae621bc40688650fae33dc0068b0f09d229aa006ca5914be2354006423b944628a451788c1001904be2a6857310de203443191fd076604bc3d4896314b1065e11d8196857708cc5b8429b88fe23720cbccbb10d21e2c00480831d69052e1939150825f0d7c0978cbb10c6052c8fe87a91681052e431886f23fa20343d488f5065e366209ec29b0192153415d8137029604f41808197153e146454095b311762a2a0cbc2bb026e4c14346814b0a9a4a2c9c4413d85361534064847f0a1e29cc09e819714c9052e15d8137053615340648a31145e0dcc2878519260a0c04512868d159a1ccc513814b11690aee14d80c9036a0cdc20c427d8ada09f4180429ba98209cc140813d0a9a0a6c4b28b42853702042ba838b0d92219214cc54d12ca2d02139c0c904770a0409e94c10a9a062e4b2818a8467141c2878b6a83172cec28a8b40827b0dd414c800881930d5c23f80090592153411984ad026e15cc43287d704760dd4a4b82bd031624245188a670bf21b541c580bf0192370ca5b813d06861e520c5c2c9026e0dd4a4b82bd0a9a15cc4329207095a062c2a68a2111820e2c139423b8a9a15cc43292070fae29d449394610fed08ce1ab854d08fe002411983750ae62194434886f0fae22242fc80bb04762a7c4848a31152613641b786d5017e0324092829b0242525c15e82bf14ce0e2c6e194b7027e037c3b185650b0a0aec540423b8a9a1f5c2fc92070e560dcc6649515056a0af429d823b0ffe0e2c4c6453b9452506c517435786ae04dc23f80090a760dd4a4b82bd1016531c2f38b428317062c9c4480b8a9615cc4329207026e) (q (ReplayFast.packedGroup 6 0x2160748a5e8103054427f404d86f625dc02782bd26ea07540d3400980120a02005cd57039e00a2004c00912f6002c071856d009a03f424980f51de5002e042804d00160204952892d0a9a1cbc0048ecb032e06940cd4081810202162938008810301342a6856d0926246c07e8ef3128603a4521404d8016195c040400b8012035c079804d0602002c071847f010e152c4d58ecb0aea232c43288690c7218f43eb920702b225ac3ea87492ada48544b4811d018202f409081230d1a1a5489984d1079e2af44ae881110e21d54302808503f9002e071847f10c20db42a58377148628f44be95531476157c2ba81c70016219431b8a3912d611bc1e8824f289503ce1da80d78012013418080f301c6021c2a688fb0aea2eec431886523fa1f5c3d487b3173202ec02880e3148a153447d8bbb01fa03a406b405186ee3b2c02840d78a9a038c522857510ca1f5c4998bb5010e15b45e380d70a1e125477540ff87261a9407f427d82860d12122c0c5168d08ee5118ba114d50426074810927f205d20d2c8fb034a2eb44438b90834b1bbc60881a515ed065e76590b728ee1bac2978197291a260c39340518dd651dc85b895f0e464aac2f68051058e18b2028c52f0a6e047402884cc83a719ac30188d70e45066e1d9819b03a62e1451a419b833606945c28a12846726c45c7422b856e0e2c183419b94be066c52e422586c246f2111c6510c961b4206ed4a706a203741a486e90b462f1450a86b70e8106b648b92af0e99069618f838d05fd0686007929e8337141c2a48244828f051c9a441978dd6257c86b86110d5106364c08c2683171ba454b85a280f701ec2cb415586ea19f209ec54f097504be2c98bae81f30d3c11140dd8dc62b2205fc0cf0455021e1648086804305840104015807a0b5a004c0bf01f2002400a8cd110ca1f5c2389577025d005605f801501ba03e42a6800916ca2ca42ba88650fae481c9ce921502421a342688cd712d504be4998b3281f300542b080dd050202fc004884101f22d7c59683b311b6334207cc281002a4a9406e856d092608ea06ec081025e0c0406e80f90a9a0a0400a80bf001224b44c0818b027a2a64ad295b316662d0c346812106d6063209ec965166d04be040854d002a157c05f8009025e0f4447988650fae481c09e80d702aa2cca06bc3d1273a1ecc09080bb01ae34742e48232827b02fc00a808101ba04bc47983d10a9a157c431886523fa1f5c90387a9270a05543ae89e9168504be04080f90a9a02fc004856d164e2d6c2ba886502b22c0206ec08101f2153400a855f017e28c451283d10aea224c18440818502153400a855f017e037442083b31236020458d838b04da2cf206ec28106f2005495280f90a9a157c22580bf0ada15d4431886523fa1f5c3d4894b0b0214dc3a1812f0a1e03749c2813d07a256c4a558196827b2cdc1368b1481bb03e41408015017e002450f8a2506d60372097c7a9145e2d049c2826d0fb903e62a680150abe02fc09e812f01f20c042508981031614642b9886310ca47f42378633146103e6097813d002a157c14080bf1082199428c8b70817f02fc07c836f0a9a53042ba849710ca1f5c90384710e6a211207cc0150ac202fc07c82810ada124ca60884104760eca06bcd1d2b62128c36640bf81ae02fc00a83d10a9a03e400494c10aea21943eb863b0daa02ec09082330552347206bc36f002a02fc14094c101ae03762af854d0b02210429b83b32b62143c06e40d7a98200542af854d01f20a0422f85751486218c420826d23fa035c1d94197880646dc826917f08d233d40ae8e4b10362c2ca798dea831b0c8415b82db2b3903e619b80f882ab0c4423740f9a982005414092a5125a0c0405f854d11a615d4545886310ca0f448fe87d70c761ea436a80bb115a04844af90b70fc208ca05fc015050202fc0c694c114fe15344698a7702aa157c42083b3123603e451c826d14b5063600a8281017e4a940aac33729822a0206bc7a9115102fe19b94c106de1534004856d027a035c4848a57153e234c3038519151615d426c886510d2049c091863b1052222405d80bf02aa07940cb4155a98204f406b8a9f0012295c00a8627143606b4a4840d7a9820dbc2a68015050200242b08155031a16044a5884108a213d436183b301ae41148a3822505a213620cbc19707824984a594197976e10720c6d4c114aa14643324155802a1584140837929820024313946b02aa160427a9045237e064c41941558c4e282452a860d0b0213d48df413d802a0a04952813c829724ec82240d799ae082c06b413d925a0c04097c50d0cc9037609084d8802b005406e8009165615b4097813d16da15d41b684f3038e21945ae863716562db4903885d16d60db4399868d0fae05643ad8969017625d4816849525424ff4394412f85020de406e801514520024595854d06d61dd42ba8b1910ca219c3eb876d192e2d742b181c316d621044a586dd025e1a3449a8aaa81bb106400a814b0a8e00245988a1f09561dd4431886510d2278c07187d7105e2224599828106f2002436e8aa101ba50d4ac68b2882970054140814b031a24b4180850702a906362a38281001224ac59983730336287c2ba81c710c6219431e8639106e1f5c903874902da485406080bd024a1a4c49683010f520fac0748b231786) (ReplayFast.packedGroup 6 0x8cca9f82a901ae153c090824105d61ed4346914c8053064c196831f04660c1c4f490b705520a1434f86b90052170c82b41d7843e075c14d421f82ce0dd410f955b27aa08c415e88cf0b920b9a118c6d707660a8c1ce87250502086c1b883070dfa050c1c587a90f6a54fc90382a901ae155c7fd84b50e6d087e1ba82a3050a09fc3f08d950b924faa0ebc2a3065a0c7c1198307216e1c9421b87e126dd04ce11d813305360a8c14080090f5d04ce11d81e102ce00241ba813326ea0bac0eb86bb0d8a1b1c1548375012a09fcaad83b283af00241ba813305ca0ad4175868d26ea0c1c0f082a30502086c39583710716155c4ca8737115608e43fc413383c2048406b81d7026e04cc1ba82a30e7e0aa41408741108611ac16d80d9019638bc71584b11c51075e09b82a90aa20a8c00481e1024208ec0b3828107220b8410f827b0462075c06582db048656bc4e9815d0a8a3652121c15d06610906a53958307661ea418341e185460a0431b83630c86086c1bc879a809f013c9ba41d786de51c412140778c6e075a004c00705460024a06947900ee075e14083630c86086c1bc874480ef002414d82a3281a500ca3c915d1ee20b548f2400980ee030410d82a30502002467081910c86545445987df0482275405d82db15f6222c331949c80ef03040c8837500120a8c140879b167e0b6a004c6370012059c15180c10502520c00785cd06ea064413f955b076601dc59f82db03c2075c07f8851012a0aa20f0c3910e4a0e741ad829f061a0782152c2a502fa0e7e00382fe873b163cad14385871a039c1dc938486db1c4c1634369a1463e6427190c886c7125c66f82db0c8a0a021b0d50f18f1035e26980d684b70dec12d435daada1ec445b884a868b10bc02483e284cf17fc133433d8e260c2207bc4b501ee4b7416b41cb896a072a19bc411101e496c16c4333872e10dca394329894215742b389210ffa1fac2a1862f076e1b4432d80250bee4ce2004c0090d4d0c4600483bc8613002468343078012298a17fc00914810b7e0048a7085b7002454342d98012146a16bc0090a390b3e0048520858f002429142ab80123032154c009151d0a760048c28853700245294281801228b211dc009142d08ce0048a9a8437002454e41d5801231520e3c00914f905d60ba81c703aa07ac7dc84dd2271080e0fa81ef201907f685f905103ce455a0ead07509ba3e220e3d14903d641e20bad0251ef2408a0b6c1cf02ea355c150816d1ac22e7c014416d854205d46ab81c7173e05b41a585ed089e187a0e3c1751aae0a840b6834b114505d619988c282db08a4856923c811b07f461681d5188629d4074808d137a19a40e38ba4811b002453a8c4503aa310c0fe8c2d01d20fa441c883b107e1f5c41388490eda1ef49c28d6f02ea3c5c5d283390276264462385110c0e023457581cf294641a436b8bdf0cf2139438a852505aa05b20fec00914ea31142458c37120a03a45d281fd038e50a20feca75107220fc3eb87bd03bb2d846b741d5801229d462281d5185a122c61b890501d22e940e38e8b2852301c41f87bd2b3907560ea94a9188e071c53a80e92aca22148fe88372b3a122460383e71229075653a8ba501ce03f474486690f721dbc44484890cee102c77d40818df602020e3c009188a198ca4f41c58dee54e20d7c5c1265503ae2ae857c807703ac01d89910c22187430b812703ba268c0938991038a24140d741c5824e26445038a3b148a28d42a983730c820e2c0be878d146d06be07e8a1114ba06e433480f51d2a09d415887e7125a1eec7ca830081d700ec4c886110c3a185c09381dd13460bcc0e28219113a0aac06c81af086208ec1b1832915960e7440191fd01d62b047448941147503ae5088a0504f2281a01dc9910c22187430b812703ba268c01d82f3038a086444e82b301b206bc21880e901fa37fc62681d4807700ec0e389910c22187430b812703ba05f407e861d05622adc0748e951d6210c4604403b8076071c4c886110c3a185c09381dd134603f40be80e705623a540dc8ae115d60dcc33489b08077185c4d181c7024e264401d8b8b173239ac1b98663046500ee0e389a30c2e187409380fd132203ac0fe8393180e2614569803b17f907f60758127132215a43a8932b02fa0ac46038bfd0c823ada0eac0c3018a2aa20e3c9910c22187430b812703ba0e6c15881c7221210c41ae41c78c2e049c30e839b056226444d18611038e389c06c81c503aa2dd43f6848083ab0d9457f8385262a1d220e3c617024e26444d186110c3a07540628385038d075630b81271322268c1b2861d0c020754062838515760e8c404888923d507564d1861d1422185c093861d109622dc4068e59140d049e09381a6838f2dd40618aff155207162ae86a8834f0e649f641278d12527a091c5c7040503c610d8626819b171c10786228157155c1b3872b074a4c744f0839f1006201434a869d0c7219043f181850fae55b40918127059e1fe405580cd0f021d543ab887101e2199c0e241a58db205da0cdc3f9284a17c43934197a1b21c2c890415182a20a7416f91570e16477a0a8c68d0e0a0b7c8e7871122b104f623193d8800f0024003410181d20a6a079c72b0a9e1f62071c50b1e7604f206bc00911dd03060048100812b00240808a9b132e298a043c4030129))))) (q (q (q (ReplayFast.packedGroup 6 0x20c440c404d8326001c0608c2d009a1d243d387b123fa22dc07087a9012903860c98007018230b414e83971322036c7448b9b2466217c0a0404d800e064c0608c2d053a06444c880db01f2030c0748b4501c204c4026844317a501360c98007018230b415e837b009a33245818b9a81c3064c00380c1185a0a744c880db09ae30940f0850b11f22b7c31380e08323025400381930322263c36d8c23053a156c0608c2d0aae0dcc39587a9132e0e2c0a187b50f721edc3de8c2500c211bc4448849242a1264296890b09d61c3423d8676832302ec003819318460a742ad80c1185a15a44ce80db103a03e405680bd01861ea41c5814301d21d3c3a88b450f6a1ee495386d70dce1b8433181530fae1dbc0908655090e122421f852b07da11dc65c819117a62e543988855058d06461bd8d1704c6068c14985408183001c0c9829d11fa001c0c9829d0182036c0e38bd3032230944988187012a3a2c6134191800e064c14e8569015a1d443318657168a29a40618221246206445cd41c7800e064c14e8657168a2ea41cc845f1735070e0038193037303e414e41a5818a1e420c9c17d005105fe250930e800f20f40039219147103761d188030e5606142ab88c7100a1f5c8fe838f2405001e0bf868703260e640038569070e05fc06e8a811752070c3a8874f1496036c33185f50cd6268440288090fae22245ca867511e229e20c9c99902fd03760bf8ba102fe08dc1c38a7701ba54b20c8c26d012905fe90c8399000e05fc4868a2482ff0d940bf88051e7905fe540836511be0e1c9888387034a3502003c007038d05ce3918ae70e4d05065e981151689036e0a08c4b03aa29fc06d8c2b1cd608643318c5906e626c20a0ca7f028230ac1c3817318b2195c2948b5882e7050453f945b185505060be81d4822b4ee402640db81b629fa07cc17d14d103c649f94fe81cf29b44e58a4881bb0c7c5a940db870e2dd462540c185e622744c8809501b603045be821917362c342c4880506be1f5c1948b95174d036e10c856901b602b45348751121a198c1c28b4481b70bcc06d8a4b01ce24a45f0865708be2c9a06dc2191322025418e8225100a1f5c5ca80db14f216240c9835e81b7264404a831d044a200c8fe838904321624073835f02e60372060c1c3092102761c383670e56480c1d18803100a47f40c287d702ee1d240a080a901d2234204ac09517f605f41554095a432296a03bc3e109ee0f7a028c0c1001100a6003800982fe0e4c01482ff00125214331856b00ee01441198095253a0884140409585fe0e4c183823b022a0c9c5794029813a1cbc0bf809506ea15c401483ac813b00240bf821b0ad621b416d81d300a205fc0048077012a0e4c2b5874f0de65214331821b060e08cca15929d2ace10dc11d848d05fd025603b8307001205fc0288233053624c4154809d012a086a04ec05102fe002403b82330536027434c83930ad64a743a7823b0dae48cca0981ce813b0a041198307053624c415484a1012a0e4c2b5874f053608cc10d86990aae24c41548321249a191c090809d05b502562b0884080ef3a2c004c3b302fe014406d829b00120c1c04a87a905521ed442887d7240e086c90a868d2a2a18dc3a480bb00ee064418282fe801305fc028896f001203e40dc40db876605fc02882330592263c18381fb04361a6491988ab23fa0e4c1198e8905fe00244bd937905020d3406d94730cda03c207cc39310a203e415480950d020c320fdc0510466263c183817f06f24de4004845f120a0a0432b82da83730af41ba821b19922c0a0c8d56d02421d2405d837506e6155c119885f0e665454140868d0c6e511c11d83270c1206e474487b90faa07ec0c88ea681b708dc14d823b065a27e41d8405180a20b6c482805105b60bfc06d897b03a72e8414040db85be036c18382c5043e086a06dc2df01b61ed43d494a906bd036e3eb920719ee19cc1408945043501460bf892d07660e4c0288269038625ec004821b0502554c94d8643069a0a6c13a82a913d2074c18380db052e1b5c0db822a84eb2e5492489a680a324b41d982ff0cd23a2407a845f0f6a1ee43db82810fae1f943f886571d96086c11d8749017609d413e81b7060e1bac3cc90b70e4601443454333873210dc38f4331a19a13747cd41cf8c120cb438b40f1839e36ac1a5834d19860ccc451815b0c3603c218fc237018632a2170c2e1120d0b9e2f2931a848b030c12242e192e6014ca2942b99bea19c46fb42a597da0c7460a42a389660cda14fc049228909761bd826115da0972144c5530ce622cc4188641289a110445a91f50cb212bc9c5427fa08a379c6d28da6843f0d9c10f427b8d623a7420b840d2321090ea6a82b88483228489e423989b613747f74231a10207ac0fe422d869253a210fc4b712ad07866158c25184e061c5e9418b8316075e298881c832717640ab897e82a715a41a98229045a054c9f6415587f250942fb80248267157414440ff8d82514a06bc0d718a636e206bc5870826103486f404f891603aa004c007054a0e7c06b8133001208ec0278307063e0c9c14d80ff0465013e1bc804f05360cb4162823281af0a941cf8029843604cc11d81e102ce0a8c140800903ae00a414d837501ae0c1c15e958324d2055435c40d787220a8c140821b03ae00a414d8371064e) (ReplayFast.packedGroup 6 0x186c04285c50b1e082499990bb212a08848514085810a186c10e85c52266371c0039150810b0874109861b092a05f42e085c326ba171430c828f27a64f14745808507260e7617b8fe887270e440748738810b12544b9831f05ee0e4439c826d01090e46610945b18090c7e7e480071b250a3e30d821d05171714115c22b063e08e4003916a845737ac8bf822b233d0876109861b0b8a18642c787c9266603a47598ead04423aba109c61b092a06dc27a85c10922156c2e385c518f61d44970828b051e084c10e8335259211da0e8c5e903a10d4e1a9916d1b9608e48b24337866e43ba1c7c4ed2849024e01281a725c1016602c809287131ab4260836d8b1e0db400c8458870b1544617431588024c3418a42e38ca20f6417186c3134a17521bccf811b1e07a47c94375a68650943a943719f0e023a1b7c36f22f6087c8c0436f84fa001c8e4436d8b220f6422442df85be1d3a1b3d1b722ee001c6f243638386090c38c433b860e0cec11c823b23a10d4e6f2822b23310d3666186d728c90d263419102868b115c260433b9bba469410f919e866f36e411590e2865b08e41108db286433ebc26e90fa836b06d439084df09b63f2a18fcdd504423772186cdf104f63752183cdeb1be208cc6ee43059c66390413d8e3e83434f4490081a1042505c60d38171293d0c0624d84e685ff1f4c42a42f59b6e08e487642f3902e4b2c16242ed8f4a0aaa172c56720250a6e02483e10b1e4cca13cc1d70d1d090638985dd05564d7c14942238962339c92d829a83a3007417e84d4830b30d40e98bd482f722340bd913709c6453a0bdc4dd048104a60be8008815f155c1c383670e56506c07180f30936142c45588b502520b948fe818523ea05dc0bc8749015e0d0c22693aa822b0e5408a40e381c650720b5c1c323590466341853481cf002408c816b02f6002408c816b0a160b9c256837d01cd05ee24d850b1206242c52c411980123a2c52c817b0aba12b437f811904f21a0c11181d10d8a2b9213cc0090232195c51181a708be28da08cc00914d604640d38905146d04660048e8b14b205ec2ae84ad0dfe1a0c13c81d10e861b141bf8a490232288a13cc6830dee002439d865311d6288c13c8a3682f700242ae85690e7a01443a08a4906920dfc3a78a2302f60d7c745822314b20464535417b801215743a0837f144615a41a4874f00a2292439e8bcd02f6032c52c833b14d50b9e346869b0d2e29240288a7485cb12e43af42e38ca2174439e416182c605842c242df85ea1d42083c0c501d2041c3c3878923fa1f5c0ee42db80920f7c16cc5590f050b3e823903d044240c2163d1ab23b608848c640938806024a162c40305b10aae20182ce8553100c1e6429d88060f2a14dc403058d0a4e20183f0800f104c00342818c16001a13ec415000d09ee208800684db145c003425b878a001a121c511000d08fe28480068477103c0034239881a001a119c40b000d08ae2048006844b101c0034221880a001a10fc417000d070e3038006831b070c0c640818ad6020210dc387254d055606b81548433105c1b641fb8b8e096a0f0c06305cd048e2f98122825f1684097411b89e2046a099c5c5068901460998050838b15ac0e241d5975201420e9c2f300a101862ab80608317155c23741738b8a1ab20b5c35f04320c0206bc029294e0d541a494a9139e035c2b586e902d6062c0e985ed255619bc3a1863102e5074e3748726831700a44e7856b0dd214c450a84fb00fa4cb401d872682d700a4a5383552952273c2b586e90ab2253425092e10485035e06b805081ff482c2508b2e81af15ac37487270076062c37480d70e4e00ec4e785ed294e0d241a892210c460e04a54892d05e612442ad800725c2112c09086630d5e0b2437f81e50e4e184c39186012556016c34686c105c64cc4315863108ee02ec0ab850102ba484c9678057262e08dc07e80ff03a61d240b585511879074e3d387ad23fa1e2caa28a6081ff03fc9d4952d148903fe07f80f503a63a7c6be84131d31074e0ea81d31d0a4c0c74841d390ee074c3df8e6d1cfe483c7eb41d59d7e4c0c76c41d38b7e21dc3df87c3241e220400e864923cd03fe9048e5881af529c1aa834906a252a44e786af0ad624b437481d301fe156c4d1857d25c2001c0ea87270c260b9402d820f01b6535406b84ef02bd075637494a706a20d244e78727007617b431186bf05d903fe374892d2952529c1a8834901fe074e1588727041a0b9207fd4a706920d4417280ff294e0d241a889cf0dd24f5cac38727007617b4311820f000e035c9e2815e83a31d0c0e8873c82930d7ca46830080f71284563920b029201ea0e7c6e313e9071e3f984dd09b63eb20e1c2391fc2138c8e741b9891600220c8cf9f0fe6137c87c418f8ab609842c18474831b3f3c8cd84df234505062ac8028826301546729213083e167488440f981d208fa070c18f087a001a06dd2d927a2115c80940c187d2001a056c43b04f6001a04ac7e9000d01361e180078326001c0dc8193000e013461380c1185a02b404a80db184a2dbc6828bd281b7001c0c980ad012a01340c640ad8326001c0608c2d009a309c05694a701b60dccace87b5240e0384a0e8c2481c3064c003804d184e03046168215053901360c98007018230b42ab8373009a070c64b80c50f5a)) (q (ReplayFast.packedGroup 6 0xbac07c862727a2069207cc12308160fac27d84a70d9610d49eb8ed30f0a0cd4067830b19c2185419990cf21fa03e4388819681f303e47578ebb062235fa0bfc40b1ffa17bc07a862113fa028c0a6817f08690696106832c82ff0fac27888e905d64f5c0648ed282af055c13c41678aa2162c25e416382820b64076801113d5041e51f921d140102761f5809c81930ef40b1923880170fac005809d877a0f32005c0d707d6002c20882ba8017002c06b8193013a041c205863715f206bc61b9367010a545405181ab044e0322083c19301ae002c04e8107120a2e8451b80af0452102c0e28399035e29d49b3828b044e212c52c838b0355041e31b80df834a20b441a91fd0f62077204ec1930016035c04e9083010630d40838a72813b0fac06b84110576002c0c980e1015a172c1f283e7053e04ec27c8151186a254c539400ba4320024482840b15f2197c06b863707d6027454f8a450732059c0bf82bb210617040d7936700164a5c53380df0ecd05fe1f5817e82cf348c0b382a114350276220855506ca0e1c1f584d32a2a4e2c14483af024206ac24c8061078221e4164846f0df602721c1c3eb281e21e218cc3eb010a03d418c42bb81d629ea04eca01013a27cc1c182ba88df1284224446b810a03d455f417f828205fa234c0d9016647da22fc3eb097d11468b6918f044a46b2058cc3b15c630e4193814f17fd00a605880288227044c014421d843a00a2049c0930051113e93c8028889b4d74014417182e200a213cc27900510b6616c802885b70b6c0144449a6ae00a2172c2e50051063e0c7802888874964014443fa6a600a221ec801005110ee267802883af075c014407780ee00a2170c2e1005105560aa8028809f013c014415382a600a201dc03b005103ae0758028824f049c01441a7834e00a221cc90d005110be4d18028883b24840144025804a00a220dc903005110664758028842b08540144417903a00a220ac9190051104ea4f80288823248c014440f937e00a2206c9910051096612c8028881722740144409a8a600a2203d47d005110162c180288807330401443fb87f600a21fcd06300510fc6857802887db4a0c01443eb8ace00a21f4c56900510f462458028879b15f401443cb8af600a21e2c57900510f0e2ae8028877b156c01443b9986a09b4617427d8772438c13e8db88773087c13d8db2876f0e6406e43b58b1e0f8a1d8d2cd2a9d0eb60399358812b10e404a43a582ea07d40f38f92873f3ef426e913e810b189c042861e866f01142e18722865b0cdc1cf832d21bd0e7e19b832d000e36d217acdb721fa087c17a93d321fd0dae007934c846341840f48db28407087c87840b1816e02c494141fd8462080c0fe4363843e36da194d1d9235208cc8f0430da3b246a4110918a84eb0a7c900421b843609d48bf827d23a109d610f80072305086e1868dea829f053c48a4187896a49b20bcd1390266449a0a7d213029d02ae1c38a1b0156282207ac627010a18a2076cd531aaa087c640409d94be291c13a8a66801300240948a6a801300240768991151203d4526839703aa2a2c4cc8a2711f228441978179013a0eca076c0f5149a29740768a89064a23dc1d98179151607541cc883d147505e61b294e1100a0e1c0048ca7042a2a0a076c0f5149a239c00481d301ae2a2c1d989990286289c076821b147604849ed812681eb0d8c07a8a83030e24c41d98e8b14b903d60048363025229ac1c389fb15162404401880923fa22242b483290766263c0bc8a5d1982007c37c86630cea18dc07a866b12b50d8e0948a6b151200244c880d714ba16241d942b79fb2137c8d541c7a2d6467c13d91a50c4e021489f86290e160b1a0dcc0dd0c4e02141cc8629038e1d2a089c4750f0a11cca5c84450cfe1a3a057c009015e0ecc15b8a29145e04a451181b914622f3c10a88051d16044c51042b7945e04a451181b9146202bc1d98e8b14420e0c46241b9825202bc1d98a2f037228a40048a231d1628841928931143e0df447582af21b906e6194800881bb20ac0428626815f02bc0948a22815f28bc0dc8a31179e0e1c05780dc837306e450f800906fa0adc4818a20856f092c51741b9945e0cac0dc8a210db60adc3d541b9945e0cac1b58009070e27ec518855d0ad2330400f857d0dae198c48089511006201c40688370eda0d8c0dc8a270aaa110424184e109ba359429640f581ea28ea1c9d0e104f643fa198c0c1233508c6118902a863f189c0428edc838f17b4970861e822f130c08b4191838e064214bc33121a10a3e22b805309824802145c21104120a5a10ec55b264d024e2f686270c460114049417da08608848264085810a171430d802902fa0824909835282fb021430d81e50b8e41142e285c30b1e16b48bb90b126e601040cf87bf241e05f4970826919e64664999836682fb527c8e180fd03c23bca042c0850c36163c99986190f92171487590fb04424452042c61b010a484c14540858c36171411580850c32186c24a85c10b864d742e385c527a64f144b9817d063e084c50092752a2e087400384b11b8e1c44548421da12a44cc38882f714c9084e6fc8007231505f62e1861b0b8a4f1404285c703ca45fc6f5915123b241347f4803527821f04a7340858b8a186c042817d0426484c11542139b5e425400390ba82fb) (q (ReplayFast.packedGroup 6 0x135c03380a91ed2043c04481450f461f44058923501de3b149748ef48163189c376833715dd02a6033818300ca0014000815b02ba135c21384311762161405380891e8e3d4c7b285eb0526208c9744089807e1a4203ad07f05ee0be47f34065800246da020c01702b63a2c44a4005800245fa001c1ef2a09000600b815b02ba135c0028001029e227c00180411e823ec4839806505fa503c898406580ce38b48108181021e01cc05280431c5200b496f879f0f461d643e880a91d7e54a4989826900ea44ba020c003000a01cc00b8001014a010c016814f113e38b40ae846f02b6135c02080651ffe3dec709818300ce043c17b81450f3e1e8c3ac87d101523a1ca94931304d240d403ac5e5039901960c9815d02b6005c2378001029e0014716889f00e602940218003008200b426b82d101ae019413684b500ea2b4450c8adb024a0bac072808905ee0be47058fc7018603142fd8683155e2b6457e408983023e2c70d813f017a030c3aa87bf033101d60fa81e7211a424c2f8862480833c2478c8f2703ce0bdc56b826d01ae2b6a001c00102ba09ec0208f6f000200140ae8017029e000c020846f0326135c2598065281e1c9a032c0b100ca0cbc1918c1880cb2b5c1928b0480830ff40024003800a0ff40944001800a005c0ad815d09ae10a405084270016000400180651e89000e0008005084e44a2000c005084e002c0b08429002e056c0ae80031e9a460c1f9807309ae1c4c155884f109a1e5c96d920f0f3a3b5402090331f86043c974908f00ea0804178918525be0b5425a80010259010626b8713055621343ce920f084e19c40208fc125d24222020c07309ae01d41788041042e3f1445c8f9c8083010475688af21d10106133933f1dad000e002842700160584050842907e601cc0ae801702b6135c03280890e2616cc155884f10a649dc96d887d1a02010400182a9139241141008f2a8007135c38982ab10a621f4680800100063c3479582ed05e201d2020c5b303ea319c0208edf0c8a3d7a044c4d702b6005c21480a1084e002c032815d1eb9019625982a3007e0b1442792770f2e0aa42d685bf0b6e3fac0ab904e800b005c0ad815d0326135c04480a1020e052c0a6806509660a8c01f82c5109e49dc3cb82a90b5a16fc0028fcf207a055e0ab9300800b00fc25982c5109e49dc15485bf0b5a15fc4268ee50f2e0a8c149800500d24bfc7c08157859206ca032cf6f09ae1c4c155884d10a63b9443e8d011eb21774149806500d23c1c72a8f0505060ac20a6c1072306052c04484d70e260aac4268ee522d6056c26b85dd052601a47e4414b820e04a60ae84d722b63d2c1519132820f0224218815b04f102260ad8501002e1bb404440cb829a065c8b74089811202cc04fc27b2349027600880190149005e0ad815d0146005c225809d013e14040f280cb0dfe041c10782090e3a00c418681050b7605f43788041033e1f1c7e983cf0fea12c47b44107811202cc7ac91a50612467a065c46b011202cc7ac91a5233e071c184409f81460274094896d281e009204ec0a30136027c0ad809d281e116420a83b4813b026c04f80a3013a032c00b846307d6167c06d94df08ae0ef40ad815d03262dcc09991950e7a041c3b2818f078e03f2083c72905d6119c0838328813b027400b41298016005c051815b07d62b3c1c184fc821b03a452740cb82b6032a082c6ff00623d3c7e4917f212a12d407dc2d5039103e629e8382819712a41c18bb08167089411091d0811345ac026d17f0466460a00bc0170146124200bc15d0146027c03b846f029e026c0f2815b0326002c06b804d002e02247fe80f90056029c05983b9019609b4608832501f644a2065c3b9010631742a880cb04160e4a065c0cb021a2d8c8bc40cb8176345c1d340b3a2da45047ad8fdb021e05ac60a8875027e140c24f9044811311bc05991411eb6022413940b388de0ee4044912908d603ea044c2a506561fba026c0d702ba028c04f80770012057423780a3029e056c0c9804d22523d347e0916d01122a44532812b05ee295484480f9040a0e4a044c26d14be0c94536404d802e028c2258595029e079400583eb09ae013452f80b30422082c07d9045019608dc153887714da1f1419292cb05ae03ac04491ae8197112c06c8a2901960c12059c017014601342258595001602cc06c8a290296032c66e83048167028c0a78a5f0016041413080b30381041610781a3149e03ec18e812914d903ee8a1827b228102ce059800b08d2097c527837706fe29b43b88a92802f028c2258595013e079400580170422083c822818121c2096c02680fb046e098443b8c1f0382041405984690f7e1f14053825f02724b2c1bf81571d863d140ad83431f69055e87e84d705ae1bfc3888661238903ee22580170422036407d40178146026c00b844b0b2a055c996814c82af028c2258595002e026c8d6916f04424cb48c840178146112c2ca800b002e04140628304802f028c225859503ca055c822817f002e484c228814d032f08848c840178896005c13d83572376429c0cb8eec802f112c8d88017214a3bac0cbc0d903c208dc28f417fa2e645c4338916e82af082c836414d88a208cc13d916481f303e4091c5f1010903e60ab93b102ae3ff4208800b07d6102c0bf850109f6056c0a684a70d96) (ReplayFast.packedGroup 6 0x346c36f8f6b26624772094d18700ee022c2f893d3259e4f14007920105ca4adc092c3eb039e1114a5c804500b501de0458077092245c203bc93707d6049403b8011001e11642d3858f07ba12fc170410d802a37446f685c50be2043447083e0821b171404593d3259e003c1f182e508ae378a00ac08b0c0204346e88de91bc600546f993311b0e04fc1de8457025a484c8f38dad0252135c1f580db0a860a3427788e31b2104fe2e7845307c2004400789370b4e117a00acde3011600548f38039807204b409f4145879613b209fc5fb284a049422c800f00ed04b61de8457071d00566f48de30c02022c33d8015077a115c9098dad0252135c1f580db0a860a3427781131b2104a60a493fb09be364200acde90e1a180404592d91b3e24bc2569213051a00546c3893707d60492089c70101c90436089810c824b0e243b04113843e18048d78113114e1aac45390b527f6509449b80791fc6479c2318ef7003a0dc47244113843e46bc04583eb01b641240fb8113028212842a1845706da2da2089c92f242642d409e8e4907d6135c04583bd08ae150c27684ef23ce3f8c17e801d0f9e1f443d0877d1a36023c7b38ef700a60ed4177410d8c020dba083c5ed0b82018c95640f9a36e379411c919881df0b9403c40e58cf60742054c0e5015103b62c78045010903960728239040503966da82331b75032e2d28024819312fc39e40bd804a069c97c40a9a21636e411d90ee814f09f4872910b000e36ea044c00324f901d603a836b259d01d603a893709420fac0a080ed0a860db41f086ad001e058a03ac1e307ba16541ef858f11c202b2037c0cb08a1004e0378013014901ae2f685ef004901a60c9835e80cf056c0bd406387d2049c1db404187d626a427880c8802f42cc8e582711de900160319302800705740ad8017000200fc5b98501152a2ec429f84a7000600140208069085a1614005806b00ce40ec84c84851ea62254aac830f007a0bc4979822f0efe3be48ce4067802e00040ad803f16e601a42168bb10b0a002c0358041000a000c54a84a70a7e04cc280815d09ae01d444a9559061e0bc4979822f1df20bac033903d1e3640fc389818680cf02247aa91a105a2019a044c7130dca07d47ab82d315a101d684d8f2920021c4c76a92dd055501ae67093d7019e0872034c041000a000c000815b002e00fc5b98133009205740a793d1232a225480090a11f1a426484d8f2903ea0622020c005000600040ad8017007e2dcc099804902ba135c020806b00d24fc49e8919505d601d41198ea1200e42fc16884b5021901d67c890b31d3e40140878181007a0b4476a81f50f8e2ef4504406989ae056c0008017007e2dcc0998003000a010421690a5214e1c4c2ee82ab109a3b9414980691f1d01ae7968f051e5e01a4120823280cf1c4425a8bee800b056c00b8001007e00142168278800b000c000815b002e00fc5b98133029e225483c9075046641ea001c15b002e000401f8b730266000c002806700d608cc8ad406b80ce0014001815b002e000401f8b731762064c21685850016135c2f5806b0526208496582ab085a04cc03a8169210501d610e80cf0566433a033c0050bd601ac001815b002e000401f8a950a622dcc0998bb102ba064c26b8067085a1614149800b104220943d092cb0fa60aac388871300ea0bdc43592df03ce3ce47b68f1d02d20f240894075885a00fc54a853116e604cc7f681690226033c1598fa480cf0014001800102b6005c01f8b73026601240ae84d7029e08cc9f893d1232a0bac0338f111f023fb416881e70d41019e17581b705ee019c0f381fd07523c72033c2f72a0a282c0748e62800b000c000815b002e00fc5b981330092057426b800500ce053c9f893d1232a0bac03a80891eaa40f48d081e70311022617b81ef220e282c0748e5c80eb3c2c7e78f7d1faa07bc3514067800a000c000815b002e00fc5b981331762057426b842d0b0a002c0338fcf1fa21c4c2ef81ef0b5e0ec41554067814e10b40c18a950a622dcc09984d700ce0bdc03a8f55021e4b7c176879f0e221d648d0803d02d2044c81e80cf19c101d638992e905fe0aaa002c00302b6005c000803f16e601241e0815d1e863ecc0bc8005085a44d2002d3d1232a408c89d81eb0311000e00b8001007e056c0ae8003000a44da01fc04900e6108c052400580920fac26b8005014a2ddc0398133232a3f347a9919b04a64672002c423090a3f3416e8f5280070004024801702b605741f38b730266000c7db8fe103de00142168fda800b3edc1f38b730326053c9e89195130e0bac39483ba800700040ad83e716e604cc2f5806b036e012400b815d09ae454417b80050526053c9f893d1007e541400181e7208d00fe0ed85e31cc1001617b81b7104220943d087d3028a4c6408781da8003056c00080050082019404480bd00ea00fc05482251fd20bdc8a4870321a102a601f815b0002010404480bd00ea019407282f719c602a47e640e5807e056c0008041011202f403a80651a5602a489b403f817a022403280050002056c0ae84d7084e2ec42c280a7007e3f3417b9136807f060c03585eb0526207c1ce8f471f6e00fc0878758817b010400090ba81530f2c05440898082000485d800102b602247f440a981f213b2044c183000a00040ae801702b6)))) (q (q (ReplayFast.packedGroup 6 0x6c00983bf03ca01c49be85f302ba064c1e880a1005200fc15986550eca2b3c0a3403f807a00b2009c02d002600f2014c0292409004e016801b0016079401f81e507a248d40f283d1012605e40c982b100060d7c09483950026204c0bd81e706d100fe021803f0bde064c001835f02b606d201fc193056600fc158805b0caa171423995a7013d010e12a8769080d00fe2c88599088a25c432781df0ed210fa016c42f0036002c01681970b8a079431185f3132500b600d8193005a00fc1af83d1016100fe00d83d1005a135c0b4402d83ca0f442e2806b0c45006e005801b005a02b42318094805b056c0c9800306be006c021800b03ca00b403880a507a210cc82283d308da00fc0bd85fd2ab20d6c02d8635117200f201fc0710326000c1af800b03ca07d401e818d056622e42fe8858805b05d4033803e8037064c005801b00060d7c016804702b605d4033c1f503de40147ba9000808f006c001819306be02cc0c9801b00060d7c0ad803f807e0e940f390b309ba426a01fd047207a13747c0402d8016006c01e802d00160f4421983d30036064c001835f03ca0acc04890450bfa00fc0fa8066807f064c001835f02b60632016c1e50016006c04e815b240a00b41e28281007a00fc0f281930566195c005801b00060d7c0c6815d077a05d402394df08ae345c68a822d069e0b0c09489790bea1ca437e4047859e079c859909b0442423201fc19305624cfc209402d80de41140248777067e2d3200dc0ad07a20cea005c00b008e17fc0f28081007e006c01680731b29002e0c9801b01020f4c0f2803f005a01cc02383d1077a016c0488445012e002c23a4081803600b41f68539087501ce2f8842107da0fc422289f726cd00b6016804700e6064c04081e50566066204bc1e5056627ba040c1e50566000c9868234805b064c00d84210be201cc02383d1077a0794016805b23d20acc040800b80164c32040c3fd2a3100b621083fd07a2243c1e885c30b8210845c9843f159e02041fe84470b5a034c26b844b03ca00b4159901f202e279c11884b105e60a72040c1e5261a227c37d889680e7011c00d83d103ca0344067809700e617c432a8acf01b64c34040889e81b70ff41e88992813f0e640944073812e033c068804700360f440f2809f00e600ac0c9815d00064c341d68277046a04a412b8351159e047a04fc0970306006a04bc1e5007e011c00d8421077a0344067845d012e4c346ca409787d60fd45284091877a016c32a8090808f079400d804707a20ef42f884210b8e016c22291e902ca110a023c01b07a2079404b80730846011c001928d0b1e06c404f8186812f064c00d83d1077a0794070813107a60f5467084791b4634dc04b87852846274402d85f70bf6069204fc251049e0fc200dc1e5003638b406d401b802a006c04f800301b7005400d821a813f484c93e942527f6064c1af809f1b36060426f827b043e374a00dc01501624f4a00ac1e516aa079400a801b0bee067c06d812d0ba64f4469b86d281b74d0c1f581e5007e484c0d7847901b5006e00d81afa426079401f8d948037006c22b801503ca10142e98055023a06c44b8805b0bf606bc1f582e5158e33b20d7c19300f2079490982b10252223c1aa83c503ca115c26084bf05d1006e00a81e5077a006c09685d31a6e508c1e641a5a7aa0ac2096c1e5007e484c13f401b83ca00fc90984c91b2900560f2803f002a11840c740158036079401f83c118b6005200dd21303ca00fc00d85d313dd006e996800f00364d0c1f5921303ca00fc1f1812d06c2404a0cfc5cb0e59063e0c790fe8333066480f81f303ea36ea0ccd01f1b0236c20cbc43506a504e600180950802057a008c15d0272025400884c509d9064622684390cb9063e1b190fc83070f44070411389be044a0abc19315d2486450c403d82ae00f40ae818f0306109c0c9815b00060d7c14b815b02ba055c01e818f0306109c0c9800306be26cc88a8197067a43c426e8fa4831f055c0c9842d0846056c00181d906bd055e01e819300060d7c93e8157221643c426e815b1f49055e88a800324fa08cc87d403d8326063c0cc84d7114a05740ad89b3032207642f780f502f21c7406686ff03ca082480f8157007a0c8460b403d807a4fcc0cf90f682af43440ab8f9a833f00f416893f30f9641ba0ccc4d7114a10c40ad81d8832f437c26e8f9c831f000c1af418781c205740c1d0fd21c243fc867833d1e6905ae226844f069104d61a5835104b101060b5813507d601020c0cd9b06f2137c6f790c103d2414a0bfc14314b105f615b919e82f310c42f780ed0c4505ce07a831f004904361ff824706f60d441ac810c802f070c121801682d70fac23783db0083010403d407581c201d405641698436058e9e9822a8163000c0f2821b01624f14115415789ba043c0e590f6829f05040c540b382b605d204fcd9b029e087c1bc404d809a467c04f916a809b02cc026414f9b1a362c13d8d8e829b03841e8821a82970abc053412d888a111c02d83f7005504a61598899056104361f482de80ef01dc6fa91a70472474a045c28f02e501de00a8df5000e474a00ac077002a04349099187025207b490990bd077a022c8e491b908ae04b48f3814b27f6052426f8fea829717a404584d707d6150c2778feb05fa00743e787a110b6) (ReplayFast.packedGroup 6 0x104c3358011133e04640c84011882619ac0d385f508320df42258029002a10741f483c301b2006c39d83ab059605c47268e371c92135c01082a30022382200dc4130cd610641be8399034e112c0148015083a0fa41e1844d03224ae478087eb0042004409c4015892200ec00a81270d6e1ca200ac0d903261e3a007c15b0001001e1f583bd079a000410d84ef08ae150c0078d62800b124403a4001800a006c00080890099000600283fd003a006c002800100d2009c0bc820900360074002800100d2009c07a871d061a05e410781e5004600640828007037e0052013c01b058e01cc0be402382ba001200ec01b000a006400e806f00ca46dc034831b09be471a00ec00507fa006c00280650f2601a200dc005003605740eb801305b5006e002804902ba006c0f2938d00e200740368cdb0b36002a00ec1e5080a4b642e9811d00160b0435a82e880370014a6f83cb000605241e2815d0032124422b846324fa006c2028503095a00746b1919f1ed2454472590bb0086043c01b886b23b21f3416a9334803b006412184dd073e353c7ac90a3008603ec8d4401b800a000c248927d08ae537c1e58149078a05740248019003604cc9a584ad003a13740038d4f008646a200ecd63002a010c8ec401b803613746a790431eb2010c0c48328802b41340138f68800f006411f824309ba0e7c851826b2085001600280f906ce012c8db91bf043e3792002c019000a086c0038d631bd6474411d919f002a476c248845708c2118c90980771c9642ec0f8801d0f9a1f4496d877d033a023c8268efb01de101200acdeb0476467c6b18038800f00140038015060e087c11c91a4802b003c01c821a801f322c10f8d68800f001410d80190046137c03483eb0a0213fc90584a7080a22f409e8077000e46540079213265a005415c8df0802b087c82a8e4f218616e411e805c800f008c26f821b02a2001c00a40239bf6087c8f14015802a087c6fc8da11b12008c07b4015a3c241547278f6f047a03da003c761002a484c003821f218603948f040079be237e40898dae800b00141f3822b27960064029803500d201cc8ed80f50bde01fc38e80310dfe4764003904d18924452003c1e51bd6392c01793f305ee001a029c00507ce08ac00c84dd00d200d65b98274800b0064002803500ae08ac02980551eb2410c02f819306be05f407a805900fd017e00c846b0a021bb402cc71d03ca06248d44057800a003c9684035800a003c968919e800b00148cf81550245001e85d82072229001602b8035000e058c1f584d704564edc6c281230be2006402c85c30e3a188c90594b9142a07940ca8dfb1b8e1bfc00285e90592443c1248d8880b3001c0b183eb0456048c0e784d719161bfc2f88019042612c416b884d241e124490983bd024a002c6d784ed003a37ea02bc5c5269a11841fc8057024611ac07a817d0291015e90084ad0b8a0fe49a6846100321bfc0aa8d4f16e605240be807f0e3a00c40f291a921f6081c10683c52146410c04586f1039100d6248822b02461bfc9db8edb003237542f88d43077a484c9e9909509ae0fac09284ed039e150c8c6800b0932007417e81d10f9e1f4433d87a125961df410b82d7011e059a00ccce91fbe00641e880351fe2015c7ec85f125a2048c1fe93d3001e364c1f5812520263fa400392011f91015e7ef801907a2015c6c982391fd1015e1f380351fe23f7c0c980570e063eba01acfe91fbe00641e8827b0466087c7e48fd91b26000c307401980be3c4c00c8d93006a3fc47f48fdf00b210b47e4833d1f79017e00c815d1b250066041815f006a3fc47ef808300323f6404a8fe918e23fdc386805f0b6a3e1202fc0351fe23f7c0418019012a31c47fb8fd91fd2017c04b85b080bf00d47f88fdf0106006404a8405095a3fa443d92cb04323ef202ccfe9006a3fc413d8233043e3f247ec829b1b2500d67ef80350862124201acd931fbe12447d78fdf08563f247f48425032600d402b93631fee088c3888fbc80af015c7ec40359fbe10ac7e48035084a3f6402f8fe903ca081c10680871f323ef47c28779113616fc96d82691d1a3b7a02bcff90a0201cc1af404ba59e4f4c0078411240100666c980a10796107c7e48fe90032135c02b8e0d00960a8c7894057803233a40488ff909da135c6c9841f1f9200d47f483d1010202dc04b8e81020601643bd92cb013a0aaa00cc0911ff217ec6c9841f1f9200d47f483d119d24c349468f990032015c2ef81f10bae342c7fb8f130d06045c04083e90a85012e7ef809f1f324c346c98fe9043e0f440488ff9009633a406a80b50289027e6c9809f0143087c7f4409f9b26107c7f48fc908b602763898fbc8123109c2128ff11b26024404bc1f91f7902467f484251fe21c1c213841f1f92176c2d9954f10f64b2c0488f99261a135c15540919b263fa4383845a81031314a578ff50ce23fca039c4e309b63fa2035c3eb0875019e45e8925089a011e22b80438d0a173c2a184bf11fd00fe021803f046608ec64140439aba321411c8d48807f351c10f8c7e805b04ac5244029818a0afa005c42f0016004e1de84168017004c0f2800b0ba60474670846308c20dec0c9815304c60ac421b84128017004c005822b009a01ac066401b8182467a009c1e50036004c2f980290c4e0cdc3114029805a)) (q (ReplayFast.packedGroup 6 0x68c175824714f60992007c3e90736286c158832f0c120a5422a867680070fa421d8017005a0e6c1de800f0006035c0aa8025009a010419b8126800700b41cd80170006003c1de8013094211bc18c815d0435004e012803727a603d418f93d50081003e009800307b200a4003800f07d20d54016839b002e0dd401f8063055e348a014c3e900060f641a2800f0052007c01c4029805a005c1cd800300522f3c0b98063081a2b2c0af813b164900a61f483bd083a102c014846108ae0322014c3bd005216a40124029805200ac01b93d300c6010201bc3e9012a052c1cc83748057035c0b9814c8007000c000402587d249f4026802501ba304c20b833703be00f2012c399055e00f2001c017005a0e6c00193fb02b6009401580bd006e069c020c2af065900de1f483bd0b8a018c47f82af1a464f3c17a402b80064fec0ad833a804b0fa41de811b006e03d402285ef00fe103409382af03420cb2001c00307d200b41cd801701ae00941de802b01ea13c401bc041015900ae06b802b063e0cea015c3e9005a005c1cd8287055e02a41968627010a4f445b3402587d20ef4200807d278a13bc22c932d038a1d4c15783550006063c2a18457014d005e2178017003f00d4200807d265a009200bc017085e0ef400f841701ae054c0078047066e00ac09380370bda4be402d844504560fa49e8924f11fe3ddc132404787d20ef40268729007e011a007c42f001d00de4b880ca80570cdc32781070195007e1f4842f0372012200bc3e9003e005c21781b8803f0fa400b842f006e03fc1de8025034e1d3c3918107012617b407e83550c5a02fc22289d1097e007c25280d10056026c0b44017806e1c9c1f4802d085e00dc02580510676484c03c837526860e041cb839907420ecc05c80171e49014693e803880970fa403d4037885e00dc024860101ea03b420685a5024e25c4331802d159600d409d8177285e1ee201bc42f284a100401b4049885e00e6007833a806b0fa421d8000805b00e474583b30072064c206839714e6012401683d1081600d453a404987d2070c06e824306ea0cc201ac3e9006a070c06e824323a100b61d98039032601242068a7314da039c53a941b06e622ac07187e3108e048401684cb057a02bc4888a37069a26ea024c3e90072064c506800b091e1bd40d34039832600e2020c095007e4f3a01cca590716004c1e8803901ae29cc0e1800714da039c173826d14ea485445588b123fa1db417d8176800f0f4400180d700822dcc235800680730ecc0608049007229b2024c23f060100e601c8a75059a2144539898f149100e61c5814302ee1edc42487b5240e053c90a84990d1a139c27582430dae1c8c539403780d6000201ac3d10a6500c620f813e805f050424e402982820b8a013c3c30d51008e3018412800b064c002402187862c7200fc3bd08ed0076122870f00110016002840b003a007c002800915c20f0c21c81d5168e036412282b30d7a259c5ea401f87d22b840048397073231ec5fe8b9d0562276c963401d8922007c00e8068803f002400280e90b52035c7458c2f070a30d45fe893111062f545a38051089e0754359864d18f618fc23e401d814600141f4801d004602540138bfd081a0fec00f840300424ae41eb816a804f00140138c2f170a265c0c24027800a1ea43db87f110a22f544e683471869008e004800501d20f0c4cf803b186a00845fe81bd020230bc4288bd4804300141f483fb003e100c2d58b470cd60a6200ec009000a03a409a84d707ce4c3400e8bfd08360e5c18a82c2803b1ea40a187b90f6e22443b788490a56122427586630dae009200dc66308250016002801b186a002400e802115c203a430483e9003e4464a908efc803b00740348023001230dc68c8b47003630d45fe898f0f5200a45ea87b515c2068c0868504803b007461b8009130208545fe87b52b3900160118005003a009c208842b08dd009e0138bfd004600742568009186e34645a3801b186a0dcc2ab8069005e263c1c58bd500c2068c9a7402f804e2ff45708029803630d419386db003a05040048c371a322d1c4c781430f521eac5ea87b50f6e0ad41bd818b0fe214fc18180991739009e011801d00360fa41cb8c13004211947df86208047007400d8c35186e048409b93a90d322f52010c005001230dc68c8b47003630d447c80a302da2f545ce9233071a06aa002c01b186a05cc0e191d1048601a40018004803b006c61a801d03860ee40b991d0803b002461b855706e6006c61a8c2f283622d48fa816f01762dbc5ea945d024234645a383e9003a07ec0108bfd072e23e46bd4021801230dc00d8c35185e5684a0d401d801230dc68c8b47185e2dbc5ea837b003630d4a0d88ab23fa5174090801d28ae56745fe401d801230dc2ab8373003630d4617941b116a47d40b780bb16de2f54a2e81211a322d1c53d858d003629ec0048c370aae0dcc61a8c2f283622d48fa816f017634645a38b6f17aa0dec5708d1503524acc93d829105620e6490d93d502c20a1423c401b801230dc2ab8373081a2ff406b80690f521ed490387330d1a0e2c0a192a7024234645a387290e460cdc01d80310dce188c0ac891d17a9004600d80110815006e0c98637128e113c3228a21166a26bc59140118052112c06c81930f1e0f0c22581a70732) (q (ReplayFast.packedGroup 5 0x424002813b00690006003800101ae0d7a000c3e9001203ac1e184d700161244000819b059a056c1158cd30a7e019a005c3e901d6013c00e80148013195c00280210c6e037c0014007800e311c001808d01d2035c2068ef3001a093400c400780061fb4002800f01ae00240038c3b16de2f7468283912b3a1ed43eb92072ada1d24a8a9215024202ec31b868d288e04bc0058156800f001c208400f80060fa43f68005077a0f341de83d1006a4fec0ad833b0456118c22b8173081a0fa400193fb049a4bac13793250086150410680e91b0a3a4c77d8ee900663c0a004c003188e34645a7400383260044007801b0766000c0048a73002e29d42a9872b08820dcc42583af01e622ac1e08a6d0ff6126400984488037000c004800f14e6005c53a85530e56110442583af11560d741e0800300121104007812108de0fbc5364017801e039c53680170b520d7a00bc00f01ce29b44288a49000600245d0898f14460fec52c401382420d72008c01307d200440c9800f000600244a28027146e1b9c38d40138326003c0098a3701ae0ecc2068003001205fc0d64013834e049c0228193001e104c53a80030026517c3944013834e049c0228193001e004406b83b3002629b401187288027000c00486410e5615540c9800f037620b4455944d134e0f046ec8a488023064c0078a2300062e84004400f8026035c1d9840d001e074c001840b0922002400b8011002a1624078401780760ab401340138026003e0018009001e1b3c401880523fa481c3398a9f081a035c085400f801e1bfc009c00300120d04057802106fe10f432686370b9210e41c0841907f60d941d18803101247f444486750cc61f6c3348f24801f1bfc0018009068202bc00b839b004a006c1bd802906be34145338325161e201440488070fae1f54444876d0cb204840098a1b0c1200ac33b92610cc648f49ea800f0dae2a4c38b868d081d004e0d18b831a2e0ffc1758013280a2be443f8359005d00ae52280030562286c12e860903fd00a61c386ff000600241a080af06ca092c53382bd072e04541d18803100a47f43eb81770cb204ec0908313062e057c26595588037009400d883d1489006e0128a57120220143eb8b951526000c004865902420cac40488890dfe0d0405780290156182400d86768053295c19586ff0736000c0b682a114ce348c47b835f081211bc0178411212200c497740258dfe000c0048341015e155400b8673116e203406388cd1cb2009401489e5148e05b450440298006002433988b7101a39644f28a32804b009408a88f9140d009650585bd1469005e1c3800301760444004401386f6) (ReplayFast.packedGroup 2 0x1c00180010009000e0048003001a1e2419c800a8003003c37f800080171f5c005400f806a10bc0ad8173003e0cea000c0070001000eaa28002801b54b4001400b992e000a004c0c50005001e90c80028003064c003800100120dfc32b8c35120a10645d14009800600045a780c31742)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34478 : (runProg 6 (evenMask 217) (s34478,get4 s34478 0) p34478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h39 h40 h56 h64 h72 h76 h79 h80 h92 h103 h108 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34478 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,Z7492,(R u1 Z3 1)⟩,⟨Z1018,Z4722,Z1018,Z1018⟩,⟨(R Z1817 u103 103),Z5657,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2628,(R Z6890 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z139,Z3813,(R Z7585 u92 92),Z139⟩,⟨Z1179,(R Z4866 u72 72),Z1179,Z1179⟩,⟨(R u39 Z1996 39),(R Z5998 u40 40),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2916,(R (R Z7067 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4032 u72 72),(R (R Z7662 u24 24) u40 40),(R (R Z352 u79 79) u103 103)⟩,⟨Z1383,Z5397,Z1383,Z1383⟩,⟨(R Z2239 u108 108),(R Z6402 u24 24),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3054,(R (R Z7169 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4462,Z7754,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,Z5514,Z1553,Z1553⟩,⟨(R u49 Z2492 49),(R Z6737 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3372,Z7314,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R Z7512 u92 92),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),(R Z4801 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,Z5705,Z1847,Z1847⟩,⟨(R Z2676 u120 120),(R Z6972 u24 24),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u76 Z182 76),Z3857,Z7602,(R u76 Z182 76)⟩,⟨Z1228,Z5314,Z1228,Z1228⟩,⟨(R u109 Z2110 109),(R Z6074 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2967,Z7101,Z2967,Z2967⟩⟩,⟨⟨Z459,Z4294,(R Z7685 u24 24),Z459⟩,⟨Z1417,Z5429,Z1417,Z1417⟩,⟨(R Z2267 u12 12),(R Z6474 u24 24),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7214 u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z908,Z4515,Z7784,Z908⟩,⟨(R (R Z1629 u16 16) u64 64),Z5537,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3427,(R (R Z7335 u24 24) u40 40),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,Z7537,(R u1 Z45 1)⟩,⟨(R Z1118 u24 24),(R Z4821 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5740,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2748 56),(R Z7010 u40 40),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u14 Z258 14),(R Z3989 u72 72),Z7621,(R u14 Z258 14)⟩,⟨(R u93 Z1287 93),Z5335,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2171,Z6154,Z2171,Z2171⟩,⟨Z2988,(R Z7119 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u15 Z530 15),Z4343,(R (R (R Z7705 u40 40) u92 92) u108 108),(R u15 Z530 15)⟩,⟨(R u29 Z1474 29),Z5451,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z6554,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z7238 u92 92),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z953,Z4564,(R (R (R Z7811 u40 40) u64 64) u128 128),Z953⟩,⟨Z1712,Z5575,Z1712,Z1712⟩,⟨(R u113 Z2549 113),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3489,(R Z7354 u40 40),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,(R Z7568 u24 24),(R u1 Z99 1)⟩,⟨Z1144,(R Z4843 u72 72),Z1144,Z1144⟩,⟨Z1962,Z5808,Z1962,Z1962⟩,⟨(R Z2786 u120 120),(R Z7046 u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4010 u72 72),(R (R Z7644 u24 24) u40 40),(R u15 Z302 15)⟩,⟨Z1352,Z5364,Z1352,Z1352⟩,⟨Z2204,Z6254,Z2204,Z2204⟩,⟨(R u127 Z3026 127),Z7139,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4397,(R Z7730 u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),Z5476,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),(R Z6638 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3324,(R Z7269 u40 40),Z3324,Z3324⟩⟩,⟨⟨Z986,Z4650,(R (R Z7841 u64 64) u128 128),Z986⟩,⟨Z1761,Z5608,Z1761,Z1761⟩,⟨(R u49 Z2586 49),(R Z6857 u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3533,(R Z7377 u108 108),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3617,Z7496,(R u1 Z11 1)⟩,⟨Z1025,(R Z4786 u72 72),Z1025,Z1025⟩,⟨Z1822,Z5665,Z1822,Z1822⟩,⟨(R u56 Z2646 56),Z6912,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z153,Z3829,(R Z7589 u40 40),Z153⟩,⟨Z1183,(R Z4873 u72 72),Z1183,Z1183⟩,⟨(R (R (R u39 Z2002 39) u40 40) u47 47),Z6014,(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R (R u39 Z2002 39) u40 40) u47 47)⟩,⟨(R u113 Z2933 113),Z7086,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z4041 u72 72),(R (R (R (R Z7666 u24 24) u40 40) u64 64) u128 128),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1400,Z5403,Z1400,Z1400⟩,⟨Z2244,(R Z6418 u40 40),Z2244,Z2244⟩,⟨Z3061,Z7178,Z3061,Z3061⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4471,(R (R Z7765 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z5519,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2499 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3393,(R Z7321 u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R Z7517 u92 92),(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),(R Z4806 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,Z5712,Z1854,Z1854⟩,⟨(R Z2680 u120 120),(R Z6982 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R Z7607 u40 40),(R u1 Z195 1)⟩,⟨(R Z1248 u72 72),Z5318,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u109 Z2122 109),Z6094,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2972,(R (R Z7106 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨(R u14 Z477 14),Z4314,(R (R Z7689 u40 40) u92 92),(R u14 Z477 14)⟩,⟨Z1424,Z5434,Z1424,Z1424⟩,⟨(R u45 Z2300 45),(R (R Z6502 u40 40) u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),Z7218,(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z927,Z4526,(R (R Z7795 u64 64) u128 128),Z927⟩,⟨(R u80 Z1640 80),Z5548,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2519 113),(R Z6811 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3452,(R Z7339 u24 24),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R Z7547 u108 108),(R u65 Z65 65)⟩,⟨Z1124,(R Z4827 u72 72),Z1124,Z1124⟩,⟨(R Z1920 u103 103),Z5754,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2759,(R Z7017 u108 108),Z2759,Z2759⟩⟩,⟨⟨(R u14 Z264 14),(R Z3993 u72 72),(R (R Z7632 u64 64) u128 128),(R u14 Z264 14)⟩,⟨Z1307,Z5341,Z1307,Z1307⟩,⟨Z2182,Z6178,Z2182,Z2182⟩,⟨Z2992,(R Z7125 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z542 76),Z4349,(R (R Z7712 u92 92) u108 108),(R u76 Z542 76)⟩,⟨(R u93 Z1484 93),Z5457,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z6578,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u127 Z3255 127),(R Z7242 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z959,Z4580,(R Z7818 u108 108),Z959⟩,⟨Z1734,Z5588,Z1734,Z1734⟩,⟨(R u113 Z2553 113),Z6839,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3496,(R (R Z7361 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,(R Z7572 u24 24),(R u1 Z103 1)⟩,⟨Z1148,(R Z4849 u72 72),Z1148,Z1148⟩,⟨Z1966,Z5854,Z1966,Z1966⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7055,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R Z4014 u72 72),(R Z7648 u24 24),(R u39 (R u15 Z309 15) 39)⟩,⟨(R Z1356 u92 92),Z5370,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2212 u47 47),(R (R Z6290 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3031 127),(R (R Z7144 u64 64) u128 128),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4422,Z7735,(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1505 29),Z5489,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6670 u64 64) u128 128),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3328,(R (R (R Z7277 u64 64) u108 108) u128 128),Z3328,Z3328⟩⟩,⟨⟨Z992,Z4664,Z992,Z992⟩,⟨(R u39 Z1770 39),Z5618,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2590 49),(R Z6864 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3543,(R (R (R Z7382 u64 64) u108 108) u128 128),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R (R Z7501 u24 24) u92 92),(R u65 Z20 65)⟩,⟨Z1034,(R Z4790 u72 72),Z1034,Z1034⟩,⟨Z1832,Z5673,Z1832,Z1832⟩,⟨Z2662,(R Z6948 u92 92),Z2662,Z2662⟩⟩,⟨⟨(R Z163 u12 12),Z3840,Z7593,(R Z163 u12 12)⟩,⟨Z1191,(R Z4886 u72 72),Z1191,Z1191⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6034,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2949,Z7093,Z2949,Z2949⟩⟩,⟨⟨(R u1 Z421 1),Z4254,(R (R Z7670 u24 24) u108 108),(R u1 Z421 1)⟩,⟨Z1406,Z5418,Z1406,Z1406⟩,⟨Z2250,Z6434,Z2250,Z2250⟩,⟨Z3068,Z7182,Z3068,Z3068⟩⟩,⟨⟨Z883,Z4490,(R Z7770 u40 40),Z883⟩,⟨(R u93 Z1581 93),Z5525,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),Z6774,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3401,(R Z7325 u108 108),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,Z7525,(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),(R Z4811 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1863,Z5719,Z1863,Z1863⟩,⟨(R u113 Z2719 113),(R (R (R Z6991 u64 64) u92 92) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3876,(R (R (R Z7611 u40 40) u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5325,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2150,Z6118,Z2150,Z2150⟩,⟨Z2978,(R (R Z7110 u24 24) u40 40),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z489 76),Z4326,(R Z7695 u92 92),(R u76 Z489 76)⟩,⟨(R Z1436 u12 12),Z5440,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u109 Z2314 109),(R Z6518 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3180 u64 64),Z7223,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z932,Z4531,(R (R Z7799 u40 40) u108 108),Z932⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5554,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z6818 u24 24) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,(R Z7343 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3729,Z7554,(R u65 Z69 65)⟩,⟨Z1134,(R Z4832 u72 72),Z1134,Z1134⟩,⟨(R Z1945 u40 40),Z5774,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2777,(R (R Z7030 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z292,(R Z3998 u72 72),(R (R (R Z7636 u24 24) u92 92) u108 108),Z292⟩,⟨Z1321,Z5349,Z1321,Z1321⟩,⟨(R Z2186 u108 108),Z6198,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2996,(R Z7129 u40 40),Z2996,Z2996⟩⟩,⟨⟨Z554,Z4358,(R (R (R (R Z7717 u64 64) u92 92) u108 108) u128 128),Z554⟩,⟨(R u93 Z1489 93),Z5462,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6599 u64 64) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7257 u40 40),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z969,Z4600,(R (R (R Z7822 u64 64) u108 108) u128 128),Z969⟩,⟨Z1749,Z5596,Z1749,Z1749⟩,⟨(R u113 Z2557 113),Z6843,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3505,Z7365,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R (R (R Z7577 u24 24) u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1167,(R Z4854 u72 72),Z1167,Z1167⟩,⟨Z1972,Z5958,Z1972,Z1972⟩,⟨(R u56 Z2841 56),Z7059,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4023 u72 72),(R Z7654 u24 24),(R u15 Z317 15)⟩,⟨Z1360,Z5376,Z1360,Z1360⟩,⟨Z2231,Z6362,Z2231,Z2231⟩,⟨Z3035,(R Z7148 u40 40),Z3035,Z3035⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4434,(R Z7743 u40 40),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1509 29),Z5496,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R Z6687 u64 64) u128 128),(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,⟨Z3337,(R (R Z7286 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z999,Z4682,Z999,Z999⟩,⟨Z1789,Z5636,Z1789,Z1789⟩,⟨(R u113 Z2604 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3575,(R (R Z7387 u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R Z7506 u24 24),(R u65 Z24 65)⟩,⟨(R Z1039 u92 92),(R Z4796 u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1839 u40 40),Z5690,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2669,(R Z6959 u24 24),Z2669,Z2669⟩⟩,⟨⟨(R Z167 u12 12),Z3849,(R Z7598 u108 108),(R Z167 u12 12)⟩,⟨Z1197,(R Z4892 u72 72),Z1197,Z1197⟩,⟨Z2083,(R Z6058 u92 92),Z2083,Z2083⟩,⟨Z2959,Z7097,Z2959,Z2959⟩⟩,⟨⟨(R u65 Z446 65),Z4270,(R (R (R Z7677 u24 24) u64 64) u128 128),(R u65 Z446 65)⟩,⟨(R Z1410 u92 92),Z5424,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2259,(R Z6458 u24 24),Z2259,Z2259⟩,⟨(R Z3077 u64 64),Z7205,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z904,Z4506,(R (R (R Z7775 u40 40) u64 64) u128 128),Z904⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5530,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2511 113),(R Z6795 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3417,(R (R Z7331 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3682,(R Z7531 u40 40),(R u1 Z41 1)⟩,⟨Z1101,(R Z4816 u72 72),Z1101,Z1101⟩,⟨(R Z1868 u108 108),Z5732,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2736 56),(R (R Z7000 u64 64) u128 128),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z244,Z3881,(R Z7616 u108 108),Z244⟩,⟨(R u29 Z1266 29),Z5330,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2157,Z6134,Z2157,Z2157⟩,⟨Z2984,(R Z7114 u24 24),Z2984,Z2984⟩⟩,⟨⟨(R Z510 u78 78),Z4334,(R Z7699 u92 92),(R Z510 u78 78)⟩,⟨(R u29 Z1468 29),Z5445,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),(R Z6538 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3201,(R Z7232 u24 24),Z3201,Z3201⟩⟩,⟨⟨Z941,Z4546,(R Z7803 u40 40),Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5569,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z6822 u24 24) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3464,(R Z7347 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R (R Z7560 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1139,(R Z4838 u72 72),Z1139,Z1139⟩,⟨Z1953,Z5786,Z1953,Z1953⟩,⟨(R Z2781 u120 120),(R Z7041 u24 24),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4003 u72 72),(R (R Z7640 u24 24) u92 92),(R (R Z297 u72 72) u78 78)⟩,⟨Z1329,Z5358,Z1329,Z1329⟩,⟨Z2191,Z6238,Z2191,Z2191⟩,⟨Z3003,Z7135,Z3003,Z3003⟩⟩,⟨⟨(R u76 Z593 76),Z4370,(R Z7721 u92 92),(R u76 Z593 76)⟩,⟨(R u93 Z1494 93),Z5470,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z6626 u40 40) u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3319,(R (R Z7264 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z981,Z4612,(R (R (R Z7831 u64 64) u108 108) u128 128),Z981⟩,⟨Z1755,Z5602,Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R Z6849 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3521,(R (R Z7369 u64 64) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R (R Z7581 u92 92) u108 108),(R u65 Z127 65)⟩,⟨(R Z1173 u24 24),(R Z4861 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1976,(R Z5982 u24 24),Z1976,Z1976⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),Z7063,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4027 u72 72),(R Z7658 u24 24),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1369,Z5384,Z1369,Z1369⟩,⟨Z2235,Z6382,Z2235,Z2235⟩,⟨(R u127 Z3043 127),(R Z7156 u108 108),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4448,(R Z7748 u108 108),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1530 93),Z5509,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2470 80),(R (R Z6730 u64 64) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3352,(R Z7309 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z1009,Z4698,Z1009,Z1009⟩,⟨(R Z1812 u103 103),Z5645,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3589,(R (R Z7397 u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R Z7493 u40 40),(R u1 Z5 1)⟩,⟨Z1019,Z4724,Z1019,Z1019⟩,⟨Z1818,Z5658,Z1818,Z1818⟩,⟨(R u56 Z2633 56),(R Z6893 u40 40),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨Z141,Z3823,(R Z7586 u92 92),Z141⟩,⟨Z1180,(R Z4869 u72 72),Z1180,Z1180⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),(R Z6002 u108 108),(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,⟨(R u113 Z2921 113),(R Z7083 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z354,(R Z4038 u72 72),(R (R Z7663 u24 24) u40 40),Z354⟩,⟨Z1384,Z5398,Z1384,Z1384⟩,⟨(R Z2240 u108 108),(R Z6406 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3055,(R (R Z7171 u64 64) u128 128),Z3055,Z3055⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4464,(R (R Z7758 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),Z5515,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2494 49),Z6742,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3373,Z7318,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7513 u92 92),(R u65 Z29 65)⟩,⟨(R u29 Z1056 29),(R Z4802 u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1848,Z5708,Z1848,Z1848⟩,⟨(R Z2677 u120 120),(R (R Z6974 u24 24) u40 40),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u76 Z187 76),Z3860,(R (R Z7604 u64 64) u128 128),(R u76 Z187 76)⟩,⟨Z1229,Z5315,Z1229,Z1229⟩,⟨(R u109 Z2115 109),Z6078,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2968,Z7102,Z2968,Z2968⟩⟩,⟨⟨(R u14 Z465 14),Z4296,(R (R (R Z7686 u24 24) u64 64) u128 128),(R u14 Z465 14)⟩,⟨Z1418,Z5431,Z1418,Z1418⟩,⟨(R Z2268 u12 12),(R (R (R Z6490 u24 24) u64 64) u128 128),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z7215 u24 24),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z920,Z4516,Z7785,Z920⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5539,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6806 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3428,(R (R Z7336 u24 24) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R (R Z7538 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R Z1119 u24 24),(R Z4823 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5741,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u56 Z2749 56),(R Z7011 u40 40),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u14 Z261 14),(R Z3990 u72 72),(R (R Z7622 u64 64) u128 128),(R u14 Z261 14)⟩,⟨(R u93 Z1292 93),Z5337,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2172,Z6162,Z2172,Z2172⟩,⟨Z2989,(R (R Z7120 u40 40) u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z531 15),Z4344,(R (R Z7706 u40 40) u92 92),(R u15 Z531 15)⟩,⟨(R u29 Z1476 29),Z5452,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6566 u64 64) u128 128),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z7239 u92 92),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z954,Z4568,(R (R (R Z7814 u40 40) u64 64) u128 128),Z954⟩,⟨Z1723,Z5578,Z1723,Z1723⟩,⟨(R u113 Z2550 113),(R Z6833 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3491,Z7357,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,(R Z7569 u24 24),(R u1 Z100 1)⟩,⟨Z1145,(R Z4844 u72 72),Z1145,Z1145⟩,⟨Z1963,Z5838,Z1963,Z1963⟩,⟨Z2787,Z7047,Z2787,Z2787⟩⟩,⟨⟨(R u15 Z305 15),(R Z4011 u72 72),(R (R Z7645 u24 24) u108 108),(R u15 Z305 15)⟩,⟨Z1353,Z5366,Z1353,Z1353⟩,⟨Z2209,(R Z6266 u108 108),Z2209,Z2209⟩,⟨Z3028,Z7140,Z3028,Z3028⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4400,(R (R (R Z7731 u64 64) u92 92) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),Z5478,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),(R (R (R Z6650 u64 64) u108 108) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3325,(R (R (R Z7271 u40 40) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z988,Z4652,(R (R Z7842 u64 64) u128 128),Z988⟩,⟨Z1762,Z5610,Z1762,Z1762⟩,⟨(R u49 Z2587 49),(R Z6858 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3536,(R Z7378 u108 108),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3618,Z7497,(R u1 Z12 1)⟩,⟨Z1027,(R Z4787 u72 72),Z1027,Z1027⟩,⟨Z1826,Z5666,Z1826,Z1826⟩,⟨(R u56 Z2647 56),Z6922,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z154,Z3830,(R Z7590 u108 108),Z154⟩,⟨Z1184,(R Z4874 u72 72),Z1184,Z1184⟩,⟨Z2067,(R (R Z6026 u64 64) u128 128),Z2067,Z2067⟩,⟨(R Z2942 u125 125),(R Z7087 u40 40),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z4042 u72 72),(R (R Z7667 u24 24) u108 108),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1401,Z5406,Z1401,Z1401⟩,⟨Z2245,(R Z6422 u108 108),Z2245,Z2245⟩,⟨Z3062,Z7179,Z3062,Z3062⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4478,(R (R Z7767 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5521,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2502 49),Z6769,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3395,Z7322,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3660,(R Z7519 u92 92),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),(R Z4807 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1856,Z5714,Z1856,Z1856⟩,⟨Z2681,(R (R Z6985 u92 92) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z200 1),Z3873,(R Z7608 u40 40),(R u1 Z200 1)⟩,⟨(R Z1249 u120 120),Z5320,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2133,(R (R Z6098 u64 64) u128 128),Z2133,Z2133⟩,⟨Z2973,(R (R Z7107 u24 24) u92 92),Z2973,Z2973⟩⟩,⟨⟨(R u14 Z478 14),Z4317,(R (R Z7690 u92 92) u108 108),(R u14 Z478 14)⟩,⟨Z1426,Z5436,Z1426,Z1426⟩,⟨(R u45 Z2306 45),(R (R Z6506 u92 92) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7219 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z928,Z4527,(R (R Z7796 u64 64) u128 128),Z928⟩,⟨(R u80 Z1646 80),Z5549,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2521 113),Z6812,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3454,(R Z7340 u24 24),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R Z7550 u108 108),(R u65 Z66 65)⟩,⟨Z1128,(R Z4828 u72 72),Z1128,Z1128⟩,⟨Z1924,Z5758,Z1924,Z1924⟩,⟨Z2768,(R (R (R Z7021 u64 64) u108 108) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u14 Z267 14),(R Z3994 u72 72),(R (R Z7633 u24 24) u92 92),(R u14 Z267 14)⟩,⟨Z1309,Z5342,Z1309,Z1309⟩,⟨(R Z2183 u108 108),Z6182,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2993,(R Z7126 u92 92),Z2993,Z2993⟩⟩,⟨⟨(R u76 Z546 76),Z4350,(R (R Z7713 u92 92) u108 108),(R u76 Z546 76)⟩,⟨(R u93 Z1485 93),Z5458,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z6582,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R (R Z7247 u64 64) u92 92) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z960,Z4582,(R Z7819 u108 108),Z960⟩,⟨Z1735,Z5589,Z1735,Z1735⟩,⟨(R u113 Z2554 113),(R Z6840 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3498,(R Z7362 u40 40),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R Z7573 u24 24),(R u1 Z104 1)⟩,⟨Z1160,(R Z4850 u72 72),Z1160,Z1160⟩,⟨Z1967,Z5855,Z1967,Z1967⟩,⟨(R u127 Z2828 127),(R Z7056 u24 24),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4015 u72 72),(R (R (R Z7651 u24 24) u64 64) u128 128),(R u39 Z310 39)⟩,⟨(R Z1357 u92 92),Z5371,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2215 u47 47),Z6350,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u127 Z3032 127),(R (R Z7145 u40 40) u108 108),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4426,(R (R Z7740 u64 64) u128 128),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5491,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6674,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3331,Z7278,Z3331,Z3331⟩⟩,⟨⟨Z993,Z4666,Z993,Z993⟩,⟨(R u39 Z1782 39),Z5620,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2591 49),(R (R (R Z6868 u64 64) u108 108) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3564,Z7383,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7503 u24 24),(R u65 Z21 65)⟩,⟨(R Z1036 u92 92),(R Z4792 u72 72),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1833,Z5675,Z1833,Z1833⟩,⟨Z2663,Z6949,Z2663,Z2663⟩⟩,⟨⟨Z164,Z3843,Z7594,Z164⟩,⟨Z1193,(R Z4887 u72 72),Z1193,Z1193⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6046,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2952,(R (R Z7094 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R Z429 u13 13),Z4256,(R (R Z7671 u24 24) u108 108),(R Z429 u13 13)⟩,⟨(R Z1407 u92 92),Z5419,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2253,(R (R Z6446 u64 64) u128 128),Z2253,Z2253⟩,⟨Z3072,(R (R Z7187 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z894,Z4492,(R Z7771 u40 40),Z894⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5526,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2508 113),(R (R Z6778 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3403,Z7326,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,Z7526,(R u1 Z38 1)⟩,⟨(R u93 Z1088 93),(R Z4813 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1865 u108 108),Z5720,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2720 113),(R Z6993 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3877,(R Z7612 u108 108),(R u65 Z226 65)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5327,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2151,(R Z6122 u24 24),Z2151,Z2151⟩,⟨Z2979,(R (R Z7111 u24 24) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z499 76),Z4330,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u76 Z499 76)⟩,⟨(R Z1437 u12 12),Z5441,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2315 109),(R Z6526 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3181 u64 64),(R Z7229 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z933,Z4532,(R (R Z7800 u40 40) u108 108),Z933⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5556,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6819 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3460,(R Z7344 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3730,Z7555,(R u65 Z70 65)⟩,⟨Z1135,(R Z4833 u72 72),Z1135,Z1135⟩,⟨(R Z1946 u40 40),Z5777,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2778,(R (R Z7035 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4000 u72 72),(R (R Z7637 u24 24) u92 92),(R (R Z294 u72 72) u78 78)⟩,⟨Z1322,Z5352,Z1322,Z1322⟩,⟨Z2187,Z6210,Z2187,Z2187⟩,⟨Z2997,(R Z7130 u108 108),Z2997,Z2997⟩⟩,⟨⟨Z558,Z4360,(R Z7718 u92 92),Z558⟩,⟨(R u93 Z1490 93),Z5464,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),(R (R Z6602 u40 40) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7258 u108 108),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z970,Z4602,(R (R (R Z7826 u64 64) u108 108) u128 128),Z970⟩,⟨Z1750,Z5598,Z1750,Z1750⟩,⟨(R u113 Z2558 113),Z6846,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3506,Z7366,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R Z7578 u92 92),(R u65 Z118 65)⟩,⟨(R Z1169 u24 24),(R Z4856 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1973,Z5962,Z1973,Z1973⟩,⟨(R u56 (R (R Z2863 u24 24) u40 40) 56),(R Z7060 u40 40),(R u56 (R (R Z2863 u24 24) u40 40) 56),(R u56 (R (R Z2863 u24 24) u40 40) 56)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R Z4024 u72 72),(R Z7655 u24 24),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1362,Z5377,Z1362,Z1362⟩,⟨Z2232,Z6366,Z2232,Z2232⟩,⟨(R u127 Z3037 127),(R (R (R Z7151 u40 40) u64 64) u128 128),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4442,(R Z7744 u40 40),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5497,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6694,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3339,(R (R Z7291 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z1003,Z4684,Z1003,Z1003⟩,⟨Z1799,Z5638,Z1799,Z1799⟩,⟨(R u113 Z2605 113),Z6875,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3581,(R (R Z7391 u64 64) u128 128),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R Z7507 u24 24),(R u65 Z25 65)⟩,⟨(R Z1040 u92 92),(R Z4797 u72 72),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z1843 u40 40),Z5696,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2670,Z6961,Z2670,Z2670⟩⟩,⟨⟨(R u76 Z175 76),Z3854,Z7599,(R u76 Z175 76)⟩,⟨Z1198,(R Z4895 u72 72),Z1198,Z1198⟩,⟨(R u45 Z2084 45),Z6062,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2962,Z7098,Z2962,Z2962⟩⟩,⟨⟨(R u65 Z447 65),Z4278,(R (R (R Z7681 u24 24) u64 64) u128 128),(R u65 Z447 65)⟩,⟨(R Z1411 u92 92),Z5425,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2264 u12 12),(R (R Z6462 u24 24) u40 40),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3078 u64 64),Z7206,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z905,Z4508,(R Z7776 u108 108),Z905⟩,⟨Z1606,Z5532,Z1606,Z1606⟩,⟨(R u113 Z2512 113),(R Z6799 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3418,(R (R Z7332 u24 24) u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3683,(R Z7532 u108 108),(R u1 Z42 1)⟩,⟨Z1105,(R Z4817 u72 72),Z1105,Z1105⟩,⟨(R Z1869 u108 108),Z5735,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2738 56),Z7003,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z247,Z3946,(R (R (R Z7617 u64 64) u108 108) u128 128),Z247⟩,⟨(R u29 Z1267 29),Z5331,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2159,(R Z6138 u40 40),Z2159,Z2159⟩,⟨Z2985,(R Z7116 u24 24),Z2985,Z2985⟩⟩,⟨⟨Z512,Z4336,(R Z7702 u92 92),Z512⟩,⟨(R u29 Z1470 29),Z5447,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),(R Z6542 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3202,(R Z7234 u24 24),Z3202,Z3202⟩⟩,⟨⟨Z942,Z4547,(R Z7804 u40 40),Z942⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5570,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6823 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3465,(R Z7351 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3738,(R (R Z7563 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1140,(R Z4839 u72 72),Z1140,Z1140⟩,⟨Z1954,Z5797,Z1954,Z1954⟩,⟨(R Z2782 u120 120),Z7043,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4006 u72 72),(R (R Z7641 u24 24) u92 92),(R Z298 u78 78)⟩,⟨Z1330,Z5360,Z1330,Z1330⟩,⟨Z2197,Z6242,Z2197,Z2197⟩,⟨Z3009,(R (R Z7136 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4378,(R (R (R Z7722 u64 64) u92 92) u128 128),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1496 93),Z5471,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z6627 u40 40) u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3320,(R (R Z7265 u40 40) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z983,Z4614,(R (R (R Z7832 u64 64) u108 108) u128 128),Z983⟩,⟨Z1756,Z5603,Z1756,Z1756⟩,⟨(R u49 Z2577 49),Z6850,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3527,(R (R Z7370 u40 40) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3797,(R Z7582 u92 92),(R u65 Z128 65)⟩,⟨Z1175,(R Z4862 u72 72),Z1175,Z1175⟩,⟨(R u39 Z1989 39),(R Z5986 u92 92),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u49 Z2895 49),Z7064,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4028 u72 72),(R (R (R Z7659 u24 24) u64 64) u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨Z1370,Z5385,Z1370,Z1370⟩,⟨(R Z2236 u108 108),Z6386,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3044 127),(R (R (R Z7157 u64 64) u108 108) u128 128),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4450,(R Z7749 u108 108),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1531 93),Z5510,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2476 80),Z6734,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3355,Z7310,Z3355,Z3355⟩⟩,⟨⟨(R Z1011 u24 24),Z4700,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1813 u103 103),Z5653,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2615 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3591,(R Z7489 u24 24),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R Z7494 u108 108),(R u1 Z9 1)⟩,⟨Z1021,(R Z4784 u72 72),Z1021,Z1021⟩,⟨Z1820,Z5660,Z1820,Z1820⟩,⟨(R u56 Z2635 56),(R (R Z6900 u64 64) u128 128),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z147,Z3826,(R (R (R Z7587 u64 64) u92 92) u128 128),Z147⟩,⟨Z1181,(R Z4870 u72 72),Z1181,Z1181⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),Z6006,(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,⟨(R u113 Z2927 113),(R Z7084 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4039 u72 72),(R (R Z7664 u24 24) u40 40),(R (R Z374 u16 16) u24 24)⟩,⟨Z1385,Z5400,Z1385,Z1385⟩,⟨Z2241,Z6410,Z2241,Z2241⟩,⟨Z3056,Z7175,Z3056,Z3056⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4469,Z7760,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1555 29),Z5516,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2496 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3375,(R (R Z7319 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R (R Z7515 u92 92) u108 108),(R u65 Z30 65)⟩,⟨(R u29 Z1057 29),(R Z4803 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1850,Z5710,Z1850,Z1850⟩,⟨Z2678,(R Z6979 u24 24),Z2678,Z2678⟩⟩,⟨⟨(R Z190 u72 72),Z3861,(R (R Z7605 u40 40) u108 108),(R Z190 u72 72)⟩,⟨Z1232,Z5316,Z1232,Z1232⟩,⟨(R u109 Z2116 109),Z6082,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2969,Z7103,Z2969,Z2969⟩⟩,⟨⟨(R u14 Z466 14),Z4306,(R (R (R Z7687 u24 24) u64 64) u128 128),(R u14 Z466 14)⟩,⟨Z1420,Z5432,Z1420,Z1420⟩,⟨(R u45 Z2298 45),(R Z6494 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7216 u92 92),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z923,Z4518,(R (R Z7786 u64 64) u128 128),Z923⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5540,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),(R Z6807 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3430,(R Z7337 u24 24),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R (R (R Z7545 u40 40) u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R Z1121 u24 24),(R Z4824 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1905 109),Z5745,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2750 56),(R (R (R Z7015 u40 40) u64 64) u128 128),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u14 Z262 14),(R Z3991 u72 72),(R (R Z7626 u64 64) u128 128),(R u14 Z262 14)⟩,⟨(R u93 Z1293 93),Z5338,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2179,(R (R Z6166 u64 64) u128 128),Z2179,Z2179⟩,⟨Z2990,(R (R Z7121 u92 92) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R Z536 u12 12),Z4345,(R (R Z7709 u40 40) u92 92),(R Z536 u12 12)⟩,⟨(R u29 Z1477 29),Z5454,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,(R (R Z6567 u64 64) u128 128),Z2329,Z2329⟩,⟨(R Z3209 u125 125),(R (R Z7240 u40 40) u92 92),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z955,Z4572,(R (R (R Z7816 u40 40) u64 64) u128 128),Z955⟩,⟨Z1725,Z5579,Z1725,Z1725⟩,⟨(R u113 Z2551 113),(R Z6834 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3493,Z7358,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3759,(R (R Z7570 u24 24) u40 40),(R u1 Z101 1)⟩,⟨Z1146,(R Z4846 u72 72),Z1146,Z1146⟩,⟨Z1964,Z5841,Z1964,Z1964⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R Z7052 u64 64) u128 128),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u39 Z307 39),(R Z4012 u72 72),(R Z7646 u24 24),(R u39 Z307 39)⟩,⟨(R Z1354 u92 92),Z5367,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2210 u47 47),Z6270,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3029,Z7141,Z3029,Z3029⟩⟩,⟨⟨(R u14 Z688 14),Z4404,(R Z7733 u40 40),(R u14 Z688 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5479,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R Z2381 u78 78),(R (R (R Z6651 u64 64) u108 108) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3326,(R Z7272 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z989,Z4656,(R (R Z7847 u64 64) u128 128),Z989⟩,⟨Z1763,Z5614,Z1763,Z1763⟩,⟨(R u49 Z2588 49),(R (R (R Z6862 u40 40) u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3540,(R Z7380 u108 108),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,Z7498,(R u1 Z18 1)⟩,⟨Z1028,(R Z4788 u72 72),Z1028,Z1028⟩,⟨Z1827,Z5667,Z1827,Z1827⟩,⟨Z2648,(R (R Z6931 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨Z160,Z3831,Z7591,Z160⟩,⟨Z1186,(R Z4883 u72 72),Z1186,Z1186⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6027 u64 64) u128 128),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2946,(R Z7088 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z4043 u72 72),(R (R Z7668 u24 24) u108 108),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1403,Z5409,Z1403,Z1403⟩,⟨Z2247,Z6426,Z2247,Z2247⟩,⟨Z3066,(R Z7180 u40 40),Z3066,Z3066⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4486,(R (R Z7768 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5522,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2505 49),(R Z6772 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3397,Z7323,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3671,(R (R (R Z7521 u64 64) u92 92) u128 128),Z35⟩,⟨(R u93 Z1077 93),(R Z4808 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1857,Z5715,Z1857,Z1857⟩,⟨(R u113 Z2708 113),(R Z6986 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3874,(R Z7609 u40 40),(R u1 Z201 1)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5322,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2136,Z6102,Z2136,Z2136⟩,⟨Z2975,(R Z7108 u24 24),Z2975,Z2975⟩⟩,⟨⟨(R Z483 u12 12),Z4318,(R Z7691 u92 92),(R Z483 u12 12)⟩,⟨Z1428,Z5437,Z1428,Z1428⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R Z6510 u92 92),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7220 u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z930,Z4528,(R (R Z7797 u40 40) u108 108),Z930⟩,⟨(R (R Z1654 u92 92) u128 128),Z5552,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨Z2522,Z6813,Z2522,Z2522⟩,⟨Z3455,(R Z7341 u24 24),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3725,(R (R (R Z7551 u64 64) u108 108) u128 128),(R u65 Z67 65)⟩,⟨Z1132,(R Z4829 u72 72),Z1132,Z1132⟩,⟨Z1931,Z5768,Z1931,Z1931⟩,⟨Z2769,Z7022,Z2769,Z2769⟩⟩,⟨⟨Z270,(R Z3995 u72 72),(R (R Z7634 u24 24) u92 92),Z270⟩,⟨Z1315,Z5345,Z1315,Z1315⟩,⟨(R Z2184 u108 108),(R Z6186 u24 24),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2994,(R (R (R Z7127 u64 64) u92 92) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u76 Z547 76),Z4351,(R (R Z7715 u92 92) u108 108),(R u76 Z547 76)⟩,⟨(R u93 Z1486 93),Z5459,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6586,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7249 u40 40),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z962,Z4584,(R Z7820 u108 108),Z962⟩,⟨Z1736,Z5591,Z1736,Z1736⟩,⟨(R u113 Z2555 113),(R Z6841 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3500,(R Z7363 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R Z7574 u24 24),(R u65 Z115 65)⟩,⟨Z1161,(R Z4852 u72 72),Z1161,Z1161⟩,⟨Z1969,Z5866,Z1969,Z1969⟩,⟨(R u127 Z2831 127),(R Z7057 u92 92),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4016 u72 72),(R (R Z7652 u24 24) u40 40),(R u15 Z314 15)⟩,⟨Z1358,Z5373,Z1358,Z1358⟩,⟨Z2229,(R Z6354 u24 24),Z2229,Z2229⟩,⟨Z3033,(R Z7146 u40 40),Z3033,Z3033⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4430,(R (R Z7741 u40 40) u108 108),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1507 29),Z5492,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z6678,Z2435,Z2435⟩,⟨Z3333,Z7280,Z3333,Z3333⟩⟩,⟨⟨Z997,Z4668,Z997,Z997⟩,⟨(R u39 Z1783 39),Z5622,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2602 113),Z6869,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3566,Z7385,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R (R Z7504 u24 24) u40 40),(R u65 Z22 65)⟩,⟨(R Z1037 u92 92),(R Z4793 u72 72),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1834,Z5677,Z1834,Z1834⟩,⟨Z2664,Z6954,Z2664,Z2664⟩⟩,⟨⟨(R Z165 u12 12),Z3847,(R (R Z7596 u64 64) u128 128),(R Z165 u12 12)⟩,⟨Z1195,(R Z4889 u72 72),Z1195,Z1195⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6050,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2953,(R Z7095 u24 24),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z440 65),Z4258,(R (R (R (R Z7672 u24 24) u64 64) u108 108) u128 128),(R u65 Z440 65)⟩,⟨(R Z1408 u92 92),Z5421,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2254,(R (R Z6450 u24 24) u92 92),Z2254,Z2254⟩,⟨(R Z3073 u64 64),Z7202,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z895,Z4496,(R Z7772 u40 40),Z895⟩,⟨(R u93 Z1590 93),Z5527,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),Z6793,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3412,Z7327,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3679,Z7527,(R u1 Z39 1)⟩,⟨Z1091,(R Z4814 u72 72),Z1091,Z1091⟩,⟨(R Z1866 u108 108),Z5722,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2731 u125 125),Z6995,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u65 Z227 65),Z3878,(R Z7613 u108 108),(R u65 Z227 65)⟩,⟨Z1254,Z5328,Z1254,Z1254⟩,⟨Z2152,(R Z6126 u92 92),Z2152,Z2152⟩,⟨Z2982,(R Z7112 u24 24),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z500 76),Z4331,(R (R Z7697 u40 40) u92 92),(R u76 Z500 76)⟩,⟨(R Z1438 u12 12),Z5443,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2317 109),(R (R (R Z6530 u64 64) u92 92) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3182 u64 64),(R (R Z7230 u24 24) u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z934,Z4542,(R (R Z7801 u40 40) u108 108),Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5557,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6820 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3462,(R (R Z7345 u40 40) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3732,(R (R Z7556 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1136,(R Z4835 u72 72),Z1136,Z1136⟩,⟨(R Z1948 u40 40),Z5780,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2779,Z7037,Z2779,Z2779⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4001 u72 72),(R (R Z7638 u24 24) u92 92),(R (R Z295 u72 72) u78 78)⟩,⟨Z1323,Z5353,Z1323,Z1323⟩,⟨(R Z2188 u108 108),Z6214,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2998,Z7131,Z2998,Z2998⟩⟩,⟨⟨(R Z564 u79 79),Z4362,(R Z7719 u92 92),(R Z564 u79 79)⟩,⟨(R u93 Z1491 93),Z5466,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6606 u40 40),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3317,Z7259,Z3317,Z3317⟩⟩,⟨⟨Z979,Z4604,(R (R (R Z7829 u64 64) u108 108) u128 128),Z979⟩,⟨Z1751,Z5599,Z1751,Z1751⟩,⟨Z2574,(R (R Z6847 u64 64) u128 128),Z2574,Z2574⟩,⟨Z3512,Z7367,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3774,(R Z7579 u92 92),(R u65 Z125 65)⟩,⟨(R Z1171 u24 24),(R Z4857 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1974,Z5974,Z1974,Z1974⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z7061 u108 108),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z4025 u72 72),(R Z7656 u24 24),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1365,Z5380,Z1365,Z1365⟩,⟨Z2233,(R Z6374 u108 108),Z2233,Z2233⟩,⟨(R u127 Z3038 127),(R Z7152 u108 108),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4444,(R Z7745 u40 40),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1527 93),Z5500,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R Z6706 u64 64) u128 128),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3341,Z7307,Z3341,Z3341⟩⟩,⟨⟨Z1004,Z4686,Z1004,Z1004⟩,⟨Z1800,Z5641,Z1800,Z1800⟩,⟨(R u113 Z2612 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3582,(R (R Z7394 u64 64) u128 128),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R Z7509 u24 24),(R u65 Z26 65)⟩,⟨(R Z1041 u92 92),(R Z4799 u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1844 u40 40),Z5699,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2674,(R (R Z6970 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u76 Z176 76),Z3855,Z7600,(R u76 Z176 76)⟩,⟨Z1199,(R Z4896 u72 72),Z1199,Z1199⟩,⟨(R u45 Z2089 45),Z6066,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2964,(R Z7099 u40 40),Z2964,Z2964⟩⟩,⟨⟨(R u65 Z452 65),Z4280,(R Z7683 u24 24),(R u65 Z452 65)⟩,⟨Z1414,Z5426,Z1414,Z1414⟩,⟨(R Z2265 u12 12),(R (R Z6466 u24 24) u108 108),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3080,Z7209,Z3080,Z3080⟩⟩,⟨⟨Z906,Z4513,(R Z7779 u108 108),Z906⟩,⟨(R (R Z1627 u16 16) u24 24),Z5533,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2513 113),Z6800,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3422,(R Z7333 u24 24),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,Z7533,(R u1 Z43 1)⟩,⟨Z1114,(R Z4819 u72 72),Z1114,Z1114⟩,⟨(R Z1870 u108 108),Z5736,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2745 56),(R (R Z7008 u64 64) u128 128),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u14 Z249 14),(R Z3986 u72 72),Z7618,(R u14 Z249 14)⟩,⟨(R u93 Z1281 93),Z5333,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2161,(R Z6142 u108 108),Z2161,Z2161⟩,⟨Z2986,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z524 15),Z4341,(R Z7703 u92 92),(R u15 Z524 15)⟩,⟨(R u29 Z1472 29),Z5448,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2322 109),Z6546,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7236 u24 24),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z943,Z4548,(R Z7805 u40 40),Z943⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5572,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6824 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3467,(R (R (R Z7352 u64 64) u92 92) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R (R Z7565 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1142,(R Z4840 u72 72),Z1142,Z1142⟩,⟨Z1957,Z5799,Z1957,Z1957⟩,⟨(R Z2783 u120 120),Z7044,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4007 u72 72),(R (R (R (R Z7642 u24 24) u64 64) u92 92) u128 128),(R (R Z299 u72 72) u78 78)⟩,⟨Z1342,Z5361,Z1342,Z1342⟩,⟨Z2198,(R Z6246 u24 24),Z2198,Z2198⟩,⟨Z3015,(R Z7137 u40 40),Z3015,Z3015⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4393,(R (R (R Z7726 u64 64) u92 92) u128 128),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5474,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2358 109),(R Z6630 u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3321,(R Z7266 u40 40),Z3321,Z3321⟩⟩,⟨⟨Z984,Z4615,Z7834,Z984⟩,⟨Z1759,Z5605,Z1759,Z1759⟩,⟨(R u49 Z2578 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3528,(R Z7375 u40 40),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R Z7583 u92 92),(R u65 Z129 65)⟩,⟨Z1177,(R Z4863 u72 72),Z1177,Z1177⟩,⟨(R u39 Z1990 39),Z5990,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u49 Z2901 49),Z7065,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z4030 u72 72),(R (R (R Z7660 u24 24) u40 40) u108 108),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1380,Z5387,Z1380,Z1380⟩,⟨(R Z2237 u108 108),(R (R Z6398 u64 64) u128 128),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3049,(R (R Z7162 u64 64) u128 128),Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4452,(R Z7751 u108 108),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1533 93),Z5511,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6735,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3357,Z7311,Z3357,Z3357⟩⟩,⟨⟨(R Z1015 u24 24),Z4702,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1814 u103 103),Z5654,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2616 113),Z6887,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3595,(R Z7490 u92 92),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3616,Z7495,(R u1 Z10 1)⟩,⟨Z1022,(R Z4785 u72 72),Z1022,Z1022⟩,⟨Z1821,Z5661,Z1821,Z1821⟩,⟨(R u56 Z2645 56),(R Z6909 u40 40),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z148,Z3827,Z7588,Z148⟩,⟨Z1182,(R Z4871 u72 72),Z1182,Z1182⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),Z6010,(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,⟨(R u113 Z2928 113),Z7085,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4040 u72 72),(R (R Z7665 u24 24) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1386,Z5401,Z1386,Z1386⟩,⟨Z2243,Z6414,Z2243,Z2243⟩,⟨Z3060,(R Z7176 u24 24),Z3060,Z3060⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4470,(R (R Z7762 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5518,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2497 49),Z6759,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3392,(R Z7320 u24 24),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3654,(R Z7516 u92 92),(R u65 Z31 65)⟩,⟨Z1065,(R Z4804 u72 72),Z1065,Z1065⟩,⟨Z1851,Z5711,Z1851,Z1851⟩,⟨(R Z2679 u120 120),(R (R (R Z6981 u24 24) u64 64) u128 128),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z194,Z3866,(R Z7606 u40 40),Z194⟩,⟨Z1238,Z5317,Z1238,Z1238⟩,⟨(R u109 Z2121 109),Z6086,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2970,Z7105,Z2970,Z2970⟩⟩,⟨⟨(R u14 Z476 14),Z4313,(R Z7688 u92 92),(R u14 Z476 14)⟩,⟨Z1422,Z5433,Z1422,Z1422⟩,⟨(R u45 Z2299 45),(R Z6498 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),Z7217,(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z926,Z4519,(R (R Z7790 u64 64) u128 128),Z926⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5544,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6810 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3451,(R Z7338 u24 24),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R Z7546 u108 108),(R u65 Z64 65)⟩,⟨Z1122,(R Z4826 u72 72),Z1122,Z1122⟩,⟨(R u109 Z1906 109),Z5750,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,(R Z7016 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z263,(R Z3992 u72 72),(R (R Z7631 u64 64) u128 128),Z263⟩,⟨Z1304,Z5340,Z1304,Z1304⟩,⟨Z2180,Z6170,Z2180,Z2180⟩,⟨Z2991,(R Z7122 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z541 76),Z4346,(R (R (R (R Z7711 u40 40) u64 64) u92 92) u128 128),(R u76 Z541 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5455,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2330 45),(R Z6574 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u127 Z3254 127),(R (R Z7241 u92 92) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z957,Z4578,(R (R (R Z7817 u40 40) u64 64) u128 128),Z957⟩,⟨Z1733,Z5584,Z1733,Z1733⟩,⟨(R u113 Z2552 113),(R (R (R Z6838 u64 64) u92 92) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3495,Z7360,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3760,(R (R Z7571 u24 24) u108 108),(R u1 Z102 1)⟩,⟨Z1147,(R Z4847 u72 72),Z1147,Z1147⟩,⟨Z1965,Z5845,Z1965,Z1965⟩,⟨(R u56 Z2794 56),Z7054,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4013 u72 72),(R Z7647 u24 24),(R u15 Z308 15)⟩,⟨(R Z1355 u92 92),Z5368,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2211 u47 47),Z6274,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3030 127),Z7143,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨(R u14 Z689 14),Z4416,(R Z7734 u108 108),(R u14 Z689 14)⟩,⟨(R u29 Z1504 29),Z5488,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),Z6654,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3327,(R Z7273 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z991,Z4662,(R (R Z7848 u64 64) u128 128),Z991⟩,⟨Z1765,Z5615,Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R Z6863 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3542,(R Z7381 u108 108),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R (R Z7500 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1031,(R Z4789 u72 72),Z1031,Z1031⟩,⟨Z1828,Z5670,Z1828,Z1828⟩,⟨Z2652,(R Z6947 u24 24),Z2652,Z2652⟩⟩,⟨⟨(R Z162 u12 12),Z3835,Z7592,(R Z162 u12 12)⟩,⟨Z1190,(R Z4884 u72 72),Z1190,Z1190⟩,⟨(R (R Z2078 u72 72) u103 103),Z6030,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2947,Z7089,Z2947,Z2947⟩⟩,⟨⟨(R u1 Z408 1),(R Z4044 u72 72),(R (R Z7669 u24 24) u108 108),(R u1 Z408 1)⟩,⟨Z1404,Z5410,Z1404,Z1404⟩,⟨Z2248,Z6430,Z2248,Z2248⟩,⟨Z3067,(R Z7181 u108 108),Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4488,(R (R Z7769 u40 40) u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),Z5523,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),Z6773,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3399,(R Z7324 u40 40),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R Z7524 u108 108),(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),(R Z4810 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,Z5718,Z1860,Z1860⟩,⟨(R u113 Z2713 113),(R Z6989 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3875,(R Z7610 u40 40),(R u1 Z207 1)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5324,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2145,Z6114,Z2145,Z2145⟩,⟨Z2976,(R Z7109 u24 24),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z488 76),Z4322,(R Z7693 u92 92),(R u76 Z488 76)⟩,⟨Z1431,Z5438,Z1431,Z1431⟩,⟨(R u109 Z2313 109),(R Z6514 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,Z7221,Z3158,Z3158⟩⟩,⟨⟨Z931,Z4530,(R (R Z7798 u40 40) u108 108),Z931⟩,⟨Z1659,Z5553,Z1659,Z1659⟩,⟨(R u49 Z2523 49),(R (R Z6817 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3456,(R (R (R Z7342 u24 24) u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3726,Z7552,(R u65 Z68 65)⟩,⟨Z1133,(R Z4831 u72 72),Z1133,Z1133⟩,⟨Z1943,Z5769,Z1943,Z1943⟩,⟨Z2770,(R (R Z7026 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z283,(R Z3996 u72 72),(R (R (R Z7635 u24 24) u40 40) u92 92),Z283⟩,⟨Z1317,Z5347,Z1317,Z1317⟩,⟨(R Z2185 u108 108),(R Z6190 u92 92),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2995,Z7128,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z548 76),Z4352,(R (R Z7716 u92 92) u108 108),(R u76 Z548 76)⟩,⟨(R u93 Z1487 93),Z5461,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2335 45),(R (R Z6598 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7256 u64 64) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z967,Z4596,(R Z7821 u108 108),Z967⟩,⟨Z1737,Z5593,Z1737,Z1737⟩,⟨(R u113 Z2556 113),Z6842,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3503,Z7364,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R Z7575 u24 24),(R u65 Z116 65)⟩,⟨Z1165,(R Z4853 u72 72),Z1165,Z1165⟩,⟨Z1971,Z5935,Z1971,Z1971⟩,⟨(R (R Z2836 u103 103) u120 120),Z7058,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R Z4022 u72 72),(R (R Z7653 u24 24) u108 108),(R u39 (R u15 Z315 15) 39)⟩,⟨(R Z1359 u92 92),Z5375,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2230,(R Z6358 u92 92),Z2230,Z2230⟩,⟨Z3034,(R Z7147 u40 40),Z3034,Z3034⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4432,(R Z7742 u40 40),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5494,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),Z6682,(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,⟨Z3335,(R (R Z7282 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z998,Z4676,Z998,Z998⟩,⟨(R u39 Z1784 39),Z5635,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2603 113),Z6872,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3570,Z7386,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R (R Z7505 u24 24) u108 108),(R u65 Z23 65)⟩,⟨Z1038,(R Z4794 u72 72),Z1038,Z1038⟩,⟨Z1838,Z5688,Z1838,Z1838⟩,⟨Z2668,(R (R Z6958 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R Z166 u12 12),Z3848,(R Z7597 u40 40),(R Z166 u12 12)⟩,⟨Z1196,(R Z4891 u72 72),Z1196,Z1196⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6054 u24 24),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2958,(R Z7096 u92 92),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z441 65),Z4262,(R Z7676 u24 24),(R u65 Z441 65)⟩,⟨(R Z1409 u92 92),Z5422,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2256,(R Z6454 u24 24),Z2256,Z2256⟩,⟨(R Z3074 u64 64),(R Z7204 u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z897,Z4502,(R Z7774 u40 40),Z897⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5529,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2510 113),(R Z6794 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3413,Z7328,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R (R Z7530 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1095,(R Z4815 u72 72),Z1095,Z1095⟩,⟨Z1867,Z5723,Z1867,Z1867⟩,⟨Z2734,Z6996,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R Z7614 u108 108),(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),Z5329,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z6130,Z2156,Z2156⟩,⟨Z2983,(R Z7113 u24 24),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z501 76),Z4332,(R (R Z7698 u92 92) u108 108),(R u76 Z501 76)⟩,⟨(R Z1439 u12 12),Z5444,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2318 109),Z6534,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3183,(R (R Z7231 u24 24) u108 108),Z3183,Z3183⟩⟩,⟨⟨Z936,Z4543,(R (R (R (R Z7802 u40 40) u64 64) u108 108) u128 128),Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5567,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z6821 u24 24) u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3463,(R (R Z7346 u92 92) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7558,Z88⟩,⟨Z1137,(R Z4836 u72 72),Z1137,Z1137⟩,⟨Z1951,Z5781,Z1951,Z1951⟩,⟨Z2780,Z7040,Z2780,Z2780⟩⟩,⟨⟨(R Z296 u72 72),(R Z4002 u72 72),(R (R Z7639 u24 24) u92 92),(R Z296 u72 72)⟩,⟨Z1327,Z5356,Z1327,Z1327⟩,⟨Z2189,Z6218,Z2189,Z2189⟩,⟨Z2999,Z7133,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4364,(R Z7720 u92 92),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1493 93),Z5468,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6610 u40 40),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3318,Z7262,Z3318,Z3318⟩⟩,⟨⟨Z980,Z4610,(R Z7830 u108 108),Z980⟩,⟨Z1752,Z5601,Z1752,Z1752⟩,⟨Z2575,(R Z6848 u40 40),Z2575,Z2575⟩,⟨Z3517,Z7368,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R (R Z7580 u40 40) u92 92),(R u65 Z126 65)⟩,⟨(R Z1172 u24 24),(R Z4859 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1975,Z5978,Z1975,Z1975⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),Z7062,(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4026 u72 72),(R Z7657 u24 24),(R (R Z347 u72 72) u79 79)⟩,⟨Z1368,Z5383,Z1368,Z1368⟩,⟨Z2234,Z6378,Z2234,Z2234⟩,⟨(R u127 Z3042 127),(R Z7153 u108 108),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4446,(R (R (R Z7747 u40 40) u64 64) u128 128),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1528 93),Z5501,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R Z6719 u24 24),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3351,(R Z7308 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z1005,Z4688,Z1005,Z1005⟩,⟨Z1811,Z5644,Z1811,Z1811⟩,⟨(R u113 Z2613 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3585,(R (R Z7396 u64 64) u128 128),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R (R (R Z7511 u24 24) u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1042,(R Z4800 u72 72),Z1042,Z1042⟩,⟨Z1845,Z5700,Z1845,Z1845⟩,⟨(R Z2675 u120 120),(R (R Z6971 u24 24) u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u76 Z181 76),Z3856,Z7601,(R u76 Z181 76)⟩,⟨Z1200,(R Z4901 u72 72),Z1200,Z1200⟩,⟨(R u45 Z2095 45),(R Z6070 u40 40),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2965,(R Z7100 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z455,Z4288,(R (R (R Z7684 u24 24) u64 64) u128 128),Z455⟩,⟨Z1415,Z5428,Z1415,Z1415⟩,⟨(R Z2266 u12 12),(R Z6470 u24 24),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7210,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z907,Z4514,(R (R (R Z7781 u64 64) u108 108) u128 128),Z907⟩,⟨(R (R Z1628 u24 24) u64 64),Z5536,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2514 113),Z6801,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3424,(R Z7334 u24 24),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,Z7536,(R u1 Z44 1)⟩,⟨(R Z1116 u24 24),(R Z4820 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1871,Z5738,Z1871,Z1871⟩,⟨(R u56 Z2747 56),(R (R Z7009 u40 40) u108 108),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u14 Z255 14),(R Z3988 u72 72),Z7620,(R u14 Z255 14)⟩,⟨(R u93 Z1286 93),Z5334,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2170,Z6150,Z2170,Z2170⟩,⟨Z2987,(R Z7118 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z529 15),Z4342,(R (R (R Z7704 u64 64) u92 92) u128 128),(R u15 Z529 15)⟩,⟨(R u29 Z1473 29),Z5449,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z6550,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R (R Z7237 u24 24) u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z945,Z4556,(R (R (R Z7807 u40 40) u64 64) u128 128),Z945⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5574,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6826 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3488,Z7353,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,(R (R Z7567 u24 24) u92 92),(R u1 Z92 1)⟩,⟨Z1143,(R Z4842 u72 72),Z1143,Z1143⟩,⟨Z1961,Z5802,Z1961,Z1961⟩,⟨(R Z2784 u120 120),(R Z7045 u40 40),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z300,(R Z4009 u72 72),(R Z7643 u24 24),Z300⟩,⟨Z1343,Z5363,Z1343,Z1343⟩,⟨Z2199,(R Z6250 u92 92),Z2199,Z2199⟩,⟨Z3023,(R Z7138 u108 108),Z3023,Z3023⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4396,(R (R (R Z7729 u64 64) u92 92) u128 128),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1500,Z5475,Z1500,Z1500⟩,⟨(R u109 Z2360 109),(R Z6634 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3323,(R Z7267 u40 40),Z3323,Z3323⟩⟩,⟨⟨Z985,Z4616,Z7840,Z985⟩,⟨Z1760,Z5606,Z1760,Z1760⟩,⟨(R u49 Z2579 49),(R (R Z6856 u40 40) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3531,(R (R (R Z7376 u40 40) u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R Z7584 u92 92),(R u65 Z130 65)⟩,⟨Z1178,(R Z4865 u72 72),Z1178,Z1178⟩,⟨(R u39 Z1993 39),Z5994,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u49 Z2902 49),Z7066,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z4031 u72 72),(R (R Z7661 u24 24) u40 40),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1381,Z5388,Z1381,Z1381⟩,⟨(R Z2238 u108 108),(R (R Z6399 u64 64) u128 128),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3052,Z7168,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R (R (R Z827 u72 72) u78 78) u79 79) 80),Z4458,(R (R (R Z7753 u64 64) u108 108) u128 128),(R u80 (R (R (R Z827 u72 72) u78 78) u79 79) 80)⟩,⟨(R u93 Z1535 93),Z5512,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),(R Z6736 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3359,(R Z7313 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z1016,Z4704,Z1016,Z1016⟩,⟨Z1815,Z5656,Z1815,Z1815⟩,⟨(R u113 Z2617 113),(R Z6889 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3596,Z7491,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34478 ok34478)
