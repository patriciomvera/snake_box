import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s38217 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116557896908867) (lf 7969822184643240591382) (lf 57349)) (node (lf 1035927981061849222) (lf 116558702215196) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736550504854511682) (lf 14362001486) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781959) (lf 1071964473856475204) (lf 16577781959) (lf 16577781959))) (node (node (lf 2751537159) (lf 1008901984982138926) (lf 134153572876356) (lf 2751537159)) (node (lf 1071961176664260750) (lf 1080950780309930014) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430150867) (lf 747682759690207244) (lf 14430150867) (lf 14430150867)) (node (lf 134706416615636) (lf 1153002877594271752) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 79724123619464) (lf 810733704497758236) (lf 891803990382477350) (lf 79724123619464)) (node (lf 101717107859607) (lf 100067101294636) (lf 101717107859607) (lf 101717107859607)) (node (lf 794713) (lf 738675561106538518) (lf 794713) (lf 794713)) (node (lf 3162383) (lf 666609716033650700) (lf 3162383) (lf 3162383))) (node (node (lf 10330573028832359645192) (lf 1080980468466057300) (lf 8560181064089500958776) (lf 10330573028832359645192)) (node (lf 8389140541) (lf 105565196386356) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457315920) (lf 91269867372582) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457357) (lf 1153040261392826382) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335443) (lf 954870333855924252) (lf 1153052356557783062) (lf 1335443)) (node (lf 57728185999397) (lf 963857187447570462) (lf 57728185999397) (lf 57728185999397)) (node (lf 15637979273) (lf 1080981566635507798) (lf 15637979273) (lf 15637979273)) (node (lf 16175112397) (lf 1130538759688732742) (lf 16175112397) (lf 16175112397))) (node (node (lf 42334217805837) (lf 107215269249088) (lf 127557845188696) (lf 42334217805837)) (node (lf 11216124835161333661736) (lf 95665833492520) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 102762974726246480931749908) (lf 1130537656284774412) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986913369) (lf 135249057988616) (lf 7986913369) (lf 7986913369))) (node (node (lf 3557007381) (lf 94567664025640) (lf 1153030367398641702) (lf 3557007381)) (node (lf 4362543159) (lf 963864886579478572) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 11007123492) (lf 1810643) (lf 1810643)) (node (lf 3195173) (lf 9076870017950147264524) (lf 3195173) (lf 3195173))) (node (node (lf 103914386137229) (lf 7895918118056491204636) (lf 1153049060304551992) (lf 103914386137229)) (node (lf 4362592287) (lf 864791192335286326) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 1098969578946330662) (lf 1925349) (lf 1925349)) (node (lf 3359067) (lf 130851816718356) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074084997) (lf 95668450738216) (lf 108862791794726) (lf 11074084997)) (node (lf 26941055082509) (lf 8855220868584682405918) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 10402988040) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957436268774) (lf 1130534362850115672) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 95118293049477) (lf 13690830915) (lf 7305658340891777351716) (lf 95118293049477)) (node (lf 93091568025198314593222676) (lf 1008911876090232872) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254343) (lf 85221681266702) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056435) (lf 8781397851398063046664) (lf 2056435) (lf 2056435))) (node (node (lf 954862087519248516) (lf 954857688666898476) (lf 1107986671322202160) (lf 954862087519248516)) (node (lf 105565532897460) (lf 8265006131814288850990) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321741) (lf 2056272) (lf 6510321741) (lf 6510321741)) (node (lf 3522863) (lf 127552879132686) (lf 3522863) (lf 3522863))) (node (node (lf 8191210140077751713934) (lf 94568469331996) (lf 9076870049835984470086) (lf 8191210140077751713934)) (node (lf 1441187618913452080) (lf 954868679756595264) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047258181) (lf 127553751547952) (lf 7047258181) (lf 7047258181)) (node (lf 3228009) (lf 9003056024455457079316) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4764852231) (lf 783720904101576748) (lf 16509747248) (lf 4764852231)) (node (lf 25841409253391) (lf 918821190637289502) (lf 25841409253391) (lf 25841409253391)) (node (lf 61029271330887) (lf 972862740790706184) (lf 61029271330887) (lf 61029271330887)) (node (lf 17248952553) (lf 140754334629998) (lf 17248952553) (lf 17248952553))) (node (node (lf 87420906365067) (lf 14362001475) (lf 8560118002699601379364) (lf 87420906365067)) (node (lf 9002839869819446395028) (lf 14227767336) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 137998641790996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3219847) (lf 7969822176946659196936) (lf 3219847) (lf 3219847))) (node (node (lf 963857191810515078) (lf 12080775220) (lf 1044953867785797680) (lf 963857191810515078)) (node (lf 2056381) (lf 8265096203806836424750) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 1130494776941264932) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 1044913185855242254) (lf 3408193) (lf 3408193))) (node (node (lf 1026915284114751620) (lf 7896071240443822080028) (lf 9076897081329353392216) (lf 1026915284114751620)) (node (lf 1728707) (lf 12885917760) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 972878684984377400) (lf 7449944167) (lf 7449944167)) (node (lf 3375485) (lf 6125057705276382412822) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1106053) (lf 13087408252) (lf 8560181045397803286550) (lf 1106053)) (node (lf 22542605918217) (lf 8855446047466539712540) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503909063) (lf 16107044942) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 1130538759554515012) (lf 1908841) (lf 1908841))) (node (node (lf 79174032212100) (lf 13087653934) (lf 118760544075846) (lf 79174032212100)) (node (lf 35737416622125) (lf 918828887084204072) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 828747552983023628) (lf 14430134419) (lf 14430134419)) (node (lf 134705476960436) (lf 7969669054559328321544) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 1204243) (lf 1080949682140479516) (lf 1071947978161651750) (lf 1204243)) (node (lf 135801968418967) (lf 105564659515436) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101272277) (lf 828747553654112278) (lf 15101272277) (lf 15101272277)) (node (lf 3375389) (lf 101164465455116) (lf 3375389) (lf 3375389))) (node (node (lf 237595) (lf 1080987065535823968) (lf 972878680488017976) (lf 237595)) (node (lf 4094009373) (lf 12080234548) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564942040) (lf 882796796832153638) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3539279) (lf 82473304375316) (lf 3539279) (lf 3539279)))) (node (node (node (lf 872488965) (lf 107212853706780) (lf 101166076067876) (lf 872488965)) (node (lf 57727649128457) (lf 10603528222) (lf 57727649128457) (lf 57727649128457)) (node (lf 127556637982856) (lf 131956428636256) (lf 127556637982856) (lf 127556637982856)) (node (lf 131957100675276) (lf 127553751547984) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 86321394720907) (lf 12886237248) (lf 17181638744) (lf 86321394720907)) (node (lf 12148170899) (lf 918833285130780712) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 140754333827084) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986683961) (lf 7969732104954111623176) (lf 7986683961) (lf 7986683961))) (node (node (lf 99516339626131) (lf 105562780467240) (lf 1107976775717748774) (lf 99516339626131)) (node (lf 466999) (lf 1080958476891324460) (lf 466999) (lf 466999)) (node (lf 1827027) (lf 1269808) (lf 1827027) (lf 1827027)) (node (lf 3162407) (lf 82472901722126) (lf 3162407) (lf 3162407))) (node (node (lf 990895282651873420) (lf 783712100156768284) (lf 1153056756886061112) (lf 990895282651873420)) (node (lf 12953575607) (lf 1080963973643878454) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 140748629696550) (lf 1925351) (lf 1925351)) (node (lf 3539291) (lf 738671705970737172) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221601413) (lf 112161125400616) (lf 130853024677926) (lf 13221601413)) (node (lf 11068316686594672459788) (lf 7896017198347805163550) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13758980293) (lf 747682759421771784) (lf 13758980293) (lf 13758980293)) (node (lf 131957436235950) (lf 1130534363923857512) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 6346382602072256233604) (lf 117660831105102) (lf 9002758795676143108132) (lf 6346382602072256233604)) (node (lf 99517816152213) (lf 954875276826345512) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426781003799) (lf 1130534357884059662) (lf 65426781003799) (lf 65426781003799)) (node (lf 14020088513050675216444) (lf 828737101985349640) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5838921751) (lf 810743600102408238) (lf 1071964470836232240) (lf 5838921751)) (node (lf 12886417588) (lf 918829986730311726) (lf 12886417588) (lf 12886417588)) (node (lf 8389369941) (lf 16846225512) (lf 8389369941) (lf 8389369941)) (node (lf 3309873) (lf 6125057700878335901710) (lf 3309873) (lf 3309873))) (node (node (lf 1368227) (lf 783712105391308828) (lf 1108004263508508752) (lf 1368227)) (node (lf 1153027620231151800) (lf 105561438404672) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 134150821412912) (lf 6778560549) (lf 6778560549)) (node (lf 3244399) (lf 1153055654958497812) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9597689991) (lf 918841537910636588) (lf 12348686392) (lf 9597689991)) (node (lf 91277957943850287122169894) (lf 963857187447881758) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644899552838074382) (lf 1071941932593037320) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662547) (lf 630578719991365640) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938927759) (lf 15033983072) (lf 8560172045895129923620) (lf 96217938927759)) (node (lf 65424767508519) (lf 15033172008) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061472918) (lf 1130512368053829652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3482023) (lf 9076626821371245559816) (lf 3482023) (lf 3482023))) (node (node (lf 1543675913) (lf 954868683783176256) (lf 1071984262045827120) (lf 1543675913)) (node (lf 2056383) (lf 8855401021365870575662) (lf 2056383) (lf 2056383)) (node (lf 6376054863) (lf 882795697320525860) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 140747018207246) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 8855355975473992138780) (lf 1153056760107286632) (lf 30239724216359)) (node (lf 11953940565910645915652) (lf 7896161338824648720460) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927751) (lf 1071957876786708536) (lf 7449927751) (lf 7449927751)) (node (lf 3473789) (lf 9002749780780306956310) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1597573) (lf 89620666974236) (lf 9002983967960930648086) (lf 1597573)) (node (lf 57727649128487) (lf 131951865233436) (lf 57727649128487) (lf 57727649128487)) (node (lf 14564253893) (lf 117661971955796) (lf 14564253893) (lf 14564253893)) (node (lf 16175145189) (lf 138001997496390) (lf 16175145189) (lf 16175145189))) (node (node (lf 9597722763) (lf 13087703092) (lf 135253218738246) (lf 9597722763)) (node (lf 62126769446959) (lf 819750793317302312) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327135158341) (lf 1130512367516958732) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805995245751) (lf 9127198728) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14161191059) (lf 774706006990356510) (lf 7305739406784581795878) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 112161729380396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 85222218137622) (lf 761931) (lf 761931)) (node (lf 3490077) (lf 130851279847436) (lf 3490077) (lf 3490077))) (node (node (lf 1302683) (lf 1179772) (lf 140749837041720) (lf 1302683)) (node (lf 12953559213) (lf 117659824472116) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668568) (lf 91269867634726) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195219) (lf 90169885884436) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1409392645) (lf 107212987236382) (lf 118758262374436) (lf 1409392645)) (node (lf 3154468875) (lf 774706002561171486) (lf 3154468875) (lf 3154468875)) (node (lf 5302231115) (lf 10402881584) (lf 5302231115) (lf 5302231115)) (node (lf 128658162942124) (lf 134150821412944) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 112710479093899) (lf 954875276826345507) (lf 17181769832) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 12080021544) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 16845488142) (lf 134704470204565) (lf 134704470204565)) (node (lf 7047159865) (lf 9076536749378697986056) (lf 7047159865) (lf 7047159865))) (node (node (lf 117108525670533) (lf 117657408553000) (lf 9003056034351061729318) (lf 117108525670533)) (node (lf 3825639465) (lf 98967723868206) (lf 3825639465) (lf 3825639465)) (node (lf 1728715) (lf 13154607172) (lf 1728715) (lf 1728715)) (node (lf 3326247) (lf 9076473702282449567758) (lf 3326247) (lf 3326247))) (node (node (lf 10551960982613777399830) (lf 954848888546983964) (lf 8781695121958818873412) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 117659958689846) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 107762541953072) (lf 1990891) (lf 1990891)) (node (lf 3440993) (lf 7969822183543728963604) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7231862348606289805445) (lf 116561319460904) (lf 12348489776) (lf 7231862348606289805445)) (node (lf 12684992677) (lf 819741998834958366) (lf 12684992677) (lf 12684992677)) (node (lf 121509793800333) (lf 828747552714588168) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913457) (lf 1130538761970434152) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7527046286980775231620) (lf 1597518) (lf 882795691481890852) (lf 7527046286980775231620)) (node (lf 134702859493557) (lf 123151745400872) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038939215151126) (lf 140754333843470) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248944320) (lf 972852292208689160) (lf 17248944320) (lf 17248944320))) (node (node (lf 100615985488019) (lf 954858788178526254) (lf 1044943972181000240) (lf 100615985488019)) (node (lf 516147) (lf 112161863598126) (lf 516147) (lf 516147)) (node (lf 8389369885) (lf 16846323828) (lf 8389369885) (lf 8389369885)) (node (lf 3359031) (lf 7305658328797149446158) (lf 3359031) (lf 3359031))) (node (node (lf 29140078370853) (lf 810733703155580956) (lf 1108016358136594512) (lf 29140078370853)) (node (lf 140750441906360) (lf 954868682440998976) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638241445) (lf 17181138992) (lf 15638241445) (lf 15638241445)) (node (lf 3252619) (lf 101165136543766) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134610055) (lf 107213927448620) (lf 134152767569976) (lf 10134610055)) (node (lf 131403384971407) (lf 954849990743326750) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192781) (lf 1130538755527983112) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224480056519836713138) (lf 6789041405042750504968) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 711647915559436422) (lf 16107724912) (lf 8560262117887677497380) (lf 711647915559436422)) (node (lf 93696104703966975552176150) (lf 7084333445201925619756) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401685) (lf 1044920335634071572) (lf 5973401685) (lf 5973401685)) (node (lf 3211529) (lf 972852292208951304) (lf 3211529) (lf 3211529))) (node (node (lf 5972877321) (lf 954875280852942924) (lf 1108016358136594480) (lf 5972877321)) (node (lf 1400987) (lf 131953073193006) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 1044925283906158628) (lf 15101321375) (lf 15101321375)) (node (lf 3293509) (lf 8781478919489890746382) (lf 3293509) (lf 3293509))) (node (node (lf 88859811120682653817520134) (lf 1008892084881047580) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758931077) (lf 123158993305676) (lf 13758931077) (lf 13758931077)) (node (lf 6912794663) (lf 1130538758749208632) (lf 6912794663) (lf 6912794663)) (node (lf 10939924520) (lf 891795194289455126) (lf 10939924520) (lf 10939924520))))) (node (node (node (node (lf 1597575) (lf 864776894858919964) (lf 9076843001849941131286) (lf 1597575)) (node (lf 31339370061861) (lf 810734797835272222) (lf 31339370061861) (lf 31339370061861)) (node (lf 14564253833) (lf 1080980467123880020) (lf 14564253833) (lf 14564253833)) (node (lf 1925291) (lf 1071965573368102982) (lf 1925291) (lf 1925291))) (node (node (lf 13624270987) (lf 13087719478) (lf 15972810832) (lf 13624270987)) (node (lf 62126769446953) (lf 954858784151683112) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327135043605) (lf 1130531059214909452) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805928128694) (lf 9127460872) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 7748434236364146507923) (lf 918821195066474526) (lf 1153022670817132582) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1080958476085739564) (lf 1515577) (lf 1515577)) (node (lf 778267) (lf 1098963531296833558) (lf 778267) (lf 778267)) (node (lf 3440927) (lf 7969822179145682452492) (lf 3440927) (lf 3440927))) (node (node (lf 10478164980977407000588) (lf 6715326497336932417564) (lf 1153040264211398712) (lf 10478164980977407000588)) (node (lf 12684992669) (lf 12080611380) (lf 12684992669) (lf 12684992669)) (node (lf 827427) (lf 1044926383417786406) (lf 827427) (lf 827427)) (node (lf 3539285) (lf 108861583835156) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630683653) (lf 10603749406) (lf 135250937036836) (lf 4630683653)) (node (lf 11745452171) (lf 7084333437505344225310) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 1130480481410842632) (lf 13758980235) (lf 13758980235)) (node (lf 61030076637231) (lf 17181925456) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 112709673787525) (lf 963882483530252364) (lf 17181868148) (lf 112709673787525)) (node (lf 93089501971846011145191444) (lf 12214255656) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9002984002601856041108) (lf 828747553117241358) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693417238545760312) (lf 7305658325498614562824) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 954848892909928580) (lf 783720902826508332) (lf 891813885987192880) (lf 954848892909928580)) (node (lf 4362543145) (lf 100067235512366) (lf 4362543145) (lf 4362543145)) (node (lf 1663131) (lf 16845946950) (lf 1663131) (lf 1663131)) (node (lf 3359023) (lf 101164599672846) (lf 3359023) (lf 3359023))) (node (node (lf 855771350710796430) (lf 10469310492) (lf 9076770970644182138950) (lf 855771350710796430)) (node (lf 11806208975238779568176) (lf 918839882334961728) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 10402529328) (lf 1990819) (lf 1990819)) (node (lf 3539297) (lf 972858889278717972) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2617319431) (lf 131954482479144) (lf 14496235568) (lf 2617319431)) (node (lf 1433647) (lf 7896071241543333707806) (lf 1433647) (lf 1433647)) (node (lf 61028331806791) (lf 891797947497889800) (lf 61028331806791) (lf 61028331806791)) (node (lf 13577312605488242360368) (lf 1130537662861443182) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 43433863667727) (lf 116561319788628) (lf 1098968476816900132) (lf 43433863667727)) (node (lf 134702322458773) (lf 963886874261880872) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 738675560972320788) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303352131776) (lf 1107960283043069960) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 118208171532423) (lf 11678122030) (lf 127550328799280) (lf 118208171532423)) (node (lf 1564861) (lf 1080959575597367342) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 16846340214) (lf 14832804045) (lf 14832804045)) (node (lf 3359035) (lf 1153012773601722382) (lf 3359035) (lf 3359035))) (node (node (lf 88255274414894044026257412) (lf 100066027552796) (lf 140753998102608) (lf 88255274414894044026257412)) (node (lf 680003) (lf 1008911877969543232) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 891813891691561016) (lf 16443547845) (lf 16443547845)) (node (lf 3506553) (lf 127553416003606) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13355901063) (lf 810743601377476654) (lf 13153992772) (lf 13355901063)) (node (lf 131404458745999) (lf 117658348077086) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513271053890756686) (lf 1130484879725854732) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8389566517) (lf 6789068426640514777096) (lf 8389566517) (lf 8389566517))) (node (node (lf 783713206178758790) (lf 711654512695427100) (lf 9076870031144286797860) (lf 783713206178758790)) (node (lf 135802102669491) (lf 8264952087519248678956) (lf 135802102669491) (lf 135802102669491)) (node (lf 729175) (lf 1130537656821645332) (lf 729175) (lf 729175)) (node (lf 3522827) (lf 1153040260990173192) (lf 3522827) (lf 3522827))) (node (node (lf 5973155861) (lf 117657408553038) (lf 7969876246530466807864) (lf 5973155861)) (node (lf 1548349) (lf 100067638165556) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 1098968479434702884) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227975) (lf 9076689875064563744782) (lf 3227975) (lf 3227975))) (node (node (lf 127005338427527) (lf 7896161312436369653788) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111747289221) (lf 1080980466318344270) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 107762542051396) (lf 15638257831) (lf 15638257831)) (node (lf 107214061830190) (lf 1098960780235505686) (lf 107214061830190) (lf 107214061830190)))))) (node (node (node (node (node (lf 90117) (lf 117657408553027) (lf 9076626829067826954262) (lf 90117)) (node (lf 8486322024707295297670) (lf 8855401011470265925660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027664488512300269574) (lf 123153624596558) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781927) (lf 1098986071620747332) (lf 16577781927) (lf 16577781927))) (node (node (lf 1188972292462395396) (lf 95668451377198) (lf 135253084520516) (lf 1188972292462395396)) (node (lf 1071961176664227982) (lf 131951999451166) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309199059) (lf 1130494775330652172) (lf 16309199059) (lf 16309199059)) (node (lf 134706416615604) (lf 82472499068936) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9731948684) (lf 864776900026302492) (lf 91264834207782) (lf 9731948684)) (node (lf 135802102669479) (lf 7896071249239915102252) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509781) (lf 747682760361295894) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244303) (lf 82472767504396) (lf 3244303) (lf 3244303))) (node (node (lf 1261056277933637640) (lf 116557897236564) (lf 8781541992974418231352) (lf 1261056277933637640)) (node (lf 4094074925) (lf 918833285265195060) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401323098192) (lf 137999849750566) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3490125) (lf 1153049057485979662) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597587) (lf 963856087936163868) (lf 1153056754604359702) (lf 1597587)) (node (lf 57727112224777) (lf 1008893184392364062) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638143113) (lf 131955757547606) (lf 15638143113) (lf 15638143113)) (node (lf 16175112365) (lf 140754334302278) (lf 16175112365) (lf 16175112365))) (node (node (lf 9887652997285959254020) (lf 954868679756505152) (lf 130856380121176) (lf 9887652997285959254020)) (node (lf 1466419) (lf 11677319208) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 1107970729880502284) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986913337) (lf 17180983304) (lf 7986913337) (lf 7986913337))) (node (node (lf 5704491029) (lf 95667175669800) (lf 972868784883367974) (lf 5704491029)) (node (lf 4362543159) (lf 117659287601196) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 16845668388) (lf 1810635) (lf 1810635)) (node (lf 3227941) (lf 1153055654421626892) (lf 3227941) (lf 3227941))) (node (node (lf 846763051944411276) (lf 8855148809891132719132) (lf 9076870042139403075640) (lf 846763051944411276)) (node (lf 4228309039) (lf 105565330604086) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 1130537658029604902) (lf 1990885) (lf 1990885)) (node (lf 3391835) (lf 134150351650836) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221568645) (lf 107214061027368) (lf 11140726822) (lf 13221568645)) (node (lf 11068316686594672508964) (lf 783713204902936606) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 44535388921869) (lf 16845438984) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317913796782) (lf 1130537661385048152) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112710479093893) (lf 13691805772) (lf 7969741127546529169444) (lf 112710479093893)) (node (lf 101716973740197) (lf 1080969471201902632) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 972862741193359374) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056427) (lf 9002758780282980319240) (lf 2056427) (lf 2056427))) (node (node (lf 1237015) (lf 1080958478233501740) (lf 140749836845104) (lf 1237015)) (node (lf 105565532897460) (lf 8855301942174068244526) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389402717) (lf 14496235547) (lf 8389402717) (lf 8389402717)) (node (lf 3178801) (lf 130851414065166) (lf 3178801) (lf 3178801))) (node (node (lf 303139) (lf 6715398554930970476572) (lf 1153052359779008582) (lf 303139)) (node (lf 141300197744825) (lf 963875879145553984) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258149) (lf 138004279394352) (lf 7047258149) (lf 7047258149)) (node (lf 3309929) (lf 1153049057888632852) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2617434119) (lf 810742501865848876) (lf 2097200) (lf 2617434119)) (node (lf 34637770711055) (lf 918821193724297246) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028197523471) (lf 1130522262853320712) (lf 61028197523471) (lf 61028197523471)) (node (lf 140753663541480) (lf 1130538762775740532) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 96216999387275) (lf 14362894422) (lf 8781478931584518651940) (lf 96216999387275)) (node (lf 9002857884217955877012) (lf 1080981565829988392) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 828747553519894548) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3350935) (lf 8560117987306438590472) (lf 3350935) (lf 3350935))) (node (node (lf 963870386419851410) (lf 864791193677463606) (lf 1071975465952673840) (lf 963870386419851410)) (node (lf 1564851) (lf 8855392014166615818286) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 90170355744804) (lf 6510338135) (lf 6510338135)) (node (lf 3440961) (lf 1071934784022118414) (lf 3440961) (lf 3440961))) (node (node (lf 1026919682161262724) (lf 8855301932278463594524) (lf 1153056759033544792) (lf 1026919682161262724)) (node (lf 1613893) (lf 1080976068271784012) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 1130522266074546232) (lf 7986815079) (lf 7986815079)) (node (lf 3391869) (lf 738672805482364950) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138821) (lf 1335440) (lf 972859988790345750) (lf 1138821)) (node (lf 57727112241189) (lf 1008892086760243228) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430036103) (lf 1015886) (lf 14430036103) (lf 14430036103)) (node (lf 7584161833) (lf 140750642962500) (lf 7584161833) (lf 7584161833))) (node (node (lf 1138699) (lf 954862082686738484) (lf 127556637229126) (lf 1138699)) (node (lf 62125695688749) (lf 94563234840616) (lf 62125695688749) (lf 62125695688749)) (node (lf 16309182611) (lf 1130504670935449612) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 1153003977105915912) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 85771571658780) (lf 1098969576328527910) (lf 1543675923)) (node (lf 135801968320663) (lf 918828887218683948) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687700) (lf 882790749182656534) (lf 123159866687700) (lf 123159866687700)) (node (lf 3391773) (lf 108861046964236) (lf 3391773) (lf 3391773))) (node (node (lf 253979) (lf 15033565280) (lf 1044936275599687736) (lf 253979)) (node (lf 8389107757) (lf 8265096207105371308084) (lf 8389107757) (lf 8389107757)) (node (lf 123709958095064) (lf 1130511269750145062) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178833) (lf 6789077440436839301140) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409359877) (lf 10940022812) (lf 107763145932836) (lf 1409359877)) (node (lf 57728185999369) (lf 6420241643651337650206) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044953874094915720) (lf 15033401440) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 131957100675244) (lf 138004279394384) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 95117487743115) (lf 12885450816) (lf 130857453863016) (lf 95117487743115)) (node (lf 16308936883) (lf 954862082686615592) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771141) (lf 698139315632504846) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852597337) (lf 8560027915313891016712) (lf 7852597337) (lf 7852597337))) (node (node (lf 117108525670547) (lf 112159850332200) (lf 140748629082150) (lf 117108525670547)) (node (lf 35737953542185) (lf 131952938975276) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827019) (lf 2056240) (lf 1827019) (lf 1827019)) (node (lf 3211559) (lf 675618012652552206) (lf 3211559) (lf 3211559))) (node (node (lf 8117414155484147122316) (lf 810733698323644444) (lf 972885277557784644) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 12214452278) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 140754334040102) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 81369229557780) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 112163272884264) (lf 134151559610406) (lf 11074183301)) (node (lf 95119232770189) (lf 810734802667208734) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1130494775062216712) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 1099005862830047336) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7526974222789667537028) (lf 131954482479182) (lf 9076545771971115532324) (lf 7526974222789667537028)) (node (lf 134702322573461) (lf 1008918473160097832) (lf 134702322573461) (lf 134702322573461)) (node (lf 52232641372183) (lf 1098963530759962638) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711436586065559612) (lf 882780298319101960) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 30238650327059) (lf 864786795630952494) (lf 1107993268392067120) (lf 30238650327059)) (node (lf 516157) (lf 7822338317239982850094) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 15973179502) (lf 6241820701) (lf 6241820701)) (node (lf 3391797) (lf 7305649321597894688782) (lf 3391797) (lf 3391797))) (node (node (lf 1400995) (lf 95667980976156) (lf 140751984590928) (lf 1400995)) (node (lf 1153027620231151800) (lf 12885540928) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908965) (lf 138005084799024) (lf 1908965) (lf 1908965)) (node (lf 3408241) (lf 1153056754470141972) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10134560903) (lf 94568939372588) (lf 118759604551736) (lf 10134560903)) (node (lf 91277957943850287122169870) (lf 1080950779504345118) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412365) (lf 1130534357481406472) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 78074452492296) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911371) (lf 131952335093872) (lf 9002893903664964468772) (lf 96217938911371)) (node (lf 65424633159703) (lf 131949717749800) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 85222083919892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3514795) (lf 1153022668803866632) (lf 3514795) (lf 3514795))) (node (node (lf 3825393685) (lf 1080969473349779520) (lf 1099005860212703280) (lf 3825393685)) (node (lf 1466539) (lf 117659421818926) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 891802896575283236) (lf 6376054815) (lf 6376054815)) (node (lf 3178821) (lf 7305739393590442262542) (lf 3178821) (lf 3178821))) (node (node (lf 88858040197222780681601030) (lf 918820094212669468) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115943859833552900) (lf 954875279510765644) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 1130534360702631992) (lf 7449927719) (lf 7449927719)) (node (lf 3506557) (lf 747680004737122326) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138823) (lf 107212853018652) (lf 9076770944255903072278) (lf 1138823)) (node (lf 31338833174537) (lf 10469998620) (lf 31338833174537) (lf 31338833174537)) (node (lf 15637995717) (lf 8855446078252865290324) (lf 15637995717) (lf 15637995717)) (node (lf 131957033582820) (lf 1130522267014070342) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11476770955) (lf 100060793061411) (lf 17181491270) (lf 11476770955)) (node (lf 35737416605737) (lf 864786790262095912) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327403610181) (lf 85221547048972) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805189939383) (lf 101164197019656) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12013723795) (lf 783713206245113886) (lf 8560118003799113007142) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 954857684640317484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 1044920335768289302) (lf 778323) (lf 778323)) (node (lf 3522845) (lf 135249326424076) (lf 3522845) (lf 3522845))) (node (node (lf 1269907) (lf 711654505716105244) (lf 8560262128882793775160) (lf 1269907)) (node (lf 12953559197) (lf 1008905280899776564) (lf 12953559197) (lf 12953559197)) (node (lf 140752589652184) (lf 137999850012710) (lf 140752589652184) (lf 140752589652184)) (node (lf 3375445) (lf 9932505108) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483134469) (lf 107212987547678) (lf 127554355527716) (lf 2483134469)) (node (lf 11745468587) (lf 8855211861385427648542) (lf 11745468587) (lf 11745468587)) (node (lf 5167996939) (lf 10402881616) (lf 5167996939) (lf 5167996939)) (node (lf 131956697825452) (lf 138005084799056) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 112711552835723) (lf 954875276826345539) (lf 135255903092846) (lf 112711552835723)) (node (lf 1482805) (lf 864791188308672552) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 738675560569667598) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693418338862825528) (lf 1153011673687425032) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 117110136348821) (lf 131951059927080) (lf 1153049059096592422) (lf 117110136348821)) (node (lf 3825639465) (lf 7896026214343152943150) (lf 3825639465) (lf 3825639465)) (node (lf 2056403) (lf 16845930564) (lf 2056403) (lf 2056403)) (node (lf 3375405) (lf 90169483231246) (lf 3375405) (lf 3375405))) (node (node (lf 10551960982613777399822) (lf 1008892084880736284) (lf 1153049061109858372) (lf 10551960982613777399822)) (node (lf 12819226783) (lf 123157516910646) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 138001863180336) (lf 1925315) (lf 1925315)) (node (lf 3473761) (lf 9002839851673342902292) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1105927) (lf 117660831105064) (lf 13153894448) (lf 1105927)) (node (lf 11611185293) (lf 8855256897381701435422) (lf 11611185293) (lf 11611185293)) (node (lf 13758931085) (lf 1130504670667014152) (lf 13758931085) (lf 13758931085)) (node (lf 62129856716849) (lf 140753058881640) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7527046286980976582788) (lf 963886874261880899) (lf 972867685371478052) (lf 7527046286980976582788)) (node (lf 101716973625493) (lf 131948912164904) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 698140415546802196) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248813248) (lf 1044909887320358920) (lf 17248813248) (lf 17248813248))) (node (node (lf 118208171532435) (lf 963865987433283630) (lf 1107994367903711280) (lf 118208171532435)) (node (lf 516139) (lf 954858784151945262) (lf 516139) (lf 516139)) (node (lf 15101305045) (lf 16509747227) (lf 15101305045) (lf 15101305045)) (node (lf 3408183) (lf 747675608838094862) (lf 3408183) (lf 3408183))) (node (node (lf 88253503491431971867082756) (lf 98966515908636) (lf 140753461166160) (lf 88253503491431971867082756)) (node (lf 565315) (lf 116561118134336) (lf 565315) (lf 565315)) (node (lf 2007269) (lf 17181925424) (lf 2007269) (lf 2007269)) (node (lf 3408249) (lf 108861718052886) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11208351879) (lf 11544059948) (lf 135252279214136) (lf 11208351879)) (node (lf 105015105872015) (lf 116558836432926) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396716473473078771788) (lf 140747891343368) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2007157) (lf 8559928836122088685576) (lf 2007157) (lf 2007157))) (node (node (lf 783705509597364358) (lf 1335420) (lf 8781695104366632828964) (lf 783705509597364358)) (node (lf 93696104730989123407757334) (lf 783720898397323308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401685) (lf 1130531059751780372) (lf 5973401685) (lf 5973401685)) (node (lf 3227913) (lf 1044909887320621064) (lf 3227913) (lf 3227913))) (node (node (lf 5973155863) (lf 112159850725452) (lf 140753461166128) (lf 5973155863)) (node (lf 2056363) (lf 11677958190) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 1130531060825522212) (lf 14967038111) (lf 14967038111)) (node (lf 3342661) (lf 1153022669206519822) (lf 3342661) (lf 3342661))) (node (node (lf 88859811120685952352403462) (lf 1080949679992717340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369674949) (lf 1080976069077368908) (lf 15369674949) (lf 15369674949)) (node (lf 16040927463) (lf 140749837656120) (lf 16040927463) (lf 16040927463)) (node (lf 13087408168) (lf 82468741185558) (lf 13087408168) (lf 13087408168))))) (node (node (node (node (lf 1204363) (lf 918841536836894748) (lf 1153049058022850582) (lf 1204363)) (node (lf 26940786647049) (lf 819741997224230942) (lf 26940786647049) (lf 26940786647049)) (node (lf 15637995657) (lf 131955623329876) (lf 15637995657) (lf 15637995657)) (node (lf 16175161549) (lf 1130534361642156102) (lf 16175161549) (lf 16175161549))) (node (node (lf 7453250302387237781643) (lf 918839882200670272) (lf 16375513168) (lf 7453250302387237781643)) (node (lf 11216124826914795126824) (lf 963865983540641832) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 102762974726248130400632900) (lf 1071941932861472780) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1112522164304265398) (lf 118756383326216) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1220629) (lf 954849992085504030) (lf 8560172046994641551398) (lf 1220629)) (node (lf 3825655861) (lf 11543363628) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 1130537656955863062) (lf 680011) (lf 680011)) (node (lf 3473695) (lf 1153022669072302092) (lf 3473695) (lf 3473695))) (node (node (lf 10478164998020038606868) (lf 7084261378811794538524) (lf 8781695115361749106744) (lf 10478164998020038606868)) (node (lf 1564735) (lf 7822284278442500816950) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 1130531060959739942) (lf 843843) (lf 843843)) (node (lf 3408215) (lf 9932767252) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630814725) (lf 13087522846) (lf 17181212708) (lf 4630814725)) (node (lf 15772016811) (lf 7527055295275178770462) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 698136016694919176) (lf 15772246155) (lf 15772246155)) (node (lf 110620845065368920025317422) (lf 1044953871208480856) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95118293082253) (lf 1080976068271767587) (lf 17181884534) (lf 95118293082253)) (node (lf 93091568025198314593337380) (lf 105558351282216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002017000365523092) (lf 882790748645785614) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1024123) (lf 747672310303211528) (lf 1024123) (lf 1024123))) (node (node (lf 954862087519248530) (lf 864785696119324716) (lf 101160438923312) (lf 954862087519248530)) (node (lf 532537) (lf 7527136368864564609070) (lf 532537) (lf 532537)) (node (lf 9224371956932425629850) (lf 655387) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408175) (lf 108861181181966) (lf 3408175) (lf 3408175))) (node (node (lf 999886538786652302) (lf 6420241642551826022428) (lf 1153040265150922822) (lf 999886538786652302)) (node (lf 1441187619047702584) (lf 8855355995265201438784) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 16844980272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162467) (lf 1098959680724140052) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4764803079) (lf 10939760680) (lf 15570108464) (lf 4764803079)) (node (lf 26941189316623) (lf 8855301933377975222302) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523106831) (lf 1130512367248523272) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194345) (lf 1108016360619688046) (lf 16175194345) (lf 16175194345))) (node (node (lf 9961448981879698046982) (lf 14227767363) (lf 1107975676205858852) (lf 9961448981879698046982)) (node (lf 6936804533563976614036) (lf 1008922871206674472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 747682760227078164) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162371) (lf 140746615554056) (lf 3162371) (lf 3162371))) (node (node (lf 118209782210711) (lf 864790094165835828) (lf 134148203872304) (lf 118209782210711)) (node (lf 1548467) (lf 95665833754670) (lf 1548467) (lf 1548467)) (node (lf 14832803997) (lf 2097307) (lf 14832803997) (lf 14832803997)) (node (lf 3473723) (lf 882783596853985294) (lf 3473723) (lf 3473723))) (node (node (lf 99517413499013) (lf 7527136358968959959068) (lf 9003056061838852423768) (lf 99517413499013)) (node (lf 1614019) (lf 123158187999296) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 1130512370469748792) (lf 16443547813) (lf 16443547813)) (node (lf 3539321) (lf 130851950936086) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13356032135) (lf 918829992434565166) (lf 118760409858116) (lf 13356032135)) (node (lf 855780147877691534) (lf 8855446048566051340318) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513271053890756684) (lf 698140415009931276) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 7852433461) (lf 666607517010395144) (lf 7852433461) (lf 7852433461))) (node (node (lf 79724190736521) (lf 85771570970652) (lf 1153055656032239652) (lf 79724190736521)) (node (lf 105015777091751) (lf 810742499248603180) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 1130538756333289492) (lf 6510288981) (lf 6510288981)) (node (lf 3178765) (lf 9003056017858387312648) (lf 3178765) (lf 3178765))) (node (node (lf 5973155849) (lf 131951059927118) (lf 1153029269094957112) (lf 5973155849)) (node (lf 4362575925) (lf 7822284277342989189172) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600517712) (lf 1130537657895387172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293511) (lf 972855590743834638) (lf 3293511) (lf 3293511))) (node (node (lf 819750800901554310) (lf 8265096193911231774748) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670172895966150788) (lf 116556554731598) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 972885282054144068) (lf 16577847527) (lf 16577847527)) (node (lf 112163273441356) (lf 1107967979624464406) (lf 112163273441356) (lf 112163273441356)))))) (node (node (node (node (node (lf 90119) (lf 131952335257712) (lf 1153022669743390742) (lf 90119)) (node (lf 26940786663461) (lf 963856090486456348) (lf 26940786663461) (lf 26940786663461)) (node (lf 12027736546106338197510) (lf 15033172046) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 1130537660042870852) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731907719) (lf 11678277678) (lf 17181474884) (lf 9731907719)) (node (lf 8781505959233624260750) (lf 10604216350) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 85221546786828) (lf 14295916691) (lf 14295916691)) (node (lf 134706416484532) (lf 6789077433839769534472) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 9731948680) (lf 85771571281948) (lf 972868784883105830) (lf 9731948680)) (node (lf 135802102669463) (lf 8265006130714777223212) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384981) (lf 1130494776001740822) (lf 14564384981) (lf 14564384981)) (node (lf 3408153) (lf 91268860657676) (lf 3408153) (lf 3408153))) (node (node (lf 1261056277933621256) (lf 14228258900) (lf 9076689898154307928120) (lf 1261056277933621256)) (node (lf 4094074909) (lf 918833288352202804) (lf 4094074909) (lf 4094074909)) (node (lf 141302345490649) (lf 828753601303609382) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359055) (lf 1153052356020912142) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7158066364012550996100) (lf 1008913529384468508) (lf 91270471270436) (lf 7158066364012550996100)) (node (lf 31339370061833) (lf 1080950779504033822) (lf 31339370061833) (lf 31339370061833)) (node (lf 127557845958852) (lf 14362312790) (lf 127557845958852) (lf 127557845958852)) (node (lf 16174915757) (lf 118757658394704) (lf 16174915757) (lf 16174915757))) (node (node (lf 9887797121270128132100) (lf 963875879145463872) (lf 134154915053656) (lf 9887797121270128132100)) (node (lf 3691421747) (lf 819754091852234792) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530389) (lf 1130538755796418572) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986815065) (lf 738665108900970504) (lf 7986815065) (lf 7986815065))) (node (node (lf 5704687637) (lf 98965710602280) (lf 1044926379995037734) (lf 5704687637)) (node (lf 3825655849) (lf 1008900882853265452) (lf 3825655849) (lf 3825655849)) (node (lf 2056413) (lf 11141341222) (lf 2056413) (lf 2056413)) (node (lf 3309861) (lf 9002677718788222386190) (lf 3309861) (lf 3309861))) (node (node (lf 990878240020267148) (lf 711654511353249820) (lf 9076897063737167347768) (lf 990878240020267148)) (node (lf 4228309023) (lf 112162400469046) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 1107976778201088038) (lf 1876163) (lf 1876163)) (node (lf 3440987) (lf 135249863294996) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000375941) (lf 98966985670696) (lf 118758396592166) (lf 10000375941)) (node (lf 11068262641749675245580) (lf 95668115193886) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388872717) (lf 738675560167014408) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080995317913796782) (lf 1130538760896692312) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112711552835717) (lf 116561319460942) (lf 8560036937906308562980) (lf 112711552835717)) (node (lf 101716973740181) (lf 12885426216) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254295) (lf 1044920335231418382) (lf 65426915254295) (lf 65426915254295)) (node (lf 1711436586065756252) (lf 9076545756577952743432) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 3691241495) (lf 94567664681004) (lf 107757508788272) (lf 3691241495)) (node (lf 12416630964) (lf 864786794288775214) (lf 12416630964) (lf 12416630964)) (node (lf 6510321693) (lf 14496784472) (lf 6510321693) (lf 6510321693)) (node (lf 3211569) (lf 135249460641806) (lf 3211569) (lf 3211569))) (node (node (lf 319523) (lf 7084333436405832597532) (lf 1044953867785797712) (lf 319523)) (node (lf 141300197728441) (lf 1008911876090347584) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 130852286480432) (lf 7852564549) (lf 7852564549)) (node (lf 3342697) (lf 9003083046053221351444) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4764917767) (lf 864785690951942188) (lf 107764488110136) (lf 4764917767)) (node (lf 61026049777679) (lf 112160789856286) (lf 61026049777679) (lf 61026049777679)) (node (lf 100948774286038799349235726) (lf 1044920334828765192) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852679251) (lf 140754334679156) (lf 7852679251) (lf 7852679251))) (node (node (lf 87420906365063) (lf 123156242071648) (lf 9002839860469435924516) (lf 87420906365063)) (node (lf 9002857885867424645268) (lf 14362001448) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 882790749048438804) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3416479) (lf 8781478916191355863048) (lf 3416479) (lf 3416479))) (node (node (lf 963870385950048390) (lf 100065222443062) (lf 1108004263508508720) (lf 963870385950048390)) (node (lf 1564843) (lf 954858786836348974) (lf 1564843) (lf 1564843)) (node (lf 6510338127) (lf 137999715532836) (lf 6510338127) (lf 6510338127)) (node (lf 3506497) (lf 1098956382188994574) (lf 3506497) (lf 3506497))) (node (node (lf 8412526040113556504708) (lf 864776898684125212) (lf 9076870068527682142312) (lf 8412526040113556504708)) (node (lf 11953868503918561476612) (lf 112158508171340) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274567) (lf 1044936279022436408) (lf 7047274567) (lf 7047274567)) (node (lf 3416479) (lf 7231862349700968775702) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 1179715) (lf 1107967979624726550) (lf 1204357)) (node (lf 31339370061863) (lf 123155772080156) (lf 31339370061863) (lf 31339370061863)) (node (lf 15503777927) (lf 8855401042256591503444) (lf 15503777927) (lf 15503777927)) (node (lf 13282160193960349040680) (lf 140754334285892) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1006739467) (lf 12080930868) (lf 130855172161606) (lf 1006739467)) (node (lf 35737416622121) (lf 1008900880973791272) (lf 35737416622121) (lf 35737416622121)) (node (lf 8929188018558074372242) (lf 882790748511567884) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986667575) (lf 90169080578056) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 10470162460) (lf 1107976775717486630) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 7896125292435443646508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 891797948437413910) (lf 778333) (lf 778333)) (node (lf 3440925) (lf 118756651761676) (lf 3440925) (lf 3440925))) (node (node (lf 221195) (lf 131951060025456) (lf 1071957873766563896) (lf 221195)) (node (lf 8389107741) (lf 954862085371232308) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564942040) (lf 891803996086911014) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211601) (lf 675621313334919188) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483101701) (lf 10469531676) (lf 108862657576996) (lf 2483101701)) (node (lf 1400875) (lf 6641602572536254922782) (lf 1400875) (lf 1400875)) (node (lf 127557845958792) (lf 16107143280) (lf 127557845958792) (lf 127557845958792)) (node (lf 1080992568731861164) (lf 130852286480464) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 112709673787531) (lf 112161125417036) (lf 134155988795496) (lf 112709673787531)) (node (lf 12282388627) (lf 1008905279020367912) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 698140415144149006) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852597305) (lf 8781388844198808289288) (lf 7852597305) (lf 7852597305))) (node (node (lf 117110136283283) (lf 9664315432) (lf 8560262118987189125158) (lf 117110136283283)) (node (lf 4362543157) (lf 11543740460) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 12349300792) (lf 2056415) (lf 2056415)) (node (lf 3227943) (lf 7305586271203111387150) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 864776894657396764) (lf 1098986069003206724) (lf 1302559)) (node (lf 12953575583) (lf 8265096208204882935862) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 101165472088112) (lf 1892547) (lf 1892547)) (node (lf 3375457) (lf 1098959680723877908) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221666949) (lf 10939383848) (lf 135251071254566) (lf 13221666949)) (node (lf 11611234469) (lf 98966650126366) (lf 11611234469) (lf 11611234469)) (node (lf 13758980237) (lf 85221278351368) (lf 13758980237) (lf 13758980237)) (node (lf 1974385) (lf 1130537662458789992) (lf 1974385) (lf 1974385))) (node (node (lf 7527046280383705464964) (lf 13087244366) (lf 1153012775078117412) (lf 7527046280383705464964)) (node (lf 103916265447589) (lf 13690830888) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 1107970730014720014) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419248833) (lf 891787497708060680) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 47830836371475) (lf 918829991159496750) (lf 140750642249776) (lf 47830836371475)) (node (lf 499763) (lf 7896125293534955274286) (lf 499763) (lf 499763)) (node (lf 8389369933) (lf 16846274670) (lf 8389369933) (lf 8389369933)) (node (lf 3424565) (lf 8781388847497343172622) (lf 3424565) (lf 3424565))) (node (node (lf 1466531) (lf 7084360458003596869660) (lf 1099005860212703312) (lf 1466531)) (node (lf 140750441922748) (lf 8265096213702441074752) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443580645) (lf 135250333057072) (lf 16443580645) (lf 16443580645)) (node (lf 3457393) (lf 90170020102166) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11208302727) (lf 963877534184423468) (lf 127555697705016) (lf 11208302727)) (node (lf 96218744414351) (lf 86869740732446) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434573) (lf 1130537656016338952) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577880275) (lf 6124958618387998687240) (lf 16577880275) (lf 16577880275))) (node (node (lf 96217938911367) (lf 131954482577520) (lf 9076680879959936892964) (lf 96217938911367)) (node (lf 93694038668630720082395158) (lf 16107044904) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 137998642053140) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 882780299124572168) (lf 3547567) (lf 3547567))) (node (node (lf 5972877333) (lf 12886081600) (lf 1108013059601662000) (lf 5972877333)) (node (lf 1466523) (lf 1008901982364893230) (lf 1466523) (lf 1466523)) (node (lf 6375989279) (lf 1130512369127571492) (lf 6375989279) (lf 6375989279)) (node (lf 3195205) (lf 828740402130911246) (lf 3195205) (lf 3195205))) (node (node (lf 88859811120685952419553314) (lf 112160655638556) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14295867589) (lf 116561923440716) (lf 14295867589) (lf 14295867589)) (node (lf 7986798663) (lf 1098979474550980664) (lf 7986798663) (lf 7986798663)) (node (lf 3539325) (lf 7305658333195195957270) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204359) (lf 878296495806578716) (lf 1153040261929697302) (lf 1204359)) (node (lf 57728185999399) (lf 774706000279437342) (lf 57728185999399) (lf 57728185999399)) (node (lf 13356277897) (lf 1008922873085821012) (lf 13356277897) (lf 13356277897)) (node (lf 1958123) (lf 1044943975603830854) (lf 1958123) (lf 1958123))) (node (node (lf 13624254603) (lf 12215148598) (lf 14496235600) (lf 13624254603)) (node (lf 62125695672361) (lf 918829986595848232) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972254741) (lf 972862741059141644) (lf 48933972254741) (lf 48933972254741)) (node (lf 135805928259798) (lf 107761266884616) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 14161207443) (lf 819742003264143390) (lf 8781478932684030279718) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 963864884029276204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 1071941933532561430) (lf 778315) (lf 778315)) (node (lf 3359007) (lf 17181016076) (lf 3359007) (lf 3359007))) (node (node (lf 1269899) (lf 6346391615862070296604) (lf 9002983986652628320312) (lf 1269899)) (node (lf 12685058221) (lf 123157382692916) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 972868789379727398) (lf 843877) (lf 843877)) (node (lf 3391829) (lf 101165002326036) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 89620801880094) (lf 130852890460196) (lf 4630618117)) (node (lf 11611234443) (lf 774706005648179230) (lf 11611234443) (lf 11611234443)) (node (lf 5302214667) (lf 130852286586990) (lf 5302214667) (lf 5302214667)) (node (lf 1957999) (lf 135250333057104) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720901) (lf 954875284275494988) (lf 17181818990) (lf 86321394720901)) (node (lf 31339638464533) (lf 963870381587218472) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 747682759824424974) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1693418338862694456) (lf 747672308155727880) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 117110136283269) (lf 9664692264) (lf 1153052357631524902) (lf 117110136283269)) (node (lf 466997) (lf 8264961095818015064110) (lf 466997) (lf 466997)) (node (lf 1728667) (lf 13288128539) (lf 1728667) (lf 1728667)) (node (lf 3391789) (lf 91268994875406) (lf 3391789) (lf 3391789))) (node (node (lf 86441664369572064459407374) (lf 1080949679992406044) (lf 8560262136579375169606) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 131953610063926) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 108862053597232) (lf 1925283) (lf 1925283)) (node (lf 3490145) (lf 1153022669609173012) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1006706695) (lf 123158389325864) (lf 13288128560) (lf 1006706695)) (node (lf 12684992653) (lf 100066161770526) (lf 12684992653) (lf 12684992653)) (node (lf 14832738445) (lf 882790748243132424) (lf 14832738445) (lf 14832738445)) (node (lf 62129454063665) (lf 140754334580840) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 963886881576763476) (lf 1044925280483147812) (lf 1171471)) (node (lf 134702591025317) (lf 8322138152) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 10403086356) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303352131776) (lf 1071931485487235080) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 118209782145171) (lf 1080959577745129518) (lf 140750776483888) (lf 118209782145171)) (node (lf 417835) (lf 963865983540903982) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 16510050422) (lf 15101305037) (lf 15101305037)) (node (lf 3506487) (lf 8560036925811680657422) (lf 3506487) (lf 3506487))) (node (node (lf 88255274378863047984037892) (lf 7084369465202851627036) (lf 1108019656671526992) (lf 88255274378863047984037892)) (node (lf 581699) (lf 8855401031261475225664) (lf 581699) (lf 581699)) (node (lf 1876165) (lf 882806692436803640) (lf 1876165) (lf 1876165)) (node (lf 3424633) (lf 10066984982) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13355835527) (lf 11543273516) (lf 17181376568) (lf 13355835527)) (node (lf 131404458746023) (lf 8855401012569777553438) (lf 131404458746023) (lf 131404458746023)) (node (lf 1513262256791076940) (lf 698136016963354636) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 8389566579) (lf 5534689829625983565832) (lf 8389566579) (lf 8389566579))) (node (node (lf 783713206245908618) (lf 1015875) (lf 9003056033251550101540) (lf 783713206245908618)) (node (lf 101717107957927) (lf 8264925065921484406828) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288983) (lf 1071941933398343700) (lf 6510288983) (lf 6510288983)) (node (lf 3293449) (lf 1071931485487497224) (lf 3293449) (lf 3293449))) (node (node (lf 3825377289) (lf 13691387980) (lf 140753863868464) (lf 3825377289)) (node (lf 2056347) (lf 7084369478396991160372) (lf 2056347) (lf 2056347)) (node (lf 123160269340830) (lf 1071946881670430756) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162439) (lf 1153029266276384782) (lf 3162439) (lf 3162439))) (node (node (lf 100617059360903) (lf 85770229104668) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295801989) (lf 131955086458956) (lf 14295801989) (lf 14295801989)) (node (lf 16577798375) (lf 891820488761327684) (lf 16577798375) (lf 16577798375)) (node (lf 107213927612460) (lf 972859988790083606) (lf 107213927612460) (lf 107213927612460))))) (node (node (node (node (lf 1335435) (lf 107212853329948) (lf 9003083047152732979222) (lf 1335435)) (node (lf 57727649128485) (lf 864777994169024542) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638143173) (lf 14228095060) (lf 15638143173) (lf 15638143173)) (node (lf 16175161517) (lf 1098987171132375110) (lf 16175161517) (lf 16175161517))) (node (node (lf 1155085) (lf 918841539252813888) (lf 16509747280) (lf 1155085)) (node (lf 11216124835161333678124) (lf 1008901980485435432) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 102762089264516544363790356) (lf 1130534357749841932) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805122822326) (lf 127552476479496) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1946329107) (lf 86871083286558) (lf 8560181054193896308774) (lf 1946329107)) (node (lf 3825655861) (lf 8265096202707324796972) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608356753915930) (lf 1107967979960582166) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3490079) (lf 972854491232206860) (lf 3490079) (lf 3490079))) (node (node (lf 10478164998020038606860) (lf 711654508266242076) (lf 9003056044246666379320) (lf 10478164998020038606860)) (node (lf 4362592311) (lf 7896071254737473241142) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 1071947981182058534) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424599) (lf 118757188632596) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9463472261) (lf 94568939094056) (lf 11140464678) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 783713201815928862) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053954476615417994) (lf 698139315229851656) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507192090799) (lf 1130531064315183192) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112710479126669) (lf 1080976073842098252) (lf 747687701318516772) (lf 112710479126669)) (node (lf 93091568025198314593337364) (lf 954868679756480552) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834291348) (lf 891797947900542990) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007731) (lf 7969741112153366380552) (lf 1007731) (lf 1007731))) (node (node (lf 954862087049461892) (lf 918828891647868972) (lf 1044936275599491120) (lf 954862087049461892)) (node (lf 466985) (lf 7822284274044454305838) (lf 466985) (lf 466985)) (node (lf 1810525) (lf 1269840) (lf 1810525) (lf 1810525)) (node (lf 3457327) (lf 9530114062) (lf 3457327) (lf 3457327))) (node (node (lf 999903581552459926) (lf 7527046286976412385308) (lf 9076843028238220197958) (lf 999903581552459926)) (node (lf 1441187619047702576) (lf 918839885421969472) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876069) (lf 118757658394672) (lf 1876069) (lf 1876069)) (node (lf 3178857) (lf 9002983966861419020308) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1543626759) (lf 1335336) (lf 15972810800) (lf 1543626759)) (node (lf 61026184060967) (lf 864777998195752990) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028331806735) (lf 85221278613512) (lf 61028331806735) (lf 61028331806735)) (node (lf 17248952559) (lf 1130538762373087342) (lf 17248952559) (lf 17248952559))) (node (node (lf 9961593105863866925062) (lf 14228676692) (lf 140748494602276) (lf 9961593105863866925062)) (node (lf 9002857885867424759972) (lf 1080980466318344232) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 1130494775867523092) (lf 122609976533143) (lf 122609976533143)) (node (lf 3187075) (lf 7305739390291907379208) (lf 3187075) (lf 3187075))) (node (node (lf 118209782145159) (lf 954862086713409588) (lf 135247849717808) (lf 118209782145159)) (node (lf 1548459) (lf 11677581358) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 2097403) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 891790796242944014) (lf 3350935) (lf 3350935))) (node (node (lf 810742502000967812) (lf 864776895597117468) (lf 9076843038133824847960) (lf 810742502000967812)) (node (lf 1630403) (lf 1080969472007602240) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 101165472284728) (lf 15369543845) (lf 15369543845)) (node (lf 3187075) (lf 135249997512726) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7305658333200028598407) (lf 918841538044854318) (lf 127556503011396) (lf 7305658333200028598407)) (node (lf 1071961176664260774) (lf 1008893186271871006) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167571) (lf 10403020812) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 7969660047360073564168) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 79724123619464) (lf 774704907478728732) (lf 828753594659766310) (lf 79724123619464)) (node (lf 105015777091735) (lf 98967589650476) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288981) (lf 10403102742) (lf 6510288981) (lf 6510288981)) (node (lf 3195149) (lf 1153049057083326472) (lf 3195149) (lf 3195149))) (node (node (lf 1261038683465875464) (lf 9664692302) (lf 891813886658396216) (lf 1261038683465875464)) (node (lf 4362575917) (lf 7896071253637961613364) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348696) (lf 1107975678689460260) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3342663) (lf 8781623034677966864398) (lf 3342663) (lf 3342663))) (node (node (lf 1035927981531652258) (lf 8855392004271011168284) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1630279) (lf 14227767374) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1044942876092203076) (lf 16040911047) (lf 16040911047)) (node (lf 10939924558) (lf 140747555078166) (lf 10939924558) (lf 10939924558)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 131954482741360) (lf 882787995705966614) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 117658213859356) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504384708614) (lf 131949717749838) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 1107993270875504708) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731907717) (lf 11677491246) (lf 13288210502) (lf 9731907717)) (node (lf 26941189365801) (lf 864785690750451752) (lf 26941189365801) (lf 26941189365801)) (node (lf 16309215443) (lf 137998104920076) (lf 16309215443) (lf 16309215443)) (node (lf 1103514964915290292) (lf 675614716265152520) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 9731932296) (lf 954848892573876252) (lf 1044926379994775590) (lf 9731932296)) (node (lf 100617327796375) (lf 864785694777147436) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 85222217875478) (lf 15101272279) (lf 15101272279)) (node (lf 3424537) (lf 9395634188) (lf 3424537) (lf 3424537))) (node (node (lf 1269787) (lf 14362476630) (lf 1153030368606601272) (lf 1269787)) (node (lf 8389107765) (lf 112162266251316) (lf 8389107765) (lf 8389107765)) (node (lf 141302345474265) (lf 1130504672680280102) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408207) (lf 1153056754067488782) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1089541) (lf 1080971123422527516) (lf 11006246948) (lf 1089541)) (node (lf 57728186064937) (lf 86869740421150) (lf 57728186064937) (lf 57728186064937)) (node (lf 118760544960648) (lf 1080987064193646688) (lf 118760544960648) (lf 118760544960648)) (node (lf 15369609389) (lf 138003205521488) (lf 15369609389) (lf 15369609389))) (node (node (lf 9887797121271134789636) (lf 1008913531800387648) (lf 135254426697816) (lf 9887797121271134789636)) (node (lf 12282405043) (lf 864790088797028392) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 140747891376140) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986815033) (lf 7305649318299359805448) (lf 7986815033) (lf 7986815033))) (node (node (lf 46732801187861) (lf 100065222246440) (lf 1071947978161913894) (lf 46732801187861)) (node (lf 3825655849) (lf 123156845821996) (lf 3825655849) (lf 3825655849)) (node (lf 1810587) (lf 16845684774) (lf 1810587) (lf 1810587)) (node (lf 3326245) (lf 1153002877996924942) (lf 3326245) (lf 3326245))) (node (node (lf 990895282651873428) (lf 86871887822876) (lf 1153055657374416952) (lf 990895282651873428)) (node (lf 4228243487) (lf 963870381587415094) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 1130538757541249062) (lf 1876131) (lf 1876131)) (node (lf 3473755) (lf 17181081620) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074117765) (lf 100059182333987) (lf 127554489745446) (lf 11074117765)) (node (lf 11068316686594672508940) (lf 7822230222052832739358) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12249052440094493458444) (lf 1130493675550572552) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 131957436268718) (lf 1071984265065775208) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 112711552966797) (lf 117653516173379) (lf 8781397866791225835556) (lf 112711552966797)) (node (lf 134702591025331) (lf 112155421147176) (lf 134702591025331) (lf 134702591025331)) (node (lf 47834326425623) (lf 1071941932995690510) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711436586065756220) (lf 1153012773199069192) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 5838725143) (lf 11543904300) (lf 1044942872669356080) (lf 5838725143)) (node (lf 12886417590) (lf 105564793733166) (lf 12886417590) (lf 12886417590)) (node (lf 6241820749) (lf 15570526312) (lf 6241820749) (lf 6241820749)) (node (lf 3244337) (lf 17181032462) (lf 3244337) (lf 3244337))) (node (node (lf 1351843) (lf 7527055294175667142684) (lf 1071975465952673872) (lf 1351843)) (node (lf 106115624304824) (lf 1080969471202017344) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564517) (lf 138004682096688) (lf 7852564517) (lf 7852564517)) (node (lf 3162479) (lf 9076897043945958047764) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4765048839) (lf 918828892922937388) (lf 108863999754296) (lf 4765048839)) (node (lf 91276186993368266130636814) (lf 954849988058923038) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364644900102929465358) (lf 1130531058946473992) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 6789032397843495747592) (lf 16577896691) (lf 16577896691))) (node (node (lf 96216999387271) (lf 15033172035) (lf 1153022670682914852) (lf 96216999387271)) (node (lf 1499191) (lf 123153624596520) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 891797948303196180) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3449251) (lf 9002839845076273135624) (lf 3449251) (lf 3449251))) (node (node (lf 963870386419851398) (lf 12214992950) (lf 140751984590896) (lf 963870386419851398)) (node (lf 1564827) (lf 116559910174766) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 828752501791981604) (lf 6510338079) (lf 6510338079)) (node (lf 3522881) (lf 1107963581577953294) (lf 3522881) (lf 3522881))) (node (node (lf 1368103) (lf 105563585773596) (lf 9076897090125446414440) (lf 1368103)) (node (lf 11953940561512599404548) (lf 13690847308) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274535) (lf 1130531062167699512) (lf 7047274535) (lf 7047274535)) (node (lf 3441021) (lf 8560027923010472411158) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335429) (lf 1597584) (lf 8560262110191096102934) (lf 1335429)) (node (lf 26940786663433) (lf 1080949680798302236) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035945575395639430) (lf 963886876812034132) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145191) (lf 108862053679174) (lf 16175145191) (lf 16175145191))) (node (node (lf 80396297311661228071944203) (lf 12080144436) (lf 134153707094086) (lf 80396297311661228071944203)) (node (lf 62125695688745) (lf 11543085096) (lf 62125695688745) (lf 62125695688745)) (node (lf 1744981) (lf 891797947766325260) (lf 1744981) (lf 1744981)) (node (lf 65427854778423) (lf 91268592222216) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 12013707411) (lf 86871082598430) (lf 140748628820006) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 918828890305691692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 1130512368188047382) (lf 761939) (lf 761939)) (node (lf 3473693) (lf 127552744914956) (lf 3473693) (lf 3473693))) (node (node (lf 1286299) (lf 16107307120) (lf 1107986671322398776) (lf 1286299)) (node (lf 12953559221) (lf 116560312827956) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668572) (lf 1130512369261789222) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244369) (lf 7969669061156398088212) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630585349) (lf 13087506460) (lf 11006509092) (lf 4630585349)) (node (lf 3154485291) (lf 7084324430306089467934) (lf 3154485291) (lf 3154485291)) (node (lf 127557845942408) (lf 90170356359204) (lf 127557845942408) (lf 127557845942408)) (node (lf 131957100478636) (lf 138004682096720) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 95118293049483) (lf 112163272900684) (lf 135255500439656) (lf 95118293049483)) (node (lf 16308953267) (lf 98964368425000) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771093) (lf 10403037198) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852466233) (lf 9002749773083725561864) (lf 7852466233) (lf 7852466233))) (node (node (lf 99516339626117) (lf 116557896908840) (lf 9076770953051996094502) (lf 99516339626117)) (node (lf 4362543157) (lf 8264952088618760306734) (lf 4362543157) (lf 4362543157)) (node (lf 1826971) (lf 13153894427) (lf 1826971) (lf 1826971)) (node (lf 3309863) (lf 7969669057857863204878) (lf 3309863) (lf 3309863))) (node (node (lf 10551960965571011592206) (lf 918820090991149084) (lf 1107993268392165444) (lf 10551960965571011592206)) (node (lf 12819292335) (lf 116560447045686) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 138001057775664) (lf 1892515) (lf 1892515)) (node (lf 3408225) (lf 140747420860436) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221798021) (lf 13086867496) (lf 17181229094) (lf 13221798021)) (node (lf 11611234445) (lf 7084369466302363254814) (lf 11611234445) (lf 11611234445)) (node (lf 14832738501) (lf 137997836484616) (lf 14832738501) (lf 14832738501)) (node (lf 62129856913489) (lf 1108013062084804712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7527046286980976582794) (lf 639043) (lf 828752495148138532) (lf 7527046286980976582794)) (node (lf 103916265447573) (lf 117653516173352) (lf 103916265447573) (lf 103916265447573)) (node (lf 103366625961301253300994070) (lf 140747018035214) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17248944352) (lf 74772159791112) (lf 17248944352) (lf 17248944352))) (node (node (lf 47832447049751) (lf 95667175931950) (lf 972886377069330480) (lf 47832447049751)) (node (lf 499755) (lf 918829989817319470) (lf 499755) (lf 499755)) (node (lf 6241755165) (lf 16375832692) (lf 6241755165) (lf 6241755165)) (node (lf 3522869) (lf 747675606690611214) (lf 3522869) (lf 3522869))) (node (node (lf 1351717) (lf 8264952078723155656732) (lf 140753058463824) (lf 1351717)) (node (lf 140750441922744) (lf 8855392024062220468288) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241477) (lf 138005219033136) (lf 15638241477) (lf 15638241477)) (node (lf 3482023) (lf 10066722838) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 94568939749420) (lf 130854232637496) (lf 13355786375)) (node (lf 131403384971431) (lf 10603839518) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192783) (lf 1107970729612066824) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880243) (lf 639585917098639368) (lf 16577880243) (lf 16577880243))) (node (node (lf 6420178585566483398790) (lf 16107044931) (lf 8781541981979301953572) (lf 6420178585566483398790)) (node (lf 93696104730989123407855638) (lf 1015848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 972862741596012564) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178761) (lf 1153030365385375752) (lf 3178761) (lf 3178761))) (node (node (lf 3825393673) (lf 112159850348620) (lf 140753058463792) (lf 3825393673)) (node (lf 2056371) (lf 123156980039726) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 972867689868099620) (lf 15101321431) (lf 15101321431)) (node (lf 3227973) (lf 7969822180245194080270) (lf 3227973) (lf 3227973))) (node (node (lf 88859811084653856798556166) (lf 963856087936253980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369609413) (lf 117661435084876) (lf 15369609413) (lf 15369609413)) (node (lf 7986798631) (lf 1130537659237564472) (lf 7986798631) (lf 7986798631)) (node (lf 3383707) (lf 747680006884605974) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 783715955829489692) (lf 9003056025554968707094) (lf 1335431)) (node (lf 57727112241161) (lf 783713199668396062) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638143175) (lf 123159530176596) (lf 15638143175) (lf 15638143175)) (node (lf 1925323) (lf 1130531063107223622) (lf 1925323) (lf 1925323))) (node (node (lf 11476787339) (lf 12214362166) (lf 15570108496) (lf 11476787339)) (node (lf 62126769446957) (lf 95662746484776) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327403610133) (lf 1044920335097200652) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805928259766) (lf 108860778528776) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14161436819) (lf 864777999537930270) (lf 9076626837863919976486) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 1008900880974069804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007711) (lf 1130534358420930582) (lf 1007711) (lf 1007711)) (node (lf 3408159) (lf 1044912086343614476) (lf 3408159) (lf 3408159))) (node (node (lf 1286173) (lf 6420178592157042720796) (lf 9076770962947600744504) (lf 1286173)) (node (lf 12685058205) (lf 131953475846196) (lf 12685058205) (lf 12685058205)) (node (lf 876645) (lf 1130522264866586662) (lf 876645) (lf 876645)) (node (lf 3424597) (lf 107762072190996) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 10940039198) (lf 134151425392676) (lf 2483200005)) (node (lf 15772000427) (lf 94568603549726) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 698134917183275016) (lf 15772262603) (lf 15772262603)) (node (lf 62129856700463) (lf 138005219033168) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 95117487743109) (lf 963882476215304259) (lf 135256305746036) (lf 95117487743109)) (node (lf 64324987297813) (lf 1008906378532012072) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 85221681004558) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693418338057388088) (lf 6789149491433807593480) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 810733704834072708) (lf 1179688) (lf 1153055656166457382) (lf 810733704834072708)) (node (lf 4362543145) (lf 8855256906177794457646) (lf 4362543145) (lf 4362543145)) (node (lf 2056395) (lf 13288824902) (lf 2056395) (lf 2056395)) (node (lf 3457325) (lf 9529851918) (lf 3457325) (lf 3457325))) (node (node (lf 105014031999119) (lf 85770228793372) (lf 8781623065464292442182) (lf 105014031999119)) (node (lf 11806208975238779568176) (lf 12214829110) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 138001997414448) (lf 1990851) (lf 1990851)) (node (lf 3514795) (lf 9002902902068126203924) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 131952334995496) (lf 655408) (lf 1543577607)) (node (lf 846771849111306380) (lf 7822284265248361283614) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990904631520952460) (lf 1130511267736879112) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657386792661942320) (lf 1099009161364930670) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 25840603750411) (lf 1008922877850550356) (lf 1071946878650023972) (lf 25840603750411)) (node (lf 134702591025301) (lf 639016) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 9933119508) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303352131776) (lf 1098953083654111240) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 100615985488007) (lf 95667176308782) (lf 118753162035248) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 1008901980485697582) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 16509788278) (lf 15101304989) (lf 15101304989)) (node (lf 3522871) (lf 8781397854696597929998) (lf 3522871) (lf 3522871))) (node (node (lf 88255274414891845003001860) (lf 819740899323330588) (lf 140753863868496) (lf 88255274414891845003001860)) (node (lf 614467) (lf 117660629778496) (lf 614467) (lf 614467)) (node (lf 1876133) (lf 1130511270958104632) (lf 1876133) (lf 1876133)) (node (lf 3449251) (lf 118757322850326) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208417415) (lf 13087637548) (lf 108864805060676) (lf 11208417415)) (node (lf 131403384938639) (lf 963857189998084126) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271052884099148) (lf 698139315498287116) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 8389566549) (lf 81372987424776) (lf 8389566549) (lf 8389566549))) (node (node (lf 783713206245908614) (lf 1597564) (lf 1153049058962374692) (lf 783713206245908614)) (node (lf 101717107957911) (lf 95669054717996) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288983) (lf 1130534358286712852) (lf 6510288983) (lf 6510288983)) (node (lf 3326217) (lf 140746615816200) (lf 3326217) (lf 3326217))) (node (node (lf 5972860937) (lf 116557896908878) (lf 140753998102576) (lf 5972860937)) (node (lf 9224227824150015983770) (lf 8264961099116549947444) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 1130534359360454692) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 7969885230639977381902) (lf 3211591) (lf 3211591))) (node (node (lf 127005875364007) (lf 10469621788) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369543813) (lf 13691224140) (lf 15369543813) (lf 15369543813)) (node (lf 15638257863) (lf 1130512371275055172) (lf 15638257863) (lf 15638257863)) (node (lf 95668451541038) (lf 1044917583901753366) (lf 95668451541038) (lf 95668451541038))))) (node (node (node (node (lf 1597579) (lf 954848888547205148) (lf 9076870023447705403414) (lf 1597579)) (node (lf 31338833158153) (lf 86866653413406) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564237449) (lf 123159664394326) (lf 14564237449) (lf 14564237449)) (node (lf 15772262573) (lf 1130537660177088582) (lf 15772262573) (lf 15772262573))) (node (node (lf 24740957888523) (lf 105558351282211) (lf 2097232) (lf 24740957888523)) (node (lf 11216124835161333678120) (lf 1080959575597105192) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 102762974726248130400632852) (lf 1098963530625744908) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913385) (lf 130851011411976) (lf 7986913385) (lf 7986913385))) (node (node (lf 46731190509587) (lf 10604380190) (lf 8781541983078813581350) (lf 46731190509587)) (node (lf 35737953558569) (lf 954857687324721196) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827037) (lf 140754333909014) (lf 1827037) (lf 1827037)) (node (lf 3178789) (lf 140746884251660) (lf 3178789) (lf 3178789))) (node (node (lf 85837127663780156267462668) (lf 7822131141761518780444) (lf 9076843020541638803512) (lf 85837127663780156267462668)) (node (lf 4362592303) (lf 8265006136212335362102) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 1130534359494672422) (lf 1892581) (lf 1892581)) (node (lf 3490135) (lf 127553281785876) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10000343173) (lf 107213926793256) (lf 101166210285606) (lf 10000343173)) (node (lf 1417261) (lf 7822203200455068467230) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 698140414741495816) (lf 1679437) (lf 1679437)) (node (lf 132507192058031) (lf 1071975468972752984) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552868493) (lf 112163273277516) (lf 6789149506826970382372) (lf 112711552868493)) (node (lf 93091568007182266614972436) (lf 963875879145439272) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 1130512367651176462) (lf 1761367) (lf 1761367)) (node (lf 1007723) (lf 8560036922513145774088) (lf 1007723) (lf 1007723))) (node (node (lf 7822230220957683957892) (lf 94567664304172) (lf 1071957873766367280) (lf 7822230220957683957892)) (node (lf 106115288719541) (lf 7896071250339426730030) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321749) (lf 1007696) (lf 6510321749) (lf 6510321749)) (node (lf 3506479) (lf 118756785979406) (lf 3506479) (lf 3506479))) (node (node (lf 999903581552459918) (lf 774704906136551452) (lf 1153049061244076102) (lf 999903581552459918)) (node (lf 1441187619047669808) (lf 112163071557696) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852597349) (lf 138003205521456) (lf 7852597349) (lf 7852597349)) (node (lf 3211625) (lf 1153040261795479572) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2617368583) (lf 1597480) (lf 16375513136) (lf 2617368583)) (node (lf 61026184060943) (lf 105563719991326) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028197556239) (lf 137997836746760) (lf 61028197556239) (lf 61028197556239)) (node (lf 141303419363561) (lf 140753461534830) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9961593105864873598982) (lf 1008923977362178134) (lf 7305739405685070168100) (lf 9961593105864873598982)) (node (lf 9002857885867424759956) (lf 116556554731560) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 85222083657748) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 828737103596027912) (lf 3195139) (lf 3195139))) (node (node (lf 819742003734659206) (lf 98965711192116) (lf 17180524592) (lf 819742003734659206)) (node (lf 1548443) (lf 7896161322331974303790) (lf 1548443) (lf 1548443)) (node (lf 1008927826794610844) (lf 747687708499165220) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3375425) (lf 78070694674446) (lf 3375425) (lf 3375425))) (node (node (lf 1026919682631049378) (lf 7822284264148849655836) (lf 1153052360986968152) (lf 1026919682631049378)) (node (lf 1663171) (lf 131954281152576) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 138001057972280) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 17181098006) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 107214061289518) (lf 130855037943876) (lf 1122313)) (node (lf 1071952929991475342) (lf 123155906297886) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102158438002440724053245970) (lf 738675560435449868) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 134706483601589) (lf 9002677715489687502856) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 79724123619464) (lf 783712106733486108) (lf 882796790993518630) (lf 79724123619464)) (node (lf 135802505339063) (lf 819749695416352812) (lf 135802505339063) (lf 135802505339063)) (node (lf 729173) (lf 16845553686) (lf 729173) (lf 729173)) (node (lf 3244301) (lf 1153052355618258952) (lf 3244301) (lf 3244301))) (node (node (lf 1261056277933637652) (lf 1179726) (lf 7969885253729721565240) (lf 1261056277933637652)) (node (lf 4362575901) (lf 8265006135112823734324) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348688) (lf 140748495478820) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391821) (lf 9076770939857856561166) (lf 3391821) (lf 3391821))) (node (node (lf 1035923583015338118) (lf 954848891231698972) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630687948871) (lf 1080981565829988430) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911015) (lf 1130531062973005892) (lf 16040911015) (lf 16040911015)) (node (lf 13087408206) (lf 7305739397988488773654) (lf 13087408206) (lf 13087408206)))))))
set_option maxRecDepth 524288 in
private def p38217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdf457d5337807a022400980cc82cf059c7ca817720d5059e0ba817b1f39058e0b3801502c54cd699a93372066087c8365337844608ac81453359d3a3a4c1108e8ca667071c02381dca6630e842b38706a65f4cbc7ce906b02d63f5a997d32f1f2a05cc7c4532f82f205b47e8532d821a04da344c5530a12162a342c6890b461a12319c01b01621eea317c6330b4218ba39bc7cf0e6d4cae0d2810d0f754ca63688590a64f17740f253258c2a190a991c091019106fe1af83590ae206fa990c2ff05f20dda101c3b10766080a98fc3af06194c760868160a637167c2d08642a633175422986328f8b1d743e253178baa48e298ac10d02791a7604880cc8d331a642d5869ca41f0644907853aa61b04ac986531383924c463018202a61f0eac934459387b6154c2aa83fa8b23164c28f8590a61b156c0d3530b860a138a0d4c18f03514c262b8858aa60f02440655305832a063c0655303890619c2980c09101e14bfe1628136a5fb072c11a8024a5f71a7c71852df80b64b7a97cc3ab078d47862f8840587aa10128d2d1a50d5a1aac8cb51a5a34a1ac48f052f787aa019c20352f5854e0dda351c6a30d42464a979c35f06e2095a978c04d02714bbe0e485ff0b75447602c805b22394bb632386eea5d70454269848ca5d317fc03681fea5cf096407b495fa5ce257c33b895ca5cf19e433d89828e43020c39092e58fbe1bc23a3c7d10e8d4b8e30681ef25bb191c3de47438fba1d0a962d2c525ba020a970d2bb0f154b7e1ea84050eeb020c3ba92dd8fba1bba96dc015003603c296ccdcb0d3e373a96bce3325ab1a7c71b52d3846609ea968c6790cee2aaa967c49b259b1f9c3cbc7d70f2d195e35d8656a597427434f909aa593418434f905ea58f16ec360866d0a754b161ea81c50e521dd40f8868d080d4b0e2f98612a583070c92281d88fc70e7c1dc46e58fc61b943d7857ca57f0dfc1dd47d58fce1ad4373c6e70fa94af62a186c487cf0f4c1f3440187aa100295dc7dd0ee94ae695c92bb208e081481952bb843a084481252b9a04e416c105903ca56f149c29c845683ab070c0ea46c78d761b1a95ac33b12514ace13d86448d8b1aec36252b18d760e1c36352a9a55219742e986cf24564ac2334c6c10cd14ac62848680a55319742e9862b0c521b4436783910aaa4aa42c5824f0a5a14bc07b922b23fa489434192af858e0dda956c3d30b820f9a955d09d212e1a9484a52a98da20e4407b922b23fa4894119868305aa095a334c6690a754a9e15a85c3006e075a069c10d0271033e067800b01a51c1e383857ca54b15641f68456a547062c1d2814503614a860c583a701b206ca947c39f251d4a7e1c586caa49715fc383c3bd0dc31ed43db8764837b06440de414189a2492c38c413b827600340a043d1838e01042ed82d503c50f3e1e88359079d1b7e00386e10dbd103e03c840e89bf1f5c383440f87ba137c300840ea53b07241808200a537170c0ea52998bf2080294bc6010cce0c1434d5295855e0dda949c2a7061d4a46026813ca51f0e041de528d80360582945c10d02c94a261ed81c7009e0092943c5d5089e0fea942c23304ad1f1e3ee87c6a5073324663853a8ee31eac3b852818fbe1c8293fc6670d3549f61598342a49b043c1bb472780960b6409e46e38dc61c9a04dc19501351c569268714a4f717f4302827ca4df49bc38a52798c2a190293bc603040149d60e48202a4e7044c0af5271821a057a388c5570e2149be3f787aca4db04c40958024a4d716c4341526984660a02933c55909694996300926387ba103a930d24f0afd497e1ee8605081d49260c79248a4bb07243028202a4b70e4c1e65259890212ea37fc7d10dfd491e0c792468f0b1fbc3c252578cce1a023a7c55508ad1bb6376874ea4ab1f7c3b652538c0a0802928c70b0f5d1cd63f28734a49f47dc3d7524d8fde1f823cfc7b70f3d492e373879c8eab1e7c3db8754a4931574923c393035149163b887ab0e4947b62ae91eca4871d343eb870ca4831db43ef87bea47f06440ca80f0a47b19e41c386c8a47748a491cc6150c5548de3a687d70fcd48d62fd8640a46708cc13e52318b3e1a5a917d22f0d561ab4835522fa0da1abc850522da0e2429435890aca45716ac2d88640a453167c2d08640a44f1bac3f547cd8bf61a5a374c6e90f99481e1c49206a44b0e441e35219870a4862142c36b0509488e06181a8a443072c0e68376a43f1a8c350906aa43b10e429d46598c1619623b3c6bb0ecd486e350869f2141486635d85510cf21b2290bd1ff077548563b0870b8fca1c2a909d1ff0771484607681bea41f04540de474b8fca1d2a906c3df07c214ea905c2a505794826278847d093d481e2a886caa40b0a9c901c233072a0dda900c1890aa2066a8ffd1f70ec11eee0d481a5072e04f23b3c5510d91192638f86478fba1ca207bc6470b52192207ac0f5002603da3a0c6ed0ecd1b7637687408b3b1b743dd859c8e7b1f3c39e51fd87561b4239cc7ef0e7147ee0868024a3f306440df47cb890212da32bc6570d961f2c8fbc7e50fc547d603480f0a3e71d7c8f8c7ef0e291c763db871ca3df0e3c1e351ed831e031c388c39903511bae3758710878311bc2b2857e834f063c0d343bf87820d2c1df51eb831215141bf819a8b07062c2b383a1036116062c1850d0b01) (ReplayFast.packedGroup 6 0x50962ca83e6a84700d42f290ef26b2101aa10c4b5283f14c422b541d8a56162aa0dc78f0edd50662b881baa82f40c42618fcca82b10e404d4d6d9ad635b429d5413888a0f9aa08c3e70b2a1012a07d24126cd503696e9366a8174d9c2e080390f7e49541f4540985ce4a2a9fdc5e508094f2e02f825b0bce07ba9b3c5c10c194d8e2f28655080a4d2e9708478a1e7195432990f2a47b4d549b550ef888a4ab27a6d23d23c13d2e7a68f4b08ba43ba9a2c0a900494d06a0285f104b648f2995d22b27cd4bfe36683cea5c70ec4962c57123f14aa62f99278a53f155c1cb81a8a537155c0d24f4d88b611647a6523d8efa1cc40f7522fa45e435410690c4a45f085411390bca45b17fc0ff522385ce058a2f7c5ef2589484603b93faa40f017c9a047ef831e4caa3ddc18f0f751f962f392e28fbf17a49b147dd8c2a4aa23ebd22f24591f4602a93ca8f9f01649b347b787b64d2a3dac3d526891eae08792fe8d471a7c35147a983864a6a3d3c6bb253d066e0c4819a8367062c0d947a58aba488a0ecc1c303b1074e0e181d283af070c0eb419d831206720cfc189033d06660c4819887cb0f4c1f243eb87a60faa0dac18b036906c60c581b0835f062c0d741f3838a07ca0f5c1c503d5101e1ea840683df07140f741ed838a07b23d1c3b324211e8635d92068ed31aec91e46c98d761b22201c3d508051b2e35d86ca811f1da404747578ed21d5a389c7690e251e0e3db87b48ebb1edc3c146f78eba1bda3bdc7ab0ef51e063e787808e9b1f5c3a646db8fca1b6a3bfc7e50efd1be63f786f88ea31fbc3a8478f8fa21e3a23fc7df08fd1bf63ef86fc800f1f74003451d8f5214723c8c7a50a391d6e3d3851c8df31e8428e46db8f46147223fc79108fd0d5e3ad8356811f1be404740078db6001a9a7c5d3269d501e2d8862aa80b17c4033845b08094e860c793a0a75b01849d654038aae4c2299dc50326754dae033936a840707241015327838e4c9a974c1c925d14c0e3609302a5d70f8497551e180ce4782950c56d25414a9e11092a6a8030eac912528787b64a1a388c18f0e2104660c981188ce31b04338423d839608f20ffc1c903fd07f60e481fc887b0f7c21e41a3831e068a0d2c18f034906ae0c781aa83cb071c0f241e3838e078a0efc1c703bd07860e381e083f707240fd43fb87b60fea158c1cd056112361f0848c83bb071c0ee41bb832206ea0e0c191038106e60c881b88ecf0e343b3527780ee49da9b4c07726d1497603d925c9e9301840338f48a7ff0dac1b2830ea7fb0d141c78346a7f707240b180e903f54fe624084e0a7ef038401253f58b2e18ea9f9c55b02794d5e0869356a7e301bc93153ef84aa0dda9a4c03926914b8e10892e2a40b0224021842484eb0ebc902420180da072497485ff04de09d410053ed856604f29f5c06d27011cc63ae8730840308049f4c2f506ed1f362fd84d50f994f9e2fd8694a5c7071412e865125c54f9600d80f2a7c7022400580f2a4ef07241859276a7c34d4c30653df86060d1a9eec1c90606180c0fe46338aba18ca9c0c1c927011e563f28794a6930f4c2e09348a7b748541db53cd87aa4f329ecc603060649fa9ebc07924bd4f5603d925e87d30f4c1f441f1838a07c29e9c3050d314d8e0e293ad04ca4d8a988c07703920c2c98853d18ba6495a929c1c924a54f3e276860908594f362618406a6a307149a8479d8a3a1e743eb87a4a4a70c0492953cb8bce4d9a9e4c0950a754f1e03a92628e5317042f086510c190b963ee872905c94e063019380a78b199c9e1c6030d294f063e186f58f561bd404153bf8c2a18a23e2c6f70f8a18329dec7c50ded4eee37a829b0f561d22252c4a50a754ee62ac84b68e031f7438047c98fa21f223a1c74305354ede07c825905354e660e29398a76b08e413d47598fde1d641ab53b3872a0b8a9b3c1c5041e4d9a9d8c3030d314ebe2e586150cb618b29d6c5e908c610129d5c1c924a54a660e49298897b00fc04444b98972148425e53a98722095a9d3c5f524fd4e9620293a381ba1c0c3bc53a18ab606929cfc5f50c254e761b5827aa737184c2dd823b0c7a0a029ccc1ef053e1d0e3a18728a72f0d7413d539587520c341ad83c6a7270c140b2539189b60c140b1538f859e0b141bb538d8b5a16bc012538b85ee0dda9c4c25901e54d569aa877a88a31144225853aa70f016c9af53858cb64c929c1c1c904014e061818200a6ff0f4c01783e8a6fb196c2f98644a6f7196c93c53798cb619129bbd34d0c514dd63858716a5cb08ec1bb476da5ca1db29b9c02f09d14dc60e285ef05d607c29b7c6670d294db63268612a6d707142f881f0a6d317e494e536784b607ba9b2c25901f14d8e3bd935503dd4d8602280d2a6bf0f542f684c1080d4d7625f8698a6b712b409c5359a4aa1dda9abc2d702794d563d5872e89ab16c432544d389aa134c29d5353a5761ef29a8c25d03dd4d3e315934d8b621a02274c3d30b8a124c1f444e789ce14a4274534b8cce17642dd5349892a0fa29a3c2eb05c94d162f684cd080d0c563d586f486270c4c1b18314a68700f407d869ca54f070c95342e5838a0b929a0c1c504b607bc06d872d0e071f44381533f801a00240af533d80120582172c5e700c607c2170c2e506b60b8299dc553267315bc2c5525380f6494a57dc38106f6)) (q (ReplayFast.packedGroup 6 0x19e4a9647d98f061f62a9dc5550b1554e605b80ab004954de8f881b4a427484c3645535854a19f4a9554e98a921ad4a7486c8aa670ee4a98d1ff0d9554be05f8106aa5b0a94a95c387057954a62ab81a6aa4f01cc140551f8732547aa92c4850231548e10491068f3307d4073827a8ddb1e6437682c0aa431c4c3cc551f8aae537aa8ec5d703c50af615e874d0fce1b22a8dc38d2a3315443655517872253e2a8ac48109c5544e33982deaa2302ec0d1550f8862119aa86c60b0d65542e0398024a9b3168ca6c55098fd61e0c2bc55078a921da2a82c6770d8953be1d994eeaa0704840cd5501a3ee1da2a7fc5490cee1b22a7ec6770ecd53ee09981a6a9f30eac1e654f787560a02a7ac55728550bbe0a482eea9e714a4259458d8ade1632a78c127033d53be07492c48b1b140c2c654ed81d20a02a75c5f903f91b7636e8788a9d31b9c3f354e78f021c3a3aec75d0fd553962ed81dea9c71f9c37386b8a9c31fa43c08446a9bf02ec0d454dd8e161c12a6dc5d30d0653662d88628a9af0ea419f91ee895f12bc34254d580960772a69c5d103bd53462ab924697c72c645f180a113e5533e0ef81dd0b3e00240ff54cd8aae06a27f6c05700b2016c7f640338b9200caa65c5d1299301040f051fb80e247ea3c9c5f103dd128637c87930941531e3908032a98b0794063813aa98701cc9fb4727895e1c9aa60d289085152fe0168721294552f62b981bc86af179c02c944903e20a941d1826b0e7a0d5aa5dc5e70b8651ba18ec31d05dd52e6083892aa867011c083522d893250ca399c0732459098e1c983c684c3170c01685e700aa1bc437792810c8e1ea40eb87d1289207c4152838304c2098c3ac8733048d52de015945aa96b4f2c37ac6f50e5d521e0259486a7db17249f654b38ae647e2a58c5d1258552be08280cea95b19ac15854ab8bba013ca2b54a983fe09d49c1529d80ee4a72a53c04b0bb60b640f154a589ba498aa51c5c3006552862ee804f07f5527e940874703ae0a7c159949d876a0d22a4dc747053552662f2802d292f170c3e254958b86178432894630065524e014949180aa020a3e2c7c50105523e21f83e6a7c31784327845927c152362e483e703aa10fc11f869ca9170fa41f3854708fa1d6e22387810eb55226120829aa6a317ac9a854878ba2521616981e2a90710fca40c5c907cd504e2e49412a8ff17a4014845925bd51f61538310a8f717ac02c826528f3020ca3bd2ed03dd516603b9458a8eb0bf41a354738c0a07faa38c5e509511bee00386fb014951be32a860ca7c34f84202524187ce4904306538980d203ec0489388806700cc12081d4a8db00e415a81d68f231e5c3c8546b8bb6078aa34c2a7075e0c42a33c51f09c951962e881e0a8c74a043df860ca6c7116c9b154618a52162aa2fc7730dc6075aa2ed25326d21092a2dc49507d151662fc85d128af4e0c0ff81e304ea0782a2ac5dd03c5514e2ee81e0a8a301ac044544f80820772a26c3970aba069aa25c03b0b8618343df925525020f9c0ea843f047e4d0a9f6c03b07d2075c24793ec9fcb179c7f254498bce085c0f7543b8be2019c12e84591e99503e01c943aa71317c40338647271207ba9fbc2770bfe49d29e6c10d27ee4c72916c277245912a6a0790ee894b12a42524fcd80ca4f3206fc0df1e65093e12786191f99511e1d483c8a88b00d422293c4a82315f436d87aea78b11dc3c6878b24aa4aeca0853a380c24eb412f93a2a1af195432790d6a7370a9c16d47038c0607fa274c23b0b75037e06f902f0e064e6c9f5903909d2108c2fc90310d4240dc81d85cd2057198430944e988b601849f590390bda10143bb9255206613a434f9031206e107c81585c1204e4d8c2bb850b091e12bc1f480391f214e6e381902f08b60ff406f806d039240a49e284230bf240c40ff93830d5e1aa41d79037207217343339277273648bc46453c5a05240cc35386ad20724f1481b5441a5c21012a1fc4b107f54e9e12f894ea1d716a43144fcd812608f2381c703205913a627490328e07037c036925e89d3510435293eb20710b961d683cc81bf3ccc812902f05ca43ac2118421204e40ac8188061280a1df439885f104b607cc173845b0ef21c0c06f80dd00061ddc92a84e91f9a0bac9d350eb85ca40bc813805f042240ca06fd44501bd3ea6a0d90ee85cb4094172841b20590b961729031083240b2172d02f09da5104a1f842500de4ae481985e70d4a1aac7d490eb05ca4f2c32387bd26ce40aaa22c1ad244607caa21c5f326f54e9e81c93a7206d510681986b1205150fe20a902ca87b47849708474a87712541f24ba78b96184a534ca69028a2e9aa06c35d035150262ea83faa68301ac98e42f785ee059294bc2d7096543b62fe9262a1b70bac2628ab48cdb19b49f350d18aa612d202fc05f26810b962f390d121b643649b3860124fe1ef417382e49fcb4f2c32a940c9f53179c02f86a50d563f942e090eb0c1a1efc3de92550c8e4d249e581f11f5250247f150eb8c9e195486b90db286a43627f2cfe521da4a5c87554398c2a1edaa1bc12d023143be01a90eea86b199c9f354338b8a0fa2a18c1f126ab4d54203542f84b607baa16c52b0b1d50ae1c981a6a8530eb40dc5417844e409a917d417205943861548118a17f48bc87090bf0422433aa13c55d0349) (q (ReplayFast.packedGroup 6 0x4b7ca5f902f28fe591a705cd292ae208a41f1819503221934b1280291c1658f4b2285e500b6526496f902f08b2591e22d8d75196651e407c82771abd591611485390a5e149c29a8d6d297e525402c80551c3236343998cbcac8737d4a4c8d68ac7b18240c981952981382eab88d2907c658943048193032a382c6618d6f251210ba661c229297e525402c80551c7e3654af78cc29c1734a41f195712c4a193411496311c1658f46ba902f2c831784254963f882235a2b1ecd292ae20f8cb128e0b0c9a58ee1ee8193032a071c94480250096588c6729639ac1658de0b48d0aac6b16c4318562387ba08a4b1187bf24aa58d487781692c163442b11c72926ce177c2f196231cb5382e326963107ba00a41148193032a185432e85fd2c661bc418a92550f8635fc0e385d7251258d42dd8e0b21de4d9c91685e31c62199c71a5635832606540e39289004a012c67590ef19c958ce01494930106016402b960b1a0657bc656563184520904a5194bf0e46015402b874705360964b0595d5195958963268229192a4f069e0963118fe170c01696250de2495494081d72c6610446465633856631fc01685c307d2123c33d8685193d589604180572c4958c611493c107ba064c0ca81c7004a012c63b81692c4b582c63d53c18326065464796250bca016c9448c8d005e4f049b3562598fe323ca4cc05b293155c6b128c691a521944ab88c55186e317487784450ede1e3c23b845d187658be083923eac5b02349d1c46327455896694861518e61974b128211189258ae2ff8640ac4b55c462a83e318c230dc6948c5d0caa589425456298cba17ec93c562780c24e92b12c5df0bc617946378c592c47135c9315621843a528aab8cc371a520dc40c9835f032a55c2b0fc65d18e54f6626b93d89bdb0fc401243e39a520dc40c9835f032a0f8c6f68c3718aa55c62ea928904ae311410e949518d21854639865d0c554fde2fe9278a7a301349964ded9a5208a42768193032a1ac435586a52ae24a24b0f93d1193e37b46bc94bf292a016402a8e571b42332c18193f6ac3f08a46518d7d297e525402c80551cb63694af78ccca7a34f442588667032a064c94485d506be0db434182db032606440b8817719a60c140af55718a4e14d46ea8e031c0e174c9e886672ae212d2b0ed61d0bfe17ec6d2561d9cb6180c6ce43e387c61824b0dc4ed085d586602d8406ac2f064c0c7804b02715856b0a92791cad58562e993d1277e396ab09c61525dd58461058d62ac1f13b494b816d19bd4a5e0c9818f0a4e14d409c9297026d58361818696ac17064c0c884d902c158262e085c31b62013c6b1560783b6095ab02c22b044636b4a428d62a71b064c0ca938cac0709946c056018b965766aec8612abff0dc41b38195032217cc2fc827d01f157f624a8ac8abf7115c31655d98cc23742960d5d90e4926f64de92c107cd24f6222893cabf3023405255f780b606540c880f904ee3204afac20f0be251e24dec18f024226f2af9c3e72be31db404155ef832a064413b80f8abdb4a043a255eb86024cfaaf4cce702ea3762af3c193032205d40b48d671a020c040af55e58ace564aaf1c04d19b1578662295c7045207fc2fc8d70abbf097c14d55dd81f24a0aaedc5f903fd57663b883e6abaf575c12f825b1b39575e29c852f0a4e14d465a825d250557560ca819101f1574e6c4825b197557360c981952b9957466408205042231fca328c96ab9f08148175479832a064407c825928f157360f081c70b4a0092434c3a10775219e0c9819510ce21a401255cb8326065441e883f00495726ae284212b8f571c102821b1891571e6af820f18895716ae2821d0422357aae2cd71040a3662ae1c0670fc957060a381aeab7f181403d94aaab7b0b540ef55bb81420672adcc61b0c4216eaadbc3e107ba138aadac46b0a8202840ce94e72b4556ce2ea85d3096556c62a195afa42e1b2aad6c1cb039209eaad5c55b0132024429d8361035156a62a29502ab4f054c0ac802488830b6422055a584720a02ad1c5412a9d56861d8857302b606f2acfc56317ad567621784270bee498aacdc3b102ae06e2accd26f0b01565e30784090849565606181aaab2706cc124d26f0af90916124834f048956462b38a5eab1f16ac2d685af0d0e4c34012558d8b3e16a4318558b8c2e10f2ac4c349062153862a694e12aad11062ed81e48507146c220849c84ff0a0c1b2827eaa131504a8487a6ab0f11f437c53ffa7fe09f2ac2c5d103c9559633c838b0d8e1f9c3f4874d0e6e5592ac1c0bd034956062a18768aaff122408c557d80e607ea135c22f01b209aaaa3d5470fcd55ee32686ceaaf30e0c0e88333058155de2eb81e0aaeb036436ec26b0dba119aa89c11b2a2555ce2a686caaae30b5c341556f83ea0d12ab6c30100ee49c2ab5c7d50ecd558e04e95628e3b1c741355569869a0bb239fc07703f51c7638e873ea46f48dc15d5567aaae489c0cf458d8aa61632ab2c29503a2090c1aa82baaac7046c0d155618bf6190aaafc53f09f615e2aaec5d703bd492605e9248aab713ec24f555983a20aeaaabc54d0d9155562a687a6aaa70d4415d555182361272aa7c431088d553623e84f109a1552e2b7858eaa93144c24f55478f2e127aaa2c1f5263d550e31195418c3a16eaa9fc5d30c5154f63f694fcaa5b) (ReplayFast.packedGroup 6 0x1ccc6c443c980b606540c9928900520f2437f89c71a12478420294251b11342622c845b288632e629c83710a5e0d9c2938535032a064413e95dc938f521c02d819503264a242e5936912aa193432d89db288a11644e349dbac6e339237fd48700b606540c992890ee61bdc041820f13b64da49c086ff1a161ed470349db8326064466d816902ee340c6ca939102c2369425f85ed2c311bfe02d85cb0bf24da437f845912aa196c4e3d64511611bfe9b693c48793016c0ca8193251200a46ea83c9041e36144e3878d13b61dbc37f95f919721ccc6f489e98ca6116423b49db832a064c9448dd503220f9c1f28595091e5864b0b84bf19c605840b48d08938f495437e83e72bf2165465c84050e6611646f443c9832a064c9448dd5038e063c0418a89135e212c378802524aa012c0ed83e519c6049c554409f805234a41f180331be6172c29c81930a4e065411f824107921bc437786f324aa4aec3c7809f138e4a2422b93af032a064c94495cd0096276c329847708b237646fa8ce72b7a48b470e49db9c0222c46f4922d2b7a395a4e3c5390a5e149c29a8d6d1ace016c08f9369270234043da8d7c823f016cae389da813f0f2437792bb0de234a4120823f00520f8c0198df3044a271c08f947f013e35d49d792b70b32276e6af94050be251e4659459987b6064c0ca81c91bd9027ea3f83d524aa08fc01485390326063c29381952512115c9d78e0107ce16642e28e57270e027c67a411fa4aa090411f85390326063c29381951ad64a2422b8df507a60f9c2cc85c51c3a4e1c673809f935e027c08f49c79a52089401985390326149c0ca805b1ad64a2422b94b8879334a4120823f07c600cc6f983c900b6016402b8d8d1ad63434ae69369009657a21e4cd29048200a41f180331be6020c1078225079236346b588bb9bb24da4a438d0d02d2339a1e4cd29052a0a4c143822504820f8c0198df3032606541ea88bb08ee1e2c95d84050bd20f2494494431ae922ee1ea8d29052a0a4c1438225041e09040c9819508b2116c1e492891abe35d4af0827719650f266948241047e0f8c0198df30a72149c22b93af1c020f24458cd751bd2521c67a43c980520dc41af818f06ce05a421388b1138e276c4f486610cb60f2413e93691a2922c60c98191013e048c08e83e50ed6001c45888bb0a0a196c0b08d149be7064c0ca8c971be6090471d411fa4aa1b7c08f83e49be7325c6328e291c2a064c0ca8df31c7753046b84df39be6016c01481950322086ca3f8083298e391c37885950dfa57e4662947901f209dc6cc4df380b600a40c98195032211146fe92891ae2086c1208083298e1bcc2ca874725be116c23693b7198900ce1f18193032a0f7401981c9004a37cc63293c1009a33c420881771c754f0669483e3006637cc64b8c651c5237f40ca819307ba07240128027278235c40258cf1085e497c26c81691a254f06a0993c09be700cc2978535082637cc929841727021394ace4df3882e57ecafe86611be605ec6a255fd806618145d355fb8b9600cc3028c3d0c25525612b862e98c333bc0bd8ce2987b19846394033ac7e00cc62e8c37292a0f7429c81930a4e14d40ca95fb038e4a24012845718aa012c2228c3d082e318425a95fcabf75254b23865b0c2a172c29c837106be149c12b84132bf5591eb1f803318925254694837106ce09f4634825d0826317461b85390a4e115c62a8445152958fe0198c4918ba30dca4a8d290a720dc40c983670a4e14d40ca820d2b8e31449449487082e115c62a8c3d096a31842228495288609f4634825d169500cea4a8d290a72064c2938535032a00cc10782252b8e32046c88d852512521c20b84571b1212d466d8d95088a12540838970806734a4a4a803319020164b1f962501061bbc32393512886326ab22c1691a2952266fc8d690ca65222019cd29292a58fca21802907ba064c0ca8033038e0094025964500b2020c37886ef24aa191c9a88e2d1c0233d4222940f082e38fab22c033032a064c1ee81c7004a012cb20ccdb02ee105c6ca4033805259046c88d891abe00cca09d24528255906014805901061bc437792810c8e4d446ba80331c0158fe209949587c634a41b8819306be065464b8c651c523664014820f00b252546fe928904ae35c412089210202531c2ca9478a92b01641078029088a020c37886ef24aa191c1f385950f9e07bca4a8cc4ac7b083c02c86f526a158ee1128de4ac6732046ce8d8d2c5a32d2b18c27d2ba95896014802f191925562fc8612928725544a1893b051625aa4a1c2890522250a4aac9392c4a2552935d26b0c55589614b894aac4717a496f5571843608946b354a3805a00a463f53c1843600ca9c3c04b0881389632387cf19891dd602d8775270d382e71f87291bf5330e32387d087c734a4ab8822907c6330c64a8c930caa4f02661ccc32c7a14e429381950326330c94484570bae382c9df8e24a92b0964aea4e25832a064c66192890c1210bc69483e32ae2330c71286552c7538960ca8193251238947168df90ca2588a661cd292ae208a41f196252c8a58fca51949519861c94b1883150caa58cc716563f9a5255c4b12964504520f8c6b7902f0caa58fcb208d74ac7f34a481783e31ade55c4b129645045258cc378925521de58fab12c029045206540c885e500b6)))) (q (q (ReplayFast.packedGroup 6 0xd9c053827b0146320463a8c7f040a116c12d8a9681470d9c1b880a704f614e4051835f013e095c69e80051a52149c41f84570e921114433886b048221b6043893c90d7357c7a48cb30be2116c046825b2749219e0c98195004a219c43588ac907f0d9c1b8827b03260654021938d004a16d441f864b2bad21ae120845b196520feae488408e9335a465d8d890482116c12d8af2814f028c1af8371013e095c69e80051a5214e429380a707c619143a484570dfb57140c786fd0f8f021c47d892b0142248237ed5c50df91d26ae280430dfb348412095ca8c8b0d7c1b8809f04ae00149d78421256d0f8e1b883672c61029e6408c7f040a0f8c95b80a70842325a053c2050be2019c0ca8191014e52ea1f1c193032a0f8c64685d5008600942da943b0c5a326c32e8ca687c717c40338195032250ec64d93af192e19549b380a78f7a191c9b281ee81470d7c1b8809f04ae34f469485390a5e0d9c29383db002216942d984570c5a19340518c8d190231fcae880670be200eca1d8c9b275e197464b93670f7e1ef492a92810c8e4aec95687a903de4784144846b079a163c45340a381460d7c1b8809f04ae14e429383db08ae004469e8d2906ce575413e93af2b8a572c05381d3848235a2053c4451095028e2d9835f06e2027c12b85a50a72149c1ed84570c5a193469e8d2906ce09ec05180a72bae4ebcae281d31b3251c46c441d38be2096c65d8cc5023f084425440a790fa21fc222845b1975028e6408c7508b6096c43f409f9a7a06540c992890a72149c22b80051a5231f40ca8193038e010401292891a62149c29a844510963494108820d1a8e34b42119487096a351466a8495116900ce1ee8d36800b34a41b88367032a064401980051c1e027c71680a304fa364407c825d02023304231894e814734a41f180331be617e404f837106ce07fcb178280813f34a41f18033288637ca002c7c710d6027c69483e3006637cc41f800501461114647811f0791028e6fa805b08b2116c7008cbb0c2a196c2f9864504ee57d46c44005813e1f1c435883f08da34a421f83e3006637cc29c837103260d7c29783670a4e14d40ca819107b64a2412b93af079221b46b68e1904360904053845d0e8a1d2465e86fd25020c5407c81d3010609f400281c901460094090804d19cd21b629c852f0a4e14d40ca819100b6116422d8d752506086c12080f9010609649dd43c98792323a435c193032a528c9449624907f1f1c019883f191e34a41f18df310d6177c2f4937b193521ae96f820f043608946408c7f1912521c9b48c7702d231ea41fc7c7013e10fc69483e3006637cc222883f1bea21ac9d78e0128fe083c10d82251b1222c46b4486b9a520f8c0198df3013e111441f886b0f8e37d41b8835f04ae21b432d8e0128fe083c1128d8911633754a43936913b521b669483e3006637cc2e5897b020257fc309486b9a52193432992a91c0120fe3e380291a52027c21f83e3006637cc1b8819306be063c0ca928904ae4ebc41f8be30ca635d470c821b00b64b7c2ca94c6907f19840ca8193251220fc1208d7e907f06540c9928907b614bc293886b004a10741fa8a8b0b122c4c10d8b1709f635ba3e3c09f087e34a41f180331be60dc40c9835f032a30dc62c844518aa4a2412b8c45275e0904634865308b230f458c409f9a520f8c0198df30326065404f8c37107e31149448c5528861f1a052c03508ee51143c680050dfa02923e3cc59006a06540c88c690ca611642f4962d13d230ec3c6878b01f249543e3825927ea0f9a41fcd29013e30dc0198c5907c637cc1b8835f0a5e14d40e7824104ae20fc10c95c718a24da49c08c3f09d631bc2669443162a1164634483f813e0d7c1b881cf04ae30dc69482410066316441f8c6908b22a2a41fc35f06e2073c12b8d2907c600cc6f985998b96185432d862a814f06540c886532bbe0a6c9b28cbc813f34a41f180331be6172c0c98195013e323c02d80a7041e086c6408c7f25122554b128c8d0c9a196c9e283c988b2326a053c05b1a52064c0ca80a718fe4a24b128c8d01061bc437992550f1e0f9c4f4859519364b7c08fc45b2bee31d2053c05b1a520dc41af81cf005a095c04186f10dde1bcc92a92bb0f1e520464689e919364ebc2cc8c81280a17c4a3c8c74813f027c69480a704360d7c1b881cf04ae064c0ca883d151220fc6f692b6814f027c69483e3006637cc29c837103260d7c29785270a6a065405382571ada047cae3957103924da49c08d0109d635f4266886d161a579c01295e3256d047e02d802928fe020c6ba86ef275e4aec95b8599023d029e04f8d2907c600cc6f985390326149c0ca928908ae029c0ca8193038e063c1e48a89135e212c012804b03b6339c0908aa88793083c11288bb1b19029e29c8527032a064c9448457013e00a469483e3006637cc02d83c90eee1de43be92550dfa1e3c37b95f9014e020c1078225138e116437f83e5091e048cb0b88b08dff380437f8cba916322c466d87331955271e0ca81932512071c0c884750a8a2c2c53088af084e159c01284ed0afa076cac987af17060d2c38595028793016c29c8527032a064c9448457013e00a469483e3006637cc1e4822501061bcc3a385390a4e115c69483e3006637cc2e58195032224ac08095ff01f209649b6829a8dff) (ReplayFast.packedGroup 6 0x27a6af5945093b700a4a49808d0297052c37749c7832606540e4807b00491c862e4803b0e4207524dec4cd119125be10480828b371114042896e83d701dc18081fa82970714380864703de07ac06d859b0296001a4d7c2090bce525a4bcc0752ba9253600480f890fb01cc07c403380660d7c43e493d9b7238b49a88d9091770e3436548b59162083c6c884591b1922c66dc84591b6922b66e8820f1b51229e6e2820f1b392286950889da3e60eea43ec37106ce0014039827d00d221b60c88853820e03d2425c81b1063117422d8e18904b01eca39481b8a7214bc293853519824a0c22c8cbc80670d7c18c8371031e0d9c0c88005050200cc036807700f64f7408082b5103620944a588ff12260a4c1bf83a1127218944a689570a9e56ba412c28d12d9206e297853509d632dc6dc8dc51a0e36d46e6845d099a25e2019c37106be0d9c14080051036310408082b5006632dc6dc8dc51b021174132894e8067083caeb8cb51b3a00cc6c8481b82060014035852f0a6a01bc41284e306be0d9c29c864d0a4e0db415a88130b9610843078457068e0c5c34a85b10c6208fc40d4825800a0d7c08182b50846204e03687ff9a52351c1088d248f8f064c0c7935a8e871d0c6c082291b311d0e10782171b810d7e32e8d5a856b0644487853906e214bc1b385270a6a0a04496892301b232dc66092832bae116403d8cbc814709743a19350806711744a7400581460ad400294431c510016002803303921d2415a8d2903260654304835f008200943e382271bba4e041e892fb1c691f1e1ee8193031e06444098831084a1dc4428850502c2214c0a38d108ee3123c091961719d50d7e15a8c931a5200cc00281c90e9214e4293845706e20d7c0c782570ee240bc10e87c72b951fee222803504821c8e2e486ffa582075237ed6210b86518a15ac7ff0dfa00cc05185ff03fe096415a8635000a07243a481e70e4637d437f85e500c2023422d93a48e4706540c9803303921c8c01280a30e660ad429c8527000a1d2422b844502061fea391c7ff1a521bf432a80330a72149c00281c90e92115c05194430e660ad41b8835f0082095c391844521de1dbc3b9878f0dc611dcb108cb308b635aa3ffcd290dfa00cc29c8527000a07243a484570146510c15a837103260d7c0ca83dd004a010412b872321de1dcc37196211a411c8e020818f11421f1a37ec0330a72149c00281c90e92115c05194430e6634a415a837103260d7c0ca8dfd088a00d437e83dd004a010401f82571ae233c412085c913791bf66628193032a385422d88af12de021c01242b581460ad4a218c96856b34a401980a30e6631d42ff81ff04b200140e48193032a0ad4020802507ba323c22d81030ffd0ad60e4865518ea064c0ca8c7f043a0ad401283dd191e0f2622d884e856b31fc10e81c90e92323401d85c1056a4e0465185e326ce1efca4f87c0856b00fc63b8c7f06be0db464482db056a021c49241d3ac42526c39140a39a7a34a400280330146074c0e48749032606541e485d70082078c9c680252706535c37e8d31088a31f237ec3dd0a72149c22b884b104a22721e4cd29000a00cc05181d30a72149c0e4874908ae0dc41af825710fa00fc1e4947304b21bf44368dfd1ad2380445094892bda588237ec6fd19190f2629c852708ae0f245858a8b1142111463f821d192d22866fe821d1ad10f261e4886d10ff37d422c8e0090fb064c0ca802510d716942d9863083a708fc32281d30ee1191602095cc83a707243a481d3032614bc29a81950c8a029c1ee8605004a00fc37e82411ae243cc6ba85e10952089c6b392532702498c20c84e48dfb31fc64b8c9b18ee087432a85e12816125420c8c948c8b1d240e98193032a0ff43228c7f192e326c1e485c9043a213c9f0802500c2021c91f8c748c8b09042228d711aea3ea44f440a38a72149c002803303921d2422b8d2906e20d9c0ca81910bf207fc14080f10dfa191405147719926090481741d383a63232322c1930a5e149c0ca8087084600942c586450ee20e24149884f109656d442a40a386e20d9c01985f9000a07fc1408195032214e429780f10a4e07243a48457032621ac0438423004a162c427884b01462152435c37106ce00cc2fc800503fe0a0429c852703921d2422b8d29032614bc0ca8191083603c40438423004a162c37e8771104b0a6440dcd3d18fa34dc6a58d3108b2029622280a48ee3227445080a3114d1bf62e5835f06ce40ac1e64645831e206c412881d014711ac69e409f9a420864696403380660f8c0518005013e105469b409f9a52001404f835f06e2095c32285390a4e115c37e8c7c814f14e429785270a6a323c1208d6c80670d7c1b8809f04ae34f40028d2906ce09ec05380332bae20fcae288610482219cb1087250ee221ac87795d290d7010cae54867998a096c6cc48619abe096c659483f8c2a4df2019cd29014e0d9c1b8827b01460d7c04f8257000a063c0198861102e09040508d6b10f6105495b4033800a00cc3a4c193032a0f6c0218024806734a4053837101460d7c04f8257000a14e40c9818f0a5e149c29a819508ae00cc01287c72b8a106c6c682051ad9029e1b3837104f6028c04f80051a52323c6408c7518fe081412d83dd0326065405388410049029e04389228147027c69e8d2906e2)) (q (ReplayFast.packedGroup 6 0x640fe86350c2a05349778af328dd0db6002807708b6118c688814d8bca014c20384bf002e1ed40a681e72c3a37e47168e350c2a1edc71886ad276237720a6c1e72c3a17942eb8009003207f41b685350b824d9c1f383e90c9a10fc2478643029a078c16a88470ce2584c72d4847a6562c2a321d61d0d5a58520a6c64d24f237a206dc5e503fa31d445a86ef2576101422d8c9280fb07f403e8029190a31d4640805f192501f603f800500fa179402981fd0322020c37786472576101c25f80db196a488c9b540db8bca001402981fd01061bbc32392df08b636e42f281fd25be116c9e58d90814f001402981fd1b82325c662802901061bbc32380a71a2601dc6cc85f10f9d029e6e08cc5192e0014b168e4710ce01fc0a1807d0bfe029c12c8e530c2a197432140a780a607f401480830dde1c040468b0d01b9001e433800500a607f41b8836703224bcca5180830de21bbc94092bb014e0f54456825904f607d403b80071b8235c464b8cc51a26070ca638241011a1b7c2ca8a15029a101a003c3d5000a014c0fe94a301061bbc38092bb0bca101c58c8cb318fe340404680db029a053c42380069633001402981fd01061bbc95d85e5080e0f5438086f103862c6465b8c851a0e023436f814d01b52c660fe9499297e195464940a79c2a36d405387a91ad52c5ea1c8e4a962b32cc9d68d74951736d465b8dc11b8a1784496c46325bd22b603f800503fa0644080892d056a243c491835f01b224cc65b8cc50caa3302433c00500fe07f41b8836700f601d413d886725e6040445682b512460d7c4edc921051624ca4a9cd991b3a1ca46c4486780fe001403d836700ea0dc413d8101115a01d403c807b00a607f44a98c971a2633146cc886713b5254e0fe805300f601e403a814b03222a2caeb8913129e102c4a98b15028e32b258ac8b508ba1bbc6618d9c829733046888c931b2222d4014808d04b6052a545c0170c2a175c00c85fd0b7601d403c807b00a607f432a8a8b196a32b463a85e70052020c37783150c8e1f0c9a3860d199a2bce2df866719952a2e03d81fd116a1bbc32393cb1a4922d6a498c7c915b0d9c002807506e201ec13d8079002e07f46c08cb71b8232146838db90bce00a4a3d94931b8a1bc437783150c2a17f492a86470f8643bc9a38db11b9a1edc6e485bf0c1a193432148a7a4c21b2a3a1cd9104b633020fec033116a1d0c5798645000a01ec01988b515e6191400281fd0e8601cc03b83710a5e0d9c29a88a7045238546898cc5162a22b458582811c8e13ac727825f15152c5670a8b0d88b638a2453c033116a1d0c5798645000a01dc4534af395e637041118d6295e708a410d8d70916b027c62048ad80661d0c2ff81fd253a229c114821b1a2635c42eb8645000a00240f182d302d233c2453c0331a0e37041118d630bae191400280092c0a05a466f41fd83fa08ac1148dac83fb58ec6e0403380660cf4696403383fa22b42e58af30c8a001400481e300a6027c620852f0a6a510c9cf8b0b114e1934019833f0d32102c27188b5083a2c341078c851b6a36e4a228db0961b32046c88d8d288a36220fec1fd115b027c57986451882001403b807900e2510c4538b0d115a36d41078d8c961b32dc1078cb4915b0014038836700ee0dc413d8463115a575cb0148ad81fa253a429d6331b0107f65798645000a027c1b88367032207f42fb85f90be601f413e885283fb2bcc3228005001251942e581e30032027c620836706da2c3418881fd0c26198445641fd86e20d9c03981fd28860a02586c1c70b960db429a82d50ce255043094645808e1912579c09f15e617e45868b1318e52c3604f8af3161a17e46bf8b138b9640aa586c5f90b96086caec4b0b86e20d9c9ee952727012bceae38d811ac608246264a9789621aac6bc47c7809a1f1a3a4ca970e923192554c04501fd2a5e54b8d99041235c254bc2170446357a3a4cc4904163112322c5d704a6078204fca971a4a01b43a48d29000a191404f4a978e9234b41068d28951348fc3ffc0fb00091d261b883670a4e14d43a487ff00d201b4037806b04f6340c6838cad1a1a0844102825b1a263404a21948707a234542108cd31a3212ec2318d0b09322d4a3ffc74903260644002803d271a19143ff8cfd02c2057c1828a888fff1ffc94e8d011a0e0874689464584a61912544c52f0a6a106c21184e08e931d24409c009007a00123b8c193032a16cc2da80248e931dc43a4881300d201b403787ff152e108c0a1852f0a6a138c94b8a89040a037a54bd4430b9601bc0368069031e06542cd8a970bea021430993050c4a0322409c7490ee2050c29785350112001407d88130ffe106c21184e3252e2a2406f82052c1e36f2409d38d02860dc40c9852f06ce14d40ca81c9270207fc012828107ba13ac06f8d29043a510c6a347498ee22aa43a481c910252aa60368812952f14bc0a1853509d60d9c1b8827b1b7232dc6da8d811b8a37344188265151713345aa47ffab8a1ffa409c4212b921ffe6e096111b011dc62eb81e303c2094c002806d0ee210843ff477184a60014034806f06ce0dc4036827b05a60f440c785270a6a12ec2cd88132886575c04288ff12a2253c42587709027204c002459b8a72149c22b800500d201bc6dc8cb7190a36c46da845b0b352a266ca816d19b5) (q (ReplayFast.packedGroup 6 0x11402385c10c7601ec053807f031e036c3789255250220c413095ef205e1ea411f94ae81b70f744e38045008e170431d807b0106036caf782619c5a1ca469440db80aa3302053c08d000e07f405380db00120124022804704c234a432a83572bde11042e0863b0e524d9c6ba8cf50bc605d472d8de906064c4c12c86bf0ede1dcc3a386e3053e075c1da927c8d7f1ca491693491cae4f64705463b801206443df87c324aa4a0418a83e90106015c31d8cd32bd6582c630463b8c86579a220c1911ad233942e18e010bc218343df9281254e05a46ea95eb1a150d5e32a8049008e01141ee81fd088235a46728cbb0b86015404186f1062a4a043e181d70c1a0adc2f185e11c06381c1ab8e0088831954023804507ba01fc0fe818f0c764ab421f8105019e08fc35f86f1062a4a043e187a90e524d9c66c85e3245a110235fc08300aa32ba31dc1910ee6495437b87bf01064d9c02a80570bc632b4666830b267d11066ba8d7d1af20d5e30a86670ba64bba130c00701b6011400480a7011a07f4130808300b2015c66d8d032c1605dc6ca4261800e036c02380450092003c053808d013a07f418a87c308820d5c02c826086af0c543e186f124aa0f740fe8d811b12254c66d86550c2a17f491693671b42178c2e98da50cce16ea130c5c303fa1bc494081d70f520e0c18a87c30dde191c0c394bb135e5124618864f045e09841ab44419ad2358c6af85c10caa179c30640db814e02341ee800703fa064c0ca89c701b610fc22986bf0e02020c37886ef24aa191c22092ad1ad236240e387d1004a01d431d4701832606540298059004a071c6af46bf800e029c06d808d07ba271c0fe86bf08a610fc0fe86f1062a49543e18441255a52ec6c440db811a0f744e380a7000e07f40c7819501a208fc06d87a90e4a0c5435fc08301bb016469240db832a063c068825307ba271c0fe8d631abe195402c85e701061bbc18a86470f861f44a24936701b5029e0468007031e0654013802f005a00ac05385d508a60fec068841104a635bc54b8cd881b718ec12c8978814f19146b4408d800e01fc04680a701b6009c017802d005603740c7819501a2094c6b48cd90baa0fec256842c8c5b1c043db40db8d7e18b404e81fd031e0654707805b01061bc492a92811062034411f82530f52036c3e44831887e4ab438046bf8c5a07f435f86f10106016c69b46bfa5021af403f81fd0a72063c29785270a6a06542ea845307f6034421684ab047e094c3d48d6d1af2016c2f285bf01064ef4a3746bd80fe10a2316c61503fa002402480470d7e18b421f80b90d7a49549568df50e0235a432a94988d7f011c0248009013a07f429c852f0a4e14d411f80b70d7a495494087a91ada036c6b446bd8d7a1bc404146bd832a064402d805900aa363465e827701dd18b60238045009202740fe81910c5a1bc4041805b00b2015c6738d8d1a1a05d4af58dd88c5b07f494086bd19ca590c6b4864d0b86075c31682b70ba6380a35ed28124aa07f42e083e901b6339c6b58643824a075a06dc5c107a607f40c3805b0bca020c96f86ef062a4aec3e18407108e1af435f8c2f03861672053c1fd031e06546da805b0bca029c04186f1062a495494087c301b6110406896090c1a165e326862e888310fc22992ad1b61036e0fe823f04a61ea46b140a7831e065406d408d800e07f40c9818f0322029c0e4808d0882190c70c85e10ca2165c39485c10f7e1f0c92a831507d2020c247805300ae34340af83011bb205d49b08ce68b2f07f40c981951bea0f6c02480250b2e014ca4b4643813a07f40c3818f032a016c2f292df01061bc4377831524aa4a0495d87c3080e20c461a8867108e380432184530f5221b611f80d0908f15a42f285c128de211c1f34867986a15a42f2809d03fa061c02480471c0235d42e0948128de211e218948a906307f432884590e5252643e48049008e590a3e4c701031e06543dbc0d104a640ba380c4531bf111060e481fd032606540008027000600bc016802b0c8619442cb93a30c7601cc01283db2c86339412984411c0616fc9f08df88b2f14e40c7852f0a4e14d40ca8d6d0b2e37d2321c18f032a38042cb8d748c77063c0ca8cbb0b2e32ca046c0a7000e07f40c781951b6a37142f2808d1516036e013863a811b36d40e48073011a064c0ca8027005e00941ed8db0814f001c0fe818f032a029c02c85e701b636d46e287df196e053445892df0c7700bc0168db11ac6165e229836d84a603420a6c0590012009ca3c40db814e0164003809d03fa061c06d8c35029a00240138047010635d41308cb8829b036c70c807f03fa063c0ca8e2d0caa52646ba825301a20376229842881b7179c02c81fd031e065412e865126a21f94051872d0e5e165c2e0823f0f920c5431d8083004e0344229887f1bf1029e00381fd1b0236346ce8651293219146af408d91624b7a03ec00506e20d9c039827d00f9001e0028007011a039c0fe8936811b001c03ec07f10d9001e433800500a601fc0fe80071c2a36d465e8c8f011a524c377870100fa037412f80a71c3101f603f807d014f36d40fe81011c1e19541af893280fb32f44188e0e800f001c433800500a607f405385e500fa036c014808325be1bc4377831524aa4aec3e1836d1036014c03b8cad0f6a333465b85e50bae) (ReplayFast.packedGroup 6 0x1cb400382b51892316462681fd18ba50ecb0f8c68856b1cb40ea81fd083e0ad401e83e3030e38546da8d8d1bea383c07d8fe519790ad60fe8005010a01a41af82b487c707f41b8819306ce065401e818701f6021413d83e30e861c04426884f00491d0e3a18db88e5b07f40c98195039211840368005007a061c01287ff0e47213c69e8d370e03116c6574461800e31020eac007084630f40038423189a07f405392a903a903760fe80dd0a7214bc29385351b3a38b470c805f25050376aeb837106ce09f406e43e38326065442088430049075662c8c5d18d250ec6244187831e0654064814b8c4a032a06ec19101ea253c425881b08c6383a03ecd91196a11746ce400780fa001c69b408d86e20d9c95940078296023400381fd07ba271c2098461030e037469883dd138e06540c98025038e07540c7802f01061bc492a94790b2a0f9c21f80d1047e1c8469041d583aa36220c3c3dd011a271c0c3805900aa32d20c3c36707ba02344e3837104f634a40ca819308c200940e387710296001c20985f703fa4de40c341d5831e06546af81d507c61c82230c14b000e104c1ee808d138e34a40fe837106ce014c03a827b08c219140c344618bee4e120c3c461030e37e449e802f0de911860c781951aea38040168721010608fc37880d124aa520a0c3c18f032a194c0c3823f01a210fc0ea93510e5a1cbc3c7831508ee020c22e802f197507566af8d89005a57c4a4041878146357c3908d888297061c0fe808d1a5201f4002814b00a6001c03f8c8f0052020c377864703aa01cc6c69351288638620eac37106ce32f408094431c32212c14093a6830f0014003807f00ea040400281fd28860ad20a5c0530032383c4e3807900ea052a03ec08d000e064c0c7807d005200ac0c39625294631dc20e9487192a3224230813f05b20752230c007030e01f4014802b18ee589420e8c952946521c64484b103ab1abc64f418780fa00b43228d2080fb1c8c03e805b07fa34a404681fd0e0219140c380830dde4aec58a81d51036212c9d68e2c83ab016c0fe80830de249540c7819525be07542f4823f01a210fc22994811c01061e32281c9013a07f40c9819500e600941ed81870ee64b7c2f48d4a830f016c0fe80830dde4aec3789255030e38b46198df9205e17a4a4085c925be101c218846129151dce22c8d4a8e03016c04186ef0c8e1c02391d443000d01f6003944300b607f404186ef0c8e34a400385cb00fa1c8c2fc87730bd2184c3308e5e8ee714e429785270a6a4b7c3b9928308b638b23b9c45908c63302392c07f020d1c8e1fe88532bae1e4a380cd4b26a23492371c1fd031e065406580c9087e08fc12987231ac50f8e21f886c811b023400386e3011a0f8c6da8009000a01246d880471ac617240228cdf004e001c0fe8d8100b2020c3789255082e52dc6de43e38012023400381fd00b61b8ca218d811b8a0f8c3ef8cb68dc717e4b0041d58de21bbc94092bb080a16542f481d51ae90236003808d014e19846ad46bf88b2588a053c5f9174d0236053808d000e07f4a2180091b1a009c6ce83e30bd224b465a40a7811a001c0fe9443014d05362f88f4c814f079c013800907c6029c65e8cc12876331a053c05903ce020c377864725764d4449e94051c3102360048005000e029c20b80590bee011c0228049004e00240fe808d029a336404187210de21bbc11f92550c8e52049a8843f275e33d20a6c059008e009c0fe80830de21bbc92a864726a20534a5b83e71ade38fc21f87210c7708fc9d7414d808e07f42ca85c903de35d406dc259270902360468ce4814f001c0538417029a036c0bb863a8d7b19849a7463b82ea37822f1c5c928d9110609281231201036e29a80090a5e036a0a6c007001200140538045082e14bc29a8cef02f6338c06dd36928862c2c272925e814f001c0048005008a5902046c1772c7237ea003c00703fa02346e080a71bfa00bc2208d990bc6385406d85f100b2020c0a68e250ddd036e04684411b3201640038dc101b619146b845e3811a11046cc8059000e37040538dfd005e07f40c781950bc6002403a80db198a020c6b886f10dde094c92a864701a250bc21f94248bc70f740468007032606542f18d710c5b071c02380248bc7001c220808d1b3237040fe8059014e37f401780830de24a0492a85c901b60fa40eb8045024a33c2220c08d000e37040c8844107ba271c0228cf102ea178c6f280572bd6344a2f1c08d000e37040538dfd08820f744e380471ae217240228cf1005e07f404186f124aa4a041f4922d03ae123c72582b30d09110605386bc86af116c96f40db814e37f42e4802f03fa063c0ca80830e421bc411f9255291e0342053c1fd0326063c0ca83db0baa012422983fb01a208fc1298d71005a029c6cc81c9138e009470a805300e601dc0418cc51a261bc43779281257607549d687b50b8e391c727961d162d029e016807f00b2020c37886ef2502191c0ea85950b8e1f3c0f78e4b198a0964255897908590236003818f032a029c0468027005e00b4316408d814e023400380db06ae11041ee89c7009237e21abc1fd00a601ec1ab40db814e02340fe80db0bc6014c1abc0751b720d5c6c845e381b6029c220cd9100b236e40fe85e728f20d5ea5a8cc084c301643f240db83fa02341ee89c7000e))))) (q (q (q (ReplayFast.packedGroup 6 0xe342a88cba9a1302746844d759f5e05a47fe4d718fda1b226b7c24d06ed35ae1028e8c8297052c12b4d69837a01c48fc4d67872a04bc06081a29ac702246a2803f0345357e81e8f3704ca41726a3c25d2165351601e80889a7b34dc629822718cd34de6278daf0456370a698c06b02bd34b66d78d830426313a694c36b04ad2a5e2ad8a969a4b0e3490087132a79346699f94509a2b123429d4d139a26087c10990249a273a3c1038e8c9a23168c3094d0d8c6e3012164c2c906ed342e03493e29a131bac3a14d07a33240540b78ef89a0701ac0b24cb9871a32e2680c00d02c933d6036870299e301b49c14cef807e0b82673c3b324053396060825699c7050c0de4b198ab62c6266fc39d06420eea66dc15903753366154810d05b5334e1c086c8999b1b4c83a4ccb8da63572663c75f077d1b5e36b9062998b0d3c1334cc38c16416a660c1cd18f532f60fb923299771b2c9138742997347dca8c42378d8608dc1bb4c51870231441de4c75818e31d265bd1f70d9532d60c982a924051cde2a8838d0e6e066a646c0ed191932ce33b84ff29d132be0979594995b3ce4abe903e8e6f489c3b3470f8e6e1c3a61ad1f9012230d2655c07703fd329e2af853a99471a0416f4c9f825204bc0124c9b87420cec44e87c8992f47cc0d94c95887230d2649c09d0e850c7e0f4831f21f9323e1f78be286e30dac1ae837109d132360758024991306f49078164990b08ec6344c81855619c263fd07521621a9c85d4c7d85ba0b7c02581e098f70aa40124c77872a480c91082ab0b751c7695083a70e391f9603687e498eb15740d54c7382520092637cbe30012010c931842c98d309f4624828098cb10dc21c823c98c3425c817820b2085316679a8f3304163d02622c1a7188a06a2274d22109d20dda62ac04728c931463b091f70ee131360399380989301cc9c14c45808a033261fc1a9034e011434e4c3da42a0efa61dc2ab06ed30de44e92a2986b06f48fc807101e530ce02483fa9863006c0b24c2f8d0242e25f1c42f27e210925c1c06d03f52d5604b823c96a70b0c1bb4b19826606aa3ffc55b0ffd2c5e3a083ba962b47c4586c3a103652c2e3a083bc95e70ec41bb4853872e214a54bc3950266031c0d54a8b866e0efa544c397034d276e31e863f0b75271e02294c4935f063cad542838a220a0a4bcc3812b61254e29f955a927b0874a5f49338bca51ba319c00b0c6524c602d8404925b11acad149018ad6570245ac3332ac922c61c29502915b088ca4c487f8072516a17bc11305ed11fe1ec847e811f0634047481b8712206a3a1c38d0e8521b601d94808f27019c3c94867807248b2430c5fd294921661c5955690af0e64a6f48538ab653ea427c5d103c5213610893ca909701943da4847875a4b123d2d1a50d3e1a9c35291948f47063c3d2470183221e8a371c5d70e010b2e16586e287c717641f1484387ba271a420c04f28a520c602793269037153cadd48138a9e4f6cadd48078a8a0e14280857d24a256a23ffc1a70352024493647fd826206aa3fcc38d0aa21c2c8fb819b2a261d9a3f9c54902460e340cd47e580d209fa3efc1450b051f462b185450af91f3e19d83be828305040d847c98ad6051c0d847b78ae21b342c7451d8862151c28e477384fa0a04048950a8ee30e04a7f47438aa20672396c4c11e5d1c8e2ae81a88e03011c12981e4889f1124227853a85e7174cb0942f185e60d4417846ff840606f2371c10f295918b602c94488b37175c12881e088c3495494093ec87c70134a1f43c9807617241f4436780d64a2a1afc35f06ce08a410b8f4e86cf3d841078f5486bf39b473782111ce50ade0c981950c590ad62e99376830f4954956408d80e203e203ec049085d001e0038c4100fa023403487fe811b01f40fe80851026064c0ca808d004a0f74391408d86ce0724ad688411a4a32bc12d8d2880fb204c0fe8193032a01f404681c90fe60092046c07d000a0644980807d000a204c2cd930508a602340ca837103260d9c13d818710c21fdc3fc8024830f07f4409807d000a166c982843f08a606540c780c9047e02340c38193056e0ad41ee841b1bfa37e40128655100901f603e81fd0a5e14d4037806d00d201ac271836706e209ec0c88923121e24c40a38d071a06096c65642b7832a063c064823f260a10fc2cd81fd011a1b8c15ac5c907c507562e4803b056d01f6230841900f9037605f862880fb07540fe8193032a0ad4230841f102601f46e08e151c5203741af8d990392009454483c919890d7e06e805f1512331206ec06d00d2366402f8cc480fb07f41b8836700fa0d7c2cd800500da01a413d80dc8b37063c0ca859a81bb07f40c7819501ba166e12980c881bb00142cd80691266248c32a874280fb07f41b8836700fa00142cd92f3010a01b403489db04f6248a03ec1fd06e2063c29783670a6a06541af80c9019608fc21f861f011a01f4036806900d6037413d956109d6037c2e183e30dc737d46fc8d8900be32ea03ec18f032a032c21f80c9047e064c9c6807d004a1bfc2e083e30dc640ba37fcdf90dc71954403407da47e01f20a6c06702990f8e01d86fe811b358c6d8803b0dc501f60e4808d0ffa212c40d807d1c1e38b403387de86bf02141af8d290caa34f21afc193032a216442b8024856f48b415b945e856b) (ReplayFast.packedGroup 6 0x4e6602c825d041e17ac9cc55138a8614fc5e8550ba3e6381aa81c4fd09ee303a809c68d202553ee6928bec9da3434c88282091da136366c694fb0422089c75b54fb9b1a3afc1068ee2a9e3168cb1a4ebd91f624d4692892e9d5353c475e82051d5153c610d820f218553a605c8024a86f0aa4a1b54e18b4e16d431854df8bae5322a6ec163023109262b38249035d531e2a185450a8227aaa62c9110526245a981c67f260553062a1854112e552fead98630a9770b8416f839503c127fe2a185450a7e27faa5cd059212a41148508f3f1fca41eaa5bc67728e130ce2ea8c32a96b0d8c1ac82e2943700fc17145198a320ce41918a1aa95f0dfc1be8381137d52b61ac82daa94b159c12481b0992f0e8464b4b53859a2d4aa51c5d90d01527e1b5835d05c5526ea4d90fd220e08ac75a549ba9363b4c10a8ec8a937085c109913c998f47c4663493b8a8615045314939927224ea5dec5430a822ef263dd22118f60ddaa40c25f04b64122543d1ff077d24ee4a5893b29022a1aa4cc5ab0b3e1a026f2c3811bca334aa4bc913122e0a344874723817a1c8aa49c7710702485aa47c567074249be2bf926f0365522e44e81b2a9130e9caf24519943a0c9c52745178ebe145c28c8758a9070e7c9478e07146952061438928942f150c2a0853f17d52856a408a1705122852a40c28d052628aaa3dc5670742564aa37c3370642249a700c33d1565328e7008ca2927351bc49c8293124551e61be8381128951ce578838b168930c60098c30a8e30e2ca70546f85120a34490493b850e24eaa36c55b10ad518e00a8009027d516e1d08a7e8e6b0e9c3e442438e6a090aa2ac04b2a39514e27c81470e321f2293ec55124fa1e82a24d33329aa068aa22c37705ea09ea9f1c90109f236260a38d888bc749142f1527f8bb61a0a60ac6670d06167c93f4b93a7c630545c953e38cf24f8a78ec55b035139ce03881608613006c0068e7285630c241584f01866a0cec5bf4e699cd23c740bb8f009c1f01a470780f09c33002c70c543f801600240785439a4ce340aa17c04101110ac6089866f0561504e1c29412a84b074456054138a9653c23f1d1ff0fc531d61cc8c74a80b085c88753f58692450a3fec55b073203043fe53f184163bca15cc74b057127ee09089faa7c719dc5c553d982463e9a9e5c1d1204d399e99981dd0082399a9e2cf09266640a2132c265221d4f061c086caa777121c29d52c78c024b1a64ac52b19294ede0929208a7630e945d953af87260b929d6c07f03054e9e1c386c889ab16ac26a53a58016006c09e531ba63648e29d1c1211f291a1e2ec8686a723175c31440ef803a005c077538d803600540794c158cf63052335c66b0d054e1692188b0a6fb0ebc919537b8b5e16d432040cb8036032a9bcc67d0a920494a9553778d9e545a4fdc12513f54db61c39572a6cf4adc9139506a6cb0cb46de88b09a1b34345b75361875a4d6e1c883cca69315449725347873a2eca99fc5f70b7534366868c289bb30ec46ec4e039c061c32993c32f07754c4e1ae83c6a4d7174c93553058bae4bea980c047109d4bee02081e2a5e7173430985ab0d054b9693e9218a58317e462452b7870a152c093819aa5670e741dd52a78b3e1a0a94bc70b03354a2611191a0a507013ca2a527d8fd61bac4585267801a00540444d718aa20e346b88742a4c3011ca35525f8a56115a91fc3e107b612ca916c4d320b1488e5d992158d1a307a680d0151a020332900c6152c5547be03a8069085146960048138a17b0a0413e807326014056009800901993ea634c91a89eab0fe409a92669cd751447354f4f9cae010416d4f338c163ccca7f4f4d871e4be27a4c2151d8d3cce27f867729c53cbe204842c9d4b08e405894149ce703340d5469b8b6216a434d4e6f8a0a1204736c3ed24cd1f6e2e9862a8eaf1d5c3ed4e5f80ee09fa72dc1cb039209f272bc2db1c020782729c5d70c55393e36192e49c9709b498f4e47890214142ac83ed096538fe2e586131c7716a43154e3582ae05440124e319c5201dc13d4c3b8d8230ea716c045008e0b82714c28104f638962ff93829c3b3a74747820b1d19386600480f29c2b2ecc57481e916dd383e00580888ceb351401e80130191167633a859c995f15741cb8cae85df1a341774e0b891214ea703c37d07791c6638c8e0389be05fa639c853072e063c2ae87a30c6631ca2d0c5a10d0131ce6398a889c030b6c2ed82de9bfb1a2c2754af3854e2bca38ec22f0e3937ee16e85d718f937d61c594fe98cb31941bb4df3807e04e2123c70f048d37b603480889bd315cc0e04de5a3fe0ef26f0c54b024613fc2514ddd875a47e2692c1231a4937662b9815b038137561d691ee8e3b18dc38e4dcd8d1a11f4278814f09a1372611091069ae31c4c6b84dc58a66149425a4dc1828605fa6ded215077505062b581409b6b53740c24dad8a9636b26cecd9d21aa548c7694d9d9b3a085c11190bc9b63152c1bf8dad8246066a6d4c06900da09ea6d2c33b067a2b026d0cedb221e082486e4d6f872a0b0c6b74d9d9d4a082c75a4d99824648226cac3fb2942012412b4ce5872a076c6724d918b5a16cc3204d118bea344434b4d8d844a08a410791129b1335e438c4d85871a48026c0c1e9209d35fe7638edb04223bf26bec2a7061935e626f81829977)) (q (ReplayFast.packedGroup 6 0x1914b3286c30bae18c411f8d8b0b82214463c83e724aa11da6c5c0a5193131e62eb8645007200d463c960d190e012c1138c8a88ef11643c684769593116436186c1038e174456488d10b752b262e886c315912b1eb3286c3158e37fc2e886290cc23832563c8511b66089c11482111bae315c6c5806d27022b1a676c06108b64fea428c8511a652b1eb318e0890a333b4b3286c30d8221442eb86290c9a38e471585e52816123c24c86811c6521465638e65158e0ff4428860908492146676811b158e3714b328850958f33b4b32966f2c7e394c428cac72cda1264428960d8d861b040e386450bae32642dd8ac98c1e18a2563c4451592126456394431c99394eb32966f2c7e33b42f28e53088a12a456486550932372a729cced2cca59bcb1f85e502360d841b7966d10ce126434f876b15be2b24a0592bb0cf2193432a846d1556394c8f082df2c1a360ab1fc6c12c7d59beb328acd0a122ba42358ad6acdb191465056698d8638e43144ced99da350271cc6611c7133b667696650d8659a4222966d0ba219143148661195159b622294a72cda19146458ca10d5a3262b36c5d7009559ae23e879124112b1e72c8459158d33b667696672cd359945665667888a191463c4def8d561ac46f746398982369a2cecdff0b8a58346cd80670be207141ea85250a66046c24c886709761dac32392bb2cce4bdc8f085fb097e392434c82e703e618e42ce8c1cac1b1b04301960caccf1b0434a8697097e0c0c97b8d9aa90b083c6e14e658bb6599a025c04b2909395672a869f1cc9599e36094a71b8a1a02b32c5370a4a191422b5649a67e071c2ee95af1b3621046e1820f2c91598e353869f1bae49fc70256619cba1a7c72c565f8956597634f8c6c952331ac625837306d209f4627821115214cfe0e385d1267d2a4612e8a90ac77180c6ed963b1c2d56be36186c107ba56bab2dc6550c9e371ab2cc2d90dc5595e36093c289af1b0426b56558a5a0f6c0e385dd0a4a1b0c29b8375258e369c93f869f1b4534166c9927f1b4616fc02d9633009e4f844998d9f0f7a1f0c2fd92bb062a369c42580831a0a00ac66e82d3095a4c52b29c65518bd135e30084d70d29394e3618ca504a6394ab28d6330bba0f6c361853706ea14b429281c72c6e16fc70f8e43258e1a947315637aca2183432a9636aca31b0c29b83750a5a14947088e33258e4b5293fc6c124fd593eb1980590d8236dcb27927f1b95593e2df869f1b9e17ec6e393e11b754ef630693bd2c1d4d7637792bb26ba4bdab26c5e70d821bbc18a92bb0f864bdc07b864d0c1a1a342df8e6324ff0b5493f564b8e5e0c54b075649ac6617f4724823f00b2370c05186531c55136e26d8694a67f1b0c36083dd267d37de361853706ea14b42928e091bee0f749635647805200ac63c56458d5a38cab20c5dd0d825902b21c6b10d32136c709564189561a02b15ce370d4e377a6f1d62b1bc558fe2ed8680ac771a9c71056398b161b4ab1bc64f1b6e17f46e356358b3e1a52b19c6c30d82071c1ed85dd0b7558c63538da6ac5f1ac43528df0ac571a9c7225625ac4a50ec6ef86b1083e389ab12cd870d62107c6cb414d84ba053237fc3010dfd229e23888a6ac470e4c0d1541f8ab2507c25d561f9c3a088c10b9024955300fc554561d8246380c6d6471d81b21c72b0cc38b114d585e2b3854324dd49862b883ad03793efe16a92609df3194c0514e819f7e3be40bc8e809f7f05ec0ba8fbeac2b081c887561185ce191c9b5560b8052582a4b7c02d12dd583e02c960b841e020a97bc5f125ed582612c8792ac0b40a481f82091d25076601d81d8ac07154c259560183a20cc486755ff87263c72afec5310a4612caafdc06d03fd469600a91a4abf314042c055f79f223e747c98f9f0436108c73b55f5828a0e94a5247cb8aa6140c3e555ef8aa215e49278766abdb1f54669555f8cee15342b1955f0f5e47dc36255eb8dd21ecaaf4c3bb0dc21602af3c54512194c9e1bd932689eb158c27a857caa8f541c33e9546abc701ccaed4dcd8ad637329b1c06126c53f961088fe48c67063c3194b0786fe2c1a2e6c5cd12a956a61c295a890c301e443055e1805a40baac7c59f2b1d523601d948c8ee7396c3b953cd80e24f322f7c0670bdd204e1c48812914f150c45355c987ea50dc012512586fe5722768c21d040a4492754cea91da157766928a72abab575406855d9873e0e7459c552387ba0724a9155d787161b22aeac01b0271574e1c4819caba30d641884b0787122c1aae6c381196d572e009800901a157266de819cab8f3b3c1049102ab8b208433b8828ab83159c2b18a78ab7b159c48f55bba44e5552adac3a10f9156c603b931ca57f0e8495f55af8c0a16ea619c453186556ae93b84e0ab47088c1049124ab2b0d8c1ac82dcab27160437083beaae3006c00680ccaacb044409c5307840a086c75d4d3d9b3a2d4c6e18c4f042e360a69bcd3d1a6d38b67169306aac30dac1538c68960f0e34583555b801a0aa40968e5696330e5c58c5437890a50daaabce9120b6085c81e530385564c0a579c19115e534f669e82250452379aaa0c3e10b6e16b434b84e0a937327c0d34d8d9b1a526aa9ec3e10b6e16b434b84eaa98b531448755278bae18c2a91c6052b7125c62a0853f12e14d362e9934d0c6154662e685d105b9) (q (ReplayFast.packedGroup 6 0x177415082e900960ff41309649014a58cc2ef8e1719d217cc2fc802b1b6e386c5a58d8e84c30ff405285dd05d2012c94182d5054258cc2ef8841047e0f6c36186c1038e098470f8ce90b7e00ac6db82290caa047cb1b8d8f0f824bbc3a38e1b0536577c0b48259197e343c180957c84c3071c05285dd2b5e0ba4b2a80a52c664a0c1fe81c70bba56bc30482610a5a0f6c29286c30a6e0dd496382e905aa0a842ef80590de6020c18a87c3082259421fec0a525060ba416a82a118b631b499f84d718cd0ba615080a52c6617741ed86c30a6e0dd429683690a4a0dbc0e383fd18b6314c99f95af258e17f46338c4b061e31c41748a9087fb0a84052963307fa17e4302963a87fb0a840528841047e58cc1fe96491c2e36dc6ed8d8f0be6089402c8ef91c350ff615080a52c66177c3048d370c8a0ff46488db71bb6363c01488510d4e097471085fb1c350ff630480a52c66177c420823f0bba0f6c361853706ea14b429281c7258e17f4b2d85db07fa36bc6f58b4b1b0d0ff6b1880590d4e373c0518e5c85430ff40529633054217e4216859d014a58cc15086030d860f6c36085dd25de17e461c8d37189a12ac72e86a71bd512ae62680a516b21afca5384ab1866591a626ce490c8a51fc64c4c39814a4a0c16a82a12c66180c2fc8d4925b2167405296330542180c36183db0d82177497782292cc22d6602d947f27c216fcb36459d87fa1b0c05283db0d82177415092ef2c66180c2fc884118ce31ac63886452cb611642ce86252942597c216459d820e25ea150c0a52c660a842ce8c4f2ca6194c63385f318d51676150864d014a58cc5ac86550ca630e47248d9f0b3a313261cc0a52c66177c2f98d9b0c8a326401492e710a12d6602d82a10c9a0294b1992831b0619145648c87087e00a45ac8dc32cb6098404186ef0c8e582407b4b599b0619342f98dc708b2374ca1e85ef8aee1b3a150c0a52c660a845ac85ef1b8619142f98c871b8e51fc696948719c205dc20e8dbe8bdf0294b1982a116b230e42f985fb1b363944322820f0bb617ba61cc0a518ae366c61c82251b0e521c66e8177083a365a62bc0a52c66083ca1d8e49189b19142fa8c4d1cba00a42f74b5986e60da46278c4b18ce17cc13e8c6b08b209743078b5885430a8462b8c4f189631ac108943a98af18241fe80a52c66181c941805b04c230e462b8083005219146264c578dde58449ae4c4d990e50ec64e4c399b3e1914a3f8c82854318240529633250617ec61c82610542360c6d386450bb61dd46cb8d050d4e361a150c0a52506182413096330bf60ff437982a11b9e1a9cb278dae85430a84b0746f38c1219142ed42a1814a58cc2fd8841047e1bbc379864725761d1c9b5879325ee0a8412c83230d1a59346f845db814a177401496470096176a61cc0a52c6617ec9418c710d4e314c16a965c969b125c5fc4ac788b611646644a958a5a1494b1c45db993232943538c8a8b3b371c1078d9e88ef012c25b426180fe0dcc1ba83691a6e08a469e411f842e179c32a93bc814b2b1c54a933f07ba047c23b96650d82071c32285d715921674aa195af0bfa02942228c99193a321c64185c104c102960e38a950bae4cfc05285db1bfd2d2e12e8850958f59945668ac7152a4cfc08f81c71b86085c2eb95af1b052b1e54a933f07ba047cb3286c1038e08a41078d9b159216743029542823f047c052933f2cca2b243308e22823f047c54ac0a51a71047e23b9665038e2a545638c570c8a175c5648b4b187256bc627864d0bc2047c6254b4b87ba11dcb3286c30d82071c32285d7159256bc2dd864d0bbe17f464e8dc7023e367a563c41907ba599436081c71cca2b1c35586a51cc62b242ce86012a852b1e1ee86c30a6e0dd42968525038e390c2eb869f258e391254ac3dd08ee599436183730d820da42928533038e37fc63386450bae3264ad785bb1b8611146cd85fd1c9209f412e8a95083210241068e3d169a379c279927f09662d2a26bc69f0d5631c426b8c62917309743164851841e0164a3b960e8bb7598c6fb4477814a384499f8e2b08ee0294708933f1c560f74361853706ea14b429281c70bb64b1c93f962a8b3b1b0ca9344779c661a7c3558e3709ae389a052c0a510a211dc715859d1c6636ec11482270422317c6ef8d9327d64b522cecdbb0452089c62f83d11bbd11de05296650ba259a2052d665014a11dc2e886c30cb618a223bc0a5158e11dc2228d8b0c8a19746544477acca2b24052865d2cca175c052885108ee36ac2ce8217290916766d588511ba608446338851042208346f383d10096393472a8cf30b3a394223bc6c10e66584c457845b19a1029656388512cca1b0c0e384771b16193432285d70c62327411f8dc7088a029422d8cc9117231ac6268e49044e08446f58d9f07a24facb304c4d8cc2398245cc3fd0d8214b42998229044a083c7248deb1b3e4da42fc8c4d09d6345caa18e5d099a22e26c5d665159111deb328477159131e607d8d4495931b0c9c84477acca2b1c1fe8ac908b2214436186c10a4a14cc0e3864d0c8a175c318823f1b1611dcaa188af0852111464382271916012c1e884bb2cce328424c88c488ef2b1c22c86452cca1b0c2eb8631047e362c42885ad08ee11146438227045208446458c3919060f443018ca10d3e329223bcac708b2) (ReplayFast.packedGroup 6 0x1eba45fc5430a8222fa419c5650ace20ca67fd0fb22ea081489b4cfb831e15749064cf78ab212ea679c305079d1f663ec86b899d30854a2b4ce18176040a66ec54b0cf64822668c32f0cf20e043b4952b0fda0d4458b4cbf804600441cc8cbe99930f7c1ed855d017a115a65fc0bb28da04f40d14ca988da553a652c0bd1631327624b8f9c993347fc4344c918aba02f40d54c8b867e511a16fc38f05bd321e2ae9582990719dc6364c71a1b243241078eae98db0e0490942df854e0cfc16f4c6b8702337a631c46b2a1123669288580904323640be882098bf344cb02451d8e261472052c0a511ed315e62b846308b23d4a62bd12708b63d5a617c56f09c126f62998fd691bf0874102912c8bc7178c8a748d58ade138a466c3ad296523161d592d290e309046b848559b5a0e243128870903b23340be881c85d70ecc8fc40a58b66169446280a50aaa18a2052c17d18ae231446a85ad0b4a008c00c80110b6e0f6c46f88550a12141c1b78361014a1a0434a86d11aa23564ae281a7027a0b7419f93832516226469382eb19fd237e462858b0ade237a46ad09f0b220f748498d5d18ae16cc2d685a5004600641ef85b707c214242838681217257142ab853b0d2a15c485d864102c242d47ef8459137923160be85a50b6e317c46285530aae571461748c598be16441ee9093118a05f462b85ad0b4a008c00c83df0b6e0f8429d856f0ae2142434a868102c242ec85c8fdf099a19dc46a4c5f82fa315c462885507ba0f6c62dc661084923162d283dd0b6e14b46ae8d391a8219746a684590d12231434086771aa1315e0c7852f0b4a16dc34495c50d02353a629c4ed0af92b265648d84987356ec40d46b385224a3a0bec17d0d652a461d981bc91bf16b42d283db0c262f8a46bc28f0cb121562c38585241905f60be88550a1223a242ac17d0aa232e43d78d2510a923261c783cc90ab13b42be88550aca14144624855919215f20bec17d15221ace69288dc82fb0f6c1ee8425187232e43e987050c12109c03f88551a4a235c19e86b3023636140be81850e26050c27c87ed11be1d9cadb86730a3e48fa359c3dd07b60f8425c84b50ce6147c35986b90d1613e427088de987330e45accb59189b32e43d74c398ac2159c46495b707ba55040ad883a919315942b188c896b315445a6c5010af922f61c691f72ae522be45e88af08e2232a45ec46b08de22f25a5c44519752b26913951a95230f6c1f08553152212d454ac67302361cda548c3db07c2580a4d8c09d197501f601e807c8147194405145e3a2ca13347fa43eb8072172410c85e307d526ae17d93e890a3185430c82809087049409089b08de72aac09189aa8c73170c30645db872653e22cec38b0a861b2a299c5331fa613148484533898613047ee4497892e3e5c2498fa2892f125c24a908088ef087423b44d78aa6162a255c4ab20b6088482844ab843a0864836447786ea088489d4375a31608648ac42e98b86087449942a180760fa2130c04f042a210cadf421584c2085471380a52c664a0c1748ddf05aa38cc35586a105410ba635486b1054338dc2fa8e2a84c30a8410a82611c550a8620e80a484c3098410a8ddf2c8a59040524261842a0294b19928305aa098430192d7014a58cc13085f9042a38aa130c215014a098420e8e2a84c3098410a80a51c6e4a0c16a869f1c650986052928305aa0294b1985fb0bea180410a8dbb1c2238cc6c98e2b1c5e16fcae14215814a098420f8214853702fc081421585360294b1982e906ea180c10a837508ee1a6405282a107da0294b1983750bf60a6c30492831592198ca6b8a9488ef0294b1983750c0617ec30082e905360984296853309c61a4c23b8daf1b0e376ca1d8dea88ef1ac4b218dbf2c4a39021fec38d242e546a10ac3fd1b0608546d7437585360ba4b17829b1bc60ba61508261014a1774292853307a211da150c29b04c2029442096330bba0f6c36186c10a5a14cc20a94a1083e0a8497786032cb6189427082e915ba2b4c57184ab08b213c470942e98a5a02942ee8261082a107c29996330542180c27088410536528436183db0d824bbc312965b009e0dd41748c0d09ae371c72082271bd60f440258e59092e33da26bc0a504c2105420f96330542180c14d837508b2384c3528e2085d314b429984e105d2089c255845908ba376c7098e21197e1314687830124225142255ce1b1cba13047204375853602942ee94a105421b0c1ed86c125de596c420862518110ba66db8dcf098236fa150c0a529421774130841f082a0a6c42082a12cb6189457682e91b6e360c6e38dbf042a11646d78bf907a2012c6e5849719c10ba605288410536528415086252cb617741308415083e08441fe8d8f1b2e367c1e8804b08b2368c5a68cdc85430294a508261083e0a6c42082a11b7e365c312865504222bb2150c52d014a17741308415083e14ccb1985fb09c2528414d884105420dd417494a7009637ba150c52d014a17741308415083e14ccb1985fb09c2528414d88410d821a0415043758a5a02942ee8261082a107c29984e129420a6c42086c1092e1a041ba43fd8422089c6c342e999d2338467d82e919b90dd670f8dcb1cc6368c174c6250caa13041088ae285431aac6e586250caa2b7460682110c72363a14dc261014a10846a44261814a)))) (q (q (ReplayFast.packedGroup 6 0x22740d850d9854e551285fc55307da1d3c28485310969420635d85490db53fd6839906b0d4a41b2709c5711c253e5e1d992c499a3046c6684f8f828e13dca524f7d876603a40dc4f57874239627a9c3b31ca53cf619d88689d7f0e4c2ab94cd1cc2069a757d1f91ad21ffa732c5631c41398e27b87d08dc31b842be4e61a4c238d44234e59870254c41de42b784660ada72bd269056f09ec15b82569cab13fc19d961c9a9312dc9e884b28e0315c43804d238aa24d9265fc2151a56348c65f821d1a91394e2b892c5002206f2728c3a10e331c640d84e4986760e0469e4e45a3e24a82721c37f067636f66de8dac9c830c045c14251849a09441bb4e3d841e4d4271cc47325c24fea71bc02f00b257ca71ac091008a0042719d1f91c5f0d640d44e2b86924142713c6150c61388e2e484950541388629f857c9c3f0fc406184569c370e04a7f91ff18d5385e2b793f89c2715542c74e118c2e025421e4011802247ea706c0112b913826008949a998300446604c7b802231ea64fc011193d37fe0088e3498e700446394c8d8022323263bc01118ed13a600884e886e300441b847ff80221ffa3b9c0110ee537de008961285e700441794df18022550a4edc01113b537be00895a69bd70044adc4de7802249b26efc0112a71375e00893cc9b93004497e4dab80224bba2ddc0110b750096008802483e3179c02c821f1b560ca40f84dab8b86087c016872b25020cd40eb4da7a69633b26cdcd9b1efa116c8db4d9b88b211747bb4d8fa1121ac48454d6d895a4a426afc5492a8d353e22d96268e071c0c18881fa99f708546914461821a00fc2304cbf8d86172c3144c5b807e01ac0868165267604f2629c5cb154d312e2fc8cf0954f1984315496f80b225ba47bc565100d23c610a821d04223582476c215043a08a462348e9842a3592471c21d040a366a46ec21506e614dc1b0852508ae5252468c2050436312a465c2151b0635941048c4e918730045b586371845136e360836906de0c3c18685f509b522fe088920f06b2069a457c32d1a79066609181989133001c13a4891871a0284ab3488986d60d7416d41d3843a09040e9424583a2091243bc011015a53a2435c011016a4d1242fcfd11d2605a47ca4843866a0cec55346f390861bca15bc0110bae584a002c011056e0012001d62700064b7a42ac00d267920eeaab88331d3a083c823483384520844747432b865620be14983be905313348444827a13237bc84348218a86353a40ec0e9076649a240ac3b329d916b61c09330814b15cc1754011814a004436985ac901f3a64404d06902ea3e6a2d9c16f20d116b684f8deb11a1169601786be82fb1404854401f871a067a00cc0d502f9004640780190b66169400892490c510046417801f107616b400880a511d2007c419857f0f5e1c2c3d691f1254656a444c94d7112100464078011014a23a429e85430a8a215c41447f5899a41522d6c80f0032029447488af2492207423788ec803f0064478880f0b5a1694309801f10be2224305828f20b516de19f929287bb140446c42659ed209948b943db875648ca0bed4811abd008e05d82568033203c05288e9002216b41ee85b707b605f405d9247197e535c28f86970a020064aa088e318b6478a00cc0a511d200440be8cbf29ae02ec923851f0a02588c08d946d0c4a0e441ee80230032142ca9e81070286057c03f83ad078e0c6445f81810e0a47dc46e950511ed15ee1c48dac87c319dcaeb43df8d9e4eba110c22b04423aca103d0bf040e086410e82052225081e6d582071b9100460088876803f0eb446185ad01d20a04a14827f06ba35b2008c86b014a23a41ef83db0022115c9528d8f0a7a15746d3882109f615f43d7870b23ee202442a8828802315ec40a80a511d221ac008801f01920f8467d856109da1fd240ac3dd00320f6c6a284268af7027440a886b014a23a41ee83db2492377c41388cb0a8a1594ae9870b0f5e15ec6eb8c53084d375e07d8dd68af7029447485010af5377e4359249103a230c6f38dd71bbe42646f7c4631e79375e4618dd71bbd379e1ee83db01f610a46f386611bd7230c1ee909308b242d26f3c661213d20563268d8e90131b2ca8d838b10291fd63fa88090716150c6f1c6e50d9535de76782191dbd34ce13689aa87c30f8410a902f0b6616944358d330c550f862d985a510d618ac4688d3307c135b694e83c69a6710fc326836106d20f3433083dd07b635246958d331a7217946c943e1842a14b429288c307ba0f7c1f08d7708b235b26efc8c307ba421c79d8ddb88ba42326ebc45b08b23d0a6e7c0bf08ad371681793072b8d230e46180a511d136fe2a4847d024a551a6ddc3b1037936de10d8205043a3afa6dacc93020536ce3ce954c9b5f085412b4daba1fa082c89e428388fa048c14186f89b230cec8924cc981d23762461cd910cba3324461909f08d623426d3c56511a1322e1c78c8a9b3f43746cbd0f70422433246cc8d92b51364e2e0803b043a49020bec17d105d0bae07482ea999305f44078cc9105d05f60be88f69b1f16cc2d2862a91db209c0be88ec91c7226434688e29b1705d47c74d87870255ca6a7c3810e0d34f6ada91f310d134de0a38fde9a5b0a9c72b4d179b5a048c6da4d1383a2037a687c6e1077511de235857e86eb11dc1ba4d05aa02) (q (ReplayFast.packedGroup 6 0x42bc2e18e108e3f036c209909081b7036c38f8ea081b7427470f85f100ce0814a1d90b312de17cc377864701b607ba70fd0af0b861c7c7508e17805a384608f909c8e3f1c7c84e4e098c8e4e244268f448e3f17c4102805f1e8a1c7c85785c312661bf43de93891e251c7e102805f1e8a3844789803d271203ec38f876b291a3822708c2050ff6382621090828dfb195437e4e0592de4bb447547c58ca217840e486bf0f8a424402b8fdd1c6a3e940bb93d709b2429a358c6b1214d36ae35890729ae71aec9064d6f837606e428f8e2e9ac30b54a354d27801a00240b246fd843a1bf2543c38b052e2a1c3654d23ab52494473142f382060ebc11995ad04f607d46879127137208cc1d7926904f6027457782f30aa21d0c38987ed0ed22ac2687c3af046609ec93486c10d8636ac311922886eb0dd481742f3872a0bca680c37f0e0d339e7d881691dc1094610a825099bb157470f48af86f622ba0ccc54b033122462a788909913049c66e4c478322339a38ec28b0e392d4e02c960a96170854adf48f3842a5162475c0591c79239601f9450911b140c70b45b7875216da0ecc5c903b10dc61b28370910b113470848838ba24bea440c2151ac121ee10a8c4690e708546b948499ad2322241bc3af288920d66188d0090570e5c704481786c65582177c32905dd202e10a8d6e900b58cca5547f7842a2d4a1b8c37306e10abe15786708dbb150c5774511890a12d21a7c39f0a1a144423386dd0f120d3c58547f19a1e15f22dace450f59097e0078021110a53e41d590fd1c0907361d4801d868a0f3a00cc873003a00643f840ef84be3e1412d913480330e440e581c704ae1fdc05d80c70b6a169c3148885039207341d680ef100a197400c8fea900b413c12d8f468fef0e440e581c704ae02744798cbb10551fc600e8873115220141ac839b0fee072c0e38257013a18943f881cb038e008c405882b06763b0a402c1cb038e1fdc31287f10046202c41588370a9e201444188811976546c04e87eb04ae1bac1ca8817111920160e581c7004620ac1bf839f039a0e549b2888c8fef20d43fb8291100920d60e381cb0046412c4158379072a223441a839f0522348c4754835838e072c01188371056220c440951b0fd61bac40b480b90f60a3442447f18fee0a343f841cd800e48840e48d271aba097432e81cc803b202c454887303920f6c702883526f607241ed801d0cba176a41ac391106a412a405c80b10e520d632e8d5c901720d44054895ab9a1d8241ac1cb038e008c41581c70396008c1bf833b106a21a43af87610eca47c43858cb90f0623942a285670b0647ac0b6857c906b0dfc44a883519721d8490b83ba80470e64011504b8b6a169c0e581c701ba095a6dec0191b793fae7a1825d1e693c162e48e369d87153c8924e518c6e45ca422c1c9108a3934887820b22dd3936102821d226538161d58ec29b7b3cd47a1825d1e6d35361d7831691cb20dc4724d4b872a0b6a0e6c1cb039a352c6a683769b4f116c6d34da3852e2a1c3d04d9f8ae206f241bc82b11e60cec65c837f0ec221a41dd8837073e2214a77880a9b27081410e913099330e041978c990ed1360e92784f49af7141c2c84d6589ae154ca794d1fa4260d449bc4cff854a4de2669c54319a51ad627c868d0d6932861bf8dbc98e3159c2808aa78a8615f2478c4f91ca1238e27f961c912b07240e583b310c5205ead4881690e313f4710481190e220441d583a9075a005c0108873106e2214471815f0392225442e48e3850e217244ac1e9028a3faa438c871102121e60e481c721ba58548a148718752225212fc63504ca097c12e8f58902323cc40888710b4e16e4341887306c20f3443c86cf0c9a238c33c888c91c716d40e481c71af6368c6e5824119425384629843f08a6393470285e71b2521e64088361079a169c2da86cd0c5521c64088361078e21c419f885d1022225443985af0b4e184c0e481cb002e008443c82871016221413d827d01d2197c0af8837028a347a43cc5a70b6a2a9c6e94871902221740e481c710e2370c6b2820b1b0521c60e481c711e2238c6b9486f8392071c67f414b98e2052c88582091dad218e074827a9023001c408922090b7430c10890f0908b07240e38d9e907b43d410890c890230e3c40885af0b4e07240e581c72572184c41e8863108a409c32d828704fa21e2422c863038e072495c800f03960084422820504820a1c78288790cb61dca422c1c703924ae42da8c5320c520f60e381c9257216bc2d381cb0b721a0c309883d0cf221bc0e890270cb60a1c13e8882907b07240e3904b20be081481b481187260e3c2d385b9038e2044422885b107a1a0c33c905f10e240da761c1cb039a0e4400383768297086c1028ec2803b0e4400781cb038e00740a5522786c2069a70ed61f1c3a411c1049032a42f0e8441b5213aa0e47fc9934e518ad6051c728520d831615b4218875aa4130e149b251fb8d62428a370c6e1077d21be431867910dd47ce2b3856d180946de64b83bea2eb05cc74d51379d3e116474b512da05240fc1029050863b0a9418e5127875e08cc140818f07320ddc15682af056e02bc0608024a22717dc9e34989850237dc13d497b931211ac4bd4e5b8502396c64650fd842a0dcc12b865d0ee50bce15388990d82085417982dc913b) (ReplayFast.packedGroup 6 0x94c0379343264611544154035809a42bc01a85e52122106485385e12166013485786ab0d7d00d6830804d215e00d40a6c655213900d601a811f0006420c02690af0b82183492087bd087e4aec84e84a91e26053420c909119da3d14a25934304a640e20a6c0032106047c02690af006a1704306909d09523c4c3df92550f821d1c9409061214e1094355887f216e3e94174903903ae1184159803d27da043c9d58825075e0964188949d053d00d60019083006a00ec78986452071047e0a6811f1d41053602685d9215d047e02690af029a047c826806d03de42cc02690af1aaa356432285d70082537c8308f1303c633a42cd824d044e18148399091101626acb168b8304e63d1208fc04d023e42ba0f7d061009a42bc6aa8d590452084410e82271d42413481c90730082166c100414da0720874830413f855a55fa08fc21120c1016602690af0bce000c84185c1126619543de84a91c123c4a026c04d209a0d5c02c8ea1023e05347d29487027d053684e814d0be642cc02c8ea108364244026904d0006420c22c91e10eee4954a0784451c09053602c8ea108364244026904d0006420c0a6948707a23e9485b88670ed64aec27c92f6829b41cc02c8ea1213a106c84885d1009a413430990bb0cbe42cc8308459041a053209fd073294e07c202cc04d209a016483088eb288642ca02cc04d209a0d5c39783150e564954026904d00b241cc0019083290e3e9443390b71f7e3c4c5a9906080b301348268003210600bc6a98d57027e40e402c872b0e5e49543bd817b214e05d40b78fa51fba043420b8727212242dc97b91e10b8a15a41f3937f0862151c2488db280b30134826821300b2000c841802f2be204fc81c804d209a084c02c8003210600bc16c9091082e429c9b9909d216e0ba42ca820303dd0ba6001908307ce21fc2228fa52cb23c4a16cc04d209a084c3c98259107e42cc475906084070964026904d107e351c830413f809a18e208fc423214d01362fc8b132175000e00190af009a10847504003827e40e40268ea1213a107c853811f2122179400182030f7a4aec7e68ced1fba3d1438f904d039238d483086fd1e25080e09f9039213a047c84882e920c104fe001813f216e12c41f1938705b247b409d413f809a3a8420f863a823f013420a8ea0809b000c02690af083a429c08f9039290e04fa0f8c6af216d04fe0bd9072823f18e402690af083a429c0bd907326d205c47ee404d83e20134826811f0c1201fc001909d085a04fc25694a1207107c6026904d00060fbc84e813f2072112402580770d6241ca09fc04d209a047c84890610caa22b2026c5dd07da080c37786470c5a09640f8807f0006013438f903905a620c483091ed2a5e213409f946327ca3d122eec00307c642dc35590a7095a52841ab420384060d5e38f9038840707c400185dd05a641845a98f1304060fb44e3420380060f8ca5087a9216d07c6830800303e2080c08fc07b023d07c6839904d03e240e4a5386ac840741cc101844900ee1ac2101d09120e6080c85985e5045640e401687331e8a0d5c84e4449823e072400185dd009641cc22486b182de3f72224c003009a04340128449214e12b439094a0889301fc9e7420384521ac400184ad213a51fc6198f12823f047c20890a70c0a0724001804d02f605c48398fdd021a55b41808025040649d464695a4823f10448538003089212c408f45d984524182224c411214e047c8308003009a35542ec83e31bee114c94384490cd23c4c4308fdd00ae24f49fb90390c4a4e1a3d4c4ad0c751c8631980d28c771aac85346398e3e41322dfc5dd0095000e8308003083e1c848578003214e18e481c85bf07a2047a2dfcdab215d047e35590b680071c847d28ea10056000c08f90911d42413402c90af0452020c3778647117218b485982590bfa1fea08fcea10006413439090af04523e94015909d2876047c85985bf0d7d000e39090af000618ec859400380061ccc7a246bfa1761f7485b463b84523e9401586392072355484e86bf161518e60018f450e4242bc7d2803701b6170c10e904d0c763a842ea86390f7e4a04b1087a91e2608fc2298e27213a1f148594639a15e18e484882e9213918e606d904d215e087431c860504ee1fee30a864a8c7742bc3fd92810f7e08742e1909d126618ea3fdc21d2c421ea4789823f08a64d0a001c721215e000c81c85c3043a1fec750841521224274676935312651fee00190390e4242bc10e8fa5006e0154a48893d0de20c5478992810f86175422987a9047e389c31cd0b30bc2194431c40039f4a000c0188e04800717740278d5500063a843fd806d04c233a484885ff216658b4702c6451e251fee0018ea10e4242bc826884d0e5e1dec20a87fb2121000e39090af1f4a08a40ba816920e63f74001904d2c962132001c30124a601dc0fd9383212209642ef85ff0006118c8594b0b961642426d5cdab214d1fee676909c8e431c8420e90a68e433e9421081771d411c7e06d90608d5b1ab485b463b882a424206dc63b1d42036c848871f082a420a38fd09d0e3e3d1431d8ea101b64244102841b0ff642bc78985e70caa512a38fc63b1d42036c848909d1fca106c857463b9c2e42bc38f90830b9201641028e051c6e1c84859843f0c75385e38f90830b92385a38fc02d0e3e))) (q (ReplayFast.packedGroup 6 0x23d2406c00f03790f4e1e988e08f0f159463143d5873a1fc21e9c82307aa20e42a1880d2b42225c2b982eb110e0e8c1e988ab10ee0c8c46d946d10a621d444782890cf231b21e9d24907a623021eac5430d760f641eb818b0ace50421e9c0c711ce0f4c1ec8573075a233431d81bd1ad2233c06a88db02a618b423583d52c4621143c347e3aaaa0a243f148b78aca233a232c48902a604a487043d587aa0f5c2b28464916735bc454c0e501c20092452c3b30b5e06e2451c89b0762156c0dc91f902a214ac316881110f1226e072959a90cb208c2b188f507b20f5c35d854310ca5042445c5431b061da243fc367020921e623093a090070394401463b87260eb431d486587a60f546a18d35082234ba422c7952aa120c60f482f09047031c473481f8cee2242401c0e108c2321a3c8c3990e2202bc0d380c10d5912763c8849c8f3f1e7c3b2449b86423282063c0c70ae21a2424d88f511b613fc43b48018aae0e64388800f034d1e6e34c83e68db71c2c64944a187da20c433995fd13624a9224dc6db09fe23d433b84a10a960f4c1ec849b0f2e1f9ca7e44a1894222aa36dc0c70ae21a2446d40c7818e20e2250c0c7094220e2363c6cd26b5133e2b885570b1d128631c882c818f21fc47a8879099e062c1ec80c70d8e1b3436d8557248e027447788cf0942236c45488c10a9a11b46b946db8db620b2363c6db11561b1c3cd85491002207a3cdc6bb03160f641eb86f90ebe1e6a400c3810aa6015c64d88228d8f22ac1c086bb099e062c1ec83d70aae219484088450a9a200436381471006015c45b4803aa7620641f6852b100602f43a748018aae2004459872300ae0e5c46988af111521961d084cf0e2e1d840d887cb02e605bc1e983d5118d20662ab80568f370cec3e540c78db61aec267818b07b20f5c08d88df0f3623ac38b91f7210221142a680c707021b1e1d0833b1139031e40c88a3114a226c1f680c709722194339838b0d8d1e6e08d86db0f35237e26783d307aa05b40b488c7a112231c83d48a5914642fc44d47cb870221a236dc6bb03160f641eb8551071a1be436d87090ebe1f8438b8d851b5a22c436492a3023619cc46f88eb028e05ac43488a30f962292475c1b1074222aa46fc11b111e0b7c44b48c7882a3a6a45fc5570b1522e619d9492915b19dc6f244a18d760f4c1ec83d70a9219dc25048a9a3da214c1f6926b1ac921fe267859090f315b4467487787a60f6433b8549259e1dc23cdd4f51059133e2838509099e23842b588db03160f641eb908111e9133e28384cf0ada15ac46344cf8f3613b447083d907aa051c267486f871e4bd242dc8df10b5092e12587f690d71404ac948679aea3b6a42ed1a11dfa084c899484d865e347a425c9ed29f62fda422c3d707b21b6a418c5590e6e1d9c08d87eb1a125082415c4fd2a0e357c3f585130f0621c2408c62d281a026a3ffc06726be4d641e440cb808a032c09c47fb8ae21f762dd81bc839700ec0e547c5831e22fc29d47c39db6084c88747bf841e086c86547a9898a13047ff47478472026a394c025026e04f40578f1c8e4f0e640d4428586c60a12390d08d0982428a38fc0e904fd1afe7ff900309824002358c21d03ad003e0078e348d5b003c7a9466b801e394a32bc00f1cc118ee0078eae8c73003c75f462d801e21aa2f3c00f10ed004600780108bbb003c70645d9801e20aa2e2c00f193d16ee0078dfe8b73003c63945af801e32322d3c00f0ffd16560078df0895b003c4ed44a9801e37ba248c00f1bd511860078de68893003c6ef4357801e375a167c00f0b750096007802484bf09440f041cb87921724a2f41c980c64dc20e3c04f1ac1003e007885d038e072495c400f801e16bc2d3902a8043147c0de401984363b1a00bc20f1d65003e0108811072208fc1ab885d0392003c00b81c7003221146d08089209603ec12f865b04c90086010885d00320a4c454402190ba07240e581c7004211842248349068e0b3c6e88dd3108a3684990938f0846106c17e84e688c3008442e85af039216e40e3844906920b5c4228da110de1a548bb84230d42459a224c87910b900867d7885d0392071c6d08879108a443c86e801700421084211841b229a459c8aa8e2300ce17c43b592bb1f9a101c9af8ffd097e4e4c8bb43e78d1a000a1abc1cb038e4ea4408434f8a021c1a18ac3970e450ba6237863701b20d3ca4742d988de150c32b42c7a7e6068a14fc5530a121622101c33919050806975853a83e3150c72c41efa0c63a8c107904e823f4eacad540db8c2a198a02bc507267101360ed8cc0806b111443693591095000e83080db209a047c01a8ea10006420c01780570f860c54a488f4500e60134214842f0c0a07c20a6c5ff04ee4c9202bc04d215e05340f790a701b6413408f804d215e000c8418729216617fc01a8ea1005e170430685e5212201ec84e805701061bc492a90ef1e260804082804d215e000c841909d006a3a8408f802f00ae020c3789255255a498c283897b0cba42ea100c07b0bfe09dca61809124c6568407c41f18106015e02b926309b23f720f7c04d000600d4b0d40db809a42bc01a8ea10006420c01785c11c210166163866a806b42748308035209a036c81c8041038e013485785e7023e000c8418655095201647f28f1321223d1407d80910dc6) (q (ReplayFast.packedGroup 6 0x393e727863f0d9d393e1d583911c9e197432042bfa096292c5388335024a19ec15f504b8ed24af433b8a46a0731fdc12b502ba85e4ae26e0c2f91b81402e20485f509cd401603680889fff10b421385cf25853fae74c9057041e410a7eeca652bea2e927dfc487089d3ed61d695a11f630d141e34faf8b4648c27d2c65121313d4e33c814a9e93089c1158ece9e8b0ca419a8aa49e3b010c01f84b49e2701ac0379514855f121c1574ee1a622138a76dce590c5104fe0aa813e855f1a44157485b90b6434c882820b22c13b1e00d800d271a0702761d0a1208a084482c4eb3a21e45bc10590dc9a8f1b0430f485d90ba351c775821722313a067408eeb1d6646620b3c1671cee3a4c0bc8e9a993b167c8754213a0d23a64109904289333274852849920f53afe0c9924c9d6705dc7da4eaf8cc6036c3254ea1986610ba476c8ed18cd396e7dc8ef102d2402a106c20d1d8d39662eb82569c7b150c2a08b4e9b8308dc1674971a46e4e9a47fc4df1b810146028896c8fe703644b845b590e249443f943c18b6a0f02313c425008610b2028ce3d00a239646ae8d5b04ea396a191c60f0cc5014602895e70c4e13b419188fe9cc30a344ac48ffab7a15f43dc89370e820ce41df9497051a21a41bf88fe8647140402895a12bb20c8a72dc34728de41d2191d5e7121a25fc4b3837f0aca0c8a72cc5770da5394e1ce8a549c8b0e7c5ae4e3d9c7a258447b897e9c7b01444864e378a86284a54ace47152a39ba71ac5430a8a2792717c5451425388ead08e0b8686246c83a4dff930a24344b09367132125760c98e0a88831104483812112b937f61d0932692e725f4235897296eb257c8384ab38732069a4b8c56724dd25be48d834320d1246e19d82c986520b2248bc15d02aa009237bca3f0ee2290a164c33516e9076e1948ab280a30144282862680a301448f681da84931484a3341dba982388c6ec85012b7a15f43d791f712da26443b8898480a3092403a83990b4e14042bb86d3215220ac12491ed2982035428086f700ea11946b780510762388a028c2490832104416481db025e0142164d1ed2982035428086f708ca092403a83991b920b240d5852515e6388a164d1ed2982035428086f708ca092403a8dc90732063c16482568def56f42be87af23ee1bdca3d896c8def246c48b87711239092612486278aee1b4c0be42498aee1b4c28282490d0a38d2124c0d509da47b428289711c5e092405785770da60e6425f86f7034e189c290851f1bf909260a18dff04911bde00785c521263f7c03480731d46413c97b816f0efa41d437b82d312de40ea415c98512c204944154e3592be42e2415c991130a20ac4b04e2fa3da14144b884ed01aa1c9c290851f1c5e189c34584eb02860926124891e9c5f56847114e27854e0c5a313c96d1322261433b833b2bd9187e313861f059d388e4b68991130a386c4b34e1f8a8614fc4c1442b909e4a0c2154d479a8e217270bc677093d0b2610a82c89bff02bc6ff4e1187022e62706d199200a05c47754e0986420cb45bc4def9bde2e22702c125105537fe06084a89be3148c04d4671890e19c26b7c0af1add37be5d58bfd19fe302a4a9c573076647e40de81530b5d19660f482ec8a2b150c2b286370af257ac32c444789f611c42a08677257a1f9c3f487eb0f2e1e043c185790a2a144c223956312a537ae20584269bcf25d46f2c46b12fd377e2b983ad037a054c6b481911ace372461a92472c4614949c74cff863633fa00cc0192199375e4d58d2f095a09f26e9c4ad04fd374600a8009027936ce27e8c109b5b140460f4dab8a0242526a6c1f71a9930f661e8db09b070fb428484269aeb140446d4d73855a0c5a6b7c0c100490f5e24283d69ac30eac6acc6cf24b5355e2d194069aab150c2bf924f2aa9354e30583330d71351e1158f489a870e2c4604d35873a2ec2697c6c125291e461d08a788dbf155c3c840c7818e1b7a68fc39911c134261d5839104664e2ca004d05871e53e2674c4250c022f8a672c39711c1334e2a888b0993f0e7c5b54c8d84660e641d981910c4630ec67284ad0502396c07680eb196a14942ec4c83996a09d40b24c73873e4822631d215000530de34290a485b30e2c16c4b5398761a52585c5651801276e2a28a04938f0c8461b49b18a02142c82c497ba6ea56a249ec5012be924ce28095e491eb150c6828c7091df14042a1882c91d713fc33b94e329f9239eabe81fb00ee50a2470c557299a069c02288df87621fec04892c491b7142c85448d386762a1a455c5550f6d21ae19d886a860f0c1c08988aa919f0d2418948c786761fc2460d4ff249e21c245bc291073e492a455c07702c9225e237961885d30a4417440318e1647dc0184823874e11bc06c96168df71d7c3d687e107762a9c3578cd286470c8c3f8410b87420a24a8592a08063031c1c685511b0a0674ab9810b00621bea1ecc6cd0bb50f5e0958e6c818f208c2808823018e15141ec83d711ea1aec0c488b72821225619f8f4c911f22a48fc426b8c6e0e9c135488782420cd490543d38742524a063c0c707a6239a406c3ad0ae6203446641c18ae612a40e04877912a4c9a43ac37b19bd219605880c300490f4e28083d2908b15cc240855b031e06ec8fc8e3309520da49e4483987325442416cd050af90f4e432882d07a6) (ReplayFast.packedGroup 6 0x14257fd5f515fd15fe2b385410afe1eb48f892a1035a15dc367904d0752496c63c48d980a223642809039216e29141d68573119a03840de84a9010e2e1455148d98a02014481c85410b021ebc8fb90b711b242542828ba906ca2a1452a8a732aaa0ca433b8a3720d2426c05d82d72c452ea61c98fb5217523660289039216e16043d791f711b20e3c5d491cb05ca141454289a729fa29ca5d4c5810f5a1e143d78ba9119a0354abe8f05217e18d483d4ba9a3ee2a144d394fd175229ca46cd03911b142de2c087af23ee1504ad094d7217540e628090391ca7159c0d685410afe1ebc8fb8b7317d61da472950398a02150485b85670afe1eb48f892a10f5e47dca6b9038a1872a149b68a4ca17742ec54250bf9e0a197c78e48d98b021ebc8fb854107ba0e447da88d921771da452650b78b021eb48f892a12099429eafa8bb6a0732e24ac08c0a87bb47dc38583dd142655544e043dd90360f7457e4feb96e632e44e54c798a8231e27a2c5811e7b1ebc8fb89a72a362a12782d0572132097482148d9949623644d24ee19d223e4c0b48fce9ccb3b842704e53a9ae2cc271ec9f72542269a6dfc4fd183531e653789f72bea23645d58c8b17112ea62829094966f2ea459b92a115052fae59c95f514892f9631b8a6f2bea2eaa59bca412bea2cda5c2d57d1fd525ce5fb897314c92d6e1048f0484bf175c12f44778a8211da443c385110d225e19e8f4489df13bc73246b18aca225a2e1c5c30d6121be1d4886e8ff70ec43fd4b4f89e636fa5a4c3a11ca52c3e31d898694c701a463c4a61a80208cc1d58007072240e251dcec32971285e1b490fc913b0e8444e46b586521ad2051c211014527ae1cf83a1148925e61cf8958929f0e745da405192f2253c5ad8051169229845f2839f12e7159c49dc543214d01464bc894f16b601442b2893b074225cc71e90a7169d25ce1d08565254247c43af87ad264e381c4388a171e7a0e044f58973170a38445874a17942e429c5f5493b947624ec531839f214d3916280833b0742150c72250b38676036414491b69c4709a45a8497980a22d6c4a7846b12f2388c1c08c0a9c470e842b38e2292f311ac51e8a6d073e0cec4bc4e4587021fc25d4ca6b17522fe427e95f49c4715044634c3586fa231a4b7c56712dd253e61a894f16b615dc3698e2317ce27aca638e450aca231a4f5c38106fe27aa853c381118d42761bf88c69c8b0e7c5a84bbb8a8a231e28088c692df0dfc3f8494f80a211ac5ad8bbb0c76253c4be896f127d2eee2bb8bbb0da6388a5ddc05108d62d6c72289f706fe11ac19d83bb181624ce45e876084d30364499426784d211741334b5b977e01442358bca88e311c45dd846b178d11c62378471177101465ad909d00a2291471e85670afe1ee43a08b730f960cdc5514a8b85322a2a84ecb5b168d38662b28a6e96b72d6c2a08dee96b72d6c0288e189d7b42745424e199c3221ac1468ad69c3315942bf87ad0f7247c43a092a1177b3b1c5144b5b977a2d6a708c0bb16312d6e5ad80512b2215fc3d691f125422f2a5adc05114bd25be1cf90a680a338644b78b51073e014484e8be480a315940288b5b0afe37be2a18bf696b71ee43a08e07162101462b2805116b615fc3dc87411d8e2b325add4c728da285a4b7ce1916b637bc4b78b5d0aca2dcc6aa8af692df38444bf83652b4225ba708c39f1d7a0d94ad08e10a15f0df466f50a7851207c26f7ce1916b60144a3695a12bb256841b28def1c2315042b284771c121ee43a093271c220eea5add0a7215e391484e8b5aa15f15042b284770f5e47dc9e08b72a14f0e7c841909d1425420e1bf9082a13b0e04841c501067657a2763c28d15153af62a0856508ee1ee43a089471c0f0e7c1448e069c3338642bb86d312da388e1b28e229c332f2c5df8565177a11dc3d791f713ce546c5f04b7b82462dea6f8c4a903791f8e1c087e29bbf112408148458ab615cc42280b51c650d962b9846506ca02d405488a9095206ea1b2c57308ca377c45984a911520d926efc397025e068a61ac63b1bce25b449c886a86cb47e41b28df11c6518ee028863b186a545a6cacd8d126d30d62f7862500a218ec61a95a1112a377a61ac0510bde18ec00383ab04660e4470c8c351e9a188c61d87f7095a4a141ed866100e64eac63c8d949c3319749874c3580a218ec1a294009057256448f80d912fd18ee028863b186a535c28089910a8620aa61ac63b00a20eb4763857303220e444668d69078e30d470c8dc9207118ee31d8ddf923e24f64c888f512c120ae48f95f512cd18ee028882b0ae618ec4c8896126922432415c05110564d6c1d483ad127920ae028882b1bbe535c49ece1f127a247a6efc82b00a2420c1c88573075a2334ad08d69078e55f46ef8ebd21231984815d02b10751f0e3d291da841b08348a19119041e3baa106c7c3044a0832841c5ef01ee42d44c7909f0ca6418a840c04307f53c7684b90430422415a789cf131e3a022249ec93d12cd3706114820f2265351e11981f71a8e26aa476c5f9085109964768c4e81df03bc132469387e210a2348c6910d263702805d00b0c253bf61108efca0f72b3456b85652a1d41ce6e482569da33b44881820b22b141861d48d2e9b2b10a421685051b29393e98788c505ea393a826cc0b17561404825c5432be9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf9c2a080510aee160c44ad59f0a0215f43d791f7112a2bfc5844895a8da1b4c46d458387ce15040288beb1ca61e1c2b184f70afa1ebc8fb8b85112a1a64001868d1752160a44ac5410aee535c44d889515de24b4596828713611e1e5918c010f0e3092729c3ad0176215cb11851f1bba388e0de80e1002231e601f810697d715042bb95c11ca613dc2be87af23ee31e485b86991c462faa85bc54129ae42ec46c8b8498f351b463c850b02c63f5c818c149028e2952729d5c10a82394c75ec47f0f5e47dc5918e59aaaa3092729d46d1aaa31e605d962328da31e2705cc3b095936ce7be82eb0a5a03a41d98191118a49a468480770c7e4e0a6aacdb31c151ac65a388d914bd0f9e0288d550d321ac450383e713b11ac60288d550d62150427a87af23ee1a64001868d2a362eda358c541184a0e3460085650d6211da711c8d907ce2952705cbb12bea29e26aac0511aaa281c4f38a13111641ea6aac5411aaa2f5c5f08c4d09e93556a6b8d551bc7158c5854d558a021504403857d189a2e624b9c50112df31342be48d9874e3e3a028c05111b1047628083a1067615144b7405180a20294223811d177e29941d08972997b31c4927859c962f0a549e548d9823a25d2223c11d12ea014405288d9023b04746f3811d088d0f7e2b28bca823b04742b982eb00a10c8e2b284770b061ee41ce8321162d047608e83df06451ff61d792f48b072edc6aa8b0087bf04743d791f70c760f7a191d5bd08fd094631f8322830b061403f8100823b047412885831bc62d2475e425184a2160c6f195f88aff0ebc0c78399046602ec72c82bf9a5e16542568cbc84a31ebc8fb874b0b0615fc028854100460f720e7c93b1469008e1d7818f0466008c5a681cf042a094407180e704ea0a8c15680250ffa0afa08ec11d0b06297a700c0e301ce00922c1c5830742159c2bf80511c0211fc3d691f1254624ec5db4e018742159c2a0847f0f5a47c40d980d5169a3586463893b06fa2cb25a6c3af031e0e6411980bb1a5e395a2c1c57f023a159c2c1847f16121ebc8fb8affaaaa2f822c1c0510a8215dc1cc82330176008c57f86d30346140470582d32bea380483a4519868e14622bfcb4d0b0615dc08e857f0da6146628c90748aff160c2b3857f0f5a1ebc8f892a313b232e45db4b4d8b0604741a3458380a204742c18b4d0aee332c3698d5b20ea394c5bcc2750e8926561be8994969b15dc66586d31ca6356c13a83488b07014408e8aff169a15dc36990750a02159c2a0857d0f5a1ebc8f8870b1c462c1c0cd881b02d6160c5844b4d80a2047457f83190a0215042b3857d0f721d043d7870b1c462c1c40d886916112bfe2bb86d31ab6357413a877f869241d43a2c33d108504762bb8051023a3584028811d0e8a394c172c2330efe0b92496c3932bfe4c343164745823a01442a0856708fe1eb43d791f123ee4a8c3a28bb70ed255545bc877f16011d161d5826307261504a6b8745289222545778b99165a14040e890310a0a3074342867b206d2256aaa876915f91dfe05d8a608e8b02ec6eb46658a02429a2bfc56708fd04762bf811d142515fe08e8a8500a204742b3854108fe1ebc38588b10f5a47c49518bb7112a2e6223fc54116990a764588b78823b01442bb811d0d9e545c317411d80a215fc2808e230a02193435d8051076a150412c84bf031230e41c68d2526922bf4a6b877f0aca10c42358477282257bc3d786650e16066c08e847f0e8a0a7482b477f95fe28c22bfc5010afe1ebc3bf91f7197227dcac089d314c20274496507ba9ae274a2bfc57f0b014136ad290398206041401e80d09baf08cc94280071cb208546eb42d98c6e0a2c16c4fdda9c61da23c3c5010f0d25764ae80249f6b0a2c11783a7086218dcaba4f458d9e4d826f2c3931bc9394e51b8501150a1e1c5374e23942627dc3c389c09bcb0d947da4de388d629ba63cd4d71ba20b9411a80f902052f9e2b28b1a97cb05141948718975311ac5d54247903602841234b378e1615ea172c0bb00465154b11405185ca01444ba4b118a8a27b251ec637213123666f7850114ca159c7ee857d0f5e2fdc8fb958129ae2e1a028c2e517ee01441728be70aca0e2c2a185011bc51ac665b87ae80a301441728bf680a30b945a8805105ca1ac41d68573037a23340a988a9010e041c05b8b108d630b94532854305ca0e9c7118be685cb1ac46f282e48d63014435882e508d614046058541187255543f587830afa15842b38a6f075a233407081bd0952021c08380b513ed1ac6172846b0d6218ec49f46b18d620b942358b5c8d630b94028846b18161ac42358b1a8d6311ac2a088d90d6202ec081850101aa522453748d9875a15cc4668d69037a03840a984a9089222f604381068d6314042bfc46b14de11ac2a085670afa1ebc45e89f685cb0b94223c447132255543f587832bf1111e31d894687bf2644aaa894687bb2a14aaa8a3685cb01441ee88d90afe0f7c1c984470aee1b3c17244479482290c51e84470d6228fca368a2a87bf2364028857707ba0f7c2808ba911b215042c087ad23e215dc36790a90a0a2cdc07b8be521690f76280857f11b201442c087af0aee1b3c7a282e526c20e3c1ee4ba98afe236402895a1075215dc367925b0a023d125c2cb732aaa2bda2bfc50100a2394c28088d90afe) (ReplayFast.packedGroup 6 0x140419d86e085e3008c6f782f0874b0e94346814085e30bc401180510cb22fbc5fb84f50f5e47dc4458771170e214c5f6465980462efc5fb805100462fbc27a87b10dce19645c382f110a62fb433b86b529ae2e9232cc0510046222c5f742f180462c44028802305e22fbc27a87af23ee4f045fb42f180462c4401186590e1a2efc4f684f50f621b9c26f87af23ee1c2c3d6875109ee2fdc6c28767023619cc16f8ba502921a34194818305e21adc10b8acc8e1b13d43d7870b13da22c45c3465980a2008c5f7457f87622ed224ec0452ba9110e222844309390a0e38482830e1915060908e02865705240a38a4e848708bc152838303a20cac14382430ea5145e44d88a301c2169c43c846106b602d431685bb2a4911fe18782ad02c10a0e3cb8189050511de11c903887cf19f49db41bb873202ec49981ba87bb0e7c99343d5867e4e6a1dfc149028e24521cdc5771ae90cae1d1865886470cd44ad42ef84721ff214ec9eb264d008e14e83e70a82014401182ef06460cac2b184f70afa1eb43d887b923e2137c3a095b507360efc1ea8947215e259a1eac3b309ee03a40dc91f90286147c544811b067605fa1dfca37215e29521cdc56309ee15f43dc87412bb20efc190839a877f2c047038b388737158c27b87f1069b0df41c08b2c8657261c5d88b2306420df41a68b0b08fd0c8e2a08e0915f60c8c4c389670ac613dc1ea432386562bec7048541069a158c27b87f1073a2eac2358322869b34d45d883bb0ebe1d948f887830fbe29e41758c010ac211da195cafb1c121504aec832b0ac613dc3f8432babb22ec45918b9116d60a941be847f10ea08bc28b42ef8a820e6c195834d05de08cc1df856309ee15f43d791f72782429c1d98bea869b0e6c1ee82ef930e259c2b184f7064215f43f887ad069a1d4417743dd873202ec1df856309ee3e3c2be87b90e8222540ddcd6710ae068c28f8129115206ea1dfc0bb16320e645d88c111aaa0c8427e8c251ace068c635811b02521d8c47f88b286570e6c704832a87370e6c1ce95d9169238c44b3432b8a820cac2b184f70fe20e041bd8b988657261c5c8946d184a21346084023853a0f9c2a0805100460cac1ee857f0ac613dc2be87ad0f7247c43a095b5077e251c49b8337105d0efe3a58a3706760efc1498a288aff261c5918b0b0afe1d2e07482eb11363df428f852b02a220442ec457f86fa15043c888c687bb008c2a083dd0ac613dc2be87af0f7247dc3a08b851c0e3b1c54743dd8a822c8c64f8b0b18690cae02883e7053a008c2a0857f0ac613dc2be87ad0f5e1ee48f891f70e8256d41ee8961128e0cac49b43dd8e9642ec1ee474b970a0e7c703932715f915fe011878688ff0df42a08c9f118d008e2a0847f0ac613dc2be87ad0f5e1ee48f8874b23ee1d04ada857f0046247c49b8ec715162564646898e804724cc0118894926702ec1cc8d670e4e068c44d8525025237245794895977a29122bfc47f0a82158c27b857d0f5a47c4ada87af23ee15fc44a896106f61b2c4c84895969a03a4861457f88fe15042b184f70afa1eb48f895b50f721d042bf896112f24c9a2bfc57f264e0e7ca368b73109a2d9a2bfc0bb0732293439381a30a3e225223fc98701762c2c499847f17222c6460888710f721d045728ec715162dac2bf8c229267327c3c880e9169911fe99387650f0611dc600429d80a20f9c14e854108fe158c27b857d0f721d0449989c10f9e0a4c4dc493387ce014414e847f07ce0dfc2a0856309ee15f43d7870b103647dc3658b2c88ff281c5918b0b10361c2c3d7847e853b1504687829d1266158c27b857d0f5a1ee48f887510e8256d46d78e57121a269c4e589d904660ecc0748321073a052413d92b303ce55a272bc57d0f5e1c2c1ca837f033a027484e839b073a57645a48967046603a40c88c3b1cad36be2b184f70afa1eb43a8839f1b5e0d341bf82ef13b136be1cf88c69267281c5d88c2506420dfc49992b2853b38246d7856309ee15f43d7870b1fd60e7414e89d89fd715f43dc8741264e1fc41bf89d29b5f34d485f4d0fa196343c2a0856309ee15f43d791f71b5e4f045094daf86fe15042b184f70afa1ebc385819d013a1eb48f895b5054e434c7f58c47872a08cc6d78c469fd715042b184f70afa1ebc8668feaa1a732e454250cd8afa1ee43a0839f1d8e42744dc50839276284a687c2a7130e281c08e8a7921062dac62380e91a1d420e841846b1801420e1cf9082a1970ed43bfc5770da61dfa85fcb912412281a6f3cebf027915e60de83b112c50f9e1f38051217e261c2a089910af2258442989851bce557a2bcc4f70ac61da43f587831bce15e232cc3250cb143263468ab88f37261c3cd8966a17f01444c3890d1cc61ebc4868cb9132113460a4868d09a1091614a8244a17703a457f50b787523562853d0a715093af63cd89d89ca70eb4718c23317d506ee0dd836701f92bfe1d891f90372147c57f487f90fe50aa711cb89169e2ff25f5c0e91c623df257fc89b1146054431687bb01fa00fc0d248958762388c8fc4583810a04021f3c3e70a8201442bb8583112a2bfc07482eb1efa147ca159247021a18b45d4c06b02092bfe1d5826306320b942a095c115fe13dc2be87ad0f5e1ec48f891f709be0f740a389010306035403f810495ff57041728ebc8b07)) (q (ReplayFast.packedGroup 6 0xe842b3833b12762d9429f8e2128f61ec406a84df03091bde5218a3f0dee150c1c087d98cee1f9c46087972a91008e3ec8a3900462d1463887af11a632e44e248d3994a18944be47d985e2234c3ec49b18ace0e8408e893b1391234e5228567074224ec5b947d991a628e45a28c710f5e47dc3ec8a972a3627123eccb45167a19dc3ec48d39362329451588d3023a26ec65e89c8945728e45788cbd168926c64be88d30ace0e8457b893b06fa0ef45b248d394862904515854311a525f651c856712f91f662808b43167a2a4cac88e21067a182c3ec45ad8a8616b24becb3d168a51cc460497781ea20ac79b43f98d9e23221a7c2a7067e1fe45b9402380462cea0c1c18312ee0d3c59882f129ae2eec1d683f892ef060c4ac49418d32478a1a7c183069e2d1a401c5ab254d060e40180f703062e245cb846f1479200e5f3818312fa200c4e98b9117323134731480392ee25041d681830ae60144ad081bd1ad2054c2f3810717060d1440186610eae2ac24bec97718ca2502401cafd15620a1c831412b8a2e200c09581b91a0603fa4bbc18312c125060c1834f170120c68f682f08eaf081ca278d8c864f182c193473b8c22323a193c68d064e20c43ab86b68a2b25f4692897684cf23f44a08d25128907a6346896683070d3c0c189b11c3e2f4417889f7137214040f48a1108de0a3c28a8a1283d326e44fb8a1329ae276447383a303d218942a189c1045e0e2c143910304ce32dc39d4e1f97a2319692482f097a30bc418a89e69363060c1a789b096b318dc5e54b558a8614fc4298bd0936326c44b6444792e6111a570c90b0b3a23f24d8c2f1136247b448649b185e20e3c4d88973121926c6178898709ee26c4486855d2856046c4a389911c3e26141c58915259a53fa4d8c853121925ce2ae942b101a06a20c1ce3116b20d3c0c148ad8a6e31921fcc573119a06f46b480e102a60f2e2f3825d9ace041a0c1c1830aca15144b98be083070eb41c782f10aca15142bb83cb29ae0f341e388e706320fe4280857d0f62137c456825d0ae606f46b4814302a6060c2f3872484bb15dc28589b1208a3b0c12e865f214522b65778d2515c10fe61c783ad078e535c17881910ab222b42b98625119a06f46b480e102a612a42f383f9026a186c22b925916aa14dc95748ad85e2151434c80031cae3094456896e9caf151473187af1b02390e3468bb69b0347dc45d43cb871e0eb436780f7079642d419f863711ce2bb46c08bb49c630bc41a78e311796535c5d588e715ae07a481e82870c4a2c6a718c5770d9e2f2c1d6838f07962b5c19f8bab11ce36025acc97f132215945ac4b379816261c54a8d2517f9231e4c395030fa21ebc59b8982915b13b4250434f915a0d3c59848ad869e2e242b2839f12762e6232cc56506fe1514456434f8cb20d3c46382f097771a640018b390d1a2daa463c31513962dcc28088c70e1b1ebc8fb870c96170c8459c48c78a8a15f42b28b5c869f0d3c32c48b796461a34580486b8172041a1dec53f118d0d3e17883bd17760d3c8f6839f1c2e37bc49d886b141d0ef61bf8545073e0cec72188c70776158c2b287610e1647ac08d8bfd1cde2c2a1a7c2f1062a52bc7188545116e0a241cf83bd0ec247dc2a2834f116e15943d08c0a97772eec5f3c62505e12eee178831517cd2c2e5858bba97cf2f9c718ce17073e420a70bc56513ed2f9ea57839f0a8a385c1448be7118d385e1cf83bd0ec247dc5dd85650e1a302a5ddc39f1775380e1448291165137c60a89436927f302c31b8c2c916f2f9c58d88ad165519664ac865912c121ae148886a915b11bc45b486b88de21aa32ccdf1115a18ec4c38563073e24ec31d89870ac60bc454b8e1f0cb20a3449a48ad9c060e7c45682891c1224fa456c543115a214c4bb8e098aca24ea701d479073e25f42b288c710a6387a6f8c991073e37c458785630702579c4634df1876a24e4af3897f0aca19626f7c93b13e934062a28d0095532aa49964dcd817a040a387c39328910916122870f0339211640188448fbb0ec43ee4daf80e24a340464d759f3a3e240b88e76929b002c4a64d67810e02140124d558a5606f269ac10d25e1343e0838103010a03e2381c7030619323610591088f3b11f43ce8dcc9913167c9148c688937197413f439d873a126a635c29305122a725dfc3b111362efc0dc4c63a666513c07e4ba58c160ccc5d24c35a5524da438f4bed867e0a9ca8c861312aa17d42db4bbf82a2179c081415782ae05442f34bbd8cf6049c95b92432af12e9689e94d3219d2e1e14a8cc291c7051419488e2970b13e46d649c7873a271a588c23b24692b3634c8c63176523c619d88f084df0ddc137831695174e7418b4a4f83fe0c5a155c36306d60aac4c447558d1a0c9c0a78dcd0eaa20c24add4132a423222499c09101f1245623e8e1691ff15c4344433985260ce41dc48b38ad2561a3aec75d0d89228e1999558912b15cc6f8487988da15b47da48758d9a4d82426c54d2a5920be2a984b690370d7411c8c4490230e5c54481290c5a06a20ddc36503751fc62a780a11036539c65447df854e0b8a352c0032436429435290ac8f0f194c855476386921ff41a34753a2f63c6c22291908e9735bc38845418a8222c21d2c3a50a1e57d2386c54327811b861be8c9a8d6b55c480a81608cb3) (q (ReplayFast.packedGroup 6 0x24bc2da8934839f055c1598031039e3d340528f7d29ae30d47298c2316462e1c57241cf839e01444c341cf930e2c3c0ab82b3006205f407580ed033a0e3c2238501039e16043d7870b23ee2b84133859d0af6260a0e7c247131a26046928908833b141473782e9033907061c783b307990676096802482fb23340ab4159931e0a544a3415785e20acc01881cf02ae03a42bb83150c4a05640f886d3180215945038771160e15f43d7870b0336067408d809d020205f47c091cb08ca01bc1ce417d8a16107c128941f0cfe12420acc0e9076637a46ec815902a6179c1a781010382010401f8347111238a20abc2f10aee1b640ab817c873b30041ce926282af0acc01881cf09de15dc36c850b0ab20fb41758f7d213e300429583a502ae115a27ac8510fb513be15980a5006111be11983952c0d11967c091bb08b6472a1d2c56508de2f544a78942873b117422d91df0bfa46ea1a7c2392829073e4c385010aee0acc0188051039e1b4c85485052b420d3c1ce85650dee25b21cecbab1796386c5fe434f976e3074509839d17c10ba62408f54848f11bc28a8904839f0ecc2328caf0b5e3a940e0414f8b8a068a0a0c14f2025035e1c4824680bb362c744403180620504011818309ee035c46c85430a8a0ba41d4805d069e073c509434f8a7e151429e942b14010ba606b82e910a623642a283a513b10ba646c853f074a2eba0e7c33f071e063c58c813327360854127886e81af035c42984fb1e7a13d20c2c7af1972269a06bc2f109ee035c27a87af0f2a2a142b1870714e6230448a838b023631d451b4141828200c40118183030a0e7c0e788d90f9247c43af8ec70db9073e0c2839f0ac6073c42984fb09ea1ee43a08ec71276289a0e7c18509ee0bc42b180d709ea1ebc3dc870b0e823b1c0e791ed05d229c41a7899e85d336c44c941cf830a381c1cf8563039d06160c288d916aa38d20c2c2f114ba18942a184f50f5e47dc3d38a2e828300c401181830282061441884ef11b204742a18a0f05d227d2277c4f70ac613ec27a87b90e8213bc4d18c4d150113be1cf82910d6634044d24185906238d446c84f514ba266c6c087ae828300c40118183030a05042a1854509f638d44df8e03074e542cada414191b205020c2c18510a60e9c3e491f10f5a1d7c46c84ef0a86544c7038b1e830b050442980d68283234c27a87af0f7247dc3a09483145e167452e405d82360e9c2b184bf11b2051c287871902820c64345947d2b624a4a018c023030601740c287f30ff21dc401847f983e2268453b95c10ee225ba3f9c05d030a31944c347b3a492261a3b8c5771b590b6650889f705b2284a36bc90b120e350c47e41858046017436b8051030a49242808031874e159c3b8854300611dc671783a70e1a5792018d5e50afa03643d787712bea00c23b8c38f054e0cfc3fc89f68e1b036460544718f5e1c2c5fe89f70af62c6a018c8930062275a0c2c051030a26447378a95026624320c2c47100460e9c0c1850103091bee537863715051b5e02e802303061bec02892490dad1c1eaee89a68daf1b5c280805109f62a143838625146d1c1e70c857d0f5e47dcaeb86e98ce638641c588c10dd2014237dc183123d1ba67238a728daf247c54180511c32492428089a70a8a15f453787b30c6e11bc37488d71451017602e82f08cb3497473244718a860f0629f8c1c80bb11c41e0805d0046189436b86fb0cb11b5e42986250dad1bee2b385430a8a27d485989be8daf1b5c32cc5010cb11b5e2b385430a7e25f48598b1e8cb3159c2be87b90e82381ca3d80d9163511c61e080230cb2008c42985011c6a0e9c2384659aa260e9c2808471abca03645e543c180ba008c0c18a79078211c227dc5430a8a26921e0ca5f10a60f042768e4707da19fcacb8490878318941cf84fb051220842a2839f09f60a2470c83c089f728d47048a3088e3297c312850101ae0e7c2388a711c12299a238c39f08e215f42b288b914d911c63d787b923ee1d043b88e07146911ae1c5959111810f063838d01132907c62a189da81af150c29f8a7080bb11ac61180230dae26c40f8846b0a02017414882e9074e159c68089ee80bb2f544f0854507822f0a018c545074e159ca5295e50afa017406b87af23ee00c2235c02303e21b5c4d8847109f619643868c0906fe15141d385672542036438b91f1291e1c2c23591eb02361bec6df8e6f17e51c361d38567141e0e0437d91f1254227ca32cca110a8a51ec06c870d180d13ee08e82e9074e159c6f7447180460e9c2b384fb17ba278c2a1838d11822f3c54a84710fe62f1a27dc56700461964411854507822f241c684fb114e2f0454a8bb89047279441189dc8cb3008c1d385670cb226742a294a52bca15f402e80d70f5e47dc5e4889f00631e84018499d93ba1966950846f2b3107c60c180230dae26c452f8a83073e0a444ce865903e229b24cec1f1134920864ce89a50aca20824d8c31505e125f62a1853f17f5250e49d8c2091a7234c14882891465234e52d828b145d1b5e4c3863b128615dc36b470d8ace0d3e2a1896e80472cc40c180230a020bc44ac9249071e272c2a28a450ace57d42be87af069e2ce21d2c1470a020e920c2c82b2bc9008e0c1895905e2008c0c289b114891bde280870d154d06161cb80bd1922329408d85010dee) (ReplayFast.packedGroup 6 0x1a422f5c361142d17164e5863713ed049e1c281268b5f1bec52241278a7e049c185459da04a083c8134583820a003c083430b8ace0c2c2be4581a9e2174c341457b9d42041a19cc21d04363bca15dc2bb06a20ce2251c67d2a0e4b342514559874e2d1a29cc28103ee0dc228cc9d303a226e228ac6790d91143e30093c689f702945c844f586665432277c68d13b103fe05c808701fd136621e8ca686730df419c43e587d60f92241c7d52bad0b6616c89c087c314e44564221902e37ea10fc21f1dfa3baa10fc21f2512439a10fc21f044243da1e0c0711cbd0d2e2b38e1885df065417742cd81d2041210bcf4922b208947794185a2163b5c10b916a823b0a5c14a892880a30bc40c28625030a0e541598031046601442bb86cf2a2e0f0408e8b0f0c76332c1ce8d5b0ff904761e08577056600c40c282f10d9e545c1ca8233017e001c12b82150ffa1d8c08e885320ea0cec2808e350ace57d42be8ba1189a275208ec051030a0acc01882f1017e001c1ca823304ae08543fe85770d9e545c1e082cd1692159c49d83c10aee0acc018818505e21b3ca8b8395046602fc0038257042a1ff4166811d0696284a166c5672a261404afa8ba1059a2e6a1e0c577056600c4028818505e21b3ca8b839504660f0458785631996356c3fe8a5f150a2d2449d43c1856600c402881852a2e0e5411980bf000e095c10a87fd0a3106160c282f086970faca2680bd0b8a039c2c141858a020d2c2b383c11c8a0d2c1e08c710f5e47dc2a181850906214c58483e117a5120e1a583c118e21ebc8fb81852a36279a238c9e71a4a2f4a1e0c34b08e2120c42983c10ace0e846b0448388e20d2c1d0811d0ace420a238c18517c111ae1d781f51c4d0d2e02881850696513408d885308e211ac1c0854314e61f6426c446b80a228bc2358a56869701440c284710696386437b434b80a2150c4cd959112dd061628094d70906150c27785670afa1ebc8fb818509ea04cc73787b31f1e0d2c36544f58a8657d42b38baf1a862c02277c1852492014448f44d994e637d451b41858a02061225dc7150d950616a6b8483030a159c2a1857d0f5e47dcafa88bb13b1061628084830a86014425d95c1030a15f225dc4830a86014470c857d0f5e47dc0288483134e28dc37487668907120c24dd2491321120ea6b847114261514332447180a22a12232c65503a50fae11c80e3087202b404d43e59ace041408380e70bcd0e9696d8e72873b058c69b42cd8cee0b321cdd1391d9a08ac8a8434f9d660d3c6cb42dd854e1ff410a82dc869f3934759430ba52e1eba174d27b278d0b562298102859b150c37292bc84cf0894114906c848f47a48df84cd203507c60208a1a83ab35fc6e0940522dd073ea8c8c7c82fb0224a178cee81db2fe409189f280a305f402884bf056600c4076839b05e2073c6f883ed0ab20ecc0ab867f09064c0c25d8135114a16bc2dd830b2769073e25f86992606055a0e5cfa702ea3a8a0e0c3b3032208cc31183951c1620720abc251092103b6178857701da535c36940ed8aee1b4c159803101da05f41d9838f078e0c640ab80e910a6189402884bf038219d4a1c8d55254907060768051097e0fb40be82b300620ecc1c783c70632055c074866108524f5441d893682af014425f8853056600c40be86250ac60ecc8fc81b90a5214ac0a18157020a01fc1b38e6d09da07043e88e370af907066bc87b0833b415c10e909682af12fc6188d2710a6032495240ed80a212fc159803102ae03b42dc80e90a0205f431285630339055e02884bf0a0215dc285817d056600c431285630766072c0e089ff0afa11c40dc81051e7e055c22e845b00d6428c876908883970acc0188ea50aba05f41d981b90bb201dc24d41c182fa18940288563097e14040cec9ff0afa1ebc8fb86d72a36231c4a2417d82fa17bc02884bf056600c41d98191038203ac07690630736123c0ce81bd1fbe1774a1b85290a3e42142d781351f4e12ec0e5816b20e9072e6ae82b305a21d8c16a826d2076413c10281ca833b17bc02884bf02fa0acc01881c101d20e6c247906301d60bc421f83ed210a073c0f885bb026a3e9c0ce907505a20b3418090b92076413c10281d4833b0fac81d8041033907c61a394391a4e41d4751801102ea3e9a0e7c1911aba03b41d98c83091e03ac0748259039e0b9c57985bb04e209b401390b5209e0f942f5876b0c8e07cc0f680672056444c84941cf868e556c0b241c1856600c41d981b9038205f42f78051097e0acc018839b05e20bac29583b3254a2efc0828645068e2fac1b38888838305f42f78051097e0acc01883b30322357483191f9073606e4294851f038209d40e782390b7604d41fa84f50975073e13d828124ee0c049548c7e83830d1ca1c9075033b3a8c11292b482fb17bc15981c10061055e2bb850b1b5501460288157056600c44c380e905d631942b081f1184a281c3b8857d02061b6c3d7405180a2073c159803102fa03ac076819c839f055c1598031071e53e4159803102ae029431d81cf00a20e3c223817d2b42091c076826712a60fc4acb93832121099e159803102ae029431d81cf00a20e3c22389ff04ce1594280857d0f62137c2b983b312a606f497c83f10286136418c8661275a10a2133c50113fe11c42be8b371c2d091e56b85650dae)))) (q (q (ReplayFast.packedGroup 6 0x1c9e3798f94858f002400a82c70e4d1d9603c806b08511c6638c821d0446313a38ccc670436370a386c42d0e1a10a20e5c1cb20e91c3628494a08df73a8c0b48fa68887001c09342838a0e15bca9d419982463e6c66b81230a9613cc23e856b03160a0c22181988dbb12b436dc37105011b2e27f8be48d6715c496289af0cd51ac62e593be8d5f1b0436182ce864b51bc1928962876f0e041468337076d1a8e1bf93db1b611996147828d12d516d62e886128b5b41ac74981711fa115f62ab8a888aef0a3482845678aaa4c222b2c07521d914ce2998829000515860118a0c8a8b15546e74543874222822a0c449020d14fe0118af9164a541c58e4501a3e62c3227ed0590d56416a27dc4fb0f861e948ce86a923cd13ee33986a30f4a4774357919e89ef008c582942516fd12ee0118f008937126c56f86791555126e33b867b155d0ee63cf83b8870b13c41c28df4888f008c61543df80462ba21eec02314fd0f5e0118b2685770cbc0e882ba877b13c41c2d2cd0d650dee0118b94869750640de8359187d0c2e0118bb285e3008c91142d988fa13c46af42bf80462dba14ec023180909a60118bda8487008c4c5418380462f12028c233072a311c026825680470144011824304d213dc27d8183053a09a417884f7048629345c885670b6a2a545c7429d84862e620c1c1830486274a134c9610487140414e824304d2008c15f85452b521c2c3d7857d0ac20bac1a542bf8306008c4d380a51d7a281a14ec24303060a744ec904b14250a762a2838502420c2a121c243070a151413480232b520484385830b0f5e15f42b28de3199229ba134c24326922642121c1831426060c70b88ee8307140412182f1004620c437d8051030609a457e8b99149a16b41498ab084d3090c63281830e31090e0c1805112c1060e01182f104861bec14e818304d2222c4c3854305e23344737426985e2008c12186fb1321090e12182f1057e13dc134829c857f090c48f429d85e2008c15f86fb05390afe1218a851c0a29ca14ec9851c0a2642121c24305e20a741eb8183074222bc36d8c24853b014449e42438ace060c196837b10d21d943c18871035a0a7460e41838306090c632888b130e111c2a1834b0a0220b214ec8f514e5090e011818312da0bc437d88f514bd060e4c88c6517c1049e11983af057d008e12181270046060c4e588f716b9090e12184f70539090e178812700462dac14e884504850a7609389588487049c011818316e638145b341278046060c09382f1077a0a7416c83dd07be13dc3129349140e2704ad087ad13b2050c12189b887bf0bc44868d23152a261a1eec023030638149a48a0085b30a741de80230306049c9a485771e8a0b6214ec3bd0046060c0938e050a860a741ee84f70dba0bc44f38a9517ad0f765e98c7314010ef60118183024e0bc41de866511161eca1dec12705e2008c0c183bd02561b744b643bd8046060c0938e050a862f4c1cf8876824f008c09383ad077a15140118183066a140440385410ac2338a1deca13024e126c17841278046060c09383bd07ba1d8438595a914250ef6011818313ce0f7c403429dabce0a72093c12705e2008c4c8812b908a04aa14ec90d18e625b2093c0230306302c2b28be1183a0e7c1de403195da18dc56b4023804600c41788a4d0696049c5398a85053a269c69187f2853b008c54285430696049c53987d5006229341788c650d6209a61eb8a78824f008c3ea8031149a14fc43887af0f721c2c3a088b1053a269c6328a5e8047049c01182f116e638145b3826913961f6454a8b6a84d3049c3ea80230ace0bc46328b47115e0a745b587650f0621c41eb8b66824f09a42a187d500620bc427b84bb024e13f454a8b9089fb0e342a195a90e261fb43654127824e13f44bd92a089771f54134854300621c343fc89d31c7a0e1c25d47f989ee00c417887f910420f5c5c848218a860e9c43b47f998ca0bc41eb8bd68e1b00c4134854311ea13f61d387f9171d09a63868545074e159c0188269100e2e22093cbfd171213f4093470d94261f5463283a70ace00c45f08b9906f60cb4386948a8ff313f4af280d917110f5e05e83d68fe72a5453c47d58faa247a3ecc0231a46272a3eac03112790ef61bd83bc87af4a9421c8e6f0a0a0fb41eb8d671bd611823e8c4ef140d1f2603581608f634ccca6a81a48f5b0eb4a5e4245870a028412247a786b657423cacfe31fc208447f3477f8ac62dea3b8c68d17451c5610790c08e0f167c9e34563824204944ef44f78e0e1dc417887150efe492427b85630a8615f43d691f100a22e0402895b514991dfe38384f70ac61c542a1857d0f5e014465c89d28ee30bc4383818300a203a437d84f70ac61c542a1857d0f5e1c2c0818c9313a51c660288b808e2b1c1c0288b988e0f222c38346b189ee158c2be87b90e820a74358412b8e460d6464380bd02551c1e69182f10e0e4924509470785661dfa37dc0e91b991bde05e8dcd00d2041a374c0e5175250a21d1cb4707462e8a372c65521611b761cf86dba64e47fcac044a38a92128a268c4f909a11b5e1d793fe876f0e841db46c9871e2fb2359c54912291a462a495348d07547c85b467f8a963662223c393088d0f9e2a483e68ab30e842ac446f816e11ba332c39312e518ee0118b2e80630acc01845ef85fe) (q (ReplayFast.packedGroup 6 0x79c43149c98c9a3d141eb49c58c9a1b3c9b083d70c9a03dc4c182bf051645ca4e1c2b5217126fe2d78ad701b22a8a02ac055131b116ca20898c936740bcad193f11d7526c607b86d5216924fe49f8b72935f0e044db467f8cfe2f7a4d6d0a31d3e05c47ed49a39fb6428c0b9906e93431484a30499f867a0cec56241db8676076a467ce27119d1f7e1ca87de933b0b8c1538346929f0e7c10147a98f52461247ec4c1098640623c1c13b0f0523c67ed81691f4122de4d68abd116734945f048b18006225e8648ae4903f05ec7eb47b39aea1ecc0b481771fad1ece74d816d1d05080e2a482028f2f2094af1842c8f0b0ee460646fd8772308a33fcb59168d15fe45494188a47148ca1644d18a46507221dc55524be54ea04dc2350156026c21d8eda869b278c1a68a02877313445088c1b0772048c47843b98f4a2a0c60d83b91366050c0a4857f1b3d13460cb834d87720d344588e4911f90d361dc898f1422547c541834d193511f65cb812513f90ee64c783b50da20ee42678a1087730ee425f83b50f721ecc49e86d910a6145c47e8b97176a0d0c33c867e87731e941dc8a1119ca2e5c5a78c2c877353bc23e8bb5129e28445b8951f16560df41448321181215a41dc84d08cff1a348d48c15234d165e2408489027914761d983f8852f0f5c14582970f85146e31b8baa8a271dc45eb43ff85d6147c42b43279802388c605401d919200720cfc84701c2498432683ff064e067c0a887fb0b2e211c0708d6701ca155470985e707e218ec22b93c7086e314c214432787fe193402b85550c5d067e1ff819f1c26165a0cfc3ff0b2e211c93080e502ca53bc32680f70286067c2b885550ace13b42898637064e230a289c1130d320eb428d920f07c20e3c1e28897227e144c8d1451b8d32371c72e8513851622da24fd59d08d3012408343ffa9de193407b88ff108e03840729261028600841d6819f0ae206441c883c70632127c02b858b05ee13b428980bf020e359c04384190846054412f851b0c6e1a641ff8c25140e30442348ae487ff0ffc34684ef176e2ebc2348ab887ff4704790917123ca474487c83ff0df9146e600832795ae0c9c5d5451383220eb41c89261108e03941e3805705ee08dc2b8858b11fe038421e85130892195c0a8920f068a085415a82e28a27041c6b3841f11ba483a24fd3610c9a23fc42380e124c215542c3849f1ace021c0a98c9d250e2c4c5f1449f8a4a0eb41c8884701ca4984a778191020e1124089824f06ed067e47f819e84bb048c40f419f93621aec28e802129de067c4d1849f04ba15245a889cb167210c4a8d81892b421f844598b6a893f2d9c1948aa3139611a630588ea833f09740cf851d004253bc09189ca84bb53bc5b3419fa9de2d7428e802129de272c2aa89b129de1934a7e8677033e1f9c3cb867f00ae230a0cfc9b1071a15242b384ed0a3a211c06a9261028653f433b87e10fce1fac3c284df0f2e1bac33f849f1bc2067c28d8513013a119c234825d065223ac0c0805b2845097642380e124c253bc1418b3302a2097228ed4ef133e27144d094ef0a3a26fcad095d9135e57644ce89c2938b14744df95a129de0d9459c8b7319fe2cc24dfd4ef16d526ee1bf961c93670dfc72a451d8a3a268ea778b5c8a3b268c21f846d29de19342b4847d134214744e5951f0c5d14760c48db11a7e14724d8d4ef16e526be1908ca11395268ea77864d16a21b4470949a1a9de2d1a4cfc5710d122d9a4cecb0b1941265683892f320d923d63dc88b5105121fe0e8837a90bf2f8c31dc59f1c7505d642f8e8302ea3e2202ec63b00ba05ec0bc8e748c773a1480081771f1518e60a3814914a516c666a8c4102d233f218dc6cd29f10b6e1b7821505b5008631c802104850af618d82a50cfa0af2010cde500410d5e48288f519fe18ea11ec37b088e3d4c1ef40218c72090c11e8357004250a21abc0211bba147c43f402181d20394010423d875a0e4c11e81a30352147c6ee81bd18f20d5a11ec89b21760eb405a862d017602a42dd8995055a08f42d885a90d2a293a010c3ad0726008405a862d0152093c4ca491588b22452010c1a303524a2c010499b8a162e144b58c36932b0eb41c9818f132a37740de811300220ddc292942a932b0eb41c9851f0a5a3afca15498d88b611d2026c39506ee31ec02680b71319264e862820f1d5526361ad8d2893174284261908a8047008c4fd4983804634324c0c02318d525f60118e1492f7008c5664973804638e24b7c0231b4d25ae0118b9292c7008ca2d494580464ec24a1c023268d24f60118da49277008c9b14915804650f2484c02315e924160118b6c88eb008c23a48fd8046309a47bc023141511ee011847a88f3008c23c48f580462cd2477c02316ed23660118b9e91af008c5d648d380462f32463c02316c123060118c169177008c60f48b1804629ea457c02317b122b60118af8914f008c5c548a580462dfa44fc0231609224e0118b1c9117008c556487780462a72438c023151921160118a229087008c55b483180462b02416c02315cd20a601189ce9047008c56d4821804626ca403c023159511ce01184728ff3008c60147f3804627c23ecc02315a11f560118b568f87008c5a047b9804628223d9c02318251ebe0118a7c8f4b008c614479f80462fc23c1c3491086) (ReplayFast.packedGroup 6 0xc6c09f83ab05d64c4c1bccf7d24ee218a15cc2b9088e04fc34594d7075649241c9826305ca512418283df07ae0dec3cf85810a9a555433c87e709061d340b6957886370eac6ac937706350d4625590288637111ca6b831b09ba111a18dc9db11ea270215cd4d7035f0cd419e888a82ff2204474820f10f504fe09f855f088d04fe09f862d185a04fc0bf83d9142505fe09f94ef150a535c0d7813f0c5a2bbc35c8b99185a04841d583190d8e0c6c36683790b2213b40bf850916422ef4607417f828e514c0bf8b2d06a21c140e882b88d73065c99d868502761ae45cb8b8d0d9a4f6235cc1211f4619ec7d386cd183118b609f8aef027e535c316853f17322c5c596462d835e0eac32694d704df0e44003826f24664aa491492b925f620ea137c2331a8e32fc4d5413f84de535c0d7813f0c5a19340cb83ab0d12142425085290d72536c35246b98a12154c9798d651a9212dc1fa83f30f56255418b4671a13e1b94831462d84de535c09f9349172e176e36685090b21166605f92a48aeb418c1ef904f040a40ea2afc26f09bb535c26c42eb81d20bac6d98bbf08ed1366564823d82420dea00cc1d529a6005e00c8da1040a005a0efd2a92452077c1a7413f84de065ca6b813b0d0a04fc11e896b09ba136445344dda9ae25ac34281970276048c7e442eb875e03a4a14830110c508f609f94d7047a0baa26cc1211f910bae34290b8847b04fca8b826f032e06bca6b813b071a0c6496885910a7e13b433c8b8f0246345c7c9821b1f2104fe137859929ae065c09d823d07ca04fc4cd423d800e06bc2cc86cf29ae1a144b58d51078a0ebc11e82331bae1e641bb82ad089108f60d785990d9e0f141d7823d1356197413e423da9ae06bc13785990a7e065c175855f0d0a04ec1d7836b047208ec81c843d04da0c5c26e84d9022a359c11e44dd8aea04fc269891709ba359c0838049084d0bae1e2819101d20bac451852d207208e441b4599835e09bc28cc6cd29ae154428c92e5172d1466a6b8685032e04ec18c851926922e3a28cc67711d6048c7dd86551f5909be0d7831929ae09bc28c86cd0b3228442ed89b913a628041c38f328bb7535c2cc89d304de4cec28c86cd0b32284450384f9137219e46a987d323ee4ac22ccc26f0a321b3422f45198bb6535c4e994d704de545c29f85910bb6270428c867921f61424342453f83ba4ccc020810684df09bc2ed856084df55ec13787b908bf0b94151d2490c5d09be0d783c529ae09bc0a1881508be15840c782e50e1e24b44b5868505460dec1ef81d1206d0a8e342896b06320ebc45688710a7e224c1c387e709fe4de4092874d0dce1ae415182c1043a0c5c7b28dcb1a65117e0a181af29ae03544ea845f104220a43f988a31382318c0e889d7206a1174817445f835e050c06a89d505ea07dc40a94d7075e24b44b58685133619c436e845f0c221a9222fc0d50c22041420c909b211e25bc856426f835e535c42c859901aa1584137845f102a24b44b58685170a142c808445f85ca535c387830104fe197c082806b268224b44b58685170a142c42d8fbd11160494411426f81aa09bc0ae81550c5a040a137c1af05ca535c3879249031e03541e283af102a275449681f705ea25ac3428d1b1fd219c47fc826f0dba407447b88710fb2201c120845f08ba51c247bc21d0c22405a451c0071c9d216685d85608b3316640d74815835e535cab780e713a916061bd83df07ae19e40e885811fd1166618c94d70ac20b9492483dd06f60f7c1eb879f0cf247cc1c381d10a9a21644b887e106a254da0d7d4d7075e098c1e79401035e27042cc85610d9a28444e988b51371166647b89d10d9a278450741af879e26540d781b5888e1b3461641af932a06bc2cc92f906ba53dc06a83af06b60c440a1881506f20f3ca0089e307ba19e490c87e10fce47c43a681b506a2228a0dad1f30369228e1ef88a307ad278e3668c0915da2cac54181d1066615b433c92190fc21f9c8f8874d2aa606d24cad4d7280206bc4f0927d0c9a2a3c3058679066626524f0cb2d15de074414a8ba4835f535c5cc94d70b324be41ae8815149a535ca008afd29ae166497c835d29ee03541d7835b0622050c3d087e123e22e242b681ae8b330f3c1d7826329ae4be41ad8391061e0c440fb827718c627841f589e3155227bc4f989f5115a2e5c14a90270b3212aa4fac33120523e540e88121138127ce631865f020a040c01e891713e312ac06f49ef905a20844f2d3491115278e366927893c34be41c889d893bf12ac819941720511e661d7879893bb20b443888211872201a4edc82d10e2208493e888a93b3197431749d7875e0f1417a830319f6348413749d5875e2a2a4e6c44521de2726a0d847a8eff1854ac6864a8ac71dfc2b189cc88fb2e5c090847c9003155c4008c44938b05e4833488d8d0a04ec220895f1f650ac6281888d05625452463c321065a23ba457c8a5115e234c67f88d8873f09a41cf82be86af0d5c46349b18246229a28ec6bb088d006600c910e81ff147432680ff0373260c4d840ff81fe0f5c32683b3103a08cc914922b1bee218a07fc4470a3a271407f893d1b4503fe11f85610c9a0ecc07481b905d618bc2958c87062a02f495280ff26292716134851d938a193428e80e9014a27241bd823f020a557468983de939f))) (q (ReplayFast.packedGroup 6 0x472442d912f1efe459402f91b8835b0b340c6831929de03fc04582eb088e029407487a505e236cc01083b323f214a47be8367186240e473683ed09da33dc339956b0ac10636a77808b05d60ecc1e3835d06a9022e05280e91efa0634693808a831b53bc07f87a501d22efc85d818d038208e40d689dd066e414414983d6835b53bc134418da9de063407484bb1efa42ec554823906f64e8c2b0418da9de09a4a7788c7088e0e0407484771b9a0ffc1eb879f031a0a4c258418d81d253bc4a184470a3a3df40a180a5035a0dec45d830b0f3e0a9425895550fc21d4418e822d05da1a3c3ac81e7031a1c7c90389d9199d11de2b0855104d2250c904837a8117022c0824379970a478a11cc34701d23df4a7780ff0f4a0ecc85d8bbf06020d2443181c108ed022e7be806b014a53bc07f87a50da624f41289263011616ec1a382f11f51022e0528f7d01d20ecc12c808b186208e413d8379060246448d48f73230e17b46a74581a0ae193c82e451988b6423227acf3710023f3a278c33d1e650d4e19d86a281af204c1a980d689d323841a08e9289bb3f247e5869f1f850e3e4288630864b0c9449442d5828e051455a4023804626c4414411f860201dc9c1811f05aa4da4797411f85aa0c0403b8e41253a137408f851f0a5a14bc2b98d3113d249cc938945d068a0d1c00d859f07560e3ca158cb506ee5324136949f29320fb481c44dd860201dc08a815f05aa120494e859f1c82494c9b4862728ba12a480283eb07f512de00d83970b7255c40a742d5a7aa4da42169369060201dc6818cf11c82058c9338e252422207421282d52b190f561c783d485f30be45cb404d800e01321aac3ab17d508be121836510a62e1428586d305e22502116c22d06aa08bc15f82ed0766273a258c54d128654ca18fc259051a07ec18f44a58ae6039466d4485a70a221a241c14506150fd68f989c687e70264252438786d6392a199c67709e255aa165c0dd06361b3431740dda80208cc18d86cd075604fc64483450596298436180dc85970eac09f823306361b346449401068a32d42378a61017e4efc3b9405986665004a8f823307220eac09f85530a121a244d0852d0a5e0ddc02c84b50596359202cc3f307ea1eac02c84b686671424199835d04720e1c082810701ce169c99d959d07ea0fb40684387a67604fca7783ab06660d741e3823902c60d14a1b8d6686674cec1c383ab29de04fc0b18333286e54941ad8fb0878b18e461143338666041c08180e31acd0cce99d813f29de058c1e283ab070e0ccc71480fb0a121eca1e2c13f267653bc1e28163286e0f921e2c3e5267604fca77816306360e1c36681932a4a12141b7926b277233dc2c2844e870f154c18d86cd07560e1c1f583c5007e36a4012812d022249ac1f685090965117e7218c24878b14241c3810501ce041c2f38111025a154c18d86cd263249ac2594387870e0eac18d86cd0aa604fc081933b020e0ba434c803f1c0204b40888509068a0f14258842109f50f1625992f308490e1e1d5813f008a0ccc49680d101c638a2199c3ab01ce572c13d88532ade098a18dc3ab027e007215ccfd302d23e62137c14702922942122c5a32c69077e86b90d4827f0ae413792ff280209140ef813f29ae14fc18d83c5070e19e45948aeb03a20ccc81443c590064dba1c3caed066643940e88b2a86374bfc99d868505f22bb4199907085f319e433d8c1884df0ae409f83ab060609bc1c886c724664cac91480070bdd09be18d81df04de27049a48b2c84df0ae418c831b03be04fc34582f90cf20e1c366826f0b2213b4ab589b8870f091418d81df2692284217cc1df29ae0ae4122853f15de074461686cd207509bea6b82b90a7e04fc18186cd090509160ef82b9027e535c3268387048a1554137830305f2001c1e283db0a7e2cb458b8aee84df0e1c0ef94d728022782122c38706360914a008a1317ee2cb43f88c0a848b0e1c18d864d03be0eaca6b8a1315de2fdc2a7824504de2cb21c3c31b03be04fc34583870cf2117c26e84f50fa647dc90c957313d913769a489b888bf193415c813f08be500414184dc88bf193415c855503be0e1c18d83ab027e0c6418182f9000e0f141ed827d06ba0f34274845f267614645008f33137113a6326863a89bb18ec22fc64d08bd0f161d585fb265648a4915954b0d5e0f1427444ab84f62c4413f445f9aae1a521c4c12111210c6e17282b924920f6431741df8636117c0ef907a8637077c15c94d707b2274a0efd4d707120ae4a77831b06320eac525838d027e1a2c6598a4714320be418184ab172e077c1e284dd145a48cc914922b0bf6001c2afc6af09d11376305838d1966291c3d087e70dce1adc99d84f91491077ea6b83ab2a2e0f341ae81df04f912ae2ed82b8890700642c88423069d0e2609f831b060a0c0c15c94d709060e2411f83190d162e645588cb3171e557495c933b0bea2e4434a81470b463f7c366939e8907535c241823315f9120e15c83ab29ae120c3638afc890704fc18d83030756001c13e85fb05f2535c57e8641072208da18dd4d7057253bc52694d705720c6c5cc8d2526762e3a18dd4d728022bf4a6b82b925fe0eac1e3835d027e0c6c5c8890101aa4cac140431b8e2e47dc3d08b988573535c1bd82b9088e158490c87eb0dd6334c2b042eb8572) (q (ReplayFast.packedGroup 6 0x2ec08d851f0a7a06ec25d93a506ae111c18f888b10861a44411435798f21f7218fc1bb00be20e4a368021088e374425d83a3068222bc1ab828d063e31b4477867d11ad145634c818d22811436730896c8707199414c898e865f00841a3402d805a086c04142bd8cf23f72085c55710ae1434197810b248e027459182bd10a62fbc6008c25182211b421894b6857b155c085942b023614340cf832f17de30045c88a7910f20e0c5b58059027e304461282bd1761042e0858bd6865f042c9248be1062a14342ab8857065d0af62a382bc8a1b042c611855710ae1454286869917ae1b340e087b702c63ff48118b2316d60a1c44b450d8a1a042c31f45158aae1434544929f015204a4476812f0216308c0a1857f0a2a18fea6b8bd68a2b145497f86cd05a6359c0828073002e205228aca59028a2e72286c10b18462f5c97f86cd072618fc1e6437d8cc61594214432f96062df445a8abe8217155c42b81971646042c53c805f193e2dac6128289065e3144608410b821604141be8b91010a23b21bec10b1b9a2fbc1d0855710ae2c8c993876123ee3962085c10b172237f40858b9101aa155c42b8b2306fa1d7c3b091f123ee2c3428685151849042e2ab8857164623b40738b6b02163002197ca0728da214c57d8909184a2e441978dcd17de153464c432f81aa0cbc4348c990ebe143458a4909921204ac53c490990a651b453c8b2317de30945c8805f065e1f8c5b5490586924f1247ec45d08b23cea47ccd35085d23de2a48a8691eb26741a448f198722f82476c557102123ae19b8c3d129e265a474c3ed0a1210ea468c33b198e56d2465cf99138a4222463c40f27aa0c3a3f8d02f2bc200ec77646bb885e34d40b3454f88621aec2a78189024619dc44887f1160522b634c80031c3a225a400c801184515ae4e58a01142615ac4dc48a79862349c068469381f61a4a451c51f0a424c2c27048938e1e1f0c44f82871061221e64b92be890710e468740ff81fe120c1ee40238d0a008c09d8fbc910336bc082417f82fe2344465487b886e314a431c233075e09d46f34861875608cc1c8930f217a001ca1f82570fee547242cc287279520f61ac9396906f116422d8f70905341642609054890b229433c848488f317a422c865308f120861d782331b511c9e09d8726903b0e543118126903714246e8472d90361cb426284cd1eed1cb63968f2c90373de47bf84c31e61205616a8a208d53487c83886a921491a9e0018ff50d521a9c850481386f619e422348038cde1a52400c68d17691f0630687c10f1e11ea3bcc45908f3101423c87788ff303d4079807124c11ea622c89728003116400046eda5c211d223cc78f08f10f9e27c9058871741bc74f816f1fb5074609183bc824b0e2c0e88331024a19f437683e68d7f1afc3d4917f099a465a3d4c4c30f511fce65c871688df0a9c1ca8007046611bc1d7825f04ad1fc62b4966a80bb01741f1842e84bb29cc48e891911f2097448847d382c6215498e8d2c8f732104322874e8f574aec20343bd877a53fa3cec38d071627023c6cc5f29d64cd23c3d23d080912662c08986892f125c24c4665925219944a5478593163f6237ecd9310791b0e88d9147040a43a22b5c28d0405062e2b5818a8b031bf43614239847216022edc5db287d076e93d81da83bf43cc0ef44b7802a12da359c1310d650b1e1cc82c68eb308cc40d42b18ade0ac23a8c54d1951053e1cb814e84d70a2c13546b18cb61ac22dac5f90b690e8eaec83a285b70d8416d419f833e03fa0c5c18b0f391cee3578c7686430cb41908aa48e3f155c94d803f0f751c765018d8518411c3e4c08909051a21c2382c94d0bda04e22f1c5e3098613047fd46fd91fa403c26691dc8a6714cc4de46e59fe2178c26291528d8740248da84c5237918de31b898e8d73164c02b46b79d9e3b4c3278ed48d47181403d856f24c51a4e007816686470cec191468fa05e3b7c10d913a8c6f25fc31b89588d170a3414c8b6282eb01ac68192e302c105ae700827e80bb01740b581748cf701c46e440fd910a10f404c80fc8ca323c474f4449889222a40814581a336462c329913c85db2de405242a5854a0bb42c0463f87520d1231cc44920e5158e04c810280bb0174673816d02e239e20bbce5b0ac605b40bb8e868c5b181447645ef8b5e051c46145ed8036005407c45e7814a16b22edc0b7250a25322b9cc33020d158e7dc8f8d02e239ea258c47d0ac60a643794239896208e489d44b18caa19448c644778c160cf48d044559daa082488443ff8dfa144a175c33d05d505ae0b5817302de39f21aac785179d0c7657183b915850bb632a8fa485d70cec56142cda0da419c79c906912764142152d05b0f0e425a11cc64f227d08b632986552335076e9ea93c704f5061e3fc871d1209000623989730f1a00040c341c18d9a0c6a0d6c65f21da10b20c6c1e9130d032602f80c90ae2090a064c18d089a1154312805f076647e40de88490192003c913418d889a11540c88573031a183c20481ac831b18840c68490835b06b43498952835b00f44a9418d8d5e4eea064cc311a4e0322074cfbf0921029619e81da811701e4876405fa9de03fc3d280e907663df48fc80a5011600846d982eb05e21a640c681ad0a1630c46939039023e007438f863f10c2197c39d81e1170a) (ReplayFast.packedGroup 6 0xe7c49e813303150086010813504860cb400f897b119a038437487ad02a600941a58d67020e203424b88c0804304d419680210ac2111c33987370246230209ac243065a007c0d7897b119a038437487ad02a600941a580210ac2111c09a84b90ce61d9c3f586eb0e86027445e434b808611a2196c32d003e0d1a197c1af003e090c1b2897a865b06bc6ea893d199906be121801f088e017c05885610aa206bc197832d057e2794146848511b10cbe0d784f7065b007c1d68345244906be121805f035e224c2ad41af848614fc00f805f0dd207ec0d78345225a0f7a192ca6304ad06960d281a707324cda190c963003e250a160d55d204d0a1e74191750b59099e27c898682df01fc2d6816f103d096e9879201118908be3768404832f0264048874e823b251c08e898e828305044c7838d130a13c449b4141832e25d412186cd028208bc1d688751192251c220895f112108be0a0838d123e259c47189848283090c366822f123e16340b1898709f2090c4b386990a120502117c2430aa61eda0e7ccf324c106ee32785e10f81062621185908303248405088fa828b55543cf412180ce1e1a011c66123f9007e121805f003e0e7c01185170ac224f413483fd088d007ea6b95a10046145c2b0814506320f7c00f844706f60e342a881890a3a048445d879f10260a7427c84310ed255ac2b482bd0fc21f9c37c84df0e9a132416082230301007ea6b889b0046145c2b08bbf01c206ec45487dd0b760ab429595250236073c083809d088e154400f87130fda204c3b341cf81f64a920ddc00d0795051602f94d71136008c28b8561076248941e3835b088e06ec5df80e1028a1c0a0ddc37b07ae1e7c4098388804706ec05895a1004506eea6b95a10da62e1446d418b9a4a234a0a7c3b111362efc6cf80e1028b05441e5413399422302011c96b0a162e140114131ab1a4f1a095c5d5210103ce4128e648187090ca68809d29ea04cc4ba898512fe151c06186cd131e26443a886770eb9030e121897512fe53d409989850a8e10c4010891f0aae322c4b381452a96261c0b18699031a34740c540b590561cb2058c0b50162030c18a8242818702c405a80c323da18fc14340c98bc61b92061c243016302d409591ed0ae21574010818f0cca030c3d194cd11c2069c058866b0f621ab406485b910a612dc98484cf068e03cc228844b1082141c24686692b2903ce49c836301e6506403a84290d7a073a079c4a9014a1452064c0b50aba4c24061812b034e1e8ca6680b10d5a0324a0c881b01e503262849314818702d409586650ae21574010835906ba0d840df83971ad206f409880c310ca237c9c681530f8a112c1a081db0852032405292f31b062dd2098c397016a509c1ac8571037a043425381bf06ba04ac33291ed0aba133c141867c825702f4391812b190e041c1ac8633007e19aa05ac131048606ec1438321016a414419b83de816b02d40988243072e06ec143822f1022147c190805f0632099c164903d04b6053c57f897c829f0384531814e859307ac6dd81fa84cf04c412181bb050e017c1ab425ba07a3a44104883b204e31540834131816a15f4094812f02620d94454857f02ea0412098c0b50afa04a46728397299a0084332813104ce1b7c6b780af04b6506406a957d05924144748816f09e90b261928e93207e083c49b425b8dbe1994010800f00ee0b241928f39207e096c491820f1d250c96a37832485930084052905084cf04c433280b50afa04bc6728397299a155c010818f087a0d2c066883520a234ac748809502f648b2098c0b519ca0cba05ac0b500420d243489050816b04c401082c9016a090c2ab8267125624a4492832d07e6237c493843d0732069c08d884d126910f649c869d1f2d0fce01080b502620b24121857100fe03043594267813a008410d822504ce03044824267844a086c46f834104ce213c81440b5859201fc0988021017602d4999832111be0d041f980b511be017c3c680a90f62155c2b88359112a212421e869b11610fce02f813101760b2403f80b50642237c999802106821e340548557034e0fcca0c80e50b4e4c242578745093641c21f9c557034e19ac0db81048643017c19042c982620fcc05d805f05920c863878286859302ec99980b500be00842ab88df0fc60d04749878d06420b221f9c021048619941f983991a3e13a4a3782c887e7090c332857100421aca098c80725361c4425d834b021a155c010930907e612bc09883490e8a2dd2403c2430977008402f8807037612ec143870f1c55201e2b88557299a4a6c719835901c231e433547e394c606fca0c8c5b034d1ec62ab836906c219ac0d346b38aae1ec41a486890d0a1d144af90e51dce086c49b469180421d121a5c5570ae20d2a1f9d4cd06c20d642b885571c664a6c0c8866b07e61eea253d291094e1aca33ec457086e314c64a82e908511996332806b11ca351494d46658ae250640de806906b2358a31fc05f0e1e156e18f853f204d13de36984bb27e90d5e4038871105a1f8c43b422f80be1c3c44d822e863f0f5c43f83de845f0084117944906820f5c1ef960106f50a1e010805f17c20a1c117889b15fe2044070851f029e02d43ee42879062227c3e18287114a13dc81394d30f625394a2794cf0ab6061433e88d283770084a36883910ae))))) (q (q (q (ReplayFast.packedGroup 6 0xf5ea8f801e8797506400f43c7a5fe007a1dbd29b003d0e7ea01801e87334cec00f43898b26007a0dfc1bf003d0dee984801e86f31a2400f43778e9e007a1b2c56f003d0d6e2c2801e86af142400f432f8aa6007a196c571003d0c86366801e863f164400f43118b1e007a185c58b003d0bc62c4801e858f161c00f42c18aae007a15fc555003d03f630b80fc8563106414bc56502090a2e7ea8fd90caa3f3a134c745069208e211ad3c727aa09fa016c86d0eda00b2117d02720a63a445ad903c837311642f4822e834f193c646418180ce17c40f9417b814e09fa087c01f020e108c210843a81df30bc00f40c1869610a2050c975128e060414980a1120502be00f94f5067e110204dc01f008a003c08681752676015c2ab80d2809b0b5c2598df28023007c2ab8399034e007c04d817b073208cc00883af1d7e1d2a008c01f009a0d2436f80ef02f64c7400893831236007c301951f02bd026e00f951f009a0d2436f80ef02f64c741cc8011031e0dbc1b49657021e0c4405780c127061184ac7809a82f7007ca8f81b91ba2013400881f512360d0403d80ef0dbe14240c140ef803e0e642ab81a7003e0044077800900f601dc6e885970a062352077c01f01de1d2a087c23306ee085494240ef803e0044026951f002a499c244810f021a05ec9c183af2b120c0c28380ee82f7007c2b786030c0a13aa0afc15f130d004600f8011009a0d0c13482350dbe0a2c740817b24e2058c2c68dd08517007ca8f8011009a0d0c11a828b0cc23652145c04d0da105ee6838e0d02f605cc7454287aa52007a135c95f234d09a6134801e846b007c11a82698a0e007c36f80112a3e058c02689870686246c0c54243a0d63f442619066846b007c1cc81ef00220134a8f86df0682358c0378234847b01bc87642359236060a0f7c819003d06e600f83992a5106c6283801e835f058c0c5c69902bd060e4c381630d321afa0afc1e9077e400a09ac70d003d004600f83990aae00440d340ff84fa159413d40ef82de0a1a008c01f0022030438840bb9b06007a008c04d0692007c1cc8557035202bc0c78233075e34bc13e827b00220c4c186836f055a218c394807505624f9a026c01f07b247b402680bb26fa038e91493be8177007c1ec839923da08cc02694db29a202bca00951f29ea063c0fa89ab08c2026e4af8d50809b007ca8f8991003e547c4b0801f2a3e47b44ba854d29ea046ca00831907b2263ca68809d26da1fa43c087512a5a259200fc44704d2060c05d8243009a1584341946d003e0c2c67f88c0803f007c1bd404d89b2007e05d804d0372535c00f809b009a038c046873f017603dc36782c701de21da071c0bb01c61b3c64540e3809a02ec071409b809a060c1ca80bb003e090c00580130036065411a8639042a026c437815f01c703dc4c180bb0f4a090c36780ff2041026e02680bb037101360c183950176090c02683eb01c6026a026c1ef0306090c1198135075e1e64665804c8307060c1218269027e062c05d87a5035e090c07f856123e625140d8823d0e2d06be05d81af04d107be1d580bb07f1061e9ea842883070afc1eb80bb0f4a060c14581ef1985060e1eb8183003e061c42280bb0ac21e943d087e10e7209ac3ec418781761e941eb801f030e1eba0c1c0bb030606be1518242830706bc05d87a5052e1f0c36c931b1ca2060a14ec64f22e507be0f785f901762e9a0f7c24303de0b04441829d29ae106c2e880bb003e0fe41d58d1125861b3c042842305e2402c0af85ed130603bc7c291c323a6116c3ea42f181761b3c1788378853b02ec16085d1026a0a74961832085830b0418f4321a6fa06e218fc0bb0daa15d2160c1ef048602ec14e82c1010e0e440428639027e0afc00f85ed1b7a17cc99242c1853a02ec09a8391058253e44c180f721690b9630c827c858f0afc05d87a5051e25f488742c181761b3a0f7c1ef07bd0a7605d8e3e840732745d341ef81761b3c0f74145840e4c146c640bb840604d4223801f07ba0c2c4a282c10ac2090c924879f0a9a007c1ee829d23e60b1c15f92a10e2e47dc3b4814506f6384405d88c12c46046c36542c78486492400f83dd05ca05143f091f125450b06101801f07ba0c2c11e871723e64a8a11eccb9088d080e13494d7047a09a4121813f057e080c1c9944906f60f7c42c83d6857b19e4a7192b084d306bc1344203835e09a4a6b8203057a08f62b08813047a1cdc22342bd8722090c09f801f017651b467081a3058e4e9407c4203927a1b4c0d78be1114a4d242b08399048602ec33c864d28da215c0d188d30d0a14f408d84ff09463c8c8eb89cd057906be1da829d065a0afc00f83dd088e0e04190813504860f7c19b83bb0ebe47c428080d504062d340d742038642111c1c083df066e0eec3b091f707ae0514149832f04060c7c160432f803e0f74190844707020f7c19b83bb0ebe47c428080d5035d080e1908243194a080c460432d803e0f7422392a123e21d7c1db83de835f111c2b082431b6a1c2c3b08321088e0e0449e83ba8317007c1ee4135888e007c13483dd026a0c2a0a2c14507ad04d61c083f482673ac41028ec4804343fc1048eca803f04cc010801f0a0a25ea099c02109da06bc00f8447065e25ec2b0838d026637543d683190286587446041338486111c197856100be) (ReplayFast.packedGroup 6 0x1a6e1f786ae84cb1c641329027045221ca34ac1b108591a46098842c8297052c4af883b0d13080c0ffcba72a5e18ea024c0cf01a20c6c024862d03fd1a0e27f8f0c8b5b3f3c0b890588a5320a4001429da2be0a748b7451b972e2bac4da936715b91406342869910020be48ea44f7a89e24dc25fcb1712c111b64af814a87a71a144af90f522d6086c77d432790563d8a121c8c30d1a200428d8b38839b09d408e412584860f4c25f8bfd024a2e246458bab039a30044648d05075a2d7456b875514dd07360d88326824b0c9c23682b307a6090c0e68ad7097e2ff41e984af1636049460544bf86ae0c9a236c1b1180109be1378a6887a725fc12183d3094e0b041eb8501179629bc58d86e102150f4e4fb8c0b1a4a0c9c1ab8bfc864f090c18f4267817a147a121cc0b04860c8413383d30486135c600838117fa0c9c70d81d1175613dc4fb424387a60e646058bfd0676386c12195a117550f4e1908bca84cf30045e58c0b1c9229ba121cbfd07a629ba116c5e5042218343de86470f264dac12c82e70f99032e133822d0a5216b499780cb097e090a065c4d920d2261c236836500ae138c32682c1082a106c065861c84cf08b429485ad010a1364133836500ae138c27a841b0a4a149c2048415265e4144834906520da04ec32a861d01f6127479c94a91fca40fa2cccbe913f22d2c6074267845a0c7c13380030a52166415a86a884cf0c7c11685ad1fa2099c83490510836419c032847920de197c9954267848a495c3eb422d8b5a099c042831f07323f448289069045a1664932906700ca11e4837865f286a1f5a2ccc6611fe908b62d6832f04ce0e6483490511fa202141bd85990d06419c20d823d27aa08b418983c48d07019423c906f24524b0c7fa4599a0d24994833806508f24cac83742439fa2090c262841b082a1662327c4f91185099e1cc82668b3333a40014529850616b4244852b0c9e0afc29495b304ce4a941f68283087e166407d864501be41a4828906508f61934329923920dd193e244832d05063f4434184f30c9d1a0e27f8c108cfb1e446504673867a225a0d1d269050256941ae80cd034512d62118488809b0cbc210804d096919be8889139041e3b72335c65f255119a61ab8c328ccb0344ae5928c8caf107c211864d0e8a1872327c14714e50c8e191888c8c935634a7886948c7f11747b5463988b2118c7b64633960e345a30ecf0920da41a44e690648c3304ac9438c33129a040230bc1b127a917ce24d86f31f823eb47928fbb12763eda2f1cc6f250e2f8a2a6c5510a9a27b22edd38f027513be27780028b8b0c84331430d8d3217ec34a866f0619165e400800288db25d44bf846d131d144696e81c886730ce4767822322b10cae0a4832b028e26645a48ca114e513be3fa8fce8217042c4c341bd876213bc0de445f875a058a12bc32f025a1442129c5c51421062604c8105020602fc0c485cb0642169a04cc09904ae03d41eb809d0722165ca6b85db04a62e9c2b18321079a06c41ab87050d3252d433980030fa235c422f45db84ae03d42ed80988bc30d5c1ad82c7036246942d88d148bb702fc2ed4597817e165c2edc60f193916ee75486a10295165e05f824f0b2e0e442e580070c520b3c1e390610689165e30e8ba684af026406e83ab0466510c85e40998722026406e8233287e095c530884e813303d468785cb020e02642cb85a70846158a2d3cc9d0c25165e21084b8877f058c1df818d0c6e407a0ecc86d248a07620f2c1e5172d03c603980f08b270c84576434f869e1bca2c8c017126d163e19683108b1b2b5455d8a1f1c922b3a2c5c6170c61162632485c28b0f2afc0a38a1c83cb26d456e895b15c504d6082810702760f5c05e958503ca1c1c09a458586921d14834457f863622022bec655139915d602d84788ae34d841a3456f87020dfc502456782c650dc1a1456586fe22722b1c321063d15865b48b3f05322a6a2aec5331185156e1ab831e89a714ec26981150aaf05d445487c886cf4d041b3803f09df0ec40a8888e87fb13bc3b883fd1c8502a600d80a90a090e86489894b12ae25441d088b88aab22142b1958a8aa7176c31c45498c9e19548a44545a28e194c8d84457a142130484541e983d236743df8db71d610bc615f84570cc214ac17844e186ca0c2c26c842507123ebc270453f8a921b1223dc47b283621b20cbc9031216065c4834523857e065490e419787423142051c0630145007e0cb801e839f073c00f41898312007a28fc8e9003d042e085801e8a3b23b400f414f829e007a28bc7b9003d145646a801e8a17434400f45098ff2007a283c6a3003d0a0e141801e8383070400f45058e3e007a0bac175003d140e417801e81bb037400f42cb8596007a02cc059003d1406aa5801e89ef339400f44f5917e007a278c57f003d10ee21d801e89d71ae400f44e99af6007a26fc523003d13664d0801e89a3134400f44d791fe007a267cd9f003d13262be801e8977159c00f44b98a8a007a25bc875003d12ce455801e895f1b1c00f43d987b2007a253c4cf003d128e3fd801e891354ec00f405780ae007a14fc29f003d121632b801e88d31c0400f44619c26007a228cf97003d111e26b801e887b53d400f4431a4c2007a1fcc847003d0fd63db801e87e7534400f43dfa58a007a1eed329003d)) (q (ReplayFast.packedGroup 6 0xfb400594d70d0213e40ec8b9705f23904198919484d3042c12dca03181a2ffc53a8b6902464a8438b870b0e39082e04280070c4e082c67a81fb0b02087411380df0d7e0bec17a825e8417076421241f18d162f3a0ecc4f910b60a6c42041818302069e0a282a5001603da0c0c0b3131d00067b18f5b1ebe00047ae40b9a0b6067479b896f20a902ce141841f028a002c020843f02be298c05f80f70c8a18ec06f95fb18c202e4209886d0ede1e3c23a80b3034e3d8422e916882bf120c1bb41458842108c0a2843a82af15744d141458082002c141842314c60c7c2e5939f028a02fc31d8b12828b499c4c387c9016903163078611018902ce7a5820518ae3d4422e911e80db00fc3138cdd18ea21ea00fcc6118b2116c6ed400b8166002c03686251082007c1678347092207dc95c40b3801601b43128841059e081c20f83ed07de1a04248860309f5027e13f83af0a7101b6005841f003e0f72034c215250632d4420401f8016010c02082cf0756007c0349005011237b420f83ef00da231403581e10956139c06f821d093101a61d5800b027e070406e8068803f002c00f80dd038204fc1d5806987de00d698b862b0c76321200fc3ab0016010c0209005011237b420f806d00d612ac27380c9130d002e02082cf084a0d5c0d88035001601b400f8a63000e01a405983f311ba12f421894391a12535c9a7863b24f20564152847d05f23eb200fc00b003e01b61908156803f002c1d5803510a2007c3f28281261e50bc25e87db293e263c27b8946803f002c12d923a801700d402082cf084a06c412c800b00da027c5318069003e02cca1783b300a2081c1a382e7028a0d74168827d02be19740ab415f887e047481382eb10da1dac323815f0416442c995869f2219057e0c09150828b01041678425001600d404f8069285e081c25e835704d223d2078d10108b2442204fc041059e1094005806d006a0d5c41e809f068e0a9c078808904d207c2078c041059e10940d8800b013e0d1c13f806d0eca4f9c235409f801609fc41e803500820b3c21281b1040e537c322942f10420adc3b280a50d320ecc0af406d86920512005c09f00820b3c21281b1006a261c0368d4506ee14dc00580f100820b3c212803500da0d240d8942f13e103c603684bd285e03c417088890ba6262415594ac81e34fac1a381f7060209d4248811d09dd002e01a806d1a8a0ddc2959005001612f4a178041059e10941ab80f103b20cac1a381f70dfd0cae17082698ba61a020ecc3490e8a0d4201ac041059e10941348035017a1c8c18a924907ae040c9fe86570eae18ec624403586560104167842504d206c41f5834505661a6406e81c100be058c043843f2aee18ec678927918c209fc53180350f2a02e40ec81a71fed00d61e281df0826182c0ec91511e2e00d48b643eb81ba07047a687570c7633c2195c041059e10940d8826906561a641a6c51300050cae1348041059e109405283470362017c0b1832b20a23f4414c83c48657017c0d883570c4a52bc1a68b490d320d54650832b0fa2400a134c00707d6359c04383af055a097c13443558cfa1e44a498a04869b29cc69e8c10864b11c45f042f18f3a52bc5f04269859e09a495c41818302441a175c4a30d85076610e8205052a076488d4269875e07dc1928a6304d2188436e426980820b3c21283250362298c06f80bd017e07dc93c813f00820b3c21281b106ae13b403f843f0da209a417582f0864b07dc09f82bf06ee124429586d106210bc61aa8633069909a6134829d05660a5410e81d923650b3e21085cb059e0bc413f8c4b0bf20ebc36d42f194c60ddc29584b4859f12b49544261846648cc13f8359064902ce00f91f4808301042088415059d0106059826105e201041bb84bb09a2181420c81070d4512ee059826105e2010425d843b083206c49e381010d4512ee14193d48947082c87f44138a921512178c5f7174d098605982610826105c178426189221814130841500823872130c0b30082548c70e837708321342059c041087e098425d864d0166105420c8a6309120a0c06f8507086f3b4405cc47b0d86082c10e90fe816702e421b82610166010425181b127aa3674298c947052625b2251c26108a610ba05cc261017210bc100c3ed0ae502e625d843704c2010499a834706920a9c1ab8411036209949ea8749017202b415f8105094601d49e3850f06fa03e46a6835b089a080225dc261008212ec20c84890a0e4ae221bc261016610dc298841508320a0c42f453184c210dc25dc0b300820b3c0d893d50d46041431d93c6886f171419085fd02ae3aba167c261008212242838e1c84c317dc2e580c5859e186c30940b3816617dc30f40b3817e02cc0378d44816702cc020842f036210da059c4150082104c15f80c5016610441f7844b04c210de9ea8e1c84c30d94797840b0d5e2572020c0410d5a1054130883a82331b440ea40418d5a1aa421b859f08121034025864503fa0ddc29884390d6610bc02080892992359c98284bb0552046440582fd02c51ace30284191075117e17e845f068d10de21b85d7059d1ab62fb84130ba20b3c21bc4370c8a0dda354c6ad0d52145e26885168d531ab430f86051b1a134435446ad883206c49ea8d8c8d53145c0378415097250ba351c98f136636746db86551325) (q (ReplayFast.packedGroup 6 0x2be1d494d70f8e0afc09d8d6d07260fcc08883cd08960d6c29d4033815a0fbc6fb800b06ae03c408e83d50d0e000400b93350066012c09980af12be39fa099c98f03be088c1e9411d800206c4025800b0d320d5c00b80ad010202fc0789335068a0fbc4c38681023252d46fb8861006903c6005800106ae005c0d8804b015a020405f80f107de210494189870d020b7c34c811d058604641d585b1240504760d88699130e3d3408cc0f7077d03c60b18077060e0c0498e933510824a0c1c88ca2817f0d5c0c8832d08624bac22740ad8002005c41d400b802e000441d8001002e02b4040800b06920d1c0d8804b130e010418093df000e13bc0e68382815b005c00080ad1c3a02b402581b1002e0d5c00081810102198c312933506b6001c24883470602113c0fb848d022224e477040ad8c4a2102040c21504c9015619681bc80970004334810680670ce48174017818a005a010cea7040a3ae200bc04b06ae000420e81b100aa002c1a483470066008418a80bf02fe02042e5939f01e2389c1d88017057e041c0828311015a113407c85ed0bc103c697580f1065a2202078c2bf0a76221408340bf883a000408c4021883a0154019804b0002263c08c8001008210fc6e280810706008202ac1b1083a012c000843f00aa1b2434c80f1017e04663168ba6817f063405f40f1800207fa05fc0bf0f7e04ca05fd027221a3b645ad914a80ab000434480550096263c25f894680ab0d5c025860909da47b409d84412bed012e2e880c50c2617d496185b5083a00043228055049a041c1bb8439036207f410a804b017e02041c140bf930e0d5c1f983db0a120fe41df898f10de0a3c220894912ae0b644a840558c8a03142da805502b2012a02ac001020d012e4c780f103fa193408c804b0002010421f814f017d012e00080410096210471f8428809719140008055083a510c1bb8439009654bc1ed85090c6e0fe4193404b8bae012c1a383490da2047440540558c3e177c0008041087e10a488e91512506456440581b900aa45a41af827901ed046632681fd000201043048d8d085221049418119101503c61ab8001008210fc7668eb500ce175c0788841083a187c7698681030a05d42fd869f1db104660ea83c3023105d67698ecf1daa1adc3d440f18082000476684291d6a019c21f94431daa06e476740218c9a10a4a21902703360084436876b25762e9c2ef80f11d9a245475a40f1841244040788930823b0bf4433408180160d241a383af000205fc1539203008210a421f944302ea041c08e90571d22415482e80810371066e22a902682eb000402080bb084e002c1a38349054e0ebc21485cb273e0c5c975817f24060afc62a844d0a76005e1ad80168017002c000804102ea07640cd81f703ea001c5d381a683b30004020814f0bfe07d40039443034f10a4402933483370ebc6c68c5f0dae09f42e885f506e105d600081d901ee069c020843f02ea02fe19e866f00b602fa0bac2250cde066c0ba41d9814e076205fd139017e44ea0ecc0f7034e0004020843f0852114c08383830736016c4c782390456085c0dc9168834f0cf40008041017610fc76f8edd034e3b942f484591d92194c2398bc70f164aec1dc8400834f3b7476f8ec9029e1ccc738893b28863b8a0a7cd8d2962317a005c0a50002010405d81a7029e44fc7649139001644ea0a7c14f1dba19bc114821b230216d486f41a7a886000402084291b1a06061f78df6829f053c0ba819b03021a5411c8bff07722f1a0cdc21308f202040338eb6830316d494c868f00a611e20bacee50452086c107919b21c616d488a414f829e3b948c68229041e20dc8cd92c12229053e22c86391dbe084c11492c1231503268fe9232817f06e489f400b80b610fc0dc4001857e000405f92670016342c02b8175079502fe000832d0016010415f837b019206c40438423083e051400d87dd1706053c08980bf068e4ff41fc83ad0d3203dc531860706ee187c1f040bf857e0dec0d88087028a044c19683670846081c0c08a63017e06fc7a787568303064408181b704bd053e23084310da105162ab84f08193000400580b989660afc1bd814f08462e0c1a3862529be081a05ac355015322cc4f34001800202a4062800b016a298c0af851f083e0fbc31294df0d024ae467a86a4816b0a0c0548001018a04940058041020602e46e680bf003e114c212401f85e20d5c192833713d6007c5398d3d11422d7a00fc9eb066e0bc41aa8ca11a7a285447589a48003002c14180a9018a342c4c392670f92049402080010086107c80280b527ce1894420801e800302a40058283018a342c05c898724ce1f243268041087e20ac2868f5d1e5613347b08f6727ce000205cc64d087e171419092e9063e1894310841f299210dc06f40a9834e0a0c0208145030210941f6800b131e076405480c91b5e040c05f85170172037a054c0bd0152343a064c04100160a0c0c08145084a0fb40ec80c9033613e4761419b87da096a064c1e719ea03240858a03181a2ffc53a8b690a96048c95083a701b21c5c38d870b0e7a33140cd41d9850601040a28181084a0fb4005826903b236bc27c8ec319ea14ca0ecc00b050606040208145084a0fb44c782690416058c14d81f109e60764720833d1ede464c8bf896f23110a6e020842507de) (ReplayFast.packedGroup 6 0x191c95d81650f26101c20281090ad2031c21a8231011e1e2423386351e0900ae0168fd4805300b47ea8117023e01fc21684270232421c014802b1b8a57842e7834706423ffc9cf834b09d6225c84c915d2c7a44a2015c5cf009e0e241bd805702c500a608f807f05ce0bf4182810102665784014802b290e39a4675813d2505040618282fd023e173c6e29283009e521c0e38841026a14d408a813d0fee19ec08041358a06320400083fa8233046418f41338222448c3ba91288233045c0169087023204cc03f8107020a3f540db9043025a0b9c02a8027008e3714088412d803a0d1a08cc119083a045c01690870e4a04cc09a834705ce05148038fef025a00bc0884145868e0b9c1a4841d00fe0bf48958145022237141078db90279044602d8110828b57840178df9027b092c62a4135836201fc2bf8fd4826700b408b811926d23f7a096cff3041e3fba08cc1b1022e00b4843805b00fe10a408c8fdf22be473c0b1866904520b9c1808f1f225600a40884119865a129c2308105020e0d2c07081bd0ae2034208bc02d1faa01fc0828107001e2022016c5b3005a415a088c6f526d500b603f802d043640bca19811706ae06c4016821b205e01fc0b48110822f00b410d902f028601fc08c402d828601fc01680272bc200ac08b8119885a521c0bb411780fe06c41ab81119f360b4c09a402d82e2425403f810702d2421c7cd809d06ae06c402d80830de24a0492a8045022204ec09e8c330dc6042c0848d3b1a7e41e481784cb098e172401681c307d2151c06384330eb5044615982d705a640bc2e181d70b92171c8e6841d235902ae334842c813f1364082808504fe4e0408f80ab013e1092055d3d50a0e139204fc08504fe4e0409585d506920d1c981809e812b040c04e82071b7a024e4d48cbb154100f60498103049e041400f80850a5a00f493286a7020a021400f80930206093c296803d24c616ac93284150ac6188c6ef834904ae1a0400f86a4807b040c12a80ab020a02146ef80070c8a158c01e8425025602542b383490bba0bf463d409582321d14660812d1a95024e00f8103013a041404d862f0c8a32745f1812b09ae0f7406e95fb054a28440498a2514ea13e442d409381261c243a181b4812747c4611873516e1007e081810501360444055801f064218ba00fc357020a044400d8103015602540ca809b06b60b1c00f853b29e2123200fc357020a044400d8df3020600f40a280ab01261064211809b06de0da41b082150da21dcc092934d003e0b8c2f94111820a026c1ad82c708320d5c2118103007a359c0688193029e171431186450aaa095408881590a75044608b848b02221a049d988f502650566082814f024a10644138ac71a71053e0818105007a034420c83570846327432282b5029e0374afd815902764ae42f94159820a108ca6b80f0829f04140a5c6d1013500ce51c8033132d018e03182411df104de04d83210cbe0d24099c74502310476190855a8233049408c917d0c72463208cc8370c7e460a078c699257222c2071d05720a6111478340bf86920d141d483cd072218ba056d09720fa1114787404d8272013409b409b863e427c078841f0846046407d90b10136453449d8f74813703c421180bf023203ec04d90b10bca038c0308f691e4e195401c80ac81c7108c078811901f642c421f8f4708b624ec4b7812501c60a7208cc41f084642c478a90850afa418a05fc0f1083e108c7ef811901f6427c78a90b109be0ddc84285e500ca15f44e690ef017e508c326876b0e66052464e93250c8e443c12c81f282333f7c078841f0846046484f8133023a3e0c7b48f591f0e3dd42f2865504221704288860c8267019408e8f831ed23d647ba865508f217041168f84823b42c449d90628233108c0d880f11fbe0f2c20c811d27d6046208ecf47213e116c092811d028e19c45ff411d824a287c23b8a6a82333f7c08c8247099a47648bb893b1f0d046608c867118450466326909f216225bc7a340f18832424a05fc9cd0afa0a7205dc6fb1fbd02be023836c80c301844c640ad93924ab2040c00d007a1412025cd89120101061948bb4806b09dc43e403394f20dfc0108a8503a20d5c53940218ac6297c54283810042269c1608057021600cc5398b4f077a293408d84c880672a1401089a707ae28dc1c0826710a6299452695550cf21f9c3f6874d0e820aec5144021804232e43b040219a4a29cc9a48a4d0942299461c8a370c460e541c0833b19be0eec52a844313d5005e14980171426269c2a68f56802f0a4c06b40018002005a005c02104361c52000c001001601041008426802f00cc4c7801712da0a640008041017626144bf800b1ffe13fc8a7916308b2455a019c00100160104062842c802f002c15f837b0ac60a0c000800b0082109c1f8801701760c7c2138fff294600cc21385cf0c2616a44aa939f0f66000c01a94870b7500d600189ad0626090c1ed8c528067109c2e7895502c61b24215814a802f000400580410859002e0008041002e10a4005804b07de06c400b8357000200cc4c385c50c4a4f9c34088411bee11b42db81e88067000400b80810362002c02583ef06ae02b405f80330f8e02bc34c8035021647b4420933502320e4c1a282c50756157c0fc85b8806b4bc48d292db1c4a07ec1d5930f0069)))) (q (q (ReplayFast.packedGroup 6 0x6fc04e83631e9e399c3938207083604da018c1050d26041a015c05f0d320d1c0018bbb014a144c2bb889680530dec05884d7065a064401d813b0aaa01340148031005610c40cf82b529b24bac23e82f919f214ea026c03b0162135c09d858f00ae017c006801500aa013419083a30686246c03b862307f61a6400190651f2a41a43e883fd0246166203bc58f0cc2015402b805f2b1a077493a80f0809b015c0068055007602c426b858f056a1a6426b813b0da2067c23e82f910023f1a01dc58f0162064401d801b001a0aa4026810701a20e5403b86d1075a37542428237049654fc9d94077816600ec006801b0162013408380d1072a01542c78321015e0d1c66c8076816703f4026c03b0aaa02c40268077801a015415484d7065a0644267843106b20da41a3853b2aca122c651404d86f6015c006805500be2e0c211832d0322134c10a80f08077015c01680318b1e00a401586d0805b10c4a6b86e902c900ae1bd858f00ae02c432e801f01c203946b3854080530dec2c78057016218bc330865d2b1a007c07093c71152359c0604005805a00ac84384d90052050c28a8005084a04040b984c3019605b47cd85bf205e0674567400580564254843802900ca050c016802b000a05cc26180cb02da3a647cd8403009a1084a43877720f240bc92a80c70b9200ec1f490430926173484d402980623f54016802b000a421c08f81171de2455c8918087009a17c403b80b3239200a48e2821102421a345674029822e00ac0028ef1010e013403b8557021a3ee40169087023e448c03385f1080a1ddc8ab80290842117c8d58039021240bc102805a822f421c01580051d32021c02680b30006130403b811f2086415c0168029159e3c74102902f08be0426084880b110502ce9e9807789b2015c07788a31a221382018cfd520d200ac84a802b063e00140bc8e991f360134096402d805a3f540158031022e41a2016c005006202cc03b802b005a04b408c9068825b021c09684d7073e034a096c10d010e0214698931d06ca13d499694d70da1046684a81791f35045e0b990948213532c42084268167026c77b4031805602cc955802b016610b403b814b005602cc21693eb0c4e109403b84d900623ebc12283050a2900c608484eb0d32535c09f81e318c242640188aa2821348a4275932a820300ac84a40b380ee00ac843802d01664aa48e384631ef603ec0878202816700b404d808700ee02cc81785d1109e07849cf92c30da201dc01580dd29ae062426c819f01de200427c88c323a102ce059802d00ee031c08083051a21040603b802d0166031c27c8421010e421c080914522ba1ffc24a8493091e3eac9ab915a8203421c05980670be2101c3be873100ee00ac102808326a20b9c26c92a901de225c8e840c7a10e019c2f884f9080e1df43988421018e13fc3ff9145200e08140e440c789f2421c27f80670be2101c3bb92550842031c1e491ae818f019c2f884070eee4954210939f0b7a34441738083040a0a848a240b3a08601dc05340838be250c203bc0051d32013604380850056158c84384d900ee147482b9095010641a41a38055004202cc28a8fd5028e05b405a8f9b05a60b5c817909b0d421aac001909706061084026904304ae081456c40b3a0d2425426c8305023e03bc001904309821a8484d8ae507a2573a041c087014a05e40b980551f363f549a0839901a501de2b185848057001474c802b00ee02cc04181b10d32225c8c7900d068e0b5421890311441020e03b8083016706c434c8673000501de04d835b0846021c01581b1037a01dc18c80b307520c8409f9395244a18ecafd40b39faa415c84b82270676161a03bc09b010e0d6c0de841f084600ac84380831faa41e484b80650b82179403b864d0c1a28a43de81470f5501de04d80770da1020e8348423033a425c78e902f27d60f4496540778136021c1ad81bd06ae535c190813f260a020c03b813b07ae0a8a041c42318c257ec2d580b3193901de21e94d706ae023c393402b805641a401580c70362026c1ad836700ee0d5c08080fb076e020c0528163078e37540cf850081070d5c08494d7010504261ab8116820300ac06381b101360d6c1b38423010a01dc1ab810102121d1428e8117867622da084c35729ae0ea413186850be5040605283f902c5031e2c1880e80ef00ac0028077205e0dd42118d7680ef00ac002802900ee415c84b822720d101de0d88423042601dc47995db00be2152015c1b1000a00a4843802b08464da422f80c702023712063c1b108be108c01480c70203041c09e9300818f06c422f842326d23aec033841d1dda3b3c81787f1020e04140078e7b00b61cac9b5935105ce3bd4335812c80b7172492a92810c860fa2015d087005640bc1ab81b1005a026c0428087083e155c086805b02c60b9c1808c61011e0d2482b90792086425c159803b0b124daa047c33f087a020e379849b0d0a3eea02dc2c706b6017c02a82c9068e31841fa804f833e2bb2016c0051d3100ae0d880050052117c3228107010a021c17b825e805306540c98d6718b90016843807f022e04640148107005600143348428800b01fc0828071020e06c49b4802d008e5194980800504960f0ca3a402d80fe041c08290430be20714038809d01aa016caf08dc50106044437886ef05ce) (q (ReplayFast.packedGroup 6 0xb4005870507ae1bdc324810b09de041c334802b005e00d422c963d2081013602f807f020a01140738035001e444c7f6804d00be01fc0829113008a039c41f8107009e19a4015802f06ae00d4007800b211a41743288fdb20921c1410781110292042a026c005001617bc0268fce809f017c03f8105008a039c41f8035001e444c7f68005001616b44d685ef009b11e47e9404580be01fc08291130b9600d40078107009e0114026959d08a6169a026c1050016041c04880f9009a0ebc2e5827d06d64e7c18b404580fe04140058107012203e41d7803500be01c4002800f0c9a0494330865b2466191418f827d0cd20e1c016802b06920114017851d01a210fc23d822f206a58f4812404f80fe041401a805f0016041c04880f900e2444c002800f00b219a4039804f0cb61914052802b0716317c2d29066809f017c2e5804f0b52184a027c05f00fe172c0838885009e18a2039c05f00fe041401a800b020e024407c834700e3172c005831b038202641d5923905ca314a02cc07f020a002c083809101f2567461980590bba01c202fc035001e01fc08381050122002c02f842d085e01f403a8c330baa13ac01280f900b21774932805500e30d040b7405f806a003c03f8107020a024400581b10cd247bc21480f924ca017c1d7831706d60ba202fc07f020a041c33491ef036210a49328003006a20ec44b4055875e35ca01ac07f020e00d402a81b10cd2061a02ac107085a10bc03e93d50baa13aa01ac0a70bf2172c357807f020e19140828091001621f4139826d006a01cc00780070c9a0494330831f0ab619a420b8005005600b402280251d7e068412a80d10bb610fc1c5847b08b240b2016c07f0ca2116415c400f80fe041c082800b001e011c0d8866902c600b4316830127aa10a45d38661039500b603f810500e2002c02381b102c204540838091011a058c1d78357110a02740038049057e02f4026827d06e614ec1ad8055054a20ec331802d03c9015603f804700920afc0838885020a01c400581b102c204540038091011a058c1d7804d04fa0dcc29d835b0cd212e421f82e710aa105c2e58005005600bc02a864d024a11ec03b81e10b39015602385cb0092041c4428105001606c4048808d02c60ebc026827d047619a4027c4b90c550136083866903620ac4a2184288093041c023866903620414048800b011a003c02482b10d6210a2024c00b02c60ebc42a827d24660d741438664808f0414083809100160234007831f008e0a0c1cc81671866047c21786610d6203243174047863e0414083809100160234038800f2b3a058c229813f075e059c08f86d1035a48cc33086908083047c9f5824880773c1c07d8f368063001420c8e98805b535c18e402b800a41dc829857520fd00a62ac856a804f02d4608400d86c60ebca6e400b8016003402a828300be135c34c8027076a00a407b8bbb00060ffc121829120b900a60058283001a015434c80030052002c02f800d00aa009caec828301621f447218551005602746c8402b8016003402a828300be041c05c88968053002c0138283001a015434c80b100be135c00186252bb21f445b58b2305120d4c608402780160a0c00680550d32118402f802701ee0c841a640278016003402a82830162017c26b8027005212cc0cf82530486230c49f8c1b00820cca014c02700160a0c00680550d32017c33f85130c9a00a408280e503f602941a391411dd24e6488b402980be02e4562402780160a0c00680550d32009c28980a5068e468a013c00b0506003402a86990966067c2cb400d810e21aa005c05f004e0eb400580f706424d6c3bf400b804e0eb405884d7001600340148107090a00ac190935b11924d3424d86f31f8900ae013800b009d00a60cf8028801b002c013819f001a00a62c9809a801b002c013819f020e00342b18aec801b009c24283ad07f210c401480b109ae06c416383cf11924d8434288a70c5e023c092803109361bcc22c8fb68017009c1fc80e10dd200a4058803b008e041c015804d001a02dc05781b1058e00b41e78049017e3714092803108b2002a057c047004e00ac0cf83f900be135c2b187971d5213fc60d404d804e011c015810707f203841d68431005202c402f805509520344473801d095e0b1c3278ea8808f009c1fc80e1033e011c218403b804e0fe4070819f086200ec023c09b010e0c8402a84a910021a64001403b8dd210c402f905d005602bc0f595db266900ae3228106804f00a402f802b058e026c0828107007601341738055004e011c05b862f2b1a0494018877f000a32ac03b800b08b24174057c0af041e086c86340af9d5a0814760400b8016415203bc005013601dc22c91211dde58f48aa40778136470c89a81111dfd0136014802b058e026c0828107007606dc07281b10a4a02c402f8191114e0594089824f27dd00ee26783b1068e00a401582c7013606c426783b10d32041406a805f014a00ec656800320a2083c44b403b814a3a4a018c09b0362104420b837c805700c4015803b068e179a01dc02b07ba19341e58031063e00a426b808701f602941a380cb20d23c64943866122f227348c9402b805600c644d80552b42021c24f402b865a0f7401485210162017c26b802b02a6129432c8347014a00c403f80871be622a4224810307be) (ReplayFast.packedGroup 6 0x3a440438085013634ac82b800104b2008c003800b2682058c0b08f9305ce0ebc156825f204e00dc00f835b058e107c21184d320a6416c2aa88850bca10fc081847b255a1934152876b029a191c81e92b903d9007e005802302c60b9c82a800104b2416400f905106020c1481e852900ce17c49aa81f2803f002c011800f00563a42000c0230016007c00080290846009c8289059007a00ae0bc93411f25009e00f809b005219842e5939f0006108c26c80852bb6106c21080270002008c005802b268236bc0b181611196142c0818dbd055a19141878359075233641438561096213047ce402b803e026c01486610836172c9cf8423004e000401181568053007c0008023001600a4015841f082a00140198daf007a01048338fd100ca11e2020c01f000200a4015841f082a002c0118005006636bc01e8027054a010422c8d8e808304945ff8031044e1e1201ed05120b205cc7e7402b803e009c152802b006600f407d905320b62734783402b8056001201ec01f004e0a9400080850136008c005803301f636bc30e815f007a4f549e392650626327419080a4807b002c00f803301f617b40118daf0052009c1528087013610941ab82c70f761c1401a847908b2019409280ed1f1100d6785908b0afa41da019c029003e009c1528001020619144ef802b11fa00c60928ad28057007c00080850046106493286a68053007c01382a50046417484c90ab005241fc4e68f1101f63d0c49d8fe5211a4f548244029803e0004013906f083e47ea013c0270135007e0078105020e3a4474c802900ea014c74b84791d3e20fc05591ee8003001c000801f06420f0c0158087006200b458995fb2572537c405951c8063002c51480230062051c57240318016003c01183190002007c190803101ee3f6c6d78163060236f45514031937e16bc9f188c2805703dc0078e911d3200d474f865315d9007e007809b1d45000600f831f0002009e32e80f68003000400f8349068e0b9c013851d0062040c04e8093063200ac9ee8dbc8057002c011831f005616342b482e7004e00a400186d1158a28a43308033000a366c39084c108ba3cea019c023082a4f5451d8dbd098a15944d440318016008c18c8001003e0d241a382e7004e1474015858d0ad200a406a80fb006210549e3815f193a2b140108887135e34f2018c2e7004e002c07c8097004636bc01480fb063e001c002853327ba58a417f87f7245e00c482a8fd3208242340318f0a806311647ed84c3214500ae54d8abf159e28842b785428053002c0828933020d009e0078053010a041474d80470f2e01d47418e8f1d2e130c041401f8002008c007800b0062163400f8105020e024433480f923de01d4a219136803f0d240008319010a1474011800b0b1a0d5c0138a29158a15a40a385650051000618c8023001e001c005802b09da0d5c1a38349006a026c04280870832147400082150c8a537c2cd824d1016040c990845f01aa1b44013804b09de29cc019828d0151000601a80850a3a108c1ab802300164ae497495fb0b56167c2d49499000218c43ef8705003d00d6007800b020a041c74880910c8a21f401a402b8056003c08281071d221e5c32280359ad63a3a015c02b07b900b62d58001193900ae042802b0616136418f80230016198432e83490a3a00b401a85ab0b520004a5f8395007a17b42a983d105a6140a01ac4d9004657ec5f192b90b7e071c281402d863e1984011802d2bf62f8c95c812b0c4a537a016c0230b56167ca4c8001210233a4352402b863e008c005832f057e18641ee86610bc633a4a4c86a48047002c1b281b10506015c274839909ea14f401181250cc20c84010856d0af604acacb802b0206035401695fb006a0c641a380412572537c1e882af0b2901062ac81b30e2e47dc5628887278226da01ac02b0206002c0d8802309d200b41cc836509ea1c1433082830af604ac212932f005f103c353402d80560a0c1cc81b109d2008c330857b0256021c190864d00ae1494003802d29be166c12682ed0ec61872016c1b1073213a401186610af6015c01692b90082277a016c1b1073213a401186610af60a0c0959597010a1974190805706ca13d40038783005a098457789b9151e30e4425402d8a4a0e6402094a9269a1f5a015c02303620a0c1cc84e90cc215ec09595970cba0c841b284f501f61914015827f013e33c44ef83af05e64132015c1b1073213a401186610af6191407d82830256565c32e800b00420c841b284f50ab257ec04a8dbd25720c645508ac529262a62011c1b106ca13d41cc800b004600ac08280470e0a1eca015c283193a008c992839929b206c426c836509ea57ec01682a500560ad4352869729ae0be4982851b0dfa417a016c1b10b96106c9cf80ee8057008c1418c9d2bf64c941cc8057001618640d8836509ea0a945fa802b2572191408180e3015a1c140f88227092e0f4430e402b953e26d45698a2515d61fcc950402383620a0c31780dd07b9003e005807f020a041c007803500be172c015836503620a0c274839909ea1ecc330849d0e0a4efc01192328057017c007807f020a002c8898005008a039c41f804d024a19842ad802d0e0a0f5c37b810b0c92000c015908d099a3f6a015c05f00fe0414889800f009a19842ad804501ce20fc0928005063e))) (q (ReplayFast.packedGroup 6 0xb040fa875904f9004e00980470cc210b2024c001074a21541e0931d0345011e00081ef007a02c4160800f06ae0064024804710aa1fbc02580110d69012e00082c10eb2063c1cb84c905ba1ff498e95b107c6136c3b24049800200f400782c10eb2063c0928349072e132409781290ec606a42f58d391a821a7422d8cb0808f00040078019075e00f41608759031e011c3a2839728d235f4b2b87fc808f02c4022c001130e3f4400fc1470019006600089870162007a009c00103de261c01e80b10582063c00792670f92004c1ab87590a0a02040d29337034217ac176886320621d8c7e84013800202c470781ef001e00641d780130cbe0a043f2835d1ac5004e00080b103de0064707803d0582003c31390050112004c41e8821188900660008018807b0004058800f007a011c7078045036213a4062804900da109480283ef1ba501262048490808f00f41b2818f0362011c797842f0d3603a2023c03d0cc213a2022c001007a02c40078e0f09d201140378d6306b20d7432e8280808b00040d886c106ca121c29180b109c601b448b8d18807b000431280b1130e00ec01e8041801a0004468896c807b0004298403b8076000448788d1125100ee00094c51252392449a40398002251c4b68293126d00860008021130d00d60008975133e1d4a019c00104d500c6000890c80330d1c0528182801f000400780b1065a00c425b84b307ea0c841e783ad065e35a4164831f003a23240e7813b0d0a00cc00c894712ea257c220890d112224d2019c423289e0d3c26e40318002003c058899f00660d5c0d88031130e050c0a4803500020cb42bc4033800225b4000800f01622434007832d088e00ca01bc001065e12047894033800225e44cf8032806b00044bc890d006732844c2403180020d5c276800f016200b649b833d004e00044b6402992da009e000890d000226ec4c2400f8002009c014800f064200b41c983cd07521e6a016c32106ae00043cd802b991637fa014c1b1001d009e00089770002143449b400f863e19840148001004e0c7c19084d901ea0494a4b85590ada00ac0078365073203cc0168f4103663cd48f882110ebe2b1419d87cb257e26da016c00101b20e82007c001292e03d44c3800f028e20ac0008f411e5208a442a8e6a80570004a4b855905822acc185811b06ca261c007833d28a500a6092800101ea416482b8f370052116c26a905509f213f42fe898720be192c1cc85a0804f000418f83211272009a014d0571e6e117482e4027800225da011c00106450086000801f868e02940d7400f94522bbc7248ac4801b000448f400b800224da002c0011309000e1d7926324ca076c1b58d4c8003002c00380230002007c0068003000a0214043800f212e0a9485580212116116423c8067024a00c40329047005a3f64678830113be058408983af04bd008600280030041003e002809b000600042e58661001e03ec08785a6801f026c330817a800b000c006801f0046003c08281071d323a7c74e86450ca6444c7468e9708b211e4018806700ca08647478e8326d23a4a001c0270c9a008c0148005001a000412c800f000e002ca219229245649e474e908b1bee177c2fd8c9d005a021c8238003087e0f943c9806700c21cac3978f410ef609e43da84070516115c9a08113083e3e7c12f907d0072016c8194027801a003ca218e9d01361974019400d8c12009c015800d0136197400f80050caa00ce93c802d15d900ae08380ab0851003600f8027000a195400082590046002c043803301f63804015800d006a3c2c0e9902d29be5474034823f08de09cc0b1904101463f4a01ac01f004e001432a8459024a3022006c0330056107c26c80870002380407d801f004e001432a82590046002c78881d3206a537ca8e806908de00340b182d3134500ce00f8027000a195401181030c8a037c10e803111fa423449d8f428057009c304842509da007c00286550046003c00580d501f600d40158459024a2ffc0188a6b044e012a015d07f0afa3c42013c023001e00a40138e99004310540104029847a0a5a013c02327aa007c000800f04fe143c00180270696104420a816b1d36011c4198e8f1d06015486d402780464f54000827f0a1e000c11a85df003e1954007802110663a3c74f8e950b8218340dd87bd087e191c02481c91d050086000802327aa09fc287800301aa08d4005841901f610ec1658c9d024a0084098856d07ae4df43e880a5110e144a00fc0010046003c82b8e91010a007c20a93d5083643b4829905b054a09fc4e680fb1e0d007e0078e910136415400f8fcf00ca009c82d85cb0cc24e7c00187b50efa2c4c4aa87310055009e0139059003e3f3c82a800f1d22026c2f28fcd0efa1cc401486150cba58a432080030bfe00ae01681c9207900a682a85e50c12007c7e7806520ae0a943bc905c804f415400f8fcf00ca003c74890570046002c20f842320a6416c01382e7029209bca11845b0075009e82a8027001e3a44211905b0bca026c163835b06ae007c7e780651a56415c00082590046001c0f9903d0052040c79b888512de018429d864d054a10fc33682b5259100a60078e910846416c20f905320ae000407d82771e0e0a944e64027801e3a44211905b083e414c82b872b0e5e49543bd90ef19da00ea00fd055001e) (q (ReplayFast.packedGroup 6 0x418c000800506ca261c1ad83e6800b00041b28987000a001c1ad89910f36535c27c8961212a0cd432a82bc800f00040028007075200249ad89468013000414a8936800f0004196891f06ca0e744c34005800200141b2898712da39244c8400580020cb448f40038002003c00183d906420014015800f00060c841d5801c800b0474001c009000e0d241a3800f075e001400880030622149c15f800d20c6000406780a11e2900260038349068e0a9c00783af0a5a14bc9018039000a418a003c001000e4ad419e80078016004c03f800f00220014003819107660024006821f10ba210421786170851004e0028eeb0002003c0088005000e06441d98009001a000c33a825929be450c8c891a121ce119478d400d8c46094406d873a801300040028007065a0a7c0018322800f000c002831f06ae13a4003885501a6072c00092670f91001e00284e9133e0112002c01100060014003800903620a0c1cc86bb00ba1f5a004c001000e00140098011001e261c0068015001210b42148357002e07d40fb801b28d20914b2b9257003e1f1c13a88050031007e2d8880505c1006e0008015001e005c0fa80070022004c0028009085a0d5c21483af001a261c001885501a6058416d8cb500d2006699a803a802f001c0088013000a0054004842d06ae0034153800f075e000c98f830f10aa034c1229257297500560098020801b001c002801300220034216842f00124eac94188ac801b001400183570045001e0008005002600449338e0f000e1f2400a8009001a1d1416640158002004c93380070f92261c00280a520623f42006c001001e0ebca3490d91afa4f0c333817c800f00049338005000600441b281b1006e37cc997806b005e0052002c0010026049400780050506261c00b92671c1e1f24003800d003e3f52003c00704fd003600081250026001414180171c1e499c3e48987047a003400c845b028e3ca200cc1471fa5005e0008013000a0a0c4c38041000a18940008017002600141418987068e004401d94c5107608a40a383011fb1005e0008013000a0a0c4c38349068e003c6218e91188209d4298803a800f4f5400c400580020c640018013000e00141cc8987007600044ba8947002e25b2002c001000e0c640018013003625d44a3825d000a065c06b88f0800b000412e8005019e02847818147130e06c43414007800e00b200dc0010692003c1a383af054e000c009801b00ae149c292920302ba05540d88011000a0094707943f250e10ba012c001019e13443a38025004e00fc47c4027804e010c9a68496804f10bc1fb838e803700040018013130e21540698975001a24340cc800480270004001800f065a2a441bc8143133e004c1a395a1130e13e40144013802600d41b0835d001e11a4228832d06f2006c4cf803301d62a441d9819100221974ac6858b29e209f463480270fba0544637848d058e14ea009c001006a0d74001832d06f2267c446801b001e11a4228803301d62a441d980110b46167c01e865d269a175c13e8c6905c2009c3ee8013007e10a201ac00100060cb41bc899f111a006c007846908a200cc01a859f0cba4d34110403d908234d4a5182e0806b0004001832d06f2267c446801b001e11a422880331522003c01a823b0c6100d600783b3032230ec256868104fa37ec01383068067000400780eb076606440018233005a2234311839500a230ec3408e2c805b003c1a3881d0691009e0d8815b2756005200dc001065a1224276800f1522050c1bc8003005900560008011240a10b2008c011082e0052008c1250022196c00c40118002004400a8423000606c41ab943f25b60e9409c86610175006641388fd0a323d0a00ac661063d0046330800f0022005413882770766064400c83490fee0c7c00084230b210066000800f002a004413b831f0846083449b4011863e00040d884ed065a0a7c00783b30322184430786af00060494548831102860afc4ba899f0022205c013920312062f842a78968802b1144007401186921a1401940098002003c1d793d500120e940458285118d00269ea800f075e233c98f86011005000e160800300ae0062001c00f05820024008800300ae004e9ea926521da1b5a008c0030012003c03c840d00f6102c11a8019075e0c3446740038002002401e82c1001e0d1c1d7800300f6102c3ac80fe80070d1c1a48397001e002401e80b10582015c1d7801500050026000801106920e5c009800f03de011c00c82c10012358c2ec825105de1abc2ea86110851005600082c1074a21540b0931d060209ec00d81ab04660332008c001001e004c12881ef0032011c004803d0162013c0268053002200543d3804902c218f4ab886310baa00d200ac001001e011c00c80b1009a014c0088987007a0b04025801480a702c40c7839728fa4c743e982db2951013e007801304a207bc00c824526de200c357804f072e226463e404f801e07bc01e80110c91013623f88ce8097058498e8308808f003c1d78018802b02c400f8fde8013004c18f8001001e07bc00c81f5007a011c00982510582063c1ab8009119e0c341a48759072e2d4a004c001007a004c0049409001e07bc00c81f5002a02c40c783a50f921d9441e8611024e51942c840478002003c0f78987007a02c40248047068e02940c540478002) (ReplayFast.packedGroup 3 0xa0de400080071322002400180c329ae050448640038002000c4c8898f130a19dc29f87e70dce13fc4b08d53126d001e000896d000200244ba8007001a361c3f687410f9d001e0008003131e0a640058009076a0034368800f0cee001a007c001125d0026002848906ae00044c880010012251c8f68031000234944c240098012000c000898f06760d5c00688f7130900360008990801300044b6828300022644000898700162614004890d087a47b408d8385128d002e002837880130e340e840078006270a002c001000a000c4c74005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38217 : (runProg 6 (evenMask 217) (s38217,get4 s38217 0) p38217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h60 h63 h64 h76 h80 h84 h88 h100 h103 h104 h118 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s38217 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4023 u8 8),Z7346,(R u1 Z3 1)⟩,⟨(R Z986 u84 84),(R (R Z5177 u63 63) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1786 u36 36),(R (R (R Z5827 u63 63) u103 103) u127 127),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2615 113),Z6554,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z149 12),Z4402,(R (R Z7450 u16 16) u80 80),(R u12 Z149 12)⟩,⟨(R Z1198 u88 88),(R Z5308 u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2110 109),Z6050,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z6763 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4755 u8 8),(R Z7569 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1394,(R (R Z5453 u63 63) u127 127),Z1394,Z1394⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6238,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3382,(R Z6909 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z589 12),(R Z4885 u8 8),Z7699,(R u12 Z589 12)⟩,⟨(R u29 Z1504 29),(R (R Z5607 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6402 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3675,(R Z7157 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4164,(R Z7394 u64 64),(R u65 Z31 65)⟩,⟨Z1004,(R Z5202 u84 84),Z1004,Z1004⟩,⟨(R u100 Z1860 100),(R Z5858 u126 126),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u118 Z2772 118),Z6596,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z267,(R Z4524 u103 103),(R (R Z7468 u16 16) u80 80),Z267⟩,⟨(R Z1227 u8 8),(R (R Z5338 u84 84) u126 126),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2161,Z6092,Z2161,Z2161⟩,⟨(R u60 Z3055 60),(R (R Z6791 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4784 u8 8) u84 84),(R Z7604 u64 64),(R u12 Z471 12)⟩,⟨(R u12 Z1419 12),(R Z5497 u126 126),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2314 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3489,Z7032,Z3489,Z3489⟩⟩,⟨⟨Z714,Z5067,(R Z7722 u64 64),Z714⟩,⟨(R u29 Z1556 29),(R Z5661 u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),Z6438,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3733,(R (R Z7198 u16 16) u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4258 u84 84),(R (R Z7414 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1107,Z5231,Z1107,Z1107⟩,⟨Z1925,(R (R Z5970 u16 16) u80 80),Z1925,Z1925⟩,⟨(R (R Z2834 u103 103) u127 127),Z6640,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z290,(R (R Z4619 u63 63) u127 127),Z7492,Z290⟩,⟨Z1333,(R Z5368 u84 84),Z1333,Z1333⟩,⟨Z2197,(R Z6138 u104 104),Z2197,Z2197⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6814,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4806 u8 8),(R Z7641 u88 88),(R Z511 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5537,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2331 45),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3543,(R (R Z7076 u16 16) u80 80),Z3543,Z3543⟩⟩,⟨⟨Z776,(R (R Z5101 u63 63) u127 127),Z7792,Z776⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5725 u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R Z6470 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3795,Z7280,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4314,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u1 Z101 1)⟩,⟨Z1160,(R Z5277 u103 103),Z1160,Z1160⟩,⟨Z1994,Z6002,Z1994,Z1994⟩,⟨(R u118 Z2877 118),(R Z6700 u64 64),(R u118 Z2877 118),(R u118 Z2877 118)⟩⟩,⟨⟨Z328,(R (R Z4691 u63 63) u127 127),Z7516,Z328⟩,⟨Z1357,(R (R (R Z5402 u63 63) u84 84) u127 127),Z1357,Z1357⟩,⟨Z2236,(R Z6188 u88 88),Z2236,Z2236⟩,⟨Z3320,Z6832,Z3320,Z3320⟩⟩,⟨⟨(R Z560 u76 76),(R (R (R Z4837 u8 8) u63 63) u127 127),(R Z7667 u88 88),(R Z560 u76 76)⟩,⟨(R u93 Z1488 93),Z5567,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,Z6352,Z2382,Z2382⟩,⟨Z3615,(R Z7112 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R Z932 u84 84),Z5142,Z7830,(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5752 u63 63) u126 126) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),Z6506,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3873,Z7307,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4044 u8 8) u126 126),Z7364,(R u65 Z19 65)⟩,⟨Z992,Z5183,Z992,Z992⟩,⟨(R u100 Z1799 100),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2628,Z6564,Z2628,Z2628⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4420 u63 63) u127 127),(R (R Z7454 u16 16) u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨Z1203,(R Z5318 u84 84),Z1203,Z1203⟩,⟨(R u109 Z2122 109),Z6058,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2998 u124 124) u126 126),Z6772,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z406,(R Z4764 u8 8),(R Z7574 u88 88),Z406⟩,⟨Z1402,(R (R Z5463 u63 63) u127 127),Z1402,Z1402⟩,⟨(R u100 Z2279 100),Z6250,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3451,(R (R Z6935 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4894 u8 8),(R Z7705 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2482 u104 104),Z6410,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3688,(R (R Z7173 u16 16) u80 80),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4184 u126 126),(R (R Z7400 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z1008,(R (R (R Z5207 u63 63) u84 84) u127 127),Z1008,Z1008⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5865 u63 63) u127 127),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R (R u118 Z2781 118) u126 126),(R Z6606 u104 104),(R (R u118 Z2781 118) u126 126),(R (R u118 Z2781 118) u126 126)⟩⟩,⟨⟨Z275,(R (R Z4550 u63 63) u127 127),(R (R (R Z7473 u16 16) u64 64) u80 80),Z275⟩,⟨(R u93 Z1286 93),(R Z5343 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2175,(R Z6100 u64 64),Z2175,Z2175⟩,⟨(R u60 Z3062 60),Z6799,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z491,(R (R Z4788 u8 8) u84 84),(R Z7610 u104 104),Z491⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5504 u126 126),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2318 109),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3498,(R (R Z7053 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R Z721 u80 80),(R Z5074 u84 84),(R Z7732 u64 64),(R Z721 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5683 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),(R Z6446 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3741,(R Z7203 u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4278 u84 84),(R (R Z7419 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z1121 u54 54),Z5241,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 Z1956 118),Z5978,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6660,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z294,(R Z4628 u103 103),Z7498,Z294⟩,⟨Z1341,(R Z5383 u84 84),Z1341,Z1341⟩,⟨Z2205,Z6156,Z2205,Z2205⟩,⟨(R Z3181 u64 64),(R Z6818 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4813 u8 8),(R Z7648 u88 88),(R u12 Z522 12)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5551 u103 103),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2335 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3550,Z7082,Z3550,Z3550⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5113 u126 126),(R Z7801 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1654 u88 88),(R (R Z5730 u103 103) u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2532 49),(R Z6482 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3821,(R Z7291 u64 64),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4336,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u65 Z115 65)⟩,⟨Z1170,(R Z5286 u103 103),Z1170,Z1170⟩,⟨Z2003,Z6014,Z2003,Z2003⟩,⟨(R u113 Z2927 113),(R Z6723 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z334,(R (R Z4708 u63 63) u127 127),Z7525,Z334⟩,⟨Z1369,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1369,Z1369⟩,⟨Z2240,Z6200,Z2240,Z2240⟩,⟨Z3335,Z6837,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z567 12),(R Z4852 u8 8),(R Z7674 u88 88),(R u12 Z567 12)⟩,⟨(R u93 Z1492 93),Z5573,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2393 45),Z6362,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3620,(R (R Z7117 u64 64) u88 88),Z3620,Z3620⟩⟩,⟨⟨Z941,Z5161,(R Z7842 u64 64),Z941⟩,⟨(R Z1736 u36 36),Z5796,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2587 49),Z6518,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3877,Z7317,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4126 u84 84),Z7380,(R u65 Z23 65)⟩,⟨Z996,(R (R Z5189 u63 63) u127 127),Z996,Z996⟩,⟨(R u100 Z1846 100),(R (R Z5842 u63 63) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u100 Z2666 100),(R Z6572 u104 104),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4468 u63 63) u127 127),(R (R Z7459 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1210,(R Z5328 u84 84),Z1210,Z1210⟩,⟨Z2144,Z6068,Z2144,Z2144⟩,⟨Z3041,(R (R (R Z6781 u16 16) u80 80) u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u65 Z441 65),(R Z4769 u8 8),Z7579,(R u65 Z441 65)⟩,⟨Z1409,(R (R Z5480 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u45 Z2299 45),(R Z6262 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3456,(R (R Z6942 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R (R Z4903 u8 8) u63 63) u126 126) u127 127),(R (R Z7711 u64 64) u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6418 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3699,(R (R Z7188 u16 16) u80 80),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4192 u84 84),(R (R Z7404 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u29 Z1056 29),(R Z5214 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u45 Z1873 45),(R Z5907 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R u118 Z2785 118) u126 126),(R Z6618 u104 104),(R (R u118 Z2785 118) u126 126),(R (R u118 Z2785 118) u126 126)⟩⟩,⟨⟨Z282,Z4593,(R (R (R Z7478 u16 16) u64 64) u80 80),Z282⟩,⟨Z1304,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1304,Z1304⟩,⟨Z2182,(R (R Z6112 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u60 Z3072 60),Z6804,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z503,(R (R Z4793 u8 8) u84 84),Z7620,Z503⟩,⟨(R u12 Z1427 12),(R (R Z5520 u63 63) u127 127),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2322 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3506,Z7066,Z3506,Z3506⟩⟩,⟨⟨(R Z747 u16 16),(R Z5081 u84 84),Z7755,(R Z747 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),(R Z6454 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3760,Z7241,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z87,(R Z4288 u84 84),(R (R (R Z7423 u16 16) u80 80) u88 88),Z87⟩,⟨(R u118 Z1139 118),(R Z5250 u103 103),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1968,Z5986,Z1968,Z1968⟩,⟨Z2847,Z6668,Z2847,Z2847⟩⟩,⟨⟨Z298,(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z7502 u88 88),Z298⟩,⟨Z1346,(R (R Z5392 u84 84) u103 103),Z1346,Z1346⟩,⟨Z2212,(R Z6168 u64 64),Z2212,Z2212⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z6822 u88 88),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z550,(R Z4819 u8 8),(R Z7654 u88 88),Z550⟩,⟨(R u29 Z1473 29),(R (R Z5558 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2339 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3572,Z7098,Z3572,Z3572⟩⟩,⟨⟨Z894,(R Z5125 u126 126),(R Z7813 u104 104),Z894⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5736 u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3854,(R (R Z7296 u16 16) u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4364 u126 126),(R (R Z7441 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1190,(R Z5296 u126 126),Z1190,Z1190⟩,⟨Z2044,Z6024,Z2044,Z2044⟩,⟨Z2942,Z6737,Z2942,Z2942⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4720 u63 63) u127 127),Z7546,(R Z348 u103 103)⟩,⟨Z1384,Z5420,Z1384,Z1384⟩,⟨(R u60 Z2245 60),Z6210,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3352,(R Z6856 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z574 12),(R Z4869 u8 8),(R Z7683 u88 88),(R u12 Z574 12)⟩,⟨(R u93 Z1496 93),(R (R Z5583 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),Z6378,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3639,Z7124,Z3639,Z3639⟩⟩,⟨⟨Z960,(R Z5167 u103 103),Z960,Z960⟩,⟨(R u100 Z1751 100),(R (R Z5810 u63 63) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2591 49),Z6528,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R (R Z3986 u8 8) u84 84),(R Z7334 u88 88),(R (R Z3986 u8 8) u84 84),(R (R Z3986 u8 8) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4147,Z7386,(R u65 Z27 65)⟩,⟨Z1000,(R Z5195 u84 84),Z1000,Z1000⟩,⟨(R u100 Z1853 100),(R Z5848 u126 126),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6586,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4512 u63 63) u127 127),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u65 Z233 65)⟩,⟨Z1219,(R Z5333 u84 84),Z1219,Z1219⟩,⟨Z2156,Z6080,Z2156,Z2156⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z6785 u16 16) u80 80) u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z455,(R Z4775 u8 8),(R Z7587 u64 64),Z455⟩,⟨Z1413,(R Z5484 u103 103),Z1413,Z1413⟩,⟨(R u45 Z2305 45),Z6282,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3463,Z6985,Z3463,Z3463⟩⟩,⟨⟨(R Z693 u16 16),Z5061,(R Z7717 u64 64),(R Z693 u16 16)⟩,⟨(R u93 Z1534 93),(R (R (R Z5652 u63 63) u126 126) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2494 49),Z6426,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3715,(R (R Z7193 u16 16) u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4251 u63 63) u127 127),(R (R Z7409 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),Z5224,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),Z5956,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2803,(R (R Z6628 u64 64) u104 104),Z2803,Z2803⟩⟩,⟨⟨Z286,Z4600,(R (R (R Z7487 u16 16) u64 64) u80 80),Z286⟩,⟨Z1328,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1328,Z1328⟩,⟨Z2186,Z6126,Z2186,Z2186⟩,⟨(R (R u60 Z3078 60) u64 64),Z6809,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4799 u8 8),(R Z7634 u88 88),(R Z507 u76 76)⟩,⟨(R u60 Z1431 60),(R (R Z5531 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2326 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3536,(R (R Z7071 u16 16) u80 80),Z3536,Z3536⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z5087 u63 63) u84 84) u127 127),Z7780,(R Z771 u80 80)⟩,⟨(R Z1628 u64 64),(R Z5717 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3764,(R Z7265 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4300 u84 84),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u1 Z91 1)⟩,⟨Z1148,Z5262,Z1148,Z1148⟩,⟨Z1983,Z5994,Z1983,Z1983⟩,⟨(R Z2865 u64 64),Z6692,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z320,(R Z4668 u126 126),(R Z7509 u88 88),Z320⟩,⟨Z1353,(R Z5397 u84 84),Z1353,Z1353⟩,⟨Z2224,Z6178,Z2224,Z2224⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z6827 u88 88),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z556,(R (R (R Z4825 u8 8) u63 63) u127 127),(R (R Z7661 u88 88) u104 104),Z556⟩,⟨(R u93 Z1484 93),(R Z5562 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3589,(R Z7106 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z908,(R (R Z5137 u63 63) u127 127),(R (R Z7817 u64 64) u104 104),Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5745 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),Z6498,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3863,(R (R Z7301 u16 16) u80 80),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4370,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u65 Z129 65)⟩,⟨Z1194,(R (R Z5302 u63 63) u127 127),Z1194,Z1194⟩,⟨(R (R Z2055 u8 8) u36 36),Z6036,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R u60 Z2959 60),Z6753,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4751 u8 8),Z7562,(R Z352 u103 103)⟩,⟨Z1390,Z5438,Z1390,Z1390⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6224,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3370,(R Z6868 u64 64),Z3370,Z3370⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4877 u8 8) u103 103),Z7690,(R u12 Z581 12)⟩,⟨Z1500,(R (R Z5597 u63 63) u127 127),Z1500,Z1500⟩,⟨(R Z2456 u64 64),Z6390,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3645,Z7143,Z3645,Z3645⟩⟩,⟨⟨Z981,Z5172,Z981,Z981⟩,⟨Z1756,(R Z5819 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2605 113),(R Z6538 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R Z3996 u8 8),(R Z7340 u88 88),(R Z3996 u8 8),(R Z3996 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4027 u8 8),Z7351,(R u1 Z4 1)⟩,⟨Z988,Z5179,Z988,Z988⟩,⟨(R Z1787 u36 36),(R (R Z5830 u103 103) u126 126),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2616 113),Z6558,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),(R Z4414 u126 126),(R (R Z7451 u16 16) u80 80),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1199 u88 88),(R (R Z5309 u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2115 109),Z6052,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z6764 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4757 u8 8),(R (R Z7570 u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1395,Z5458,Z1395,Z1395⟩,⟨Z2269,Z6242,Z2269,Z2269⟩,⟨Z3385,(R (R Z6917 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4887 u8 8) u126 126),Z7701,(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1505 29),(R Z5617 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6404 u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3677,(R Z7162 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4167,(R Z7397 u64 64),(R u65 Z32 65)⟩,⟨Z1005,(R Z5203 u84 84),Z1005,Z1005⟩,⟨(R u100 Z1864 100),(R (R Z5859 u63 63) u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u118 Z2773 118),(R Z6600 u64 64),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R Z268 u8 8),Z4527,(R (R Z7470 u16 16) u80 80),(R Z268 u8 8)⟩,⟨Z1254,(R (R (R Z5339 u63 63) u84 84) u127 127),Z1254,Z1254⟩,⟨Z2162,Z6094,Z2162,Z2162⟩,⟨(R u60 Z3056 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4785 u8 8) u84 84),(R Z7605 u104 104),(R u12 Z472 12)⟩,⟨(R u60 Z1420 60),(R (R Z5498 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2315 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3491,(R Z7035 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R Z718 u80 80),Z5069,Z7728,(R Z718 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5662 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z6440,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3735,(R (R Z7199 u16 16) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4260 u84 84),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u65 Z65 65)⟩,⟨(R Z1117 u54 54),(R Z5233 u126 126),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1928,(R (R Z5972 u16 16) u80 80),Z1928,Z1928⟩,⟨(R Z2835 u127 127),Z6644,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z291,(R (R Z4620 u63 63) u127 127),Z7494,Z291⟩,⟨Z1335,(R Z5369 u84 84),Z1335,Z1335⟩,⟨Z2198,Z6142,Z2198,Z2198⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6815,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z512,(R Z4809 u8 8),(R (R Z7642 u64 64) u88 88),Z512⟩,⟨(R (R Z1462 u76 76) u124 124),Z5538,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2332 45),(R (R Z6321 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3545,(R (R Z7078 u16 16) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5103,(R Z7793 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1639,(R Z5726 u103 103),Z1639,Z1639⟩,⟨(R u49 Z2526 49),(R Z6472 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3799,(R Z7282 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4318,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u1 Z102 1)⟩,⟨Z1165,(R Z5283 u126 126),Z1165,Z1165⟩,⟨Z1996,Z6004,Z1996,Z1996⟩,⟨(R (R Z2891 u88 88) u104 104),Z6704,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z329,(R (R Z4692 u63 63) u127 127),Z7518,Z329⟩,⟨Z1358,(R Z5404 u84 84),Z1358,Z1358⟩,⟨Z2237,Z6190,Z2237,Z2237⟩,⟨Z3328,Z6833,Z3328,Z3328⟩⟩,⟨⟨(R Z561 u76 76),(R Z4838 u8 8),(R Z7669 u88 88),(R Z561 u76 76)⟩,⟨(R u93 Z1489 93),Z5568,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),(R Z6354 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3616,(R Z7114 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R Z933 u84 84),Z5144,(R Z7832 u64 64),(R Z933 u84 84)⟩,⟨Z1712,(R Z5792 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2577 49),Z6508,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3874,(R Z7308 u88 88),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4046 u8 8) u63 63) u127 127),(R Z7370 u104 104),(R u65 Z20 65)⟩,⟨Z993,(R Z5185 u126 126),Z993,Z993⟩,⟨(R u100 Z1800 100),(R (R (R (R Z5837 u63 63) u103 103) u126 126) u127 127),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u60 Z2646 60),(R Z6566 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z194,Z4443,(R (R Z7455 u16 16) u80 80),Z194⟩,⟨Z1205,(R (R Z5319 u84 84) u103 103),Z1205,Z1205⟩,⟨(R u109 Z2128 109),Z6060,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,(R Z6778 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4766 u8 8) u126 126),(R Z7575 u88 88),(R u1 Z408 1)⟩,⟨Z1406,(R Z5473 u103 103),Z1406,Z1406⟩,⟨(R (R Z2291 u76 76) u124 124),Z6254,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3452,(R (R Z6937 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4897 u8 8) u63 63) u127 127),(R Z7706 u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1509 29),Z5633,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6412,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3689,Z7177,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4186 u63 63) u127 127),(R (R Z7401 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z1009,Z5208,Z1009,Z1009⟩,⟨(R u100 Z1868 100),(R (R (R Z5868 u63 63) u126 126) u127 127),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R u118 Z2782 118) u126 126),(R Z6608 u104 104),(R (R u118 Z2782 118) u126 126),(R (R u118 Z2782 118) u126 126)⟩⟩,⟨⟨Z276,(R (R Z4551 u63 63) u127 127),(R (R Z7475 u16 16) u80 80),Z276⟩,⟨(R u93 Z1287 93),(R Z5345 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2176,Z6102,Z2176,Z2176⟩,⟨(R u60 Z3066 60),Z6800,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z492,(R (R Z4790 u8 8) u84 84),(R (R Z7611 u64 64) u104 104),Z492⟩,⟨Z1424,(R (R Z5505 u63 63) u127 127),Z1424,Z1424⟩,⟨(R u109 Z2319 109),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3500,(R Z7056 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z722,(R Z5075 u84 84),(R Z7741 u104 104),Z722⟩,⟨(R u93 Z1581 93),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),(R Z6448 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3756,(R (R Z7230 u88 88) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4280 u84 84),(R (R Z7420 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1127,(R Z5245 u126 126),Z1127,Z1127⟩,⟨Z1957,Z5980,Z1957,Z1957⟩,⟨(R (R Z2839 u103 103) u127 127),Z6662,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z295,(R Z4636 u103 103),Z7499,Z295⟩,⟨Z1343,(R Z5385 u84 84),Z1343,Z1343⟩,⟨Z2207,Z6158,Z2207,Z2207⟩,⟨(R (R Z3182 u54 54) u64 64),(R Z6819 u88 88),(R (R Z3182 u54 54) u64 64),(R (R Z3182 u54 54) u64 64)⟩⟩,⟨⟨Z524,(R Z4815 u8 8),(R Z7650 u88 88),Z524⟩,⟨(R u29 Z1468 29),Z5552,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2336 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3564,Z7086,Z3564,Z3564⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5114 u63 63) u127 127),(R (R Z7802 u64 64) u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1655 u80 80),(R (R (R Z5731 u63 63) u103 103) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6484 u88 88),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3827,(R Z7292 u64 64),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4338 u103 103),(R (R Z7437 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1172,(R Z5288 u103 103),Z1172,Z1172⟩,⟨Z2032,Z6016,Z2032,Z2032⟩,⟨(R u113 Z2928 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z340,(R Z4714 u126 126),Z7528,Z340⟩,⟨Z1380,(R (R Z5413 u84 84) u126 126),Z1380,Z1380⟩,⟨Z2241,(R Z6202 u104 104),Z2241,Z2241⟩,⟨Z3337,(R Z6838 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z568 12),(R Z4855 u8 8),(R Z7675 u88 88),(R u12 Z568 12)⟩,⟨(R u93 Z1493 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z6366,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3632,Z7119,Z3632,Z3632⟩⟩,⟨⟨Z957,(R Z5163 u126 126),Z957,Z957⟩,⟨Z1737,(R Z5800 u126 126),Z1737,Z1737⟩,⟨(R u49 Z2588 49),Z6520,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3878,(R Z7320 u88 88),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4128 u84 84),Z7381,(R u65 Z24 65)⟩,⟨Z997,(R (R (R Z5192 u63 63) u126 126) u127 127),Z997,Z997⟩,⟨(R u100 Z1847 100),Z5843,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6576,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4481 u103 103),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z226 65)⟩,⟨Z1212,(R Z5329 u84 84),Z1212,Z1212⟩,⟨Z2150,(R Z6070 u104 104),Z2150,Z2150⟩,⟨Z3045,(R (R Z6782 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R u65 Z446 65),(R Z4770 u8 8),Z7582,(R u65 Z446 65)⟩,⟨Z1410,(R Z5481 u103 103),Z1410,Z1410⟩,⟨(R u45 Z2302 45),Z6270,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3458,(R (R Z6944 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5057 u84 84),Z7712,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1529 93),(R Z5645 u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6420 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3707,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4224 u103 103),(R (R Z7405 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),Z5218,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1880 45),(R Z5923 u104 104),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R u118 Z2786 118) u126 126),(R Z6620 u104 104),(R (R u118 Z2786 118) u126 126),(R (R u118 Z2786 118) u126 126)⟩⟩,⟨⟨Z283,Z4595,(R (R Z7484 u16 16) u80 80),Z283⟩,⟨Z1307,(R Z5352 u84 84),Z1307,Z1307⟩,⟨Z2183,Z6114,Z2183,Z2183⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6805 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z504,(R (R Z4795 u8 8) u84 84),(R Z7622 u64 64),Z504⟩,⟨(R u60 Z1428 60),Z5526,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2323 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3527,(R (R Z7068 u16 16) u80 80),Z3527,Z3527⟩⟩,⟨⟨(R Z748 u16 16),(R Z5083 u84 84),(R Z7758 u64 64),(R Z748 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5701 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),(R Z6456 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3761,Z7245,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z88,(R Z4292 u84 84),(R (R (R Z7424 u16 16) u80 80) u88 88),Z88⟩,⟨(R u118 Z1140 118),Z5254,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1969 118),Z5988,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2850,(R Z6670 u64 64),Z2850,Z2850⟩⟩,⟨⟨Z299,Z4651,(R Z7505 u88 88),Z299⟩,⟨Z1347,(R (R Z5393 u84 84) u103 103),Z1347,Z1347⟩,⟨Z2219,Z6170,Z2219,Z2219⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z6823 u88 88),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z551,(R Z4820 u8 8),(R Z7658 u88 88),Z551⟩,⟨(R u29 Z1474 29),(R Z5559 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2356 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3574,(R Z7099 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z904,(R (R Z5126 u63 63) u127 127),(R (R Z7814 u64 64) u104 104),Z904⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5737 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z6492 u64 64) u88 88),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3859,(R (R Z7298 u16 16) u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4366 u63 63) u127 127),(R (R Z7442 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1191,(R (R Z5297 u63 63) u127 127),Z1191,Z1191⟩,⟨(R Z2051 u36 36),(R Z6026 u64 64),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2946,Z6742,Z2946,Z2946⟩⟩,⟨⟨(R Z349 u103 103),(R (R (R Z4730 u63 63) u126 126) u127 127),Z7553,(R Z349 u103 103)⟩,⟨Z1385,(R Z5423 u103 103),Z1385,Z1385⟩,⟨(R u12 Z2246 12),Z6212,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3353,(R Z6857 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4874 u8 8) u126 126),(R (R Z7684 u64 64) u88 88),(R u12 Z575 12)⟩,⟨(R u93 Z1497 93),(R (R (R Z5586 u63 63) u126 126) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),Z6380,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3641,(R Z7127 u64 64),Z3641,Z3641⟩⟩,⟨⟨Z962,(R Z5168 u103 103),Z962,Z962⟩,⟨(R u100 Z1752 100),(R Z5812 u126 126),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2602 113),(R Z6530 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R (R Z3988 u8 8) u84 84),(R (R Z7335 u88 88) u104 104),(R (R Z3988 u8 8) u84 84),(R (R Z3988 u8 8) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4156,(R Z7387 u64 64),(R u65 Z28 65)⟩,⟨Z1001,(R Z5196 u84 84),Z1001,Z1001⟩,⟨(R u100 Z1854 100),(R (R Z5849 u63 63) u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u118 Z2763 118),Z6588,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z244,Z4519,(R (R (R Z7465 u16 16) u80 80) u104 104),Z244⟩,⟨(R Z1224 u8 8),(R Z5334 u84 84),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2157,Z6086,Z2157,Z2157⟩,⟨(R Z3049 u124 124),(R (R Z6786 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z459,(R Z4777 u8 8),Z7591,Z459⟩,⟨(R u12 Z1416 12),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2306 45),Z6284,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3464,(R Z6991 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R Z694 u16 16),Z5062,Z7719,(R Z694 u16 16)⟩,⟨Z1553,Z5656,Z1553,Z1553⟩,⟨(R u49 Z2497 49),Z6428,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3718,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4252 u63 63) u127 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),Z5226,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z5958,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2810,Z6630,Z2810,Z2810⟩⟩,⟨⟨Z287,Z4605,(R (R (R Z7488 u16 16) u64 64) u80 80),Z287⟩,⟨Z1329,(R (R Z5365 u84 84) u103 103),Z1329,Z1329⟩,⟨Z2187,Z6130,Z2187,Z2187⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6810 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4802 u8 8),(R (R Z7635 u88 88) u104 104),(R Z508 u76 76)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5533,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2328 109),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3538,(R (R Z7073 u16 16) u80 80),Z3538,Z3538⟩⟩,⟨⟨(R Z772 u80 80),Z5088,(R Z7781 u64 64),(R Z772 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5721,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3765,(R Z7269 u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4306 u84 84) u126 126),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u1 Z92 1)⟩,⟨Z1154,Z5264,Z1154,Z1154⟩,⟨Z1984,Z5996,Z1984,Z1984⟩,⟨(R u118 Z2867 118),Z6694,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4671 u63 63) u127 127),(R Z7510 u88 88),(R Z321 u8 8)⟩,⟨Z1354,(R Z5398 u84 84),Z1354,Z1354⟩,⟨Z2225,Z6182,Z2225,Z2225⟩,⟨Z3317,(R (R Z6828 u64 64) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z557,(R Z4827 u8 8),(R (R Z7664 u88 88) u104 104),Z557⟩,⟨(R u93 Z1485 93),(R (R Z5564 u103 103) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2362 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3594,(R Z7108 u88 88),Z3594,Z3594⟩⟩,⟨⟨Z926,Z5139,Z7820,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5746 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),Z6500,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3864,(R (R Z7303 u16 16) u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4386,(R (R Z7446 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z1195 u88 88),Z5303,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2056 u8 8) u36 36),Z6038,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R u60 Z2962 60),(R Z6756 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z380,(R (R Z4752 u8 8) u84 84),(R Z7565 u64 64),Z380⟩,⟨Z1391,(R Z5441 u126 126),Z1391,Z1391⟩,⟨(R u60 Z2254 60),Z6228,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3372,Z6871,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4879 u8 8) u103 103),(R Z7696 u64 64),(R u12 Z585 12)⟩,⟨(R u29 Z1501 29),Z5601,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2457 u16 16),Z6392,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3649,(R Z7145 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R Z983 u84 84),Z5173,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1763,(R (R Z5821 u103 103) u126 126),Z1763,Z1763⟩,⟨(R u113 Z2612 113),Z6542,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R Z4016 u8 8),(R Z7341 u88 88),(R Z4016 u8 8),(R Z4016 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4034 u8 8),(R Z7352 u64 64),(R u1 Z8 1)⟩,⟨Z990,(R Z5181 u126 126),Z990,Z990⟩,⟨(R Z1788 u36 36),(R (R (R Z5831 u63 63) u103 103) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2617 113),Z6560,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z4418 u63 63) u127 127),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u100 Z174 100)⟩,⟨Z1200,(R (R (R Z5312 u63 63) u126 126) u127 127),Z1200,Z1200⟩,⟨(R u109 Z2116 109),(R Z6054 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2995 u124 124) u126 126),Z6768,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4760 u8 8) u103 103),(R Z7571 u88 88),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1396,Z5459,Z1396,Z1396⟩,⟨(R u100 Z2270 100),Z6244,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3433,(R (R Z6933 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R (R Z4888 u8 8) u63 63) u127 127),Z7703,(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1506 29),(R Z5623 u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2467,Z6406,Z2467,Z2467⟩,⟨Z3680,(R Z7169 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4172,(R (R Z7398 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z1006,(R Z5204 u84 84),Z1006,Z1006⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R (R Z5862 u63 63) u126 126) u127 127),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u118 Z2776 118),(R Z6602 u104 104),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z270 u8 8),Z4531,(R (R Z7471 u16 16) u80 80),(R Z270 u8 8)⟩,⟨(R u29 Z1255 29),(R Z5340 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2166,Z6096,Z2166,Z2166⟩,⟨(R u60 Z3060 60),(R Z6794 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4786 u8 8) u84 84),(R Z7606 u104 104),(R u12 Z475 12)⟩,⟨(R u12 Z1421 12),(R Z5501 u126 126),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2316 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3495,Z7050,Z3495,Z3495⟩⟩,⟨⟨(R Z719 u80 80),(R Z5071 u126 126),Z7730,(R Z719 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5679 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),Z6442,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3737,(R (R Z7200 u16 16) u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4262 u84 84),(R (R Z7416 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z1118 u54 54),(R (R Z5234 u63 63) u127 127),(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨Z1937,Z5974,Z1937,Z1937⟩,⟨(R Z2836 u103 103),Z6648,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z292,(R Z4624 u103 103),Z7495,Z292⟩,⟨Z1336,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1336,Z1336⟩,⟨Z2199,Z6146,Z2199,Z2199⟩,⟨(R (R Z3179 u54 54) u64 64),Z6816,(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4811 u8 8) u126 126),(R (R Z7644 u88 88) u104 104),(R u12 Z518 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5540 u126 126),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2333 45),(R (R Z6322 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3546,(R (R Z7080 u16 16) u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5104,(R Z7797 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1645,(R Z5727 u103 103),Z1645,Z1645⟩,⟨(R u49 Z2530 49),(R Z6478 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3800,Z7287,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4327,(R (R Z7434 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1167,(R (R Z5284 u63 63) u127 127),Z1167,Z1167⟩,⟨Z1999,Z6006,Z1999,Z1999⟩,⟨(R u49 Z2901 49),(R Z6708 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z331,(R Z4702 u126 126),Z7519,Z331⟩,⟨Z1359,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1359,Z1359⟩,⟨Z2238,Z6194,Z2238,Z2238⟩,⟨Z3331,Z6835,Z3331,Z3331⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4841 u8 8) u103 103),(R Z7671 u88 88),(R Z562 u76 76)⟩,⟨(R u93 Z1490 93),(R Z5570 u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2384 45),(R Z6356 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3618,(R Z7115 u88 88),Z3618,Z3618⟩⟩,⟨⟨Z934,(R Z5146 u126 126),Z7838,Z934⟩,⟨(R Z1734 u36 36),(R (R Z5794 u103 103) u126 126),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2578 49),Z6510,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3875,Z7310,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4047 u8 8) u63 63) u127 127),(R Z7375 u104 104),(R u65 Z21 65)⟩,⟨Z994,(R (R Z5186 u63 63) u127 127),Z994,Z994⟩,⟨(R u100 Z1801 100),Z5839,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R Z2651 u36 36),(R Z6568 u64 64),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4466 u63 63) u127 127),(R (R Z7457 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1206,(R Z5322 u84 84),Z1206,Z1206⟩,⟨Z2133,Z6062,Z2133,Z2133⟩,⟨(R u60 Z3009 60),(R (R Z6779 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4767 u8 8) u63 63) u127 127),(R Z7576 u88 88),(R u65 Z434 65)⟩,⟨Z1407,Z5475,Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z6258,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3454,(R (R Z6939 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4899 u8 8) u126 126),(R Z7708 u104 104),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1510 29),(R Z5636 u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2484 u80 80),Z6414,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3690,(R Z7180 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4187 u63 63) u127 127),(R (R Z7402 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z1042,Z5209,Z1042,Z1042⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R (R Z5871 u63 63) u126 126) u127 127),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u118 Z2783 118),(R Z6614 u104 104),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z277,(R Z4590 u103 103),(R (R Z7476 u16 16) u80 80),Z277⟩,⟨(R u93 Z1292 93),(R Z5347 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2177,Z6106,Z2177,Z2177⟩,⟨(R u60 Z3067 60),Z6802,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z495,(R (R (R Z4791 u8 8) u84 84) u103 103),Z7612,Z495⟩,⟨(R u12 Z1425 12),(R (R (R Z5508 u63 63) u126 126) u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2320 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3501,Z7059,Z3501,Z3501⟩⟩,⟨⟨Z724,(R Z5077 u84 84),(R Z7745 u104 104),Z724⟩,⟨(R u93 Z1582 93),Z5688,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2513 113),(R Z6450 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3758,(R Z7235 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4282 u84 84) u103 103),(R (R Z7421 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u118 Z1128 118),(R (R Z5246 u63 63) u127 127),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1960 118),(R Z5982 u88 88),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2840,Z6664,Z2840,Z2840⟩⟩,⟨⟨Z296,(R (R Z4644 u103 103) u126 126),(R Z7500 u64 64),Z296⟩,⟨Z1344,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1344,Z1344⟩,⟨Z2209,Z6162,Z2209,Z2209⟩,⟨Z3310,(R Z6820 u88 88),Z3310,Z3310⟩⟩,⟨⟨Z525,(R Z4817 u8 8),(R (R Z7651 u64 64) u88 88),Z525⟩,⟨(R u29 Z1469 29),Z5553,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2337 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3566,Z7091,Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5116,(R Z7805 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5733,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),(R Z6486 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3829,(R (R Z7293 u16 16) u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4348,(R (R Z7438 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1186,(R (R Z5290 u103 103) u126 126),Z1186,Z1186⟩,⟨Z2033,Z6020,Z2033,Z2033⟩,⟨(R u113 Z2933 113),Z6735,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z343,(R Z4716 u126 126),Z7529,Z343⟩,⟨Z1381,(R (R (R Z5414 u63 63) u84 84) u127 127),Z1381,Z1381⟩,⟨Z2242,(R Z6204 u104 104),Z2242,Z2242⟩,⟨Z3339,(R Z6840 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z569 12),(R (R (R Z4858 u8 8) u63 63) u127 127),(R Z7676 u88 88),(R u12 Z569 12)⟩,⟨(R u93 Z1494 93),(R Z5579 u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2397 45),Z6368,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3633,(R Z7120 u104 104),Z3633,Z3633⟩⟩,⟨⟨Z958,(R (R Z5164 u63 63) u127 127),Z958,Z958⟩,⟨(R u100 Z1749 100),(R (R Z5801 u63 63) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2589 49),Z6522,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3879,Z7323,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4132,(R Z7382 u64 64),(R u65 Z25 65)⟩,⟨Z998,(R Z5193 u84 84),Z998,Z998⟩,⟨(R u100 Z1848 100),(R Z5845 u126 126),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6578,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4510 u63 63) u127 127),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u65 Z227 65)⟩,⟨Z1214,(R Z5331 u84 84),Z1214,Z1214⟩,⟨Z2151,Z6074,Z2151,Z2151⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6783 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4772 u8 8),Z7584,(R u65 Z447 65)⟩,⟨Z1411,(R Z5482 u103 103),Z1411,Z1411⟩,⟨(R u45 Z2303 45),Z6278,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3460,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5058,Z7715,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z5646 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),Z6422,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3708,(R (R Z7191 u16 16) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4246 u126 126),(R (R Z7407 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),(R Z5220 u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1886 45),Z5939,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2787,(R Z6622 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z284,Z4596,(R (R (R Z7485 u16 16) u64 64) u80 80),Z284⟩,⟨Z1321,(R Z5357 u84 84),Z1321,Z1321⟩,⟨Z2184,Z6118,Z2184,Z2184⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6806 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z505,(R (R (R Z4797 u8 8) u84 84) u126 126),(R Z7629 u64 64),Z505⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5527,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2324 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3528,(R (R Z7069 u16 16) u80 80),Z3528,Z3528⟩⟩,⟨⟨Z750,(R Z5084 u84 84),Z7776,Z750⟩,⟨Z1606,(R (R Z5704 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2517 113),(R Z6458 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3762,(R Z7247 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4296 u84 84),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u1 Z89 1)⟩,⟨(R u118 Z1141 118),(R (R Z5257 u63 63) u127 127),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1970 118),Z5990,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2859,(R Z6672 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z300,Z4652,(R Z7506 u88 88),Z300⟩,⟨Z1348,(R (R (R Z5395 u84 84) u103 103) u126 126),Z1348,Z1348⟩,⟨Z2222,(R (R Z6174 u16 16) u80 80),Z2222,Z2222⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z6825 u88 88),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z554,(R Z4822 u8 8),(R (R Z7659 u64 64) u88 88),Z554⟩,⟨(R u29 Z1477 29),(R Z5560 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3578,Z7101,Z3578,Z3578⟩⟩,⟨⟨Z906,Z5127,(R Z7815 u104 104),Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5739,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6494,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3860,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4367 u63 63) u127 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨Z1192,Z5299,Z1192,Z1192⟩,⟨(R (R Z2052 u8 8) u36 36),Z6030,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u60 Z2947 60),Z6748,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z350 u103 103),(R (R (R Z4731 u63 63) u126 126) u127 127),Z7554,(R Z350 u103 103)⟩,⟨Z1388,Z5426,Z1388,Z1388⟩,⟨(R u60 Z2248 60),Z6218,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3357,(R Z6859 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u12 Z579 12),(R (R (R Z4875 u8 8) u63 63) u127 127),(R (R Z7686 u64 64) u88 88),(R u12 Z579 12)⟩,⟨(R u93 Z1498 93),Z5587,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6386,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3642,(R Z7136 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z979,(R (R Z5170 u103 103) u126 126),Z979,Z979⟩,⟨(R u100 Z1753 100),(R (R Z5813 u63 63) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2603 113),Z6534,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R Z3992 u8 8),(R Z7336 u88 88),(R Z3992 u8 8),(R Z3992 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4160 u103 103),Z7392,(R u65 Z29 65)⟩,⟨Z1002,(R Z5197 u84 84),Z1002,Z1002⟩,⟨(R u100 Z1858 100),(R (R (R Z5852 u63 63) u126 126) u127 127),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u118 Z2764 118),Z6590,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z247,Z4520,(R (R (R Z7466 u16 16) u80 80) u104 104),Z247⟩,⟨(R Z1225 u8 8),(R Z5335 u84 84),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2158,Z6088,Z2158,Z2158⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6787 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4782 u8 8) u126 126),Z7599,(R u12 Z460 12)⟩,⟨(R u60 Z1417 60),Z5489,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2312 45),Z6287,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3465,(R Z7009 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R Z695 u16 16),(R Z5065 u103 103),Z7720,(R Z695 u16 16)⟩,⟨(R u29 Z1554 29),Z5657,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z6434,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3719,(R (R Z7195 u16 16) u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4254 u84 84),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z62 65)⟩,⟨Z1091,(R Z5227 u103 103),Z1091,Z1091⟩,⟨(R Z1920 u103 103),Z5962,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2817,Z6632,Z2817,Z2817⟩⟩,⟨⟨Z288,Z4608,(R Z7489 u88 88),Z288⟩,⟨Z1330,(R Z5366 u84 84),Z1330,Z1330⟩,⟨Z2188,Z6134,Z2188,Z2188⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6811,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4804 u8 8),(R Z7637 u88 88),(R Z509 u76 76)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5535,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨Z2329,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2329,Z2329⟩,⟨Z3540,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R Z773 u80 80),Z5093,Z7785,(R Z773 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5723 u126 126),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2522,(R Z6466 u88 88),Z2522,Z2522⟩,⟨Z3793,Z7275,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4310 u63 63) u84 84) u127 127),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u1 Z99 1)⟩,⟨Z1155,(R Z5266 u126 126),Z1155,Z1155⟩,⟨Z1987,(R Z5998 u104 104),Z1987,Z1987⟩,⟨(R u118 Z2868 118),Z6696,(R u118 Z2868 118),(R u118 Z2868 118)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4672 u63 63) u127 127),(R (R Z7511 u64 64) u88 88),(R Z323 u8 8)⟩,⟨Z1355,(R Z5399 u84 84),Z1355,Z1355⟩,⟨Z2233,Z6184,Z2233,Z2233⟩,⟨Z3318,Z6830,Z3318,Z3318⟩⟩,⟨⟨Z558,(R Z4831 u8 8),(R (R Z7665 u88 88) u104 104),Z558⟩,⟨(R u93 Z1486 93),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3613,(R Z7109 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R Z930 u84 84),(R Z5140 u103 103),Z7821,(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5748 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6502 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3866,(R (R Z7305 u16 16) u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z139,Z4388,(R (R Z7447 u16 16) u80 80),Z139⟩,⟨(R Z1196 u88 88),(R Z5305 u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2084 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2965,Z6757,Z2965,Z2965⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4753 u8 8),(R Z7567 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1392,(R (R Z5442 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u12 Z2255 12),(R (R Z6234 u16 16) u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3373,(R Z6873 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R (R Z4881 u8 8) u103 103) u126 126),(R Z7697 u104 104),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1502 29),Z5602,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6394,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3651,Z7154,Z3651,Z3651⟩⟩,⟨⟨(R Z984 u84 84),Z5174,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1765,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2613 113),Z6546,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R (R Z4018 u8 8) u103 103),(R (R Z7342 u64 64) u88 88),(R (R Z4018 u8 8) u103 103),(R (R Z4018 u8 8) u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4036 u8 8),(R Z7354 u104 104),(R u1 Z18 1)⟩,⟨Z991,(R (R Z5182 u63 63) u127 127),Z991,Z991⟩,⟨(R Z1789 u36 36),(R (R Z5833 u103 103) u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2626,Z6562,Z2626,Z2626⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4419 u63 63) u127 127),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u100 Z180 100)⟩,⟨Z1202,(R Z5316 u84 84),Z1202,Z1202⟩,⟨(R u109 Z2121 109),(R Z6056 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2996 u124 124),(R Z6771 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4761 u8 8),(R Z7572 u88 88),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1400,(R Z5462 u126 126),Z1400,Z1400⟩,⟨(R u100 Z2273 100),(R Z6246 u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3434,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z618,(R (R (R Z4893 u8 8) u63 63) u127 127),(R Z7704 u64 64),Z618⟩,⟨(R u29 Z1507 29),(R (R Z5624 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2473,Z6408,Z2473,Z2473⟩,⟨Z3682,(R Z7172 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z35,Z4176,(R (R (R Z7399 u16 16) u80 80) u88 88),Z35⟩,⟨Z1007,(R (R Z5206 u84 84) u126 126),Z1007,Z1007⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5864 u126 126),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u118 Z2779 118),(R Z6604 u104 104),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R Z273 u8 8),Z4536,(R (R Z7472 u16 16) u80 80),(R Z273 u8 8)⟩,⟨(R u93 Z1281 93),(R Z5341 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,(R Z6098 u64 64),Z2171,Z2171⟩,⟨(R u60 Z3061 60),Z6797,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z478,(R (R Z4787 u8 8) u84 84),(R Z7608 u104 104),Z478⟩,⟨(R u60 Z1422 60),(R (R Z5502 u63 63) u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2317 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3496,(R Z7052 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5072 u63 63) u127 127),(R Z7731 u64 64),(R Z720 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5681 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),Z6444,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3738,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4265 u84 84),(R (R Z7417 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z1119 u54 54),Z5240,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R Z1948 u54 54),Z5976,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6658,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z293,(R Z4627 u103 103),Z7497,Z293⟩,⟨Z1337,(R (R Z5382 u84 84) u103 103),Z1337,Z1337⟩,⟨Z2204,Z6154,Z2204,Z2204⟩,⟨(R (R Z3180 u54 54) u64 64),(R Z6817 u64 64),(R (R Z3180 u54 54) u64 64),(R (R Z3180 u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z519 12),(R (R (R Z4812 u8 8) u63 63) u127 127),(R Z7646 u88 88),(R u12 Z519 12)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5541 u63 63) u127 127),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2334 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3547,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5106,(R Z7799 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5728 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),(R Z6480 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3818,Z7290,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4334,(R (R Z7435 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1169,(R Z5285 u103 103),Z1169,Z1169⟩,⟨Z2001,Z6008,Z2001,Z2001⟩,⟨(R u113 Z2921 113),Z6720,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z332,(R (R Z4707 u63 63) u127 127),(R Z7521 u64 64),Z332⟩,⟨Z1360,(R (R Z5410 u84 84) u126 126),Z1360,Z1360⟩,⟨Z2239,Z6198,Z2239,Z2239⟩,⟨Z3333,Z6836,Z3333,Z3333⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R Z4848 u8 8) u63 63) u127 127),(R (R Z7672 u64 64) u88 88),(R Z563 u76 76)⟩,⟨(R u93 Z1491 93),(R (R Z5571 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),Z6358,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3619,(R Z7116 u88 88),Z3619,Z3619⟩⟩,⟨⟨Z936,(R (R Z5147 u63 63) u127 127),Z7840,Z936⟩,⟨(R Z1735 u36 36),(R (R (R Z5795 u63 63) u103 103) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2579 49),Z6512,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3876,Z7314,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4048 u8 8) u63 63) u127 127),Z7377,(R u65 Z22 65)⟩,⟨Z995,(R Z5188 u126 126),Z995,Z995⟩,⟨(R Z1817 u103 103),(R Z5841 u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u100 Z2660 100),(R Z6570 u104 104),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z218,(R (R Z4467 u63 63) u127 127),(R (R Z7458 u16 16) u80 80),Z218⟩,⟨Z1208,(R (R (R Z5326 u63 63) u84 84) u127 127),Z1208,Z1208⟩,⟨Z2136,Z6066,Z2136,Z2136⟩,⟨Z3019,(R (R Z6780 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4768 u8 8) u84 84),(R (R Z7577 u64 64) u88 88),(R u65 Z440 65)⟩,⟨Z1408,(R Z5479 u126 126),Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z6260,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3455,(R (R Z6940 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4900 u8 8) u63 63) u127 127),(R Z7710 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6416,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3691,Z7181,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4188 u63 63) u127 127),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),Z5211,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5899,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R (R u118 Z2784 118) u126 126),(R Z6616 u104 104),(R (R u118 Z2784 118) u126 126),(R (R u118 Z2784 118) u126 126)⟩⟩,⟨⟨Z281,(R Z4592 u103 103),(R (R Z7477 u16 16) u80 80),Z281⟩,⟨(R u93 Z1293 93),(R (R Z5350 u84 84) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2178,(R (R Z6110 u16 16) u80 80),Z2178,Z2178⟩,⟨(R u60 Z3068 60),Z6803,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z502,(R (R Z4792 u8 8) u84 84),Z7616,Z502⟩,⟨(R u60 Z1426 60),Z5516,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2321 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3505,Z7061,Z3505,Z3505⟩⟩,⟨⟨(R Z746 u16 16),(R Z5079 u84 84),(R Z7746 u104 104),(R Z746 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5692 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),(R Z6452 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3759,(R (R Z7237 u64 64) u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4284 u84 84) u103 103),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨(R u118 Z1131 118),Z5247,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1967 118),(R Z5984 u88 88),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2846,Z6666,Z2846,Z2846⟩⟩,⟨⟨Z297,(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z7501 u88 88),Z297⟩,⟨Z1345,(R (R Z5391 u84 84) u103 103),Z1345,Z1345⟩,⟨Z2211,(R Z6165 u64 64),Z2211,Z2211⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z6821 u88 88) u104 104),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z531,(R (R Z4818 u8 8) u103 103),(R Z7653 u88 88),Z531⟩,⟨(R u29 Z1470 29),(R Z5557 u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2338 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3570,(R Z7095 u88 88),Z3570,Z3570⟩⟩,⟨⟨Z883,Z5122,(R (R Z7807 u64 64) u104 104),Z883⟩,⟨(R (R Z1657 u80 80) u88 88),Z5734,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),(R Z6488 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3830,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4362 u126 126),(R (R Z7440 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1187,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1187,Z1187⟩,⟨Z2038,Z6022,Z2038,Z2038⟩,⟨(R u113 Z2934 113),(R Z6736 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z347,(R (R Z4719 u63 63) u127 127),Z7535,Z347⟩,⟨Z1383,(R (R (R (R Z5417 u63 63) u84 84) u126 126) u127 127),Z1383,Z1383⟩,⟨Z2243,Z6206,Z2243,Z2243⟩,⟨Z3351,(R Z6855 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4868 u8 8) u103 103),(R (R Z7677 u64 64) u88 88),(R u12 Z573 12)⟩,⟨(R u93 Z1495 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z6374,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3635,Z7121,Z3635,Z3635⟩⟩,⟨⟨Z959,(R Z5166 u103 103),Z959,Z959⟩,⟨(R u100 Z1750 100),(R (R Z5806 u63 63) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2590 49),Z6524,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3881,(R Z7324 u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4134,Z7385,(R u65 Z26 65)⟩,⟨Z999,(R Z5194 u84 84),Z999,Z999⟩,⟨(R u100 Z1852 100),(R (R Z5846 u63 63) u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6580,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4511 u63 63) u127 127),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u65 Z232 65)⟩,⟨Z1216,(R (R Z5332 u84 84) u103 103),Z1216,Z1216⟩,⟨Z2152,Z6078,Z2152,Z2152⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6784 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4773 u8 8),Z7586,(R u65 Z452 65)⟩,⟨Z1412,(R Z5483 u103 103),Z1412,Z1412⟩,⟨(R u45 Z2304 45),Z6280,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3462,(R Z6976 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z671,Z5059,Z7716,Z671⟩,⟨(R u93 Z1532 93),(R (R Z5649 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2491 49),Z6424,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3710,(R (R Z7192 u16 16) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4250 u63 63) u127 127),(R (R Z7408 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),(R (R Z5221 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),Z5954,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2797,(R Z6624 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z285,Z4599,(R (R Z7486 u16 16) u80 80),Z285⟩,⟨Z1327,(R Z5358 u84 84),Z1327,Z1327⟩,⟨Z2185,(R Z6122 u88 88),Z2185,Z2185⟩,⟨(R (R u60 Z3077 60) u64 64),Z6807,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R (R Z4798 u8 8) u63 63) u84 84) u127 127),(R Z7631 u64 64),(R Z506 u76 76)⟩,⟨(R u12 Z1430 12),Z5528,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2325 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3531,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3531,Z3531⟩⟩,⟨⟨Z767,(R (R Z5086 u84 84) u126 126),Z7778,Z767⟩,⟨(R Z1627 u16 16),(R (R (R Z5707 u63 63) u126 126) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2518 113),(R Z6460 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3763,Z7262,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4298 u84 84),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u1 Z90 1)⟩,⟨(R Z1142 u88 88),Z5261,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1972 u104 104),Z5992,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2864 u54 54) u64 64),Z6690,(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩⟩,⟨⟨Z314,Z4656,(R Z7508 u88 88),Z314⟩,⟨Z1349,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z1349,Z1349⟩,⟨Z2223,(R (R Z6175 u16 16) u80 80),Z2223,Z2223⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z6826 u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z555,(R (R Z4824 u8 8) u126 126),(R (R Z7660 u88 88) u104 104),Z555⟩,⟨(R u29 Z1483 29),(R Z5561 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),(R (R Z6343 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3579,Z7103,Z3579,Z3579⟩⟩,⟨⟨Z907,(R Z5130 u103 103),(R (R Z7816 u64 64) u104 104),Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5742 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6496,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3861,(R (R Z7300 u16 16) u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4368 u63 63) u127 127),(R (R Z7444 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1193,(R Z5301 u126 126),Z1193,Z1193⟩,⟨(R (R Z2053 u8 8) u36 36),Z6034,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u60 Z2958 60),(R (R Z6749 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z351 u103 103),(R (R (R Z4732 u63 63) u126 126) u127 127),(R Z7556 u64 64),(R Z351 u103 103)⟩,⟨Z1389,(R (R Z5430 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u12 Z2249 12),Z6220,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3359,(R (R Z6862 u64 64) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4876 u8 8) u103 103),(R (R Z7687 u64 64) u88 88),(R u12 Z580 12)⟩,⟨(R u93 Z1499 93),Z5593,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,Z6388,Z2435,Z2435⟩,⟨Z3644,Z7138,Z3644,Z3644⟩⟩,⟨⟨Z980,(R (R (R Z5171 u63 63) u103 103) u127 127),Z980,Z980⟩,⟨(R u100 Z1754 100),(R (R (R Z5816 u63 63) u126 126) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2604 113),Z6536,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R Z3994 u8 8),(R Z7337 u88 88),(R Z3994 u8 8),(R Z3994 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4163,Z7393,(R u65 Z30 65)⟩,⟨Z1003,(R (R Z5200 u84 84) u103 103),Z1003,Z1003⟩,⟨(R u100 Z1859 100),(R (R Z5856 u63 63) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u118 Z2770 118),Z6592,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z255,(R Z4521 u103 103),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z255⟩,⟨(R Z1226 u8 8),(R Z5336 u84 84),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2159,Z6090,Z2159,Z2159⟩,⟨(R u60 Z3054 60),(R (R Z6789 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z466,(R (R (R Z4783 u8 8) u63 63) u127 127),Z7601,Z466⟩,⟨Z1418,(R Z5492 u126 126),Z1418,Z1418⟩,⟨(R u109 Z2313 109),(R Z6292 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3488,(R (R Z7015 u64 64) u104 104),Z3488,Z3488⟩⟩,⟨⟨Z696,Z5066,Z7721,Z696⟩,⟨(R u29 Z1555 29),Z5658,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z6436,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3722,(R (R Z7196 u16 16) u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4256 u84 84),(R (R Z7412 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1095,Z5228,Z1095,Z1095⟩,⟨Z1924,Z5966,Z1924,Z1924⟩,⟨Z2820,Z6638,Z2820,Z2820⟩⟩,⟨⟨Z289,(R Z4616 u126 126),Z7490,Z289⟩,⟨Z1331,(R Z5367 u84 84),Z1331,Z1331⟩,⟨Z2189,Z6136,Z2189,Z2189⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6812,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z510,(R (R Z4805 u8 8) u103 103),(R Z7639 u88 88),Z510⟩,⟨Z1440,Z5536,Z1440,Z1440⟩,⟨(R u45 Z2330 45),(R (R (R Z6319 u16 16) u80 80) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3542,(R (R Z7075 u16 16) u80 80),Z3542,Z3542⟩⟩,⟨⟨(R Z774 u80 80),(R Z5100 u126 126),(R Z7786 u64 64),(R Z774 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5724 u63 63) u127 127),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R Z6468 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3794,(R Z7277 u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4312 u63 63) u84 84) u127 127),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u1 Z100 1)⟩,⟨Z1158,(R (R Z5267 u63 63) u127 127),Z1158,Z1158⟩,⟨Z1993,(R Z6000 u104 104),Z1993,Z1993⟩,⟨Z2871,(R Z6698 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R Z325 u8 8),Z4676,Z7513,(R Z325 u8 8)⟩,⟨Z1356,(R (R Z5401 u84 84) u126 126),Z1356,Z1356⟩,⟨Z2235,(R Z6186 u88 88),Z2235,Z2235⟩,⟨Z3319,(R Z6831 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4836 u8 8) u126 126),(R (R (R Z7666 u64 64) u88 88) u104 104),(R Z559 u76 76)⟩,⟨(R u93 Z1487 93),Z5566,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2381 u126 126),Z6350,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3614,(R (R Z7110 u88 88) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R Z931 u84 84),Z5141,(R Z7829 u64 64),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5749 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,(R Z6504 u104 104),Z2575,Z2575⟩,⟨Z3868,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z141,(R Z4392 u103 103),(R (R Z7449 u16 16) u80 80),Z141⟩,⟨(R Z1197 u88 88),(R (R Z5306 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2107,Z6046,Z2107,Z2107⟩,⟨Z2982,Z6761,Z2982,Z2982⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4754 u8 8),(R Z7568 u88 88),(R (R Z401 u80 80) u104 104)⟩,⟨Z1393,(R Z5446 u103 103),Z1393,Z1393⟩,⟨(R u60 (R u12 Z2258 12) 60),(R (R Z6236 u16 16) u80 80),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3375,(R Z6880 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),Z7698,(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1503 29),Z5603,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6398 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3672,Z7156,Z3672,Z3672⟩⟩,⟨⟨(R Z985 u84 84),(R Z5176 u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1782,(R Z5824 u103 103),Z1782,Z1782⟩,⟨(R u113 Z2614 113),Z6548,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R (R Z4020 u8 8) u103 103),Z7344,(R (R Z4020 u8 8) u103 103),(R (R Z4020 u8 8) u103 103)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38217 ok38217)
