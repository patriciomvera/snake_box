import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s32483 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506491) (lf 9002839848374808018958) (lf 155653)) (node (lf 1400995) (lf 900803493189894168) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 123152819290152) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 747682760361295894) (lf 7315726437) (lf 7315726437))) (node (node (lf 2751668233) (lf 3416479) (lf 9002902903167637831702) (lf 2751668233)) (node (lf 15906218125) (lf 783712100156686364) (lf 15906218125) (lf 15906218125)) (node (lf 1044949476249747652) (lf 9298167915131978907694) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68727060930667) (lf 1130512371275055172) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1543675923) (lf 109964249595934) (lf 8781695105466144456742) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 8265105201110486532124) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027423944) (lf 9298113881832055013440) (lf 14027423944) (lf 14027423944)) (node (lf 1135041812513980596) (lf 8781289765007005958152) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1677910037) (lf 1008913531800387648) (lf 9076843033735778336848) (lf 1677910037)) (node (lf 1564861) (lf 109958679560222) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 1107970729612066824) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 7231790286609372577804) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3293511) (lf 9003056021156922195982) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 7084324427007554584600) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172896167502018) (lf 8264961094718503436332) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 1130512369127571492) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 783715955561054232) (lf 8560036937906308562980) (lf 9597722763)) (node (lf 16040452263) (lf 918820090991149084) (lf 16040452263) (lf 16040452263)) (node (lf 59928820162573) (lf 8265042163909842763828) (lf 59928820162573) (lf 59928820162573)) (node (lf 1067481769849749676) (lf 1130533262130511942) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83418980840616371656237060) (lf 138546787147806) (lf 8560181064089500958776) (lf 83418980840616371656237060)) (node (lf 100617327796375) (lf 138546786926622) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 1008916275210747976) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805928259766) (lf 8560027915313891016712) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 3825410057) (lf 963882476215304259) (lf 1153052362329145452) (lf 3825410057)) (node (lf 1548349) (lf 138546787516446) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 1062934733606715404) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 7231952416195958210572) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 8560036929110215540756) (lf 13221568645)) (node (lf 57727112241161) (lf 8264952076524132401176) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 954857686519414828) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 1130504672680280102) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 89620666974236) (lf 7674737337554715590692) (lf 112711552835723)) (node (lf 12282388627) (lf 783712104586002460) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323533) (lf 1135006070466281524) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856946257) (lf 1130533264412213352) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136283269) (lf 963864884028997667) (lf 9076861034940148318264) (lf 117110136283269)) (node (lf 35737953558553) (lf 963865983540641822) (lf 35737953558553) (lf 35737953558553)) (node (lf 5839151127) (lf 1008922872280514644) (lf 5839151127) (lf 5839151127)) (node (lf 2072827) (lf 9076626821371245559816) (lf 2072827) (lf 2072827))) (node (node (lf 1269899) (lf 1008923970718318659) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 954862082686615592) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 1130511268139532302) (lf 16980353229) (lf 16980353229)) (node (lf 3522847) (lf 8707800028486463782924) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617434119) (lf 3244397) (lf 6789140491931134230550) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 900803495874592792) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 7379562416274619760686) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 1130538757541249062) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9597698182) (lf 89620667564060) (lf 1153052357497307172) (lf 9597698182)) (node (lf 134702591025331) (lf 8265006121918684200988) (lf 134702591025331) (lf 134702591025331)) (node (lf 1712209) (lf 1008906379606097974) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 1130537662861443182) (lf 2007157) (lf 2007157))) (node (node (lf 84023517546404981246148614) (lf 98966986162228) (lf 9003056050843736145988) (lf 84023517546404981246148614)) (node (lf 106115288703129) (lf 954863182198259742) (lf 106115288703129) (lf 106115288703129)) (node (lf 712789) (lf 828747552714588168) (lf 712789) (lf 712789)) (node (lf 9335178535360133824700) (lf 8707908112678497615880) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6509813789) (lf 702645106767003672) (lf 6509813789) (lf 6509813789)) (node (lf 1581121) (lf 963880277192015912) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 747682760227078164) (lf 1892581) (lf 1892581)) (node (lf 3440941) (lf 6125057700878335901710) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 8560172033800502018062) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 1008889885857398808) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115943860034904130) (lf 7822203208151649861676) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852630117) (lf 1130531059885998102) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187370119) (lf 3539325) (lf 9076734915458884042774) (lf 110511187370119)) (node (lf 1433647) (lf 900805692213149724) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747592) (lf 7896026217641687826484) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129722466349) (lf 1062957274601717828) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161191059) (lf 116559171977246) (lf 9003074048749571244070) (lf 14161191059)) (node (lf 30239992635415) (lf 9298167905236374257692) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 1008911877164236864) (lf 1728595) (lf 1728595)) (node (lf 1135041811574325428) (lf 8707529810309797806088) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 204823) (lf 1135012670153392192) (lf 1153051260938453072) (lf 204823)) (node (lf 2056381) (lf 1008918473160097822) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 698136016963354636) (lf 1810587) (lf 1810587)) (node (lf 3318163) (lf 7305586270103599759372) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 9076861011850404134926) (lf 1409359877)) (node (lf 100617059360903) (lf 8264916047727113371672) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172895966150788) (lf 8265006130714777223212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 1044925283906158628) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624270987) (lf 918823944382414872) (lf 7305739405685070168100) (lf 13624270987)) (node (lf 131403384938639) (lf 85769423487004) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 8265060178308352278580) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 1107994370387132486) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 100066497314856) (lf 9076689898154307928120) (lf 99516339626131)) (node (lf 135802505322663) (lf 900814488306286622) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319253) (lf 8265096220299510841420) (lf 134704470319253) (lf 134704470319253)) (node (lf 1112522164304265398) (lf 6789149491433807593480) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101715094446217) (lf 1008918479804039244) (lf 1153056760509939822) (lf 101715094446217)) (node (lf 8389140541) (lf 954857684640038952) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 1130537656284774412) (lf 8389369941) (lf 8389369941)) (node (lf 3195157) (lf 8707691942095406694412) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3490139) (lf 8560117993903508357140) (lf 11074183301)) (node (lf 57728185999369) (lf 7896026202248525037592) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 9298122878036193493036) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 1130512369261789222) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907278172292) (lf 878301993364799516) (lf 8707800041680603316260) (lf 774704907278172292)) (node (lf 29140480991253) (lf 8264952078723155656732) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898132676) (lf 7896107283534492270646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657386792662171728) (lf 1130537662458789992) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7822230218758660702340) (lf 107213927350316) (lf 1153052358839484472) (lf 7822230218758660702340)) (node (lf 3825655833) (lf 819754091852234782) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 9298167937122211463254) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711436585663037532) (lf 8560172030501967134728) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 6241361941) (lf 117660831318102) (lf 6241361941) (lf 6241361941)) (node (lf 16980091037) (lf 900819985864507432) (lf 16980091037) (lf 16980091037)) (node (lf 15034212566) (lf 1130517865209397262) (lf 15034212566) (lf 15034212566)) (node (lf 3309861) (lf 1153049057351761932) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3408241) (lf 6789149499130388987926) (lf 10134560903)) (node (lf 11068316684945203691532) (lf 8265060162915189489688) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7047028745) (lf 8265042160611307880494) (lf 7047028745) (lf 7047028745)) (node (lf 15638249700) (lf 1130512370469748792) (lf 15638249700) (lf 15638249700))) (node (node (lf 95667109314694) (lf 1134992876326379548) (lf 7674674288259443916838) (lf 95667109314694)) (node (lf 103916265447589) (lf 7896107269240841109532) (lf 103916265447589) (lf 103916265447589)) (node (lf 7583965257) (lf 7822320312737077985344) (lf 7583965257) (lf 7583965257)) (node (lf 8389566549) (lf 1130538762775740532) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615582834823) (lf 100066497790006) (lf 8560226107782356140102) (lf 100615582834823)) (node (lf 101717040857240) (lf 1135007169977434142) (lf 101717040857240) (lf 101717040857240)) (node (lf 712729) (lf 891797947497889800) (lf 712729) (lf 712729)) (node (lf 25636552766) (lf 1153049057083326472) (lf 25636552766) (lf 25636552766))) (node (node (lf 237593) (lf 7379400274593406222360) (lf 237593) (lf 237593)) (node (lf 17248559295) (lf 954875276826345512) (lf 17248559295) (lf 17248559295)) (node (lf 1876131) (lf 1130512368053829652) (lf 1876131) (lf 1876131)) (node (lf 3457327) (lf 7674584203072756809742) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 8781541969884674048014) (lf 1597573)) (node (lf 810742502000967812) (lf 810731499300388888) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115943859833552900) (lf 7527082324569524437036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 1107970730551590934) (lf 7852564517) (lf 7852564517))) (node (node (lf 109960357789828) (lf 3441023) (lf 9076843001849941131286) (lf 109960357789828)) (node (lf 11142328842320922066958) (lf 1008892084880654364) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 876619) (lf 7527136372163099492404) (lf 876619) (lf 876619)) (node (lf 110016824868412175078228012) (lf 1130537660042870852) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7748434236364146507923) (lf 117653516083230) (lf 1153056755678101542) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 100059182333982) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916691) (lf 8265060189303468556360) (lf 14295916691) (lf 14295916691)) (node (lf 974935) (lf 6789077433839769534472) (lf 974935) (lf 974935))) (node (node (lf 1677893641) (lf 963880282359513160) (lf 9076861061328427384936) (lf 1677893641)) (node (lf 2056383) (lf 1008922871206674462) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 1130494775330652172) (lf 1826971) (lf 1826971)) (node (lf 3482023) (lf 9076473701182937939980) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 9076897040647423164430) (lf 2483134469)) (node (lf 1035923583015338118) (lf 7895990173451506008088) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023060679) (lf 900814490990870572) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 1071946881670430756) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932939) (lf 1008913529116033048) (lf 8781478931584518651940) (lf 42333143932939)) (node (lf 12886327468) (lf 7527046286976412385308) (lf 12886327468) (lf 12886327468)) (node (lf 130306155323595) (lf 8265096207105371308084) (lf 130306155323595) (lf 130306155323595)) (node (lf 909359) (lf 1130531063778312272) (lf 909359) (lf 909359))) (node (node (lf 99516339658901) (lf 123158389325864) (lf 9002947957855609290808) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 1008900880973791262) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364932) (lf 963882477960216652) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 974953) (lf 9002758780282980319240) (lf 974953) (lf 974953))) (node (node (lf 828746454143238280) (lf 1135019269370642508) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094009373) (lf 1135001672419213352) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 698139315632504846) (lf 8389369885) (lf 8389369885)) (node (lf 3277079) (lf 1153022669072302092) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3195235) (lf 9076680871163843870740) (lf 1105927)) (node (lf 3154485291) (lf 7527136356769936703512) (lf 3154485291) (lf 3154485291)) (node (lf 7047028807) (lf 7084360467899201519662) (lf 7047028807) (lf 7047028807)) (node (lf 15503777959) (lf 1130531060959739942) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980775231620) (lf 900805692213452828) (lf 1153035864822644772) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 7822239228152575868956) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449747527) (lf 8265060179407863906358) (lf 7449747527) (lf 7449747527)) (node (lf 13651122103080490516530) (lf 1071986464089030764) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 30238650343447) (lf 107214061568046) (lf 7674737355146901635140) (lf 30238650343447)) (node (lf 3825639449) (lf 954862082686615582) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068487) (lf 698136016694919176) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224719085) (lf 7674737322161552801800) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990878240020267148) (lf 123152819290179) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309023) (lf 1008906378532012072) (lf 4228309023) (lf 4228309023)) (node (lf 141302345474257) (lf 1130533258372415502) (lf 141302345474257) (lf 141302345474257)) (node (lf 3260711) (lf 9076870017950147264524) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208351879) (lf 3391859) (lf 8781478923887937257494) (lf 11208351879)) (node (lf 11068532865973856010252) (lf 8265105198911463276568) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 110514274869385) (lf 8265060175009817395246) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638233288) (lf 1062950677531951160) (lf 15638233288) (lf 15638233288))) (node (node (lf 122889) (lf 95668450738206) (lf 9002839861568947552294) (lf 122889)) (node (lf 134702591025301) (lf 7822338307344378200092) (lf 134702591025301) (lf 134702591025301)) (node (lf 62127843418185) (lf 9298059838636526469184) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104664576213) (lf 7231754255613330292744) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782145159) (lf 918839882200670272) (lf 8781695123058330501190) (lf 118209782145159)) (node (lf 499755) (lf 963875879145439262) (lf 499755) (lf 499755)) (node (lf 696345) (lf 1044920334828765192) (lf 696345) (lf 696345)) (node (lf 17249042656) (lf 1153055654153191432) (lf 17249042656) (lf 17249042656))) (node (node (lf 794649) (lf 702645112269930520) (lf 794649) (lf 794649)) (node (lf 17248559289) (lf 1135019264605519912) (lf 17248559289) (lf 17248559289)) (node (lf 1892515) (lf 1062934734143586324) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 9076536752677232869390) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 8781587005880947834894) (lf 1597575)) (node (lf 8412526040113556504708) (lf 963853888912687128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 810742498443296812) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 828752501791981604) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 702645109250031640) (lf 1153056754604359702) (lf 1138699)) (node (lf 11745452175) (lf 810733698323644444) (lf 11745452175) (lf 11745452175)) (node (lf 1053954476615417994) (lf 864790092018352180) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590573) (lf 1130517868967493702) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801187861) (lf 10939662366) (lf 8707746009480191049784) (lf 46732801187861)) (node (lf 135802505339063) (lf 116553870016542) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 8265096218100487585864) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 6125057697579801018376) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410069) (lf 109962102440008) (lf 9076897090125446414440) (lf 3825410069)) (node (lf 1400987) (lf 117655261069342) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 1130512367516958732) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 7674584201973245181964) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 7231862348601457147924) (lf 4630814725)) (node (lf 22542605918217) (lf 7084360455804573614104) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 918828889500385324) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798663) (lf 1130538757407031332) (lf 7986798663) (lf 7986798663))) (node (node (lf 5167751181) (lf 1134990677303123992) (lf 7305793448880598712356) (lf 5167751181)) (node (lf 3691421747) (lf 9297933718055750565916) (lf 3691421747) (lf 3691421747)) (node (lf 130305886871693) (lf 963869283820683316) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040935598) (lf 1130537660848177232) (lf 16040935598) (lf 16040935598))) (node (node (lf 117110136316053) (lf 138551552344104) (lf 9003056044246666379320) (lf 117110136316053)) (node (lf 1515577) (lf 819750793317302302) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 1135019264605814860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852597305) (lf 8560117987306438590472) (lf 7852597305) (lf 7852597305))) (node (node (lf 237595) (lf 1008922877850550356) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 819754091852234792) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 1130494775464869902) (lf 15101304989) (lf 15101304989)) (node (lf 3359007) (lf 8560181039900245147660) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 9003056024455457079316) (lf 4764803079)) (node (lf 11611234443) (lf 9298023787849274884120) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 7896026214343152943150) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161893) (lf 1130534359494672422) (lf 7584161893) (lf 7584161893))) (node (node (lf 253967) (lf 963856087936163868) (lf 9076843009546522525732) (lf 253967)) (node (lf 93091568007182266614972436) (lf 7379562406379015110684) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1504262754050588742) (lf 954863184077553718) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16577880275) (lf 1108015261108060268) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447049751) (lf 954862087988478004) (lf 9076689904751377694788) (lf 47832447049751)) (node (lf 94298575369917379513745432) (lf 1135006070465789982) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1108007568553951382) (lf 698140414741495816) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445872513900345131228) (lf 1153030365385375752) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2080563215) (lf 1135030264486920288) (lf 2080563215) (lf 2080563215)) (node (lf 516127) (lf 954868679756480552) (lf 516127) (lf 516127)) (node (lf 1153045214564942032) (lf 1130537656418992142) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424553) (lf 6051207674188580175886) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 8560172038198548529174) (lf 13356032135)) (node (lf 12684992677) (lf 9298167903037351002136) (lf 12684992677) (lf 12684992677)) (node (lf 128107132035269) (lf 8265105211006091182126) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 1130537659237564472) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435924489) (lf 105557613084702) (lf 8560172046994641551398) (lf 5435924489)) (node (lf 6936804533563976614036) (lf 9298077833243826683932) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7583965261) (lf 918839884616663104) (lf 7583965261) (lf 7583965261)) (node (lf 139104664461493) (lf 6051171642093026263048) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7896026202252887867526) (lf 963875884313002048) (lf 9076861042636729712710) (lf 7896026202252887867526)) (node (lf 516123) (lf 918844280247222302) (lf 516123) (lf 516123)) (node (lf 761931) (lf 1071941932593037320) (lf 761931) (lf 761931)) (node (lf 17248813248) (lf 8781289767206029213708) (lf 17248813248) (lf 17248813248))) (node (node (lf 352291) (lf 783709901133430808) (lf 352291) (lf 352291)) (node (lf 614467) (lf 1135023662652096552) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1107970730417373204) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 7305739393590442262542) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 9076626824669780443150) (lf 155655)) (node (lf 1466531) (lf 918817891967811608) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 1135030259721961512) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 891797948437413910) (lf 7852597349) (lf 7852597349))) (node (node (lf 4899282953) (lf 3441021) (lf 1153030366324899862) (lf 4899282953)) (node (lf 103915460010125) (lf 810733698323562524) (lf 103915460010125) (lf 103915460010125)) (node (lf 936859236700815496) (lf 7084369478396991160372) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792478765) (lf 1130517868833275972) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3422740499) (lf 112161125400606) (lf 9003056034351061729318) (lf 3422740499)) (node (lf 1499191) (lf 963856089681149980) (lf 1499191) (lf 1499191)) (node (lf 15034097868) (lf 8265105220901695832128) (lf 15034097868) (lf 15034097868)) (node (lf 1135041812513849524) (lf 9076437670186895654920) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1677910037) (lf 105564055928896) (lf 8781713142954398154832) (lf 1677910037)) (node (lf 1548467) (lf 1135017065582231582) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 1130538755527983112) (lf 1810643) (lf 1810643)) (node (lf 3219847) (lf 8559955859918876213260) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 9076842997451894620174) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 7379472332187444281368) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7822338331541218279556) (lf 819749697698054188) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 936838887815544859) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 810737553325326360) (lf 8707610890496253411364) (lf 11476770955)) (node (lf 12819226767) (lf 954848888546983964) (lf 12819226767) (lf 12819226767)) (node (lf 59928551661581) (lf 900818889037381684) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930401964) (lf 1071965573368102982) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 86321931657363) (lf 138551552344094) (lf 8707755016679445807160) (lf 86321931657363)) (node (lf 135801968418983) (lf 810742494416699422) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726246480931749908) (lf 9298167929425630068808) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135805928128694) (lf 8707601867903835865096) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 84122774184073) (lf 963882483530252364) (lf 9076897092324469669996) (lf 84122774184073)) (node (lf 4362575925) (lf 810742494416699432) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 1130533258238197772) (lf 6510321741) (lf 6510321741)) (node (lf 3440913) (lf 7305739392490930634764) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 7231952420594004721684) (lf 10000375941)) (node (lf 31338833158153) (lf 810731503327019032) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 9298113870836938735660) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 882796796832153638) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 774708756574732316) (lf 8560181053094384680996) (lf 95118293049477)) (node (lf 16308953267) (lf 6715425576528734748700) (lf 16308953267) (lf 16308953267)) (node (lf 130306960629957) (lf 7379562420672666271798) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856913489) (lf 1071984265065775208) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6641530511650192507012) (lf 963864884029186092) (lf 1153051259327840312) (lf 6641530511650192507012)) (node (lf 4362543159) (lf 1008901980485435422) (lf 4362543159) (lf 4362543159)) (node (lf 7986667591) (lf 9298167936022699835476) (lf 7986667591) (lf 7986667591)) (node (lf 2056435) (lf 1153022668803866632) (lf 2056435) (lf 2056435))) (node (node (lf 1286173) (lf 117655261069347) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 963869282075574312) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 891797947900542990) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 8707908114877520871436) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 3309933) (lf 7305649325995941199894) (lf 4764917767)) (node (lf 1417261) (lf 9298059816646293913624) (lf 1417261) (lf 1417261)) (node (lf 7047094345) (lf 7822284274044454305838) (lf 7047094345) (lf 7047094345)) (node (lf 7047028777) (lf 140748629696550) (lf 7047028777) (lf 7047028777))) (node (node (lf 95667109314694) (lf 85769423708188) (lf 1153055656032239652) (lf 95667109314694)) (node (lf 99517816152213) (lf 864776897878818844) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223437) (lf 9298167919530025418806) (lf 6510223437) (lf 6510223437)) (node (lf 8389566579) (lf 1108016360619688046) (lf 8389566579) (lf 8389566579))) (node (node (lf 84023517546408279848181766) (lf 1135006073083625524) (lf 9076843027138708570180) (lf 84023517546408279848181766)) (node (lf 864792845495992472) (lf 963870381587218462) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 794711) (lf 1130504670667014152) (lf 794711) (lf 794711)) (node (lf 7986864191) (lf 8781695088973470040072) (lf 7986864191) (lf 7986864191))) (node (node (lf 253977) (lf 702645107438092312) (lf 253977) (lf 253977)) (node (lf 1441187619047702584) (lf 1008916274136809512) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 1130494775867523092) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 6789140487533087719438) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 9002893891570336563214) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 83570400149528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 8264925065921484406828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 1062934734277804054) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370117) (lf 3359103) (lf 1153035863883120662) (lf 110511187370117)) (node (lf 61026049777679) (lf 918820090991067164) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249731208) (lf 8264961099116549947444) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792233005) (lf 1130533261996294212) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013723795) (lf 116553870237726) (lf 9076861025044543668262) (lf 12013723795)) (node (lf 34638307581975) (lf 1134992876326748188) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167571) (lf 9298167925027583557696) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 9002677715489687502856) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 1135012667535679552) (lf 1153052360450097232) (lf 31337759301641)) (node (lf 1564851) (lf 112157702848542) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 1130484879725854732) (lf 1827027) (lf 1827027)) (node (lf 3350935) (lf 7674521151578461880332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3440973) (lf 9003083042754686468110) (lf 2483101701)) (node (lf 127005875364007) (lf 774702706307989528) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 7822320301741961707564) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1130531060825522212) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 918817891968114712) (lf 7674674287159932289060) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 1134992876326158364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 918833287546896436) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 925807) (lf 1130538759688732742) (lf 925807) (lf 925807))) (node (node (lf 117108525670547) (lf 109962102112296) (lf 8560226100085774745656) (lf 117108525670547)) (node (lf 135801968320663) (lf 918828887084204062) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206597) (lf 954875278705459276) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913385) (lf 7674593206973476683784) (lf 7986913385) (lf 7986913385))) (node (node (lf 828746454143238280) (lf 112157702848579) (lf 1153056760912593012) (lf 828746454143238280)) (node (lf 4094074925) (lf 963864884028997672) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 1107970729880502284) (lf 6241820701) (lf 6241820701)) (node (lf 3277077) (lf 8781478918390379118604) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 8707691946493453205524) (lf 13221666949)) (node (lf 89464347826474012186542088) (lf 8264961083723387158552) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 5436416071) (lf 1008900882047959084) (lf 5436416071) (lf 5436416071)) (node (lf 16040911015) (lf 936839992360697894) (lf 16040911015) (lf 16040911015))) (node (node (lf 918820095354028164) (lf 864780749122306076) (lf 8781587017975575740452) (lf 918820095354028164)) (node (lf 31339638464533) (lf 810733702350274588) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117504253868195217548) (lf 900819988549009462) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657386792662138960) (lf 1108013062084804712) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7822230220957683957892) (lf 819750800632234030) (lf 9076897063737167347768) (lf 7822230220957683957892)) (node (lf 4362543157) (lf 864790088797028382) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164807) (lf 1135030259722092640) (lf 135804116164807) (lf 135804116164807)) (node (lf 1711436585663037500) (lf 8707745983091911983112) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 85837127663780156267462668) (lf 1135024762163740739) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 918834384642424872) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1044920335231418382) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 9003074034455920082956) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 1153012774138593302) (lf 11208302727)) (node (lf 11068532865973856059428) (lf 918817894384107544) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 99135754491495030974873608) (lf 900815590502498350) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 128108541542600) (lf 1130517868027969592) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1006739465) (lf 1135014318951071772) (lf 8560118003799113007142) (lf 1006739465)) (node (lf 134702859493557) (lf 8265042150715703230492) (lf 134702859493557) (lf 134702859493557)) (node (lf 663625) (lf 7896107289032050409536) (lf 663625) (lf 663625)) (node (lf 8389566517) (lf 140754334679156) (lf 8389566517) (lf 8389566517))) (node (node (lf 118207768879239) (lf 1135007172595253302) (lf 9002947965552190685254) (lf 118207768879239)) (node (lf 105565532897432) (lf 900825483422728222) (lf 105565532897432) (lf 105565532897432)) (node (lf 794709) (lf 1130512367248523272) (lf 794709) (lf 794709)) (node (lf 25636487230) (lf 9076861008551869251592) (lf 25636487230) (lf 25636487230))) (node (node (lf 532509) (lf 7526974227183351070744) (lf 532509) (lf 532509)) (node (lf 12953559225) (lf 963882476215304232) (lf 12953559225) (lf 12953559225)) (node (lf 1925351) (lf 1130517865612050452) (lf 1925351) (lf 1925351)) (node (lf 3522863) (lf 8560027918612425900046) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 9002902898769591320590) (lf 1138823)) (node (lf 1026919682631049378) (lf 864774695634141208) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111747322053) (lf 7822230229749414133804) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 140754333909014) (lf 6778560549) (lf 6778560549))) (node (node (lf 900803497552822404) (lf 3473791) (lf 1153049058022850582) (lf 900803497552822404)) (node (lf 11142328850567594852366) (lf 85769423405084) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772262603) (lf 7822284277342989189172) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 1107993270875504708) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1220629) (lf 123156241842206) (lf 7305793459875714990136) (lf 1220629)) (node (lf 101717107957927) (lf 105557411561502) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309215443) (lf 918844282663174216) (lf 16309215443) (lf 16309215443)) (node (lf 974903) (lf 8559964864919107715080) (lf 974903) (lf 974903))) (node (node (lf 3825410069) (lf 963880277192015939) (lf 1153051262549065832) (lf 3825410069)) (node (lf 1466539) (lf 116555749425182) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 828747552983023628) (lf 1728715) (lf 1728715)) (node (lf 3514795) (lf 1153003977374351372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3408207) (lf 1153055654555844622) (lf 4630618117)) (node (lf 1035927981061849222) (lf 8264925054926368129048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 118210990497927) (lf 9298059827641410191404) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986864231) (lf 1130534359360454692) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217674763) (lf 89620399128600) (lf 9002839860469435924516) (lf 42334217674763)) (node (lf 1573038) (lf 7895981168451274506268) (lf 1573038) (lf 1573038)) (node (lf 114912724082829) (lf 954862084565925940) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040935654) (lf 1062963871671484496) (lf 16040935654) (lf 16040935654))) (node (node (lf 117108525703317) (lf 10939662376) (lf 9076734934150581715000) (lf 117108525703317)) (node (lf 9076626847213796245654) (lf 94565516541982) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990909030104334484) (lf 9298122895628379537484) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986815033) (lf 1153012773199069192) (lf 7986815033) (lf 7986815033))) (node (node (lf 101165338640520) (lf 963886874261880867) (lf 101165338640520) (lf 101165338640520)) (node (lf 8389107757) (lf 900815587817930792) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 698140415144149006) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 8560172032700990390284) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 8560181044298291658772) (lf 1006706695)) (node (lf 3154468875) (lf 7896071238244798824472) (lf 3154468875) (lf 3154468875)) (node (lf 4899528713) (lf 7379508373079091216430) (lf 4899528713) (lf 4899528713)) (node (lf 9076870068535266164902) (lf 1062940781927301158) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828892453707908) (lf 918820090991370268) (lf 8707908128071660404772) (lf 918828892453707908)) (node (lf 93089501971846011145191444) (lf 7896026204447548293148) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436399631) (lf 918834387058524214) (lf 5436399631) (lf 5436399631)) (node (lf 16577896691) (lf 1130534364192292972) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836387863) (lf 1135002774548742190) (lf 8560181070686570725444) (lf 47830836387863)) (node (lf 4362543145) (lf 963869282075574302) (lf 4362543145) (lf 4362543145)) (node (lf 135804116066455) (lf 1130481580922486792) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719037) (lf 8560181037701221892104) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 990895282651873428) (lf 123158389456992) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516151) (lf 100063074762792) (lf 516151) (lf 516151)) (node (lf 1153045214564942032) (lf 1071941932995690510) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309863) (lf 1153052355886694412) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 9076626829067826954262) (lf 13355835527)) (node (lf 11611234469) (lf 963853890657894424) (lf 11611234469) (lf 11611234469)) (node (lf 128107132035271) (lf 8265096203806836424750) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 1130533261190987832) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435940873) (lf 98966985670686) (lf 9076626837863919976486) (lf 5435940873)) (node (lf 103915996881045) (lf 7896125283639350624284) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448841) (lf 7822338327135587500096) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576181) (lf 7674476113383164837896) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 819738705199775878) (lf 918841539252813888) (lf 9003056051943247773766) (lf 819738705199775878)) (node (lf 499739) (lf 1008911876090232862) (lf 499739) (lf 499739)) (node (lf 794649) (lf 1130531058946473992) (lf 794649) (lf 794649)) (node (lf 17249042624) (lf 1153056753664835592) (lf 17249042624) (lf 17249042624))) (node (node (lf 794689) (lf 9297861658262689251352) (lf 794689) (lf 794689)) (node (lf 1153027620231151800) (lf 963886874261880872) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 1130533258775068692) (lf 1990891) (lf 1990891)) (node (lf 3473717) (lf 1153011674090078222) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 9076734911060837531662) (lf 1204363)) (node (lf 1368103) (lf 1008889885857480728) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 9297969755648862617644) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 1130504672546062372) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 89620398456856) (lf 6789149506826970382372) (lf 1006739467)) (node (lf 16040452267) (lf 819740897712603164) (lf 16040452267) (lf 16040452267)) (node (lf 1679437) (lf 9298023803242437673012) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 1044943975603830854) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 83418980732527781374738436) (lf 7516741662) (lf 9002893914660080746552) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 117653515862046) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852433477) (lf 954873079682203720) (lf 7852433477) (lf 7852433477)) (node (lf 135805995245751) (lf 6789140484234552836104) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3825410057) (lf 109958679560259) (lf 1153055660595642472) (lf 3825410057)) (node (lf 2056363) (lf 1135024762163740702) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 1130517865075179532) (lf 1663131) (lf 1663131)) (node (lf 3211529) (lf 8560027917512914272268) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 7674584206371291693076) (lf 9463472261)) (node (lf 57727112241189) (lf 7379508360984463310872) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 9298077842039919706156) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798631) (lf 140748495478820) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217805837) (lf 89620666892316) (lf 7674728330355460833316) (lf 42334217805837)) (node (lf 12282405043) (lf 7379481341585722294300) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323589) (lf 9298122882434240004148) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040902830) (lf 1130538760359821392) (lf 16040902830) (lf 16040902830))) (node (node (lf 99516339626117) (lf 864785697394393132) (lf 9076843020541638803512) (lf 99516339626117)) (node (lf 31339772813353) (lf 864786790262095902) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269653250196) (lf 8265105231896812109908) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 958521) (lf 8707691939896383438856) (lf 958521) (lf 958521))) (node (node (lf 253979) (lf 116559172206676) (lf 253979) (lf 253979)) (node (lf 12953559197) (lf 864790088797028392) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 828747553117241358) (lf 14832804045) (lf 14832804045)) (node (lf 3408159) (lf 9076689873965052117004) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543626759) (lf 3309929) (lf 9076843000750429503508) (lf 1543626759)) (node (lf 15772000427) (lf 7527172385566955733016) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 8264961095818015064110) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258185) (lf 1098969578946330662) (lf 7047258185) (lf 7047258185))) (node (node (lf 385039) (lf 1008895937198424092) (lf 1153049058962374692) (lf 385039)) (node (lf 93091568025196665124454420) (lf 7527136358968959959068) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1504246260973486094) (lf 9298113876334496874550) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16577880243) (lf 1130538762238869612) (lf 16577880243) (lf 16577880243))) (node (node (lf 84022336846697872777953286) (lf 963869282075697204) (lf 8560226106682844512324) (lf 84022336846697872777953286)) (node (lf 106115288719541) (lf 864791188308672542) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108003719927611542) (lf 738675560167014408) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445872513900345131196) (lf 8560226073697495678984) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 34636696838159) (lf 138549404860528) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953575607) (lf 105560632983592) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668560) (lf 1107970730014720014) (lf 140752589668560) (lf 140752589668560)) (node (lf 3457321) (lf 7305586271203111387150) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 1153029266813255702) (lf 7305658333200028598407)) (node (lf 11611185293) (lf 1134990677303492632) (lf 11611185293) (lf 11611185293)) (node (lf 114912455598217) (lf 963865985285799982) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772246187) (lf 1130538758749208632) (lf 15772246187) (lf 15772246187))) (node (node (lf 663565) (lf 107215269134366) (lf 8560181054193896308774) (lf 663565)) (node (lf 9002857885867424759972) (lf 7896161312436369653788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965257) (lf 9298077853035035983936) (lf 7583965257) (lf 7583965257)) (node (lf 139104664330421) (lf 6789041405042750504968) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 963870386017198214) (lf 963875879145463872) (lf 8707908152260916215888) (lf 963870386017198214)) (node (lf 417835) (lf 954873077803057182) (lf 417835) (lf 417835)) (node (lf 761883) (lf 1130534357481406472) (lf 761883) (lf 761883)) (node (lf 141304157438144) (lf 6051198665889813790732) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 417827) (lf 810731499300306968) (lf 417827) (lf 417827)) (node (lf 680003) (lf 1008923970718318632) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 140754333892628) (lf 1990819) (lf 1990819)) (node (lf 3277113) (lf 7674674275065304383502) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 548871) (lf 3350935) (lf 1153022669206519822) (lf 548871)) (node (lf 1351717) (lf 954846689523646488) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 138546787516456) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1130512368188047382) (lf 7047258181) (lf 7047258181))) (node (node (lf 40134926082057) (lf 3473789) (lf 8560226081394077073430) (lf 40134926082057)) (node (lf 130303739076749) (lf 819740897712521244) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560226109437932765320) (lf 7379517383576880857140) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930637) (lf 1044942876092203076) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10134659219) (lf 112155286855710) (lf 9076843010646034153510) (lf 10134659219)) (node (lf 31339772698647) (lf 9298122869240100470812) (lf 31339772698647) (lf 31339772698647)) (node (lf 15034097864) (lf 963875880890449984) (lf 15034097864) (lf 15034097864)) (node (lf 1103514964915290292) (lf 5534689829625983565832) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1677910025) (lf 105560633008192) (lf 9003074071839315427408) (lf 1677910025)) (node (lf 1548459) (lf 954875276826345502) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 140747891343368) (lf 1810635) (lf 1810635)) (node (lf 3260675) (lf 9002677717688710758412) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3424585) (lf 1153049057485979662) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 7527046284777389129752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 7379562415175108132908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 936838892849070116) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 864780748853870616) (lf 9002758795676143108132) (lf 13624254603)) (node (lf 16040452239) (lf 963856087935942684) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939109294114947140) (lf 9298059832039456702516) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298226494919463764140) (lf 1130534361642156102) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516071190675) (lf 94568939094056) (lf 8781541992974418231352) (lf 99516071190675)) (node (lf 135801968418967) (lf 819749693805658142) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470319301) (lf 1135017065582559304) (lf 134704470319301) (lf 134704470319301)) (node (lf 1112522164304265398) (lf 9002749773083725561864) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101715094462613) (lf 1008918477656555596) (lf 1153055660864077932) (lf 101715094462613)) (node (lf 4362575917) (lf 900814488306286632) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 1071941932861472780) (lf 8389402717) (lf 8389402717)) (node (lf 3457297) (lf 7674674273965792755724) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 7305739396888977145876) (lf 11074117765)) (node (lf 57728185999397) (lf 7084369463003828371480) (lf 57728185999397) (lf 57728185999397)) (node (lf 4899528773) (lf 8265105209906579554348) (lf 4899528773) (lf 4899528773)) (node (lf 15638257831) (lf 1130511269750145062) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093893) (lf 783715955829489692) (lf 9002902910864219226148) (lf 112710479093893)) (node (lf 8929043885775664726162) (lf 7527082315773431414812) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121509793800333) (lf 864791191529979958) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722695761) (lf 1130534363923857512) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822122132367603810436) (lf 1008900880973979692) (lf 9003083065844430651448) (lf 7822122132367603810436)) (node (lf 31339772715033) (lf 95665028186142) (lf 31339772715033) (lf 31339772715033)) (node (lf 5839052823) (lf 1135023662652325972) (lf 5839052823) (lf 5839052823)) (node (lf 2056427) (lf 7305793433487435923464) (lf 2056427) (lf 2056427))) (node (node (lf 1946329101) (lf 117658683834454) (lf 1946329101) (lf 1946329101)) (node (lf 12684992669) (lf 1008905279020367912) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 1130512367651176462) (lf 16980353181) (lf 16980353181)) (node (lf 3195173) (lf 8781695091172493295628) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 7674584207470803320854) (lf 4765048839)) (node (lf 59926403964965) (lf 7822338305145354944536) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436416009) (lf 7896071250339426730030) (lf 5436416009) (lf 5436416009)) (node (lf 108807456308923179341512744) (lf 140754334040102) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11678113930) (lf 107212853608476) (lf 1153056755543883812) (lf 11678113930)) (node (lf 134702322573477) (lf 9298023790048298139676) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965261) (lf 1135007169977909302) (lf 7583965261) (lf 7583965261)) (node (lf 7852679253) (lf 1130538762373087342) (lf 7852679253) (lf 7852679253))) (node (node (lf 100615582834835) (lf 864791194952532022) (lf 1153049061109858372) (lf 100615582834835)) (node (lf 105565532897460) (lf 1008906378532012062) (lf 105565532897460) (lf 105565532897460)) (node (lf 712777) (lf 882790748243132424) (lf 712777) (lf 712777)) (node (lf 25636552814) (lf 9003056017858387312648) (lf 25636552814) (lf 25636552814))) (node (node (lf 532511) (lf 6346382606463792283672) (lf 532511) (lf 532511)) (node (lf 12953575609) (lf 109958679560232) (lf 12953575609) (lf 12953575609)) (node (lf 1990885) (lf 1130504671472320532) (lf 1990885) (lf 1990885)) (node (lf 3522861) (lf 7231862345302922264590) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 7674737325460087685134) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 1134990677302820888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 7084360466799689891884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 1071941933532561430) (lf 7315693605) (lf 7315693605))) (node (node (lf 83572078723204) (lf 3383707) (lf 8707908120375079010326) (lf 83572078723204)) (node (lf 11142112669538808283150) (lf 954848888546902044) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1663051) (lf 819754095744565300) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630988) (lf 1130534361507938372) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161207443) (lf 116561319460894) (lf 1153051258119880742) (lf 14161207443)) (node (lf 65424633159703) (lf 95660598951966) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430150867) (lf 1135012667536048192) (lf 14430150867) (lf 14430150867)) (node (lf 974963) (lf 1153002877594271752) (lf 974963) (lf 974963))) (node (node (lf 1677910025) (lf 1135014321366990912) (lf 1153056758496673872) (lf 1677910025)) (node (lf 1564843) (lf 1135019264605519902) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 738675560435449868) (lf 1827019) (lf 1827019)) (node (lf 3416479) (lf 8559964867118130970636) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 9076870019049658892302) (lf 4630585349)) (node (lf 819750800901554310) (lf 7379481339386699038744) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5839069255) (lf 7896107278036934131756) (lf 5839069255) (lf 5839069255)) (node (lf 7449944167) (lf 1062939682415673380) (lf 7449944167) (lf 7449944167))) (node (node (lf 7453250302387237781643) (lf 963853888912908312) (lf 8560118002699601379364) (lf 7453250302387237781643)) (node (lf 12953444525) (lf 6641602571436743295004) (lf 12953444525) (lf 12953444525)) (node (lf 100344827939109294114897932) (lf 9298077846437966217268) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584210991) (lf 140754334302278) (lf 7584210991) (lf 7584210991))) (node (node (lf 117110136283283) (lf 112155286634531) (lf 8707800052675719594040) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 954857684640038942) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 9298113888429124780108) (lf 121510330671253) (lf 121510330671253)) (node (lf 974965) (lf 8560036922513145774088) (lf 974965) (lf 974965))) (node (node (lf 84122707067016) (lf 112163273179212) (lf 84122707067016) (lf 84122707067016)) (node (lf 4094074909) (lf 1008900880973791272) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 1130538755796418572) (lf 8389369933) (lf 8389369933)) (node (lf 3293461) (lf 9002839847275296391180) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 1153022669609173012) (lf 13221798021)) (node (lf 10920940896786378424328) (lf 819738702581776408) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729796874311) (lf 9298167914032467279916) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 1130517866820010022) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891447050372) (lf 864776894858919964) (lf 9002947946860493013028) (lf 918828891447050372)) (node (lf 64325255864357) (lf 9297969746852769595420) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132620) (lf 9298059833138968330294) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792527921232) (lf 1130538761970434152) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 7822230220957885309060) (lf 864786796906020910) (lf 1153055657374416952) (lf 7822230220957885309060)) (node (lf 31339638497305) (lf 900818886352863262) (lf 31339638497305) (lf 31339638497305)) (node (lf 118211661586583) (lf 698134917183275016) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436585662906428) (lf 8781532959386884407304) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 121506572181645) (lf 1135024766928781398) (lf 121506572181645) (lf 121506572181645)) (node (lf 532543) (lf 954863182198259752) (lf 532543) (lf 532543)) (node (lf 794705) (lf 1130531059349127182) (lf 794705) (lf 794705)) (node (lf 3162407) (lf 9076861010750892507148) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 7305739397988488773654) (lf 13355786375)) (node (lf 11068532857727317475340) (lf 9298077831044803428376) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455614661) (lf 9298059828740921819182) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541542600) (lf 1044936279022436408) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 122893) (lf 10939072542) (lf 8707691956389057855526) (lf 122893)) (node (lf 101716973625493) (lf 900805694897848348) (lf 101716973625493) (lf 101716973625493)) (node (lf 794705) (lf 8265042170506912530496) (lf 794705) (lf 794705)) (node (lf 7852433461) (lf 140754334695542) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782161559) (lf 900825483422752832) (lf 9076734941847163109446) (lf 118209782161559)) (node (lf 105565532881048) (lf 918839882200645662) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510256153) (lf 936833943771676680) (lf 6510256153) (lf 6510256153)) (node (lf 210014640652350) (lf 1153051256106614792) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 794653) (lf 7895909108658213191704) (lf 794653) (lf 794653)) (node (lf 141300197728441) (lf 1008918473160097832) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990887) (lf 1044920335634071572) (lf 1990887) (lf 1990887)) (node (lf 3375413) (lf 8781388847497343172622) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 9076689875064563744782) (lf 1204359)) (node (lf 1026915284114751620) (lf 900803493189976088) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840344261) (lf 7896017206044386557996) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 747687708499165220) (lf 15906709733) (lf 15906709733))) (node (node (lf 109961364447366) (lf 3506559) (lf 9076861016248450646038) (lf 109961364447366)) (node (lf 11142328850567594819598) (lf 1134992876326076444) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758980235) (lf 7896071253637961613364) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 1130538759554515012) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46731190509587) (lf 123151745310750) (lf 7674728341350577111096) (lf 46731190509587)) (node (lf 135802102669491) (lf 109955994943518) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134419) (lf 9298077857433082495048) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 9076473698983914684424) (lf 7986667575) (lf 7986667575))) (node (node (lf 204821) (lf 1008916274136809539) (lf 9076870068527682142312) (lf 204821)) (node (lf 1466523) (lf 1135023662652096542) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 1130504670935449612) (lf 2056403) (lf 2056403)) (node (lf 3547567) (lf 6789140486433576091660) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 6789077440436839301140) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 783709905562746904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044231) (lf 7822338316140471222316) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927751) (lf 1098968479434702884) (lf 7449927751) (lf 7449927751))) (node (node (lf 3020136461) (lf 83570400452632) (lf 9076626836764408348708) (lf 3020136461)) (node (lf 1573036) (lf 8264916049926136627228) (lf 1573036) (lf 1573036)) (node (lf 130305886871749) (lf 9298113875234985246772) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877742) (lf 1130533262801600592) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516071190661) (lf 13087146024) (lf 8707908139066776682552) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 1135001672419213342) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364884) (lf 1008918474234003532) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 974905) (lf 7231952413996934955016) (lf 974905) (lf 974905))) (node (node (lf 101165338624136) (lf 963886874261880899) (lf 101165338624136) (lf 101165338624136)) (node (lf 8389107741) (lf 1008901980485435432) (lf 8389107741) (lf 8389107741)) (node (lf 15101305037) (lf 738675560569667598) (lf 15101305037) (lf 15101305037)) (node (lf 3440925) (lf 9002893890470824935436) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543577607) (lf 3309923) (lf 8560226080294565445652) (lf 1543577607)) (node (lf 7181033515) (lf 8265006119719660945432) (lf 7181033515) (lf 7181033515)) (node (lf 57729259986953) (lf 7822230230848925761582) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1130533259983028262) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 918841536836894748) (lf 8781695104366632828964) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 8264961085922410414108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7449747471) (lf 7896161326730020814902) (lf 7449747471) (lf 7449747471)) (node (lf 16443662547) (lf 1099008061853302892) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447000599) (lf 819754099167117364) (lf 8781541999571487998020) (lf 47832447000599)) (node (lf 4362543129) (lf 1008905279020367902) (lf 4362543129) (lf 4362543129)) (node (lf 1108007568553951430) (lf 698139315229851656) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224653501) (lf 8781541966586139164680) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 990895282651873420) (lf 1135030262339436640) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228243487) (lf 1135007169977434152) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095056) (lf 1130534357884059662) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326247) (lf 1153056753933271052) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3424633) (lf 1153022669743390742) (lf 11208417415)) (node (lf 11611234445) (lf 9298122867041077215256) (lf 11611234445) (lf 11611234445)) (node (lf 114912455614601) (lf 954858786031042606) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 1071957876786708536) (lf 16040960235) (lf 16040960235))) (node (node (lf 663567) (lf 98960543219742) (lf 1153022670817132582) (lf 663567)) (node (lf 134702859460757) (lf 8265060165114212745244) (lf 134702859460757) (lf 134702859460757)) (node (lf 62128917192781) (lf 7896125303430559924288) (lf 62128917192781) (lf 62128917192781)) (node (lf 134706483601589) (lf 8707493781512778776584) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 963853893275631750) (lf 954868685058244672) (lf 9076843028238220197958) (lf 963853893275631750)) (node (lf 516147) (lf 105560632983582) (lf 516147) (lf 516147)) (node (lf 598041) (lf 1062934733338279944) (lf 598041) (lf 598041)) (node (lf 141304157438144) (lf 6051171644292049518604) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 303139) (lf 83565568311320) (lf 303139) (lf 303139)) (node (lf 565315) (lf 1008922871206674472) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1130534358286712852) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 8781397854696597929998) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335435) (lf 3211591) (lf 8707908115977032499214) (lf 1335435)) (node (lf 30239724216359) (lf 83570400231448) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377247941) (lf 7379517379178834346028) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 882795697320525860) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885804043) (lf 83567380250648) (lf 7305658340891777351716) (lf 2885804043)) (node (lf 12819226791) (lf 864776894657396764) (lf 12819226791) (lf 12819226791)) (node (lf 59928820162629) (lf 7822320306140008218676) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930598604) (lf 1130531063107223622) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 83418980840616371656237074) (lf 13087146014) (lf 9076680890955053170744) (lf 83418980840616371656237074)) (node (lf 135802102669479) (lf 123151745089566) (lf 135802102669479) (lf 135802102669479)) (node (lf 5704818709) (lf 9298113886230101524552) (lf 5704818709) (lf 5704818709)) (node (lf 135805189939383) (lf 7305649318299359805448) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 204809) (lf 954875276826345507) (lf 1153056760107286632) (lf 204809)) (node (lf 2056347) (lf 123152819290142) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 1044920335097200652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260681) (lf 1153011673955860492) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000343173) (lf 3178841) (lf 8560027921910960783380) (lf 10000343173)) (node (lf 31338833174537) (lf 7527082313574408159256) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 7896161321232462676012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 140754334023716) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049483) (lf 85766403506204) (lf 8560172045895129923620) (lf 95118293049483)) (node (lf 12148170899) (lf 7895990175650529263644) (lf 12148170899) (lf 12148170899)) (node (lf 114912724033677) (lf 1008905280094470196) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 140754334384208) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108525670533) (lf 918841537910636588) (lf 1153049060304551992) (lf 117108525670533)) (node (lf 31339772813337) (lf 900815587817930782) (lf 31339772813337) (lf 31339772813337)) (node (lf 1761367) (lf 963886876006727764) (lf 1761367) (lf 1761367)) (node (lf 860217) (lf 8781478916191355863048) (lf 860217) (lf 860217))) (node (node (lf 1286299) (lf 116555749425219) (lf 1286299) (lf 1286299)) (node (lf 16980123837) (lf 900818886352863272) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 1130504671069667342) (lf 16980353237) (lf 16980353237)) (node (lf 3440927) (lf 1153030365653811212) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3342697) (lf 9076861015148939018260) (lf 2617368583)) (node (lf 11745452171) (lf 7822320290746845429784) (lf 11745452171) (lf 11745452171)) (node (lf 7047028805) (lf 819750797209681966) (lf 7047028805) (lf 7047028805)) (node (lf 7584161865) (lf 1130537658029604902) (lf 7584161865) (lf 7584161865))) (node (node (lf 3154370575) (lf 1008892084880957468) (lf 9076861023945032040484) (lf 3154370575)) (node (lf 93091568025198314593222676) (lf 7822284264148849655836) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1504262754050588686) (lf 8265105215404137693238) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16309182643) (lf 140754334613612) (lf 16309182643) (lf 16309182643))) (node (node (lf 84023517438318590189256710) (lf 1008905279020490804) (lf 9002947964452679057476) (lf 84023517438318590189256710)) (node (lf 101717107974297) (lf 900819985864507422) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553853078) (lf 747682759421771784) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445872513900345000124) (lf 8707800026287440527368) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10551816850382935736334) (lf 138546787516483) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575599) (lf 918844280247222312) (lf 12953575599) (lf 12953575599)) (node (lf 140752589652176) (lf 140747891392526) (lf 140752589652176) (lf 140752589652176)) (node (lf 3375405) (lf 8781325797102559870990) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122313) (lf 3375485) (lf 7674737329858134196246) (lf 1122313)) (node (lf 15906218149) (lf 85764591566876) (lf 15906218149) (lf 15906218149)) (node (lf 128106595131529) (lf 9298122879135705120814) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 140754334187576) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 663561) (lf 109962102112286) (lf 8560226090190170095654) (lf 663561)) (node (lf 9002857885867424759956) (lf 954848890426392604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7584096337) (lf 7896161332227578953792) (lf 7584096337) (lf 7584096337)) (node (lf 134705544077493) (lf 8559928836122088685576) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 963870385950048390) (lf 1008911880586788928) (lf 8781695128555888640080) (lf 963870385950048390)) (node (lf 417819) (lf 963880277192015902) (lf 417819) (lf 417819)) (node (lf 680011) (lf 1098963530357309448) (lf 680011) (lf 680011)) (node (lf 3162371) (lf 6124985642184786214924) (lf 3162371) (lf 3162371))) (node (node (lf 1351843) (lf 819738698689265688) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 117655261069352) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 738675561106538518) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 8560117990604973473806) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 7305793436785970806798) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 963853888912605208) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 7379481350381815316524) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1044920335768289302) (lf 7047258149) (lf 7047258149))) (node (node (lf 79791760605869319544422404) (lf 3506557) (lf 8781587010278994346006) (lf 79791760605869319544422404)) (node (lf 8707709974640019669132) (lf 864776894657314844) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044945627757707400) (lf 7822239241346715402292) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930605) (lf 1130531062973005892) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013707411) (lf 112163272884254) (lf 1153049059096592422) (lf 12013707411)) (node (lf 65424767508519) (lf 1008892085954936860) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159329734856) (lf 9298122889031309770816) (lf 123159329734856) (lf 123159329734856)) (node (lf 9298262528114529304756) (lf 6789068426640514777096) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3825410071) (lf 107215269527616) (lf 9076861048134287851600) (lf 3825410071)) (node (lf 1548443) (lf 963882476215304222) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 140754333794312) (lf 2056413) (lf 2056413)) (node (lf 3293443) (lf 7231799293808627335180) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3375437) (lf 9003074035555431710734) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 7895981166252251250712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 7896071249239915102252) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 1130517866685792292) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 864774695835664408) (lf 1153012775078117412) (lf 11476787339)) (node (lf 96218744414351) (lf 1008892084880736284) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 7822338320538517733428) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413527748780) (lf 1130537660177088582) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117108257235091) (lf 95668450738216) (lf 9002902921859335503928) (lf 117108257235091)) (node (lf 105015642742935) (lf 864785690750451742) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 7896161338824648720460) (lf 117112149942421) (lf 117112149942421)) (node (lf 135805122822326) (lf 1153011673687425032) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 101715094462601) (lf 1008918473160097859) (lf 1153056760375722092) (lf 101715094462601)) (node (lf 4362575901) (lf 918828887084204072) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 1130534357749841932) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 8560117989505461846028) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 7674674278363839266836) (lf 13221601413)) (node (lf 57727112224777) (lf 7379517368183718068248) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 963864885774172204) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 891803996086911014) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552966797) (lf 819740898585133084) (lf 8560226089090658467876) (lf 112711552966797)) (node (lf 1482805) (lf 7822230220953321111580) (lf 1482805) (lf 1482805)) (node (lf 130305886822541) (lf 7822320307239519846454) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992464) (lf 1099005862830047336) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7822230220957885309074) (lf 1008913530458210348) (lf 9076870042139403075640) (lf 7822230220957885309074)) (node (lf 3825655849) (lf 1135002771930857502) (lf 3825655849) (lf 3825655849)) (node (lf 7986667543) (lf 1008923971792142422) (lf 7986667543) (lf 7986667543)) (node (lf 2072701) (lf 7674728314962298044424) (lf 2072701) (lf 2072701))) (node (node (lf 4093878293) (lf 117655261069379) (lf 4093878293) (lf 4093878293)) (node (lf 16980091053) (lf 1135006070465789992) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 936833944174329870) (lf 15101321431) (lf 15101321431)) (node (lf 3260709) (lf 9003056020057410568204) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3375473) (lf 1153011674626949142) (lf 9597689991)) (node (lf 59926403915789) (lf 7896125281440327368728) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 7896107279136445759534) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542600) (lf 1130511270958104632) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11678113926) (lf 1134996726765027356) (lf 7305739406784581795878) (lf 11678113926)) (node (lf 134702322573461) (lf 7527172387765978988572) (lf 134702322573461) (lf 134702322573461)) (node (lf 663629) (lf 7527172407557188288576) (lf 663629) (lf 663629)) (node (lf 8389566565) (lf 140754334629998) (lf 8389566565) (lf 8389566565))) (node (node (lf 118207768879251) (lf 1008906378532118582) (lf 9076861041537218084932) (lf 118207768879251)) (node (lf 864792845495992472) (lf 100063074762782) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5839069209) (lf 1130511267736879112) (lf 5839069209) (lf 5839069209)) (node (lf 210014640652350) (lf 9076842994153359736840) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 794655) (lf 7084252369413516525592) (lf 794655) (lf 794655)) (node (lf 141300197744825) (lf 1135017065582231592) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 1130511268542185492) (lf 1876163) (lf 1876163)) (node (lf 3359023) (lf 7305649321597894688782) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 8560181040999756775438) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 774702701744554008) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 7379508371979579588652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 1130537656955863062) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803497552822404) (lf 3408255) (lf 8781695096670051434518) (lf 900803497552822404)) (node (lf 11142328850567594852390) (lf 963856087935860764) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 630859) (lf 7379562419573154644020) (lf 630859) (lf 630859)) (node (lf 110016382146554406048989228) (lf 1098986071620747332) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161436819) (lf 117653515821086) (lf 9076870032243798425638) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 98959536488478) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309199059) (lf 7822338331533634011208) (lf 16309199059) (lf 16309199059)) (node (lf 7986896983) (lf 6051207670890045292552) (lf 7986896983) (lf 7986896983))) (node (node (lf 3825410071) (lf 918844280247222307) (lf 9003074085033454960744) (lf 3825410071)) (node (lf 1564827) (lf 963886874261880862) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 747682759690207244) (lf 2056415) (lf 2056415)) (node (lf 3449251) (lf 8707538819708075819020) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 1153052356020912142) (lf 1409392645)) (node (lf 1035927981531652258) (lf 7527055291976643887128) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98531217821732469624815622) (lf 8265042159511796252716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 1130533259848810532) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 1008889885857701912) (lf 8707691955289546227748) (lf 1155085)) (node (lf 1425580) (lf 7379472334386467536924) (lf 1425580) (lf 1425580)) (node (lf 114912724082885) (lf 7896161325630509187124) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584210991) (lf 1044949473161969744) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321931657349) (lf 112163272884264) (lf 8781587028970692018232) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 963864884028997662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 8265105227498765598796) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913337) (lf 8707610875103090622472) (lf 7986913337) (lf 7986913337))) (node (node (lf 101165338640532) (lf 1135019264605519939) (lf 101165338640532) (lf 101165338640532)) (node (lf 8389107765) (lf 94565516541992) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 140754333827084) (lf 6241755165) (lf 6241755165)) (node (lf 3162391) (lf 9076626823570268815372) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7231862348606289805445) (lf 3162467) (lf 8560172037099036901396) (lf 7231862348606289805445)) (node (lf 1400875) (lf 7379562404179991855128) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 1135001672419770412) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 1044926383417786406) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828892453707914) (lf 878307490923020316) (lf 9076734923155465437220) (lf 918828892453707914)) (node (lf 64325255864341) (lf 7379517370382741323804) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854107422429315212) (lf 7822338321638029361206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913395) (lf 140754334580840) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 1008901984982138926) (lf 1153056756886061112) (lf 1237015)) (node (lf 3825639465) (lf 918833285130780702) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164759) (lf 1130480481410842632) (lf 135804116164759) (lf 135804116164759)) (node (lf 1711436585126035516) (lf 1153029265873731592) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 846763051944411276) (lf 123156241973344) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309039) (lf 963870381587218472) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490641) (lf 1062934733740933134) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211559) (lf 1153051256375050252) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3539313) (lf 8560117995003019984918) (lf 10134610055)) (node (lf 11068532865973856059404) (lf 954846691403137048) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595147973) (lf 7822338317239982850094) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638249672) (lf 1130531062167699512) (lf 15638249672) (lf 15638249672))) (node (node (lf 5435940877) (lf 94568939094046) (lf 8781478932684030279718) (lf 5435940877)) (node (lf 134702591025317) (lf 9298059818845317169180) (lf 134702591025317) (lf 134702591025317)) (node (lf 925777) (lf 900825486107148352) (lf 925777) (lf 925777)) (node (lf 68727329169461) (lf 5460866824533992112136) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145171) (lf 918839888039215168) (lf 8707908146763358076998) (lf 118209782145171)) (node (lf 516157) (lf 954868679756480542) (lf 516157) (lf 516157)) (node (lf 696393) (lf 1130517864806744072) (lf 696393) (lf 696393)) (node (lf 141304224555201) (lf 9076870015751124008968) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 532505) (lf 8264843990133075312664) (lf 532505) (lf 532505)) (node (lf 17248559293) (lf 112157702848552) (lf 17248559293) (lf 17248559293)) (node (lf 1892547) (lf 1130531059751780372) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 9002749776382260445198) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 8560226076996030562318) (lf 1335431)) (node (lf 1026919682161262724) (lf 954846689523728408) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 112713432342661) (lf 8264952087519248678956) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 1130494776941264932) (lf 16443580645) (lf 16443580645))) (node (node (lf 109961364447364) (lf 3539327) (lf 1153055655092715542) (lf 109961364447364)) (node (lf 11745452199) (lf 774704900767809564) (lf 11745452199) (lf 11745452199)) (node (lf 15772246155) (lf 8265006135112823734324) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590605) (lf 140754334285892) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46731190509573) (lf 123158389325854) (lf 8560172056890246201400) (lf 46731190509573)) (node (lf 105015777091751) (lf 112155286634526) (lf 105015777091751) (lf 105015777091751)) (node (lf 8929188018558074372242) (lf 7896161336625625464904) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896951) (lf 1153003977105915912) (lf 7986896951) (lf 7986896951))) (node (node (lf 1677893641) (lf 109958679560227) (lf 1153052362060709992) (lf 1677893641)) (node (lf 2056371) (lf 1008923970718318622) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 1130511268005314572) (lf 1728667) (lf 1728667)) (node (lf 3383707) (lf 7231862344203410636812) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 1153003977911222292) (lf 4630683653)) (node (lf 31338833174565) (lf 6715425574329711493144) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575462789314) (lf 8265060173910305767468) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927719) (lf 1107975678689460260) (lf 7449927719) (lf 7449927719))) (node (node (lf 5167620109) (lf 1134996726496591896) (lf 1153022670682914852) (lf 5167620109)) (node (lf 1466419) (lf 774704905331245084) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 8265105214304626065460) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 1130534362313244752) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108257235077) (lf 138549404860456) (lf 8781695115361749106744) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 810743593928343582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098995421161226388) (lf 9298167931624653324364) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 958569) (lf 7674674271766769500168) (lf 958569) (lf 958569))) (node (node (lf 1269787) (lf 1008922871206674499) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 95665028186152) (lf 12953559221) (lf 12953559221)) (node (lf 16980386013) (lf 747682759824424974) (lf 16980386013) (lf 16980386013)) (node (lf 3490077) (lf 7674737324360576057356) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 9002947938064399990804) (lf 2617319431)) (node (lf 11745468587) (lf 864774698855563288) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 8264952088618760306734) (lf 5436416069) (lf 5436416069)) (node (lf 7584161895) (lf 1071947981182058534) (lf 7584161895) (lf 7584161895))) (node (node (lf 3154370575) (lf 963856087935901724) (lf 9003056033251550101540) (lf 3154370575)) (node (lf 93091568025198314593337364) (lf 819740901605031964) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449665551) (lf 8265096208204882935862) (lf 7449665551) (lf 7449665551)) (node (lf 16443662515) (lf 1130537662727225452) (lf 16443662515) (lf 16443662515))) (node (node (lf 47830836371475) (lf 864790095440904244) (lf 9002902928456405270596) (lf 47830836371475)) (node (lf 3825541145) (lf 98963563118622) (lf 3825541145) (lf 3825541145)) (node (lf 999917328870719638) (lf 1130484879457419272) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664527037) (lf 9076689871766028861448) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117414155484147122316) (lf 1135030259721961539) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516143) (lf 900825483422728232) (lf 516143) (lf 516143)) (node (lf 140752589668572) (lf 1098963530759962638) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375401) (lf 6051198666989325418510) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 7305793441184017317910) (lf 13355901063)) (node (lf 15906218155) (lf 1008889886931681304) (lf 15906218155) (lf 15906218155)) (node (lf 128106595147913) (lf 9298113871936450363438) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 1130534360702631992) (lf 15906726091) (lf 15906726091))) (node (node (lf 106505) (lf 105564055535646) (lf 7305793449980110340134) (lf 106505)) (node (lf 134702322458773) (lf 918820093407363100) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223437) (lf 8265060184905422045248) (lf 6510223437) (lf 6510223437)) (node (lf 139104664461525) (lf 8781280757807751200776) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 963870386017198226) (lf 954868679756505152) (lf 9003074066341757288518) (lf 963870386017198226)) (node (lf 516139) (lf 1135012667535654942) (lf 516139) (lf 516139)) (node (lf 12691792315561036808216) (lf 1130533257969762312) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 141304157438144) (lf 8707502790911056789516) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 319523) (lf 774702701744472088) (lf 319523) (lf 319523)) (node (lf 581699) (lf 116555749425192) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 1130537656821645332) (lf 1925283) (lf 1925283)) (node (lf 3408183) (lf 7231952417295469838350) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597579) (lf 3260743) (lf 8781695092272004923406) (lf 1597579)) (node (lf 30239321546759) (lf 1134990677302902808) (lf 30239321546759) (lf 30239321546759)) (node (lf 117111747289221) (lf 7822239236948668891180) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 891802896575283236) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033287691) (lf 107212584501272) (lf 7674593222366639472676) (lf 5033287691)) (node (lf 11745419407) (lf 900805692213231644) (lf 11745419407) (lf 11745419407)) (node (lf 44535388872717) (lf 7896107282434980642868) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598572) (lf 1062958374113345606) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 83418980840614172431630340) (lf 138549404860446) (lf 7674737348549831868472) (lf 83418980840614172431630340)) (node (lf 135802102669463) (lf 7516520478) (lf 135802102669463) (lf 135802102669463)) (node (lf 7852433429) (lf 9298122893429356281928) (lf 7852433429) (lf 7852433429)) (node (lf 135805928259798) (lf 7674584199774221926408) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 466969) (lf 954875276826345539) (lf 9076870070726705397868) (lf 466969)) (node (lf 9224227824150015983770) (lf 1135030259721961502) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 1130531059214909452) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 7231871351402665394188) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3211609) (lf 7231871355800711905300) (lf 11074084997)) (node (lf 57728185999399) (lf 7896017195049270280216) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575395639430) (lf 8265096202707324796972) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 828753601303609382) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093899) (lf 107212852936732) (lf 9076680879959936892964) (lf 112710479093899)) (node (lf 16308936883) (lf 8264925057125391384604) (lf 16308936883) (lf 16308936883)) (node (lf 121510062301325) (lf 9298167918430513791028) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856946281) (lf 1062977065811017832) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136348821) (lf 954857684640227372) (lf 9003074058645175894072) (lf 117110136348821)) (node (lf 3825655861) (lf 954858784151683102) (lf 3825655861) (lf 3825655861)) (node (lf 5839151175) (lf 9298122900026426048596) (lf 5839151175) (lf 5839151175)) (node (lf 1693418338862825528) (lf 9002839845076273135624) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1269907) (lf 1135023665269669972) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 918833285130780712) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 882790748645785614) (lf 14832803997) (lf 14832803997)) (node (lf 3490079) (lf 8560226075896518934540) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3178861) (lf 1153055654958497812) (lf 4764852231)) (node (lf 15772016811) (lf 8265042148516679974936) (lf 15772016811) (lf 15772016811)) (node (lf 4899512329) (lf 9297978763947629002798) (lf 4899512329) (lf 4899512329)) (node (lf 7584161833) (lf 1107976778201088038) (lf 7584161833) (lf 7584161833))) (node (node (lf 95667109314694) (lf 1008913529384468508) (lf 1153051257985663012) (lf 95667109314694)) (node (lf 101716973740197) (lf 7896071240443822080028) (lf 101716973740197) (lf 101716973740197)) (node (lf 1504262754050555918) (lf 963870383332311094) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 9224480056519836713138) (lf 1099009161364930670) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84023517546408279848181778) (lf 1008913530995081268) (lf 8707908145663846449220) (lf 84023517546408279848181778)) (node (lf 106115288719513) (lf 918834384642424862) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798001593970114710) (lf 1130494775062216712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513899808129212) (lf 9076734907762302648328) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 253981) (lf 138551552344176) (lf 253981) (lf 253981)) (node (lf 12819292335) (lf 954873077803057192) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 738675560972320788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391789) (lf 9076473702282449567758) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4899020805) (lf 3391869) (lf 8560181045397803286550) (lf 4899020805)) (node (lf 12684992653) (lf 774704900767727644) (lf 12684992653) (lf 12684992653)) (node (lf 128107132035209) (lf 1008901981559586862) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 891820488761327684) (lf 1941613) (lf 1941613))) (node (node (lf 1225023080049508360) (lf 109955995164702) (lf 8707908129171172032550) (lf 1225023080049508360)) (node (lf 9002839869819446395028) (lf 9298113862040845713436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556937) (lf 954868681635692608) (lf 123709085556937) (lf 123709085556937)) (node (lf 1135041812513980628) (lf 8707502788712033533960) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1253401) (lf 1008911876090257472) (lf 9003056057440805912656) (lf 1253401)) (node (lf 11584834534455200006170) (lf 1008916274136809502) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1558296054108602394) (lf 1130537656016338952) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3187075) (lf 6789068428839538032652) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 864774695634059288) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 1135024762163740712) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1130493676490096662) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 8781478919489890746382) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p32483 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48f633a86b2a44b194421d51f58c9e08ca8f9c10502e547c627f85d48f6f16e43db51e3878a074a8d9c13d0256008a8d8c127026e008a70dc5f30e01074e2df81d298db16ec299499b8c9a26661ff843e932f0ffc328843e8eff06f43bf423583fe194411a488b8b6a13fc265472f837a1cba418c88d106121fe40a887390ca1eaa430c87310c121c636986fe909f352c34d8c4a8fd316d426547df8e821d7a3e6c87b10211ed632882328f2f218443988128f231e4441a478d91021f7a32bc1bd0cad1dfe2e1872f87760752373c81110f620fa348c5c3236119663f888770f69195e2e287cc8923204443d8858874f0704070425589fe13841d3849b0dce16d4248876f01ce1244397849b0d5a0f5c06d876b1116223c44987970f1a1e44433887d10e21fa441a86cb0d920a4c26f84dd0cbe195c32c837104aa15e42be86910e6e1d32397cc6d0efe1aac8da8c0723622aec1f88bb30cde197c91d872f226d12463b9849b09211f361e481d489231dfc24883cd07ae31823bfc0db0da3036459e44918d561dac445879710ce1b2436586590cae197c4498791106a1fa4447878d10e21d1c26f84dd0afa124434891f318c11a461fb8295052607dc032837b04a21a4442f877f0f9a213c11285df0e261cdc36846e798d6036c1eb86b10ed6222c44987970f2221f43f4883509be13742bc84910dce47c467746e79336265c3b78d25052a0a4c31e837104a21d343a786e70dc61a3c2ef91b310bd19c637583af0e990e9e27f85cf0b6a478c3b79225074e2bb40de91b1077648640ea84b318622bb41dd91ad037a34944cc83f117ca19c46518211069e1bac10390b31c36167429486d50e050e9e2da84ff23c61dbc91283a7076e0fc4156866f058e1384355887f02fe47e41ec876b11161e5c43386cb0cbe47d454f487f89c221fc32f923b0e6a48f243fca1503c62c521d3c4ff23c61dbc27083a7055a21fc1a78ca5181e1aac8da80d916990e9e92685b50b9e13fc1d391e30ede489427083ef07e20ab433792490cbe21fa924c4e11cde39b49059217247a49245778aaf15121aac06c91b4a49339b424d91ad243207540918211017e12f401190ad222e01440b482290c2600e41fa81b320de43ac206806d101e44843bf863d0a8a206c217523d9cda492490c81d5012e130491e524f8cea1a7a926d1e307de13fc8f1876f09c24934156924f190a0d3c5e4524f868e21fa926c4ff244a13849268acf0e2648ec54f524d8b6a13fc1d391e30ede13840de91b12432075426083f10cde21fc32f8e6f226a485c10890ad249a1a1c1038ca4a49b3074925c713247521fe5f38ba5177a1aac37583af0d0e21fc3a5523da26a3ce40ce923d144549264f481e31511491e91786c8a48b1fc443b8882a487191c91c8720a4831904333523f8bc21c8291ec68714c519c657691ad026204fc53085711a3519be33785e10ce148ee32f9232a44b478c3b784ff244948e62f685f30d6548de2f085e30d6548d63238720a4671aac8ff92318d9648be445888d10cd48b6355922aa44f1e5c445876aa44b48940ef8b80a44b1384355922724560ab4912522ba40e1a1c44292298d9221ae3c8886aa44f077c5c152078762481a912c1df165121fe43e887f0f2e1e3444588690ed61b2c1ec92238cbe2c52910c769241b46e443e51ff8d561d928fdc3ad2419478e27f85b523c607ac8fd480b8d56202a8f1c4e123fe33bc3558b6b07b2478a8ffd1f123fe46c40f781e5165247e490fc6ab079a0e941a5880b90161daa90ec33724370e4c1555219818a075290bc20104060e7a90ac4950b39484e3a083c70d361d82908c65f0d95483e033809100160382906c5b10dd61d328fed1fd07c51fbe44087eea4171004201859ca383470436652098d0e09ba903c5b1240b1a1c3a752038576480612b83bf073d47fe0f28a88a3fb46fc40451fb83be2daa8dac3b30d0e1b2443388690f2e1e34418887f236947e65448a01169a47de1e091f5826246b28f9c1e5167947c60f28b80a3df07540e883c1029147b615c8310a3d716c43a651e9827206d28f3c6170ccd1cbe2d883b50e661cbc36591c10e99479631184268d771f0c35cc8790f99039e35c85eb0d750396072801301cd0e9e27f84e107d20e9c0f28cef07961aac8f1c76b11161e5c43386cb0cbe2f5a1d3c5b509fe0fa41e58381074e0f7c5b58b81167a07ac0f786af151228043b591b1235a04c44458b29169a1e5c1d2834b100e0f8a1d3c4ff074e2e02405c89707c61e563ca880a874f13fc1d38b5c8fd71e543f543a789fe0fa41d383cb16d60d0c1f188070f2e222c8ef51e18d5a1c4c3b351df8d561c4c3b251cd8efe213c2ef43a78b6a13fc8e68a89074e2daa8eec86d112547361c091cd074a2daa8e6d1b1184a07bc1d191cca3b705a40d951d98ed6475e14991d59126474e43687e8a3a31aac3b551cf8d5e1daa8e6d1b1235a288c0988c0ea3970f743b951c98526219c3f3c88d0fcd471e0828022a38b143429a51c38d921d3c8e0c869237f220443f51bd80ce03823dcc88d0f7146ee44a87bf909a1efa8dcc88d111546de44588930f2e1e4443e8835236b1d3c2bc84dca36721e442751b1837a031c3dbc3c503a91e4e3c987b6a35f17cc2f183c90b8a46b40e9876102621c120e9c1bd0266074a8d6c1bd03a5) (ReplayFast.packedGroup 6 0x19049375399806e1474080840f02c2203c9cbc8790f5d4e561828224898b0ff402384c4a72703c407b8fe9257a3e629c8c299073d4e3e339868ea71b19a4337861909054e2e14f82a6a71317bc2f88022a70f0a240715351a6a220829c2c0f11fd14e0e00d800d019113162638424896f131425b859ca70305b40d9537f80b24d6a944c32306520e7a428c87b10a2177a3abc69d0d421d5c944537d8c2a4dee3208668a6f307fc11953778c864c662379318a6a714bc1788704a56b4d4c1b5463b83ee015c31d92b4a6eb19d43505373a3960e7a9b8c31d04654dbe1fa802d081d499e0d29266a6db4d1434e536b8da61d4437f536984be0e7a951d2a310214d9e016855ca6cb48dc33453638da61c7a9b0c6450cd14d7e0fb863d04494d7632287aca6b70fdc31c8543085d4d6629e8722a6730904318818d010e1e843cf8805109621743e986650d7e4ce4865535784fe09d41cf53558f9a20729a9c3f121a14d4642587d2a69f05fc0d4903b0a8a040499a534d8b1a132299cc1f7044a4ce41118303219e0a243239235269717cc35e5349863e433a9a3c69f268b17cc37f455d87ea183c28d840e8ab7156c2c5855ca68701e491253418a1a156299fc6d30c4617f299ec51d081d4cee998933302c147961fe91e4a6730c3499253378e7a1cdc85582f121994cd61fb842f02ba4cce991881ea66318e42a4842ea65f021c19ac84b0f3d0cce199838b06694cb601d8726a657016c0ec815ca50b07d494253298dfe0afc381532583ee4c92993c00d001205ca952c1f7047a088c9528086a64b18c40308224886f0ffc21b532390ca1ec2180c07308750bfe180838305fd4c862d9931f8b8e17523dac0790f694c7609985bf0a694c6e27f8708a6331864333417b8076023400980cc82ef05ec00a8176a62f07f40228210a62b0d5c1a98a38a3df04140a147098b661752381c7090bca1c0a353c01b017e47ba351c6a70bc61a8a989c5ad017212b4345826f262322143f1c86d0fc54c3e3b985da8fcb20343f2530d8c4e0862985c5270b394c2635584ef23694c1e33a86b4a38713f42d291c2a45b13bc916530581420322981c6d30e014c0636992ff8c461c0218cc5b70ee50c5618c8315073d295e97f8a5703ca282a8e1c6872385229698088a503ca226a980c1e303de23da97fc1e303de2dd297ec3df06594bd697992f4a5f704140ba52e5a5ce4b947d352f98bc24bde2f186b4a5d313bc97452f59ffa1cdc80052f38e7a1cec81052f189de44ac89786bf22594bbe414888110654bb697681e303e22d0a976ca3325d7079c4fc52e981b61abc80c52e78e7a1cec7e352e58e6e3eb2105d2e522fe1cec895403183ea00c4133820aa5cb1cf439b9130a5c71b4c91a52e1820a052296fc0a101bd1c9e05080cc8e471c8c2f68726a5bb28a40f18b30a5b74b5c96cca7703ce282a96bc1e303e22e7293ed27d03d227c40ef8a0aa5ab1ab493f52d38d5a4b4627c927ea59b038c12c80a1050d225e1fe85b30b6a10a22eed27b2599176e2ee85810bb5200e44b837f101a200a967c8910ff321dc3fc52cda59627bc0ef8a08a597078c0f48a9082570ff43139263025610a252ad2cb14aa07cc0f389fe94ab4b2c50481e514a94b2e0f181f103de2dca964c7210e3e0cac2ab52c7863e155a0eac1bd03a94b161ee86b4a5874b0c0f781e503d62782961d2c313ce077c4ff52c383c607a454352c18142032a95fc1c1037a032a95ec0a101c14aee100825900454ae63968d7ca56f18fc35952b5860e0892959c0170bf94ac6150864b0d6d452e39b873d22954abe32486b2a55b0fdc032842ea5570a9407352a985760e7a953c1ff0c9617f2952c6b90f310e1e1c3859ca54721ec3cd52a18d72215a94fc81b10f21e6294ec0150036038294dc6e91bed2bf657e81df17254a6636e839ea52f17f43a186d90b394a5658381df173921d631f86688f1f1e3c43a440d87ea1032949c87910354a460fa820a830b06440c2819b20694a3e1d7874aa51b18fc33352878e864a1a945c3f50c0a1164206528984ee0e7a943c6d50b394a161658607006a0832069c6fb0eb9033e067800b01a54a0e2dd841309954a0637b86f10bf91d963888764895b0ecc345874e895312a42bc84aca4ff16b434291c2a4fb27c40f18a92a4f707c40f681e713c11d7e2e0875e829b1d043ae875f0da618742fe4147828e00340a6527983fa00fc31282ef042d025e04b8009012949de0348094a4eb012c2114783800e1e0c3c05273814a12cc066443f80ee0ffc2a9864d087d49c6303820a8f5b07fc18d82328f131e243d6452b88e619ba292c5250a561672153c1ff0c8a08c2053c0a7054e037a937c6170cd149b632686d3063e1c92935c2c3073d49a61ff84730c8610f2882c73d0e6a44128c0c2bb065d44ce8c0912b0e6244ca8c0c73d0e6a4602933c10502f1408e93290230e7a400a932c7350e623ff23fdc8650ff5498e1fe81fd009a008a930c50d0b39497e30f84c30851497643d87a8a4b737546e9859ca4b3189c0268424902f212c40b47c590f61f1292bc6d30e49495623992538c8649323e5c107073d1e2e3c587ca815b0704056429d853a0a5c1cf484190ca2102928c0a901c110e61ff8438a49b0ffc21d522587fe4892924c2e50c4a1b5c38351dd803605ca41ad1dd1069)) (q (ReplayFast.packedGroup 6 0x1d043ad47598e821d6221ec3ff08790b1610182c48a2f100c28b421183fa08423b0c7410ec11ebe1da91ea884b0ff4212442187fa10823c1c0750f051eae32687fc8a8301d49ae430b80e24e2a11ac07904690bae1fe9258838f1704909405f80be01947f04103897a109204ec393071a0cba04ac09521820bac032909f0206027403481c700be3fa4046800b06130a7c07141c98a1a15520e3c09d0206069c9c6415b834e49da04ac09d012a1cf439887372156433c866855324d9046e173839e816301ac0ff829f046102769c68103013a389c9d2409da0ca0624832909f271a02c481d809d219102c603082eb0206027403681030162023204ec09500c20bac081920308e242ec1fa844100da07dc71181a92076040428e91f5006e203c40a887910ca1df43d787ab000e046c04c81c9038e02740708fe8813f01b44cc409d80c20764995809f013a056c2a08309061615fc1bf8801109102c6081804100764a8485d80b11f314a860818095004a010485d881b88ba206a933c64d2499480e03082eb020601b492680950c9a4e8a8fac03710354346324924ca19701b491250c9812a1cf499b90ab1c4a4342262c61f09893c7e1ef92029003213440042eb8206025432a82eb0e7a1cc439b90ab219e43340d493530902025a713c06b081d1f5640287d49c4b0fc41b64a3f847e4e5243dc5830aa9217624a84cc90770c4c1cf42eb812a430431781031c4e389481d938d08a21cc439b90cf219a434441d836b034e419451f83f11fd20d9417582e105660a8c9c8483b812a114431783f706060c7c8328545218e4ccc217436b87e20daa408c6470e3d1ed695086648f3f023400580e28f0707fc19591f4823f1e0c40e4103812a3c7c08f8241213e040c3cf47a983fe0c74327822e8f3f025478f811f0482427c12490ab081e4e8a119c1ff046608c4189829c8d4f170c353440f83fe4dc208fcf1f012a11a408f42d9910220ea08fcf1f05b2427c02b82d9213e103c9c6879f1e3e14f404a87310e6e433c86690d10aa61b4c832811f20764cdc9a990bb0c0a00b499c90c90c3a1d4438042d9881e1ed49c6411f831a1b4c04a8029273a0b64080879b0f420c0c43d8805246a20443d4885d219618b440d90bb023e432430086bf0cc9047e311936b0ea2146498082c7023d206e1fa86052679103e9c6879f0a7a3c7c04a90c107ee18bc02c842f103a206c43d887910221e6439b90cd273a40ec04a8731219e4d4c85d8605005a021c2b8840e8f3f4e3478f80950caa1cc439b90cf219a1b4c9d9909f03ee18c402b93b520ca0c7c92b92350c9a432c860848909ae3fa4037926720764e743cf884b0fa6088c3578be4a76b025439890cf0e6e43349d9909f00ae06349da939d010e40ec016935321754ed604a93b3213e18c43d0879f100a212c41187d3264a0c0c92b864d21824e4e1fb9392a767193c18e9256a50f4a1c2ce810d0a2d4ec614f92dea75f01e44cb53ad82121672985d34b0e3d14b6296930aa7570fd4207422583ee08929cac1f70c624e529d4c3c3073d4e9e30e936aa74b4e8c04a538da71a025216cc055273a0b64863538583fe4e123dac09503fe1ed418e93a38e62433a9cec02926914e4e2a2842ea71b1cf4855538586361ed29a9c6d30c464d4a9b8c64f26e14d96327871ea69f19dc2ce53498322021a99dc7510d394ad69518086a18f04040c181608ffb0ffc03b8553087910ee1ff806d0875025686380950f631104337479d803603a23c0c88d0ffa0dfa16cc7b110ca1e7204ac09505b201b478f807327090b6604a8051218e43041fb878105b201a4035806720ca427c7f4863d147e1514217881f10ca1ec40ec818902c60c0c95a466d8c8219b42f28720a66304040c1851d006e047a51fc1d9269d0b66863809505b201bc7f490c109ae432c41ec63f26c90b6616c90652182427c31e81f70f020fdc028883c85330a64072483d8a8a10bc410884b0fa620f4867830d044e43441448a1987e20aca41ec64127190b6678f810380e24e1204ad0c727263c7c29d8094816321fc1254095a7263c7c86390c107ee1e0441e8095011a11f40068025007a00ec85d903b1f321474058935d0206427c032863d085e207443d881105b2102c20790cd0936128c2ff90c90cd217ac34e875121a102c69c98f1f218e1e0441e808d007a40ec04a847d217641940c180b0907b431c9c98f1f0f0205fc0d38a19012211f441e4a19a7263c7c8638781034e05fc020883d816242ea3edc6d30e411e069ce90aa8a770ffc3218477087514de0ff87b485b30094020855d2175078601e808c82f314dc2c1853a820714f42a1934902f102c69c98f1f21820fdc83280630a8a040c0fb863d085e207443d88110f021ea40f0808d004a00f401d903b1f32040428e8007023602c420541e18a8a0fdc031842f103621e441e881d10f61ea40d4934f2076040401b851d023607842bb4103a18241942a28063218e4e4c78f83f7213e040c0ff8645046606a4181831d2076433c080933a849700cc080851d038a046a081d0c120ca151403190c727260ce41fb909f03fe19141198303063a433c2ad93311432207c125872d10ca1f6c86687b110da05843f9810302020b6481d82f1147d109e1fe8426a74316fc0e8539f8b2616342aa539d8e6a1cec86790cd2737) (ReplayFast.packedGroup 6 0x3ec8c3478ba72a417425f8fcd005e1174302880d265a206401f878b234e437494893a187e2098c15a539580ce00f4048808d088206a4996914122ce11f439e9190a65b019c51f93a123220c2c885809108ee11fc8bc93b7014247d4407840b20ba068c84a855b0a8a4e5419c8333060a2f3a205c0370a3a102c9d5849b0c264cb413d90dca74312fc9d093b7a726461a9d0d3a122f2019c9d1c47501214e8651f862f27424a4c4cb9095034e4e4251fc067011928668fa880e897f4e8c25f9187147e028401d8067012211049db90dd0c0e28648b3847122f218bc3328857276347d4184910a94334edc86e80670076024422093a3097e461c51f8a192762442c31580b0a76f019c01d809108824e8c25f9187014209ec06682150bc2105405891671432442a9d1c0a10076019c9d1808d21ba09ec98b80cd01924ed609883c1274b170c8d644bf814200ec03393a5011a4e8c86e827b262e03340648131078212fc8d653a380ce08ec9d153a580ce00ec9d28090a76300e4303866510b21f343e2840d2522126c131932ca74b0284033803b08ea11ec8bc9167274247d49d1d3b122154e86033880f101a417404693998e7a4e560d49140947f019c9ca4a198c6228649c9808d147e4e549424a3f90b2215c3e686b9101a41740d481a3228228fc84a53958d86467c15292dea72703ec7e64a19807e00f401d90dd20ba3f348668fed10321b0c3c5919f234e21941528a1922814e4639e9140a71b08ec11f90dd22824e1e93c93538e6e468a3fbc6310482088a164c79b0f321f1435c820d2522088c11283ab059209441e7837f0fee0c42950c05704824e728fac63d00ca1ae49c3822285530aa48fa4feda54243324cbc0632725017e9a989971fce017c04a933f1fd94e2e2a290609fb319e47ec537f85760be292bc64f04613fce12f85fc9fe31d4c3814fef8a5e10a27f0c5eb0d393f660518260932f017c03589969faf162c299444d8c7e21321b5c5c31ee9017e9a98fe1089a02542e6937f1fce017c9c58fe31fae0dac7ec8545031229c42ed83f1140e0794529436b86d63fac7f688750bca185c7f7872d10223fc21b5d38b1fc61cc47f8836b1fe53f5e31e844102fe069c0d48fd91fae1514217881f26462104863857706060c3428f8ff11fde495c3238feca7171cf439d87351fd63fbc9cd8ff0a6ff113423b806d1fd61cc44cd8ff0a5171274945436b863e0daa9b8c289055d4dae1f882b4a6bf07144f14a3f80c228fa964c2f10a614a961ee83f2a4ef19244cc52718b6614ca90cc5b5099111362268096a42704b408850cd806649c27f2c60f27553dd61dd91ac889b19bc999844d1eea00ec0bf92a5012a43349a98fd91fd63f9c317854500c610bc40f88410b9a48642bb8fe50a361cc439e8fef1fe24ecc7f150cda66611347ba803b02fe4a9404a90cd03524d4c7ec8fd71fd63f847f3863100ca15142e6842f103a207c3e68841101a48647f250cda6a6484c7f1444d812a113499980f5259142d638890b4889b02549a990cd089a3f9c7f686192519433603690cd24ed4d760358090a6ab19049b1535381ea02529a8d355085d4d1e2c685d4a67f01ac90152198aee1cdc28c9218a67b109421186230a694ce6861873d21514cde29791e4a66b2c541a38b5ca66701b421c4f759eea0252995c06d21994c4e24a80aca61b387c710859ca6174c8c003521d87be4872965c347069e2d22964cfe708863f92952c09524be00ec7ba52a189224a12943d2850c0a00dc42c87cd27554a163028664889b3fac2268fe6a4ef118c7f55275a6a23fa2938c49f251549b630f8424a4bf01a40485259a472204290cc4270c463fba909c73d1fd548262dc81d09eeb03d407d8f749fdb134c2688feca4070a848fac64b046147ae4398006a35f077c57550cf8ca210f2866c64308791d5e30e8756a193060c9cc50c1a4164a1a85dc64f259142ae0319334911b015c95248818c8e4c2a125c195049521e61d993128257013409548778e8a46ba436c3b32411040e1fe810290ab01c4048485380760232426c6150cd1212e1fe933e909307d4938484783e24b2a069c74101a520be2e19218841307d4104420f83ea083a106c1f50419072e0dc81ca88130fd4204440b87ea102a208c3f5082107760dd81dc844f07dc113422183ee0882217c3f7085d088e0fb8222901b11748fa47c1901a1f023ffc84d0ffd2016426882e8f4320143d0478790961e1a410c84b104120b6436882c8f4b21b43d2482590ee20923f8c8770fe11f6643b87d88f0b22043c2437f91020dfa414c8811051210e44688428feb22343fa477d90f21df22efc8550bbd211642985de8aff211c2bf4843908615fa3ffc8490afd1e16422857e86ff1ffc1bf40078f0a001a3bec77d000d1e1e3c38006a13f1d4430e9346a0cb17cc34f503b837a4e827f4c06526bd3e66229937e86030ffc1804e2383fa4c32018c60d00611d7e3a0875e90cb0914942480187fa49d23fec3fd24bd1eb603a87ac814f01c405347b7837a1eda088c1bf02211b7e3a186de84c30804130423183fe08c2117c1ff045d12662008498839f06f40e741d1837a07420ebc1bd03ad08660fe8218842f07f410b421383fa084a10ac1fd042908b60ff822c88470ff4211442987fa10a233ec7450cf91d763a0875c8eb7))) (q (q (ReplayFast.packedGroup 6 0x16412588230f420ba401a9191005e3dac015802d005243748b3905d0c4e12f4214852f26a54cde30c847902054a7e02593368207011c0815253895647d6416857e9f9b186c76dc2ed042d113e166844e942f01dc92946118d62088a227c61104190ba60ce8086854703dc7e64035806a09fe1748fcc84c3124c33e418385760cc201ac02f1ed600d4012802b04c2437201ad3bb142e092c8cf802f1ed600d4885863704fe1e640438441030645e432183010cd640a430d828b21ba3b6c111427fa33e18dc1519141142e092c35c939504464254144828b055e40a413d827f00de4b3201ac44f233e0c2c81484d70069285e0178f6b00ae014c885830b20510a8e22787b12776092c8cf802f1ed64a7c82e802923ea287450a847908e6459c8bc851d00b218d450b808702f21e6430b86b90cd2191435782a2a3eb4a7c0178f6b20ba00a422793bb0496467c0d6852b0cde15048bc84412216016426b808720521e64050806f23e94a7e8f593bb04960ad494f8a1303ca27d294fc02f1ed609ec86e802b034a42540178f6b00aa113c9dd824b233e14ac3379179088218d4043929f132d4eee017819d1ed53b6e0178f6b00561f4c19a80870882060c76d9178830700bc7b581830892011c8b34edb805e3dac32183012771113e0178f6b01fa461a18bc64308de479a189c4d1233d0a8e111910a8497467c0178f6b1db63b641258009054646441748fcd008a437411c824322164504322823307d609fc15a42e9805e03dc7b542a38012002c0178f6b0482091c88590dd008a3f34151917909ae0c2481442a3805e3dac18983168497467c1258fcd005e3dac174917905460c5e075902885470c4c1519190862701cc0178f6b0482442c14f82318ca208c2174c02f1ed63b6c76c84d720520a8c8c882410492091c885914121ba01c414f822d04620c4c18b85e1042e085417482df84e60e7a151c02f1ed63b6c76c830b221608e411e90dd2282186c10b821504f209cc16f839f05460f941594183805e3dac220844f0892060a125c02f1ed6092c86e82392216091c8c8802f1ed60c2c9dcc0f120514e8e26b9028849700bc7b593b92282092c885824127454ee60178f6b04924e8e8c8826184f61f1a125cedb1db2092c13d8215262e17842f182df04660a74009822f04c20c5c1cf424b85d2092a9ccc037059608329cac061060a08929c9c625042d4e3615d83df06614e1e2c08558a61704e48e24a1982ce0442049c069034e024a3e3c61b04291e7e2d985330f13162c2ea42838a3a4eaa125c2830421060e8c391670c32040a058c627042d00d62959178805f00d4885933f233e02c4814802f0f3d0586020847b012102ce3138214805f00d4885933f233e01ac0589029005e3f3401d809108ea13548c3402f806a442c29b830300d602cc82e80b12052026c017818308ea433c04880970a7a010401f817f02da459c86e909507ea07d402d8101261605820c1c0b12052461c1258035816240a401a9191030611fc23b8788897f09ec10a4183830601a40588a192051060e01a9191212a12fc059905d030604043e380b1205218f4996c54503b242aa01ad38d0069047e080809b005e047a432c069034e023208fc3f7023e265a01ad391016240a4059905d006a4e1c86e403580ba00d499688651092450413191eb05694cb631887c30d72088c144873d056645048f5c3f1234d1e263c49178a19300fc10847c788821f1c8c8845108ba45e48b3806d008202423e3c441016240a43e39167088a45e40368a19812200ec0768fcc903300dc1fa810123d64cc23e3c441016240a430c93b7251a01b48cf879f89ae45e2059c03d016642543c5c069034602323c4c4d3230d02ce0a7803d016240a40ec80b3230e1e248bc855b0a8a1e2c8c8847f26ba025c88581a922820ccc1828b628f171e248bc8545029e156c058902903b206249cc8a068f1302cc8c3803d00da4e8a29dc06d08ee024225fd179081701b429d424ba2164cfc26a919e816702c407a90288163019c0589167276e464425f88191f9902c6033878908821f1c8a080b1221602cc04681a9034e417484a840b103a1e2c40a887304963f3425f919108ee45e431e89968f171f1c8a08067016602340d4905d0a3a00dc3c48441101a4eac8c886130f164372205c7c72282019c059808d034e42540d4905d0f1211043e6925d0816092c7e640b38162442c3c480b300ce002c01f90dd0476464423b847f22f2461c26880e3054a467a058c7c722821e242208067061602c414f91910ca208b4302917906060c6c84a879f00c60fd40d4905d0a8a43223e3c0b30f8e43743c59191047e442c14f80e48f1700fc3c4847f0c36461c10a827b27251e2605980670122009401f803d0076437482e8fcd0c261e243c591410f8f091411b91910616442a3c5c15b212a1474125887f27551e26033845d2322115c222918724aa45e2059c067272a41743c591910616442c9db9167006e1474996800b007e00ec86e8fcd0c26286404b817f01664504165820d0f8e104643981c5024102ce309851d006e0fd40fb815b212a0404030824b0f4e1e24439877d0f92205494880b308212866033844108ee4eac50c9178a65b019c048844126594ede020847d01211e2e03384bf1f9a1cf48a0878b22ce2066020809108f6) (ReplayFast.packedGroup 6 0x50ec3a486710dd22d34a1ed3e916f550ee27c888510d6503458a541f8d22478c5bd941f170650e42b58b7ea8731dbc635541f8d222de48f18b7b0b4e507c5a686ef075e1d34442886b162a2e049fc84f92819507e1dc8361026206d40e7941b835e00ec92f485583c621540f28a4f19da507c2dc869123c633a4a0d94378ac233aaa1ac3d9282550ce43e91b928630f648e8542f85760bf2a0bc70b282d50b630f8426a8571ffc44351fd875247f43a654298572509e3779410a59f1aac9234805900a1292188c71906224b3c3b454238b72508aa12c65f27c5508e3db91ad008602f4091802299db079c6765411875e50423dec3d102b21c540ee83110ff21ef2a10c64b045d507e0ef8ad8a83b16e48d653e38e261da49f1873ea837171ca0cc5010ba9505e0b68558a82b144408854138e221da2a08c2d70fe2220c3a6540d8cbe1b329fed1c10e9146be0f391ae9a23195c2e282810fbd31a609882fc95d713e49fe4855855a503442a83d903be079c5758be318d21a4432f86ad1a221dac27c9230a81f14342ab540d90aa502a187c21d061d502e0f38d20a8130ae4389821d061e1fe454fc89127ad215642a8a9f1577077c5764a9f87b2474455d86ad153d2aee15681df1575501e0ef8aeea80b4d1c2664a9f912621ac0ef8a9f2313197c27786ca94b704e417e485590aa296a7b8c7131e7f197c39f4d258d5a491a42ac5b9077246b40989167025e1a440e982ad04f62154635c5010bb5314e6518d251a361bbc5f2866f0e0647ac8cd914d21c6091c0d48f7090ab1dbc1f8866f0e06314c68d8be523d631ac69286e9227242cc06b82470476400479f885521e1314e3b7870318a632963818ca51a3a2f9c687c34f0dda197c89c4c5387b2314c06b86ad0ed6223c44991bf23a60a4c1b88d0f0dd21bac64e4d0f8e961d3434285a91a1d314e6298bb30cbe1bac1a7913894b70ee40f18a61055a28b40ef81e707aa27a452f869122ce16e452d82810d5a46243b7876b14c6223c2d68685237e50128c4ca6114b613e43ef8a630d0a14048c454058ce21d2451d86e927d22972a01c5a90ce150061788702a7ff01dc8f953fd8d0a491e923876aa7f707940f78a00a7f32e043428b78a7ef0f5c1ec8b3ca7eb20d426c53f3891e4fba9f8c6b10ed548863889220976f1ac45db53ef8ed620d426e53ed8b521ba43a644ab891e12aa9f5c6e90f5d4fa609f91aca7cf1c4c8d44ac18d622b02585c68b16154f96906874ca7c71e3c44853e1a41a4f5a9efc7ff11294f762dc8f74a7b71c643b453d9a3724f5e1e987130ed14f562c58530a7a7171c2eb53d18232072a9e7c5b30bad1fae3f58836a797193421d4805900a221a9e3c62504254f1624c859ca75314d429893a3809649b29c8c61d0e024cae2f9869ca3d72f941a78ca2a38f012410851a387b207743b4814f0e160cc28c8c79109b545e630d8212a2cf16e4397443980ee10e28a0c3db06be0fca41dc3df10760aaa885c61b21bb00fc10a50c188ee4caa84ac5830a5243020e6c043029606f40e6859ca0bb474c1494fcd80de471a7b5c63d044520e638286ff05764ea240dc8430f3b20e429142a3820e0b1201ac06f0f3a05f2017c03527460a949d1881b00e600bc7b580e301420a8a40dd05d005e3dac40d90dd00564f1c84a87c32522098c01a8fcd274542568bc803527460aa4885863d005e3dac02b93c72795417640d90dd0c0e464401a85ff10e93f3615282ae903700d40178f6b212a206c22090d122f211548c8863f0c3619aa40dc81b20ba4d248d1802f1ed600d49d182a92216015c8f59179212a43447e6873723213f3602493c7005e3dac2378fcd22ce45049a9c02d03424a8e95a855c903747ac8bc80350c924d4c8b3881b2322186c334481b805e3dac01a93a30552442c02b93c7005300a49ce92a310354d4e84a91eb22f200d4868804d0c4e11bc10b91910e6e468c1779390a3d700d48f593c49fcb14847f251eba3d641749a49352a3d747ac01a93a30552442c31e802f1ed6015c9e38029010e1e649e5c6b904460a2407351eb805e3dac8f5819b228147ae0178f6b23d60bb40c8905ca3d705fc8f5836ca7931e442bf5095806a4e8c154910b00e645e431e802f1ed6015c9e3806f212a4f248c8845527961f4c11193cd851203929e5c821132d4f2630d887500694f1e9d18035005e3dac154910b04724f1c86e42a980e20aa29e3c035005e3dac12093c5a322186c43a53c3858e08329e0c5f30e094efe3c087dd04dd4d2e2f6934aa77b00a422f8282a777011410a53b987d20e7a9d8c473142d4e8e01793b91ed504ae313812aa74301247e653998dae0b129a4c0490c4a0bdc10b51a7808e108a8cfc627009a10a28c3c02d010d40a608485168f4317cc2f1870484ff0a7c157424b85de085a095c04d084d00d613f8035232200bc7b58469025645e4125802f01e23daa189c28b0fed092e8148073257904ae0958025008e0114021916721ba4174125802f1ed60164189833526910c4e01a9191234e181412587c9273221249d091408257467c9d1919f006a4644316802f1ed6028418991870f424ec4015802d005243748b3905d097a4b04095806f132e42529d8c7a1014200bc7b58059233e00d48c8862d049606744cb8087212a1e6403793b08f430c4c8c3802f1ed6)) (q (ReplayFast.packedGroup 6 0x2d361ec80d909de2d32567caef159e501a577c3bd0ede4502567c35f0776074c2dc91ad228204c43b7866f194912b63ca80a70f722abc25681df159e0eec0e985b922ce46b466380af026232145778b7b1999301e06b944105261f9c3ee4b7b8ede2b9c5748a5e95df0eac34385a90e9e22143f18271040e2f22256c6ab09592ba626085da895b029c3ca87b9155e301c06c84ac95cf0ef43ef44ad83be12b44478b7c895b46fc57485c716f6167c2dc85b50b6e2bbc2568ae696f70f642eb85d50ede13845be924711261a1c4358b7a95d346fc3f78b1518ce2ba41dd81d30b7246b468b81130262327c1d582b9181e1dbc9f68d1e981f0eac1ee83f306722f8410382d2980f1e5405387b9155e094406b83d90526474c4498b7c955f077c55783bb03a616e48d68c2b0262303c1ec8c332282407460e83dd180e035c3568b1527a630b258ac3d90e322c52619c76f186650cca01501da2820fcc60e8339174a1bb4a124f71876e0d841f94b83912650c25c0c65f232d2dfe84681d920392df61ec876a96f7138412a86c90d1234525b5c3d5239d2d761d58207069e0b725a6c6ab236e474259ec131039d2ca634284f5248d298e310821494c303743f5c2930fd6137252fc76f0eba1f7c4f4c61d27821a823dcc795014e29844f481e30f7129763b787de947716b43a74a2d8f1a09ba511c7130572200c3b447b98f72079c52f47b994460eec2dc91670f72298c3b787df0bb6130428047b9a2ce02bc1dd85b907661a1c51d88850fc651043dc8a2c948f1b6c1514a3b8e964fb43758a5d27d228ea3dcc3dd0d0e0ecc43e88850f7246e43f1886b27ae09c45238a15040e503451d80f506b60aec8d149e993d21e5258ac1590eda2a7e8dd81dc94c329840f187948f031e043ee826a8fc30eac15c833b040e0b4c3f082709513188410949e983c6077c4f447958f2a2e0216ac2d527b21fb2500c5b327a51e560538b29167a2e0c3ca8b6b15120ce499a8b4d06c20d6c7b88a0116ba2c545bf8713153e1e3c79f86e90ad22dec5be85b3287b0fc49e9533586721a1c1d986eb0e96220c44287f10fc62c548fcc20704d60dec16a4f718f2a2dac544836128852de61dd83f295132cf45c18b15014e2ca434383b30f2a2dac8fc8b4d076e2de43a792070b3e16a4a1e8a8896f31e545b580a716522cf45c18b1523f22d341db83b31106221c3c7879316f22a242d880b51202072c102811305f20bfc15d86e116ba4cd47b84b79910a1f8c43e91b90f2a2dac0538b29167a2e0c5bc886d254b0ddc8e851f98d0e0ecc1038901151247e444287e304e22de605780b90efe2de28fcc6eb251d240634383b3240e02d4480505da48e224c07a905c967b029c59491f907622a241d58b4d0b8a1e545b583bd235a2cf4a228b7e967b0ef43b7875d05e24a9459e51f98f2a2dac8fc876f16fe07c450083bd03da2a240e99446a7f7084c911c6250c421d828fcc79516d60ef4a2593fb16fe07c4500914116ba170491181ed23f1488ea25879516d60ef45c085c10eba1b841e9833f24464f8a9fdd44b0f2a2dac1de875f0b8219fc05393fb167b2e0459e86b1162a19bc32f80e7232d4fee5b58b81077a1d743708b2907ba0fcc58a866f0cbe51343f793fb1402025c0408f68a89b21a4a0684e10bb5512e3ca944516fe50e45b5544984e21f8416e5445a88a511e2b58b7aa88b1e545b583bd03da2a240e9944383e22802a20c25104dd4fee19c914106c22d745a68b150572081c16a4795814e4fec0f5817f03e62a245bf85b923f20d2c3ca543f87921f7aa1dc4ef283f1a1c42a53f98b5a12b23cacb29074a1e529fbc3c903a54b3e1d2888910120f8c1bb837504de0b5c3f0c7f10fc122263c687ef11112406988827091fb171c2ec488984de0dec16b48818c3a4dd242ac3cd259d0aa61f188072372504a053c0a727f6029c42a817f055207ac0f98a8916fe16e48fc83a306721e561e6880b17010aa642a82a917060f1c0538b8102fe240447e81eb03e62a245bf91e30b72508c5bd91f9235a0e8c1a586ed02260f341f18807101246e43f387ef05ae0dec15b82b916ba05a43a48b3d0d5a0a3c3b3821b0e160cca3a4c22925f90aa642a817f014e0ea40f581f315122dfc1e2869123c616e45bc8b7b23f246b42d686e9069619c4089888928221e541ba83e2814f21543a48a89014e07b45bf40a790aa1d245448b6b0772029c5c1876f0b6e2e043ef867f0d362de41548b5d228207a450042a9855a2cf435693f70e261d9c449886b09f21b22053c85516d62e041568b3d0d5a2c543a48a8903d228043a383b90cde197c9fc83f107d2507c5ae80a705520b7c15d82c3169a1bac1a7913925f21c0216fc32d065e05b444042a99d8a3b0c89b9101069e08dc5a690d505760b7a053c85516d60ab458a8b3d17021ab4337865f07e2507c5ae83e90e922a240f48a0107720aa41a78b4d057650ec7628ec326ae0e7c7e280a701da407aa1dd203267e476a154d13705524cfc7fe80f11e71507e181821d068e43aca109136a7f32cf458a914116ba4cd4389821d227a46743d491068e9321545b5941f14021d242dc81f116fd1d2642a941f140207c45bf8749055a2cf45c086ad07721a445bc84f927ee4fe46888b82a7f32e049fc92468e930ee43488b790ede2e0c5c093f90b5a) (q (ReplayFast.packedGroup 6 0x6fc2c885890b2e07041648e2d24c601343138ed11be2009ca12824900e201d47388dcf1c16155c1258545023e3b5429a851f1365009e1528eb300ba11ec6ba8ed11be2065c1648e2d0c4e01340e081bf24c6009c2368e9f00b211e475f862f0882021c3cc86b92526465c4cb87370a7a382c76a80751ca63fa4181824b036a05da768c2c91c5a01341528eb300ba11e475f81bf037a1cdc76a852f20750b261528eb300ba11ec6ba8027059237c402582a51d66017423d8d75004e11e475f8ed121a31cdc76a4ed1859237c41528eb300ba11e475f81bf037a14bc0a582f112671cf473842c9854a3acc02e847b1aea11e475f82470c0e11b474f80590c5e11040db939d0f321cdc39e873125263b547388ed9232e265c29e82c92766394a02ec05d014e24cc6e7807300ce4342499ced11d120a94759893301da36828d1c9331b41434674f84531ae93b460538ed108be35d2768c05d00da111474f405d80ba36841d380ed1b9d11261d38dce80bb112475f82a51d6624cc744805d007635d422ac461014d01762248ebf054a3acc22a8e9f21a23b4431683ff12663a2430281bf037a070468e80c9289a008c18082631ca607f46e78e2d00ba0a2c01c823b23451aee35d929088ab112475f8455014d24ce023893288ab0a947598455088e35d4744803b126712f495f4449854a3acc92a89331d3e35d422482a51d6624cc6ba8da1074e03ac6e74449a66e3a2422480a6a80f0aac15749338b36162436193b7099e1402361c03b01210a961528dcf288a24cca038da1008e1b0c238806d286d1b0e15286c31b9d51360df81c103fe01e401153198076032a499c4e10b12166c26482a51b9e501c6d092bf00761b0e0798d74854b513471694071b4213842cd85890382513c131893300e61b0c06f8e8909920a24152829f0072184c95f8ed11ca600ec31b8d750472015c8d1d1a3252124ce9558e9f09a23b42361d4071b42011c1fe944d1c5a06fc0e0807301be008c68e82a5053e3b4472993191d7e08ec3618932a89f166c0de85890382033c064804709915136a038da1008a512e0de81c104f60322a23c6430cd1501ea0380f91ae903a614f80e8a80f03bca038dcea3af06fc0e091d6a88b134c74f54438496085ca1fc2ed0a6950de68e924ca84b394c1208ebea8171804120866481d3070403880e8a80f019c1d353d98b620ed43a753c19a4601b473f423180f208c29c4c5910b2e4cd603c8651270a26642078558a59338c41238ec28cd71854335524596c6035c62c4e7f9cfe11749224e7f9cfe11447425245888a3a6a691c61f008211ec69151f988fe19ba8f5c1bf03820ff40208022a3af07f401f8022a36f49042ac41b182da06c28d7c6ab24b5386e70d869ea3471aec111519780b210ba865c1bf037a01240a2503b85ee052a80ec1bf037a16242cb81452592050a71ac31d0e41348e25d84249a3f08f40d080869a3b06fc0e093889a371c4c1124d198e5a38d2678ccf1009a01046ad4cf19aca00fc70e40d38b7a0f0c06944ad83e612b2677c2ef042533b630f861d0a6133ae32b804318a52bb628685328df3168c25546f38de61be42fe427184a2036c1384a4f8bda178438247958916120c321899884e30f5c35891d884db09c41b8826c895b07b40f38a86814f2bb425680a70f2a078c5274ce98dd64692673c3c90eb92a7e1ec8a9e814f12b43ca80a703ca33b2661c5c5287d314e2e28c52993f4ca417c42dda48a0b72615c8830fe22d72612c62504312cf62e28c2a955f04cc81d488987822cf2053c889095a1e540538aaf15da3092647c50b108530ce3438b4c984b30946308c8f07560f646198cf10dd6339c43e91b927ae1da4661870b0e22327c6754ce78e961a1c6774c338b720f240e98c33263e33ac2b08ce89867195c1e48c330a0133362dc85d6998f1c2c1974ca5826614ca651c16b0365327e0b6855b0366432c1994c858d12319e272885491131e542568889155e31862dc91f6985704c46294889895a1e540538c2b03ca2222629c3c923591f8605787e0985f0f2461786569113323c2db8aaf079246b40e9812f19d2222498f9436911333bc1e486571866339c27085b707b21bb48d68113015e06f461283ab0e820ce439380cd0d12028c9238d2511121aa4630888f10761da43898cc298670954617c4c10ebd30ae19c8aed095a029c6128c8f19e22f5c6778b7b8dd60ecc343874b110622143f887e323f12bb60f2879495b3171c567c7730bad2aee15c87bd81b21ef2557c1df03ca2b623dcc6eb0dda3472256c795095a1ee41dd8aba8f731e540ef87b9095a2bb23fac2b90f791fb63fa87ec94bb16dc52e47f38d62475c3b647b9814e1e543dc84ad2816074c2dc9167235a04bc09882110fe60fc45bd8c528fe716e48d68131025e08440899167015e074c6188be523d6346c65183ab0dda081c5ae90b30fe61c0c3f18c2b14b908be327822e90f3094443c41118a2a0442256c7b90f2a029c25691af07762abc0f38d230b8a195c8d68131194230bc98b8ace985b0f741574c2b8cfe09c2567cbe3040e19bc1a7865f159e436a60ec207069e197c567c3f121592abe8d783bb03a6079c6178d190d0e0ecc9f6888510d613bca068be2895b1e543dc84ad155e2b3a607c03d01212abe05387950f722abc1d986870f2a) (ReplayFast.packedGroup 6 0x9c150862104fa084c16382c919de00a4026804902f20024022820500ba16442cb831b01d2103c2ac805b036e026c6e58db11bae36fc234810126cd06de70387311c21026e04d85471d963a4c6fc8605277a040643f9330813706dc0de809b03f207ec4a088d7121e0ec40ed8780813704046fc809b1b55040608087311bd9040604d87311b39026e029809b10323a1439b8e8e80b716442cb8559004a33c46aa8d4d1ab235446c083f526621474080809b00b6151c3d389b30ef90a86164805d1aea0a846b8805d061203a46a8430980ba0c2420787311b010c260048c591b6d0a8602e8d75119e0c2403c8e9b00e2192c26b82a125910c2602e8d75119e06f4184864b01d603cc6ce8eaf1a3b0a0426080ce863706fc2c8859700ea1e0c18d93850aaa05f2467c24700ba35d416488cf0012480c9648d1d2712387a68ec4d7061236d2467c24700ba35d416488cf07fa07fc0df81c1004601c432580eb18b23632467c4691aea16442cb9335090e029a164c05d1a3a233c1648dde919f35844678d709a3b017468e82050c4200a413e8049008a009410982c704fe364c6788d611aaa35346b88199101a36ee28e8411882220526c9cdbb1b2603ac6ce4d93849203ac6c94d1d9a3a35c46ae823f1ac136ee6e582491b75356e6f88d5b1aba08dc6b04c59837a070462c4ddb9cae08e47184dcf9c7608e47314d759bb635d46b8464b9b96091c6da42a18c960a849834d1d9a3a373a6f8cdf1048608f470a4df19c7e08e470c4ddf9cda091c70c42c984920b226c4c0f101ee36226edcddb1c9e08e47144ddb8482091c70a4dcf9cda090471f4dc39aa236de0768d4c9aeb357411d8d5a9a3b092411e8e4e919f09141248d5a859335c41218e2880bb35d4053805d059207fc03591eb244a39fa335c16d035d0b26322866a80bb35d468e8da100ba0b2433788ce9aeb34746d0805d0b2216246ba82c9119e11fc2ea8db7046e025428c8089074e03d46da4db78b1216442ea8e4b0a3202241d380f51b6d35d62c885891aea0ffc23a944d0baa022c28c4d759b42347499f806b0612017c6ba430983820c226bacd75048a372c74d84d71d8535d62cd85910b12165c9868db509ae38c268ec05d038234748de8dba9a3b01740de81c101da364c01d8c5985020322499c44d0555236e310828504290a960de82a4919f38a411b8e4e85930b24122823f1c290b2670c823b1c7d01762c885971aea069c62c805d03fe103c8f5855900be0b248678e7f014d0b260ff81bf037a07040458d1d00464de41af82a5854a23ec0f588be854b077c0f288ce80bf1914426405d9aea069c2c8859700ba017c30a8477236e430202fcc5900ba0ffc8eb8d75054a017c16484750d860e9c053845d089336740768dca8593475c0df85910b1207042ea82c9014e022c01184490b9a24ca224c1bd05d3236c0ef89128593115c22e8eae854b3164020811f88e2024202fc11f1c85017662c83a718b235d402e86150cde022c68e866880bb31646ba81a7035205fc02f844101160b2469180290b3616442c4859700ba37f46da8e29261a377c70a810103b2151431890aa80bb165c2c485330b22155c224805d1c9e38047238de10c5e0404996405d854a017411d811f1c0e14740ec8545171d0b260df81c10902498c174405f9aea069c2c885970aae31640df81c11b86029c73f8d2324c6017c152844b059131666ba8089014e35d40d3808900ce01ac0368c59001206a42c48597278239fc174942d24f214d26e1ce4f1c8e36ce22880a698b316442cb855707320e3c1ca8615089a490415583371b6631646db8e4709ae395a62ccdcf1b863aa4751828b061a151c62c4dcf8b22166c2c485971b9e3b8c92d830d0a9207645b14dcf89ae376c2a2830d0d6231626d9cdb31c06135c7064da1807e00a26bac5910b1235d40de92c29aeb0fc42eb851892670b2404a4519837a1772174c2e90592112426982a51c8d11266e5823b1b6d0ba62c8859b0b12165c04a930d09a636d2164ce4b04763aba152ce9b0476387a08fce1d04763a1202ecded0476377a014c27d14c5009e02e82a51d6600a46ba84751d3e11fc75f862f088206fc013880f2526265c3988e0b1db21cf40348e71063e069c0b9402780ba0a9475980291aea11fc75f80271d12047c7168613007211040df81bd27560a0c28c8df1007a05140d48932805300a474f805900fa009c744811f1c5a00e402e84410b22165c24382c91c16155c0c682e9010e08e4729830b01e2373a174c05d00fa00a401384871d3e3a24220879b0f321f3494993671f323b549aa8ed8859303c46e7806f074d00a60138e89023e38b401c805d08820a9475984731d7e091c16482e9005237c408f8e2d054a3acc02e84731d7e091c0138e890c2600e4220839d0b3606fc2c885970f361f343e293ab081a08344248519058e073405c8da08053047c71682a51d6601742398ebf048e009c744844100520b2602880530891047e08f803f1aea011407b8da0823f047c75f8ed10c36085c1778e710e6a0b22768c2a51d66017408f8ebf08fe35d42398e9f004e3a2430d84411daa4d9c40792931f320b269bd8ed8823f434408f8d7524f224ca125c6250495047e07b944b1b41009e1528eb323460a94759805d08da3a7c23d8d7500b211e475f862f0882))))) (q (q (q (ReplayFast.packedGroup 6 0x85a8a4d1fb16a90a56356914885230a541bb8290a44348848fd540b8c2e19a42f687009fd7090c7f554078b620464a1353f18bc21c029f4c10b058902c602680b0a7c7185c38046598cb20b5a9edc00d002a02329e0c04527254ef623a8556a77713bc91d53b382fa06b29cec3cd23a14e660048144a19f0f0c8678760a7130bf402482faa70b004c00480cca6db13bc9975369989630849a88baca6cf0f0c37d93558b7a1d829a8c65f1a3d4cfe01d935c909f213c6108bad0cbe0d1c68f532f8e2648ca925c4ef249531b620f814118d94cb62dd84cf0b2614e298ec6ab09de1a1c923530da44a00fc17c53078cbe4b263748d1ea57317b43344c37986e34d2959c06d012136ee2f786471b76008a950c68b1a694a46343926387a64072930c50d24bf104c636524f8c9e1c92913c3b30d0e21b4988874aa44b0be48688214a40b019c95e51eb8c421a7a3b6c7190ed921be3a293688fcb1f94437501d8d5640728f0c50d0b76104c29851cf8c2a19a48dec5eb0d3d46de2dd92609df73bec40c4235843a08d28d1c6e32399465e369923f0dfd453e10d832c934b26944d48022a29743449dd82f8a1a30be431282fc8fd70f5c06d86b109ce123c3f550cf85f618846fc4c6998d20e2c7b850ab8dc21d2a84ac03d028940ee35683d7203b13bc9234ff38c42493a7f7c3d7244d3fb61eb93f09ed71ab41eb8f6a9fcb0f5c35682929ed70a4c8e9889319493cb62dd84c89e5319343904f199e523c641228f2c9e6716042994f278b2a161c2994efb85e2314a77cc4f91a49391e429803b1c8d3b8e2e2865705021d8276fc0ad0b0a1d8276cc27b05f13b560b487489da30f3c8f04ecb816e3ec2763c38b07e5396e3208e5b0e413afe389914e9d670aec1964ea9811a214c01e81ce9d471bfc17d4e9f80d205ca725ce4b1e653a4e430868e9d1f3be477d82451df93a2673e8ecf0492361a73fc6410e4139c632e86ca9cc74c9c034808c9cbf145c2ce4e5b8bca19a211ac6b10ece224c8e982349ca701ac92b4e4f80d64de2723c013019508d63588e46845f08bc11a822d00ea156a725cf2704763da2723c0db052938de71b8ce29c870ea43a64e3f8d5a1b2271dc35d0cd538de601821d190138b62c185569c534f5c5e84e2380ce01bc0d64e1f8cba1b3270ec25d073d04860b5811d8866156a000c1210002047270ac5830b26133a708c4a3222938361c582f884b71d1412d839e9c17019c0484dcf818e373a703c1b524be06ba701c50d2639380604186630499375e37f82fc8f2f1e5c3474129825204ec0114dbf816e375a6c0c5bb1b0135e62909286986f28ec61b8d791b7d0e661c98385073236da6fec393070a0bea6fcc2fb05fa012410a4df1939e274c2fe4ded8d0e30da6f0c4ef2819377e2d6868b01724fe46edc8851baf20b42554dcf8b86075a6dfcd2927f230fa6ddc25d055536c68d68db103a936de90b8ff3073d36d602287c69b63010c0664dab83aa46b4021872681c70a842fe801f01c536761cf921704b617f26c9c0470851363e36c85fc813f122c04f84809b1b01ac1164d8586f60a3a6c0c413099135f65fa8bad1af316a490244ab89ce12aa287c50f0a61357627786c8897f011425f48db8782236a6adc68509f2470451dc6851475356614382570565355609883c103ad35461e091ac9a4b0f5c6924d4d8b26425268fc3d327c50e1e2e083868c97111c3254d198c62502a688c0571a3d33c622c8fec8d4f002c3534ca587ae473a37cc50d1949138e27186f896f70d3c5bd4c69878231a2677c3c71a21339e23492a08627015c1894283806e0a0a62cc3d327b50e3e036838e94bb01947b549b38c4a33ba4a0c45f26cd243e01b8fe491b716fc9f448d78e62452a417c1bd105d233e1dd81d2850b1884142440f85ce103a18dc623063502ce02680b290ff0ef452e48198b8a339a3fbc079219d1ed60268e22870f1d0425d84af070e1f7a3d3c1d519d6033209ec13d03ad1e061ec87688efb0f14a1144c38d361d7a142c045050a086225ac4b509861672325c02d0c0a18bc32580870f361e643e69293275615848cb464b8c5e00b430285710ad24d449d5441186e615fa207c10727310ec602b87f6871f11d4361431b80963fba18bc61d26d90c263da8222859300e430992908543006495941fba65e1f220dbc605081903a6236805d89760baa02dc04511b50096013805d004a016c02f80e91ab606dc6e7875103b70fc43b941b7a6fa016c02f80e9036e08e472d872d1cbd06de68c8e3681d34df407486a900be09f4014800907320e3c1d3940681d3113402f805b0c2a395c6ed8ee3047a09f473a8cef0e5a3b7a02dc61526c2017402d8d591aba18542c8838f072a165c9bd8559066e3604186854719be11343558d7880b7017402d80e91ab60406024802881d318540df85910b2e4dec0d280e9203a00240ba94470aa903a602e861501d1016e02e861500b603a69bd8d812572017418b866f089a35a423c8d7909a235b204dc04d0051016e2c485970a66016c02e86150cd217b437f87511b09016e02e861526f64ae46c04025804e017416482a10c4200a413e8049008a33bc012804d04260b1c02d809b1ae21cdc6be409b813637b46ce8ec71d0a065c28e860f08224ef204dc24108d2363c6f08e5b1c864d9c0cb8dba80b7) (ReplayFast.packedGroup 6 0xa4c3ad865710320ef43b1914118a6103c66181bd0e823f641cf83e505260ef43b19141284a1d6c32b80af198619fc40c8b3d119e08d43ee8a4f0fb6292c60b87e118ad292e19f8ebe8fbb308462d8c8b16ca1ab412883ab180d1d6e14983bd0ec6450411a94770fba292c57083dd1ee252243ad9495040e1c4c32f90db21ca4df486f4ae1877a1f74525914128ee2afc3f0c2510d5a0f4c3f04a4b8cfe509c344875f03be2e223eecab503be2cc23b1c2930ec633bc2ee4763852608d452583390ec620646618c530cae3bec370867f022602bc96e948d2916081c3ee4763852608d41de948115c238341de948115c25104525835b1fde1d6c32f820721b6437c80e844d0c2a43849bd876321c92b8633f94270d121d7c0f48a6894970ef41f983cb07b60f74a4285dd14961ab46618cef0cfe4b7412887e1a0ba3b4211ac293077a4b6c8a08ce107a62b841b08c010e261f84156823518fd1f8665e8c01077a4b6c8a08ce118964a546618c530cae19fc08987e095c30ef48a08ce107e60f7494a8b9d18fe330c6778657167a06ec33f8c4b015e32f412883ab05724efa3eec3ab28910b561d2880a852b0f64342901c85270a4c14a8d0b03ca2e7a14ac29505260b5448086910fba07941d48b890d564b423eec2d505262404348829516e633dc1ec84f9289a1f72383c61d0e0d0b56149829505aa07941e6931d166107462e1812f03a1240648081eb03ca2a42480cae103be2dca3eec6ab27e50b5661482d50d0e1aac27783770d9246d443480ed06771e3443642d5a63a30a214ac2931a1207945ce429385260ee4156829506720b5464083d7290e45041b08ce31806502465f42d5852a0a4c15682d515d631c43488bb506c20cec1d78c3718ae31a45e2433b9202302c19d86ad043a4b443ee8b88976b5214a2b8bb498e3177455f947706c21ab4a44821d0fba45245484aeb86be52142ee86ad07ae1a445758bb59712078c53443458dd6347a19dd47d18e10a5614982ad07720b541f983db052a2e7c6408e370d5a1f7214ac3b907e60f6c1e5838b055a0d1419d82950d2230dc5da8c6918ae04c476c888898d31ab410e87dd28ae2e225dacbb528ae2fb261bcc5b28ae334214ad489157e51dc1a382948fbb035c5be91d505210cee15683b907e60f2c1ed8345075e1f7434888cf12020ae4605833b052a31cc63885a90dde1a14a08914302260a040e74c0b976a4b4c5f6490198b64b4c66847dda9122afca3b833b052b087414a4345a90a522c2ee8a4b0d5a08743488295068a2bac5344295852a508487a429385aa4a44149833906be0d843ee8b9f1806338c65f81df0cbe2c2468f88cf28d11f769b483b30fba233c4808b7b19164c1c65849019c5248346be47dda9122deca4a4293a5220b543ee8c4d173e077c1ec8b09077645041f983dd19021ab412880d70526474c44994508fbb4a4416a87dd1662077c1ec8ab50776233c1f98c3f07ba302c35680d7194a223c44991bf23a6500c1498c1706e24ed49688c368fbb4a4416a89010fba0f747b883f316aa0eeca4947dd8d0e0ecca4b83bb07e60e2c3ee8c570262222463482f9015e42ac102948ea8ef2b540ef8b649203524416a8687058e0abc1ee83f307765224103947712020cec56a549787661f7455f5491a5220f6c8a08f7107765244a4acb552927077c5645491a52245041dd82d516f65222a47d31104d9522655381df16392afe5a181df157d4da660b86eb26d14a4616a92dd290e5224a45948f14964b749489486a91f0d6c5bd948d96aa078c520548b9436078c58e5489876617741dd83f307ba1f74a42548794f2078c5cf54859686078c5194a4b96ca078c525548389de1c449194a2d945a21a2706d2631c19510650d81e9154d3fbe52081e915911f7635686871fde1f74433944101f61b22a40ca2903d22ad2706cad503d2292a16ac2d507720ab496d9141252a520465e8361026222247b8827b1c19520663f8c0122963382a3fc16b00ce06ca8a5c33b07ae502216acc011a96312c96d92950776450467082d5197a0d8409888891ee20e2c8a542d5919e35041d982070dde0cec15c82d49b9f0f146e7547d8cbe356a09ec5bf078a030c09e5149a7c245223b6c3d30ed951ee600820718954cb69e38a89262e1ed48e3932ca8f31ba46584c2d985a0fcaa3bd143151242da3add3c715121d6a3a5c6870e9551d61d182d683a303140e852978c9a4a5aa39c25107560dfa3a5c6eb0e95516e358945aa8e3044c16b45c98b921672950cc5319d605222bdc57b0e9d34de6f68d37189a1a246a54deda5421a146f652a1a542312a261c3c7098551be1e3839e9ce321ac738546d8c461c128a7c6210d39037e00e801701bd0a361bd82b7229e0a32a35c5e30e0151a63768d42a8cf1b5c38054658086050aa31c6dd0a2a0b12a30c475011d517e2f885f70d65058e00d800d0195057e00d80ca8007058c001815ea8bb0ebc51d545b891e139c26e465982321962a2cc6b10d5631faa2bc6851df10c460aa8310a8ab0b0419854538c620892a28cc8119c63b446a5544f89de1362a26c0d916e5512e33f86e10ec1511e33f8ae6a88b190c2fe54378da6293c39047eb84a21faaa13c67f0d121d7c57a542587ae0f4c62d428f84360a3a188c3d30621386e30e8e1a9b7f36fc44254238c36)) (q (ReplayFast.packedGroup 6 0x198c0028d1a81d307f4a798d670c4e1ca46af81f7297619246bd858f07fe161c3a28599073a4a5c6c1862b08820134a228d7308c635bc07491eb1aee218433988450d9e35fc12587331ac547aea5d86491af60bac24d80b304c651146b980e91aee47ac9c754f388ba53caa7ac7391cd553cea22845f1ae61104875544583fa186ca2254f18e7a53be39b8e789af339bc7338e791bca1b146bc545b805a4a2a394c7450e860ffca2d432b8e86193c1958728a9db1d0c9b254eb87fe1d142cc839d0b1e161c0fe87311cc24a5c31287371cb93ca63a18f28a9d3338c6bf54e788c635baa72c7371d21538e39b8ea699c71d0c3a08ce2a6b31e649499359255953863a187411d561cac7538ce385de338aa6fc7430e3e1c8429e830324e9537639a8ecca9b71c447765275a4ea4ab2a22c7450e860ffca2254d98936535e022827b0e4d4dbe3a28599073a163c2c38e951d020ffc94b52b5a56a4dbaa6ac7430e821bfaa69c4d11dc1534613e8ea0a99f1ccc01747fb894610321acc63b0fa21fec183874106b20f843b98ecea99b03dc6cf427d8e8a1d0413e54cb8e8a4aba8f5c7450e821afc6bb827d84fa47aa8c3c461230d532622f8e869cff1d0c73f54c78aae1c8aa62c4511cd1530e75d87331cd524062568900a98339f43998eeca97f114422e8e80a97b178438f54bb8e8a1d0c0fe83fd0c4e17f2204c6090a36127420454b98e723b5aa5bc62f0c623922a5ac73d0e6239eaa59c6050c063a42a58c12b09fe467a9a7c3bd269d522e2d9948aa13701ac84d54af8c464712a56c3bb039d52ae1769316861318c418454a986da0cc2a53c54500055296016860b27554f0617793c09e1b06840cc8f0ca947147c5e054a186061ae47f4549f84f602ca6dac27b1b694ab631e92aca93b0254898904785a2411aa4dc1891e21083e01c820ea8f751ec65e4f2b846e3caaa4ccc410d1634aaa4bc1ed152551a62e3940e93e351a436140bb94d628ac05d89f09e47525c7918f3b046e3cbaa4bd497048608f48515497a15e08e487654958b7614c2a49c03d26b952468a190df046e44329ccc015273152361db838107e52ec63448bb0a91714c42c585d6a69f1dbc3ae51c58b664712676cced0d3a1d149a7431185720c4252dc2bb06ba296a405c3cd101510de3218436a9130e8c1a582a884c31a4c13054878d2e1bdc3b0480384a2200c6524bb587b207725b9cbb516e5084e1088213001217849bc4ee3878e3b8a325c0590c951a9e0de86a6a00b0f448024a5f8b6e297a511c3d31445521617d929f05f152061d9874ca8f331645ad40d1802600240684a19824a2862a3bc62308513c0e07e80f51e053d7e7af80f1203551c603a92fa887b01dc21e546980260024064545b8ca217f26c9c5c518a60bdca2644c7898e364aa28c7830aa951361e1876087030e2c1c082faa893006c00680cca88f04240a254418b8a1d827dfd055038a3efaa13c00d057a04b491252138a22484aa12c1292359286628a8a18a84305b4759442185d61084400862305fd50462e2865701421e9a9a2c87105f51a9630e93450d4937e66fc85ed0dfd502630b861b05f504ee09d8422a7e7158c9e8c56b171d4efe0f681e714f94df61e186f30ec14da60f881e713e904ee1e0813b008e073a72fc14524490afe15e8397057e397a983c5c309914bde29985350dfa109296ec0b714fd484e15e921294330af450c4d9d877e3672948c6f50a693846708912ca4170c6c17d51d58c3e10826c9c61f1b25327e1df8c9ea1d701b484dc03f01213c8605c80b515153c6679090a1213608ec1238f18a1433c84124823f1e31426e78d824121353c8679090a1046e090c78c50a1a1d608e479c4f21a15a428411e8f20a31b17b42f086fe9d4707f41018ea2a29315cc2b58a04a15715ac5ca4ea38bf617a4751505d8b9629526ebc2fd0da643446eb5025802a00240a5500582b207727f7c4f11c3d0aa61e682a89fd717e42f387048fdb1fb416b4fd99f4e0714824488190322204661426b8f1a09aa785c6ed1a3d3b662c4944700493afe2de92810eb93a3e43a863f25ed38de37094709c530ae4a394e0d83ca2d526c7c16904520cca6c2d317238e073a6bec323053933de0e9870499c718943804cd199a251a465f4cd18dd651e237cc5bf0df132062df81d498e3409439e900481c7037c0714c69922e07944c04c5b818604bc0e7484f864a213a62bc6ef02323c2a61bc03b258130a6005800901c1302e01f808c980f482c6c7859c976b3a3c1248fea96e73f8c7fe82471d1d2bae9e38a890eb12b8632f90ac9497197c1a790ac909f042c3af47e19a1207ac583475f8db60b123adc5031f810a4e06d945a846b0a4c3af8cc30cfe08d41e681e5203a2e7211ac293046a33bc3af45ab875a16aa11ac2930ebe08d46848c2907921d6c5b9876387b240723afc235120116ae2d593d08eb719fc344875f19ed08d614983bd046a1d8c8a0875b055a509467782ad077a450455f947729121ab43898ed11122224c3fc91d3061f08741a38d85061d1f761168d8d00ea06aa3adc293077a1d8c8a082350e8e1d6c0de88191986233c6758c530cae2cf4370861d184a103c3ee83dd10de0fcc3508a4f067206a442784c709821f6c334848b014e13ec04a87e119164d445e247e1840e46343898bd08fbb) (ReplayFast.packedGroup 6 0x1b043408ee50e1a4732325c4910c3611342ae8113059e132c3258f2729a9192e08985870e82165429c8eb90a421fec5fc868517ed1246226855d006e044c16784cb000a161c3a085950c96189429c87170c5e124475c852117f22fa4342928689234a2c2488d948e2f3ac4764849d0a422fa2325c44d0c16157401b82cf09960fdc00287450e861d040fe864b1d6212745f8892f125a10345f786810bfa203c360862b0d723b148e692a70c8e394476687171fd1192e22682cf0996192c24e89978d8a2fba325c62f089a182c2ae8037059e132c1fb80050e8a1d0c3a081fd097e192c6cd86bf094600cc75b8bf1125e24b440786810bfa4734323870d1d75192e305862f0cca21643e6928b0066366a226c2cf09961d143a0844d229e3ad2226c7b10aba044c79382cf085600142268655090214745ef444d8aba044c79382cf099610ac002844d177a14845ef84810f72265a226c49f17d2148476b94d3089a3b222aec5870b2a15749a485310c95365631786c525092ef676b805b1b5121ce13d817a8c9715749a482cf099610ac00287410c963ae45de8df51b3621cc2428d9490e74d2475c87411bee21cc75a4df78c361a3a6fac2cf00b6362c75a4d9597be1ba45f34d8b859e132c21580050e8212fc13d861b090a2f9c5ee868b17492ef6325855d00920b3c2658bbd1b3609ec5f9c21102f604c40674bbd8c960b3c265855d0f723ad49a48eb90e8221ce25187fb97e21ba45f4403380661fea3dcc7450e82453a325c55d0c96127424f88730f71265e30d84bf1b4521ce024861b097e00a46d147b9893e12749a487b910e64d2402d8e7329723b02439cd951b521ce46cf47b9a6920b3c21580050e82270c17686211dae1ee45de464b859e132c3258be88f734914242464b859e132c497800517ba10ac3a287430b1e16540fe84810c3617f432085550ac22faa2aec2cf099637ac3258f270aba2fa43a08bf119c64a6a325c49d093e37cc02d8d8a8abb0b3c2658deb0aba1d0c3a086ff059e37ac21580050e8a1d0c1c48741072e07f46fb82fd177a085c008803f0bfa1214268863f1be915761c485870e820e5c2ca86210c4a43446f98df70a7212745f48bf10dde2efa167c7b1059e53942ca85870a620b3c3dc855d08560014325887317e62f7c243803f248a1cdc3178df7101a203c949899710ca383a5f9c51b0a3a35fc9228df690e753c4167c7b90aba10ac002858f0b0e165474387b10a623b2428d8bdf090e21cc16793310aae38242a28bf2859f39bc7648389072e37bc17e82cf17811ee62ae94c51d0e10aca598487000a161c3a085950f6214c476487b90e76146c3968c9d1cde3b34176943ea98b52cc21587430b1e165439b87310f6235fc774824121763972a59c7b10aba161c2ca853129663a1c7648873297f1cec737533180d2068c60548738a36183c21580050b1e1d042ca92451bde0a0c40a8873297e155c704854526621bac69f54bf807e2192a59c5950b0e14c401f80050c5e52cc39b8e91297e265c707886529e152fe002881d0f9a0a0ca53cdf7248a1cf473c4e358e86193c71a543f9d0e37bc487880f0d724a4ca53862b0c9e191c7288ec500ca4ab429e943f0e45529e3a1871f0e4214f418e92ad1ca150fe18186b1044d2ef65f38bdf0dde2ef2922c03f05da06a49ed81488f6318943d851eb84963a1a76dc7410ee13816728870b07220e5c737832f047a0c1c5e94d518e8a4ac268dc27d1aed270e0248eda90bf09543b8455d90be186c1fb85870e82165413e88750cd24d8431586410aba1ec42988d510ce6346c70289c31d2a3ba4730851b128207dc6a291a3101d381630586091d21270e339858f0856165432085550c560fdc2a18f991386208438685de9aa33b5c396802e9a37186c42f827d10ea19a432086ab0ab918ee11e863a8abb00147468ed31dca00b43058f99103a1f342ae82831dc24d246fa4bb397ca1ab45d9485fa3f2186c42f8d7f0cd219043968d8290bf186c3d8c7430e824d2479386fe8d1f1d143a0869c800b1ec4002463d8b32161c13e8db5099d132e2cc85870996016c26440058d1e18f400288459ae6114c74e468f800a18f423484511ad518f6002803f0c7a508c058868f297e3a72347c0050c7a02c401f942304221a3c033827b108a111c6e680ed1b3d2116a5f8e868e57196c175463d8882025c002863d0e561ec474e472b8d1e01a40028e0500d639240338dc507220e5c3958339047e0c1419680d9162118f6228863c8e57001422085870b2a52fca62812b24f250fa31ec68f00ce163c034806b00a200142c387410f6237347288e090e560a2431e8e6f05da0d846a887730bae240231ec63d02fe0c1411387d126460764a53472b9c1239446e683910b1e1d141cb85950e561ad4159864706c20cdc766855f1cde152418392448e57373426b8ec48d1f00fc220809086b3118c2258e9c800b11041ac90eb0009196e2cc85870136527c266435988d25114a798e870b1e0ffc0fe85870e8a16641ce8627252e3b343948e5101620d643968ec886b30b1c9a482ef1bde39bc0cb823d06b1092e399872b1cce338c74840e98ce61afc3474005a88a35cc32d94451ae6539c07494f31ace52ec2c783ff03fa161c3a28599073a189c94b8d830e52357c220862b288a35cc8f5885f0d72))) (q (q (ReplayFast.packedGroup 6 0x1b8c6964053805203bc039805305163a741678d728517186ca228d6b08fe4a341458ea480a701cc13e8029000a014c7408e9d07ea182c30d83092742338c6f48ea7121e203c33483358c5618fc32086451d4a3aac72486730d9e07dc8e64309805239a418486410e6a3aaa184c0291cd2186c13e87450e8607f42fe83090c3600a4740863d097e24bc2518d988613186c014823d1c920c2c25f8dc501d63662029c073288a014c1848e6f047a3944a228231053e03c46e64309a88a01cc76781b78e82076a029c073288a3a1c077827d000a014c6718ec91d0e161c3a085950a62146c5ef8bf91d9e0fc45fb87770d0a13fc5f44053805a182ca2280051cde014c72880571a224d4c3cd8ec90f9a18949a48033050612fc7c14053a88a39bc00281fd04621ca414f86251b9a3b24029935280e700a403981b71d02532c74641b780e603bc0db8029061215743a2833486131d141848335859e4abc6bd41b780e600a40db8ea5005a00a400287451aa23924a5b83091cd21ccc75586470d6a0a240d0888c861300a467194e2836f01cc0db8ce329961cdc77042ed8482015c18441b780e6532c39e8e7680e703bc03982ed0a7218b413e86bf076214843e685df04fa1804014800503fa1a04124866510ae216c35c8335036e3a44312872926de18ec72241b78c0200140198005005a06dc24d824903422034688918700a6135c6d494d71bb1135e0fe86252692135a340ce671cf220349a48de48bbf03bc13e82ed00e614e41d885210f9a1ce44a08e668a4318b435f8601000a07f442c86651a32092472087290c4a53ba1d8c73d1ac501ce176853904fa1afc30080050bbe216442b87cd0d72338c29080731ace35fc019890f1a9e0ec46ab407399c61f3413e8601000a01cc1898e451cba00cc4878d911bc60ec613d94aa80e709f435487cd076218b43398601000a01cc0fb824100ae0894181868080e739146dc803300e64b7c6c843b18c0200141cd839105120aac1d88e45006600b46c894d9036d1a063e6827d0c0200143988ce31e523a5477483f5294a1b9442845df99c609f400287310e6e35fc7748d191c6a3972176c53904fa1afc3008029000a3a046b585df05da1f3442c8d191c9238d4a7042ed800a00cc6cc827b27824c5c75382ed121e37a22efc02d0c5a1afc30080051cd20924942885910b61f3419a8033036e366424d94d71b8a014c0cd91868a7300a416785390abb1cf47344539805249e4a71428b807e1aa4002839b0722426c7058e491b8a0aac14586d08a43163c2ca933489af1ca46f1427d805209f4a6844d3a56e3a9213ed445092209f4760449184fa1cdc3d88ed6859f11d4875424b84964dba077c0291d32511475880ef00523a64a228eb107fe1d142cc839d0b1e161c0fe8625252e338ca6140ef8e6e3ae2014c2cf099603bc3dc855d0052366c022821529ae372426b92371d6d00a616784cb0052124407784d31d621a0475c87b90aba3ad431783f7000a14848e382ed29e914863028033102e128c75c85870e8216546f585390a4230d44ce8d2d0d061b8c2ef455d84c6124416780ef09a63ac430280051d6a157475b86730d7e09ec6cd84a30e1b1e5c019455d81de0b3c2ae827b1b35157607782cf09a63ac4014842b0e8a4ac472682411ade15740768dc88d03181400287450c4a1ee425f8eb51b36128c019881310c21c3413180e91d6e4ac47268241047e1a02386c625042a26cc01f8e6b049235ba340cd6f24f239aa269c2cf0996186c347861b01de124416780050e8a1d0c0fe8eb509a63adc31a86730d0217f432086451d7639343868db51b351c360fb860b07ee00cc4079293239a1c3c956468181de0b3c75a84d31d6e19cc248860b0c36001400887c704c612fc6cd84a30066204c3558e9289a71d1495b40ef8e8a03bc95b84910d02127424f82cf09961ee46d194d709a63742340c0ef0d024aac2698dcc8d030b3c265842b000a1a040778d51059e132c3dc80290e821b1472a8edd047e076c73946bd89961ee2077c4d1059e124426586bd1d8a186c3dc8ed30c16001425f8da70066203c949861b097e369c2cc858f0b0e165438680ef24b51c3630d800506163964032935b26f63b9235ec49109a20b3c26587b91da6127421580050caa1b14340c4811a25192e13d8873042247dc067455d807e019c240809089230b3c74184d109a63a349558dc0889b1af47464029889a00a46cb805b1d1612446f38049059e132c13d8bf31b1500a6226855d1d0e12446f38049059e3a0c26580291d1612844cb455d889a0b3c26587450e82186c2ae869d1d151246167844d09961d143a08491229e3a2a248c2cf089a3a0c26580050e8212445f38bdd0d1612845d2827b1b2d1246226855d1d0e18bc00282cf1d0610ac24284910bc218943258e950d02537c72246819d223a1c0898e270e7235e2325c44d0aba47aa248c55d089a3a1c248824b1d29124622682cf1d061d143a181fd0c9617f432384908c970b3c2268e83099624bc25084bf1b2d157622682cf09961d143a1874103fa186c2ae8e950c8217f449c892f0d0a24d22aec005089a186c9b087130e2249d4722449189a23a32226c2cf09960fdc00287450e861d040fe855d006e113430584910c36192c24e8bf1125e24b420685fd101e18ac31f864117de) (ReplayFast.packedGroup 6 0x49c2176c0110032110404883fd07fe0c4c242844105d91216229846908be454a226c44508a23d221a0c5f50bde179c2fc8df113521a144ec43138bce17bc22083ff0682111418943b19346272434289cc8683179c2f7844107fa0ffc7a284510cce3d2219ac45d1ea50c4e22e86671ea50c2647288eb0bea179c46a869d0d0a00ba177c4010806173c2e8859c85db17bc2f3866685d70d74a1042cf8b6220149ec4001838a064c000428b8bc217ac350427d8c0e1992125c50d1e66503a0fbc6fb14b503ce1d986870b4a1d3a074c6630cba2c7a02ec05d180219745f1405d8cbe198c690403380724eaa014c5b7269d00160198005005252ec05880e91cd60bbc75c87370e5a0172074c7350e7a017675d86411d61001601480b100ba0bbc0fb80051db6014e33780f2800b00a402e80b105de4d24a5d800508f611e42368053005211e40fb8edb01d108c62a28e1283ef001401480b100ba4d2417781f705d611b423c847b29760e242c380530e6a1cf47668def1ae646b40cd81b50c9e527c7288d9f047a4d7a029cde51cde358c73494b50c9e3904673824100a507de2c7858701f309542eb40f39cfa03a639e8ece80bb00a402e86271386161c2ca8535296204ac23d8479233e12f407487410e6e1dc477540e9a99a35ca02ec02900ba04ac23c809ba9e2026a02ec02900ba11e407494ef1cdd03a6014805d08f253c407440ef9b06150c6b540e98e763b2202ec02901620e241cb82fd02720014175805d013603a4a5a8097000a03bc12481a1142903be01494bb0c9e191c0028d5f1a3635ec11f86bf17c903a63a0885f1cf9017601480b107120e5c17e81390166017404b94bb0c560014a22863f0c8219140748d631cd239cc73b8e7b1c820fdc3398f9903ee207473c86090d9e2142074c39707221904322832f01e603a40778bc9142a2ecc1a082ad17ad03ce2c785950aaa357c6c18d6b060e150c66440ef8c8a190411e87351cc1026ea5f8ec880e71cf4739404d88e24cca019c04d01de00cc014862707fa1d142cc839d0b1e161c0fe809b1d4239cca22929700e503be01980292976026c02680ef09a23b4a077ce730c7e191c039d4cf1d81013601484e10cb601348cf40538f3252849ac403380a6138401494bb0e5600cc23e94450c7e35ac2688d7a806713842c785870baa00a4270865b233e013403994bb0e821dc4019864729823b3a039c02909c2196c8cf872b00a6189c1fe87450b320e742c7858703fa4a5c238804d296a35ca029c07d09c200a4a5d872b0cb6467c02680730d8203a4244864900a503a631f86411dca1cd473b40738052138432d919f009a1cac03994bb0c4e0ff42c7858703fa03a4a22863f0baa00ca074c07d0e8a16641ce858f0b0e122439492971c0a3b32039c4e10b1e161c2ea8029293e00a42c3859900fa138432a86c50cfe1d04266919f009a1dc47448072809b00a4313804d0b0e1654a21407397de12846d740538d8a1b0476240338e821dc477384d11d5900a602984e1006601f4014944500e6122c9a1407380e600a4a22803300a6138426580f301f23734a6b8d9e80e709f4019805309c2132c00287450d8a18040398e4504823464176885705121ae407484a11b2e12fca6b85e11b820c4c22640e980525114019807d00a61384265800509162f72039c05304fa1b140148033000a516c3e688591a3253aa014c05309c2132c01480730f723a82039c0291d0201cc74e860500a61384019807d090a0fd426580050e8a1d0424e945b1a2a263c5ee880f049209047348e4919c64ac47538ea50ce618b48d14073806600a4740802d00a6001430d80ef1d42182c24e840d10262184039826301d221d475240e98d824e3a039c0291d02014c0778ea1093a00cc01680050c16103440786b90c360fd43a2874303fa45e43e380110bfa190432283351d563924753863b05de39a2019c073005251146b5910b04c63a0430d805309c2132c002874503fa1ee425f8ea11b32182c24e80331026218407486c109a503a63a28743271e3a9431f89ad0bf901ce029802900e635ac07480fb1b3103a601f805309c2132c2c3864a80e701cc24880e881df014c27086bc81d301cc02984e109961ee4760407387fe014c27084cb0e8a1d0c2c3859503fa01cc07480ef1d0e3b1424e86490bfa189476485310a3613842c785870baa173469440ef81de3a340fe87430e8a0ffc32485fd0c4a5392077c0ef00a6138426580f501f63754a6b8da681df014c24e86c503fa1d0c3a283ff0c9217f431280ee81d301cc1ff87450e8607f46b98d7b0c9217f431287371afd01ce02986730d8201cc6b98d670c0218b424e80e91a9e33c4866880f1026218434684d51aa6092c6af829f0461092e6b383f503ee08fc8e68d630dc653a2074c05309c2132ca6b84d51aa501ce03980e90c4a5394074862500a6127403986c101df014c27084cb0b2a161c2988d2b0a361474a5340e980e600fc10a827b005207f4125803f042a098c2c783ff03fa161c3a28599073a4a5c3008053093a03a44318817219a1cc46d64073807e014c3608673000a3a1c305849d00e6085425f82630e1a367a039c6251d92014c743849d0c160fd433984e1099600142c385950a62146c204899d101e01cc8e686370c661cec7288ecd1c4e39ba039c51b0e82)) (q (ReplayFast.packedGroup 6 0x4d6c29e831f1dd9014e02980551d5a056c76780330cb637ec0028e3d00c63a5c30984450506203c94980931b0e14742ca85870a6615041188e271c26152468b4093800a38f411c8f991cca38d4776406380220154756815b1d9e00cc029861924823bb431c865b1bf6001471e87450e86163c2ca85550a860cdc0318991103e17f499186451cca08e40328d870082024c709830d218d0cde0ad8ecf00aa3ab4229844b1b0e47e475e403382b63b3c02a80530b1e16540198e7f258e0c7a019c0550b1e16542aa8eed092200cc02a8ead0c22384c7768391072e1acc7328337061a2f3a308c03302b63b3c02a8ead00a6150473287131fd21f3c3e284530d1a361a248c15b1d9e14f4a6d831f8e8609f6320871e8067056c767803304fa3b9c31f853d0e86124213ec6ab17c900ce0ad8ecf00aa3ab40298be100663b9c31a806310461f541188e6500ca1842118c58f0b2a08c2031d2ad085e399403185411c2500ce0088be102b63b3c02a8ead00a6001471e87450e86163c3a085950c7e24ac5f391e70bfa3bac2ff86191d2e00cc40e92ad1cca08c62a08e350abd00ce01c87cd0f8a00cc377820c82b71b1402980051c7a056c11d82471cca389c6c3415b80aa3ab422880531c6a3994a6f85e102b61c8c181831f046249d20adc0551d5a1a047738451000a38f431780530b1e165429e8557255a056c13e802b1b0d1a0602a8ead0e86163c2ca86811cca42ec36246818d8a001471e823b08a21a0213ec0051c7a1d143a0881d10421f1442d884904fa098c35f869f1db9015602a8eed0b1e0e441cb85950d6e3a5c35e8e130ab2151c3fb8e65066e0c34664845d08be3b3c8608d868d7b01547768731142e3b3a35bc0550d6e190c35e46c58e623bb235ec6bd1dd91ade02a8eed0d6e1af63988ece8d6f1d143a186190542493202ac0a700aa3b3c32692670e8a1d0c03682a11b0e186422f8e9680ab193402a843b1b0d01563d58e1300a6001471e802b048e01540c68469010e1e6435c8e351e52399418194528d6700440ff87450e8611442228ecf1d2e191430c85fc8d1b001471e844b08a2111475e8ecf1d2e4cdc6918daf00623b72341c03d00d2068c04746818c8e537a32dc0051c7a196c73e8243046e361ca498e648cb7001471e865b1b0e091c3378ece8ce7116c053465b8352025a325c50d0a6119261c9838505f10616103826c8303061478381811e2118f631e8a130696284231ec35106aa2eea26ac4c728da1d821a0c35d271901ce37491a4802313540398341002115262a48eec83070f6c0c1455d86b646020c1c35b030513562ae807309aa004231dce4b0472091c883455d80e600442ae88cf03ce15ac486463387ae200a2aec0730aba0042316c1a70ab518261eb86b101b64fba2fcd20d27f117d624f8fc28bdf466c39891aa8bcf0dbc51d434183e60d022aec1ed03ce22fa26ac1e703e2227a1a0c1e711f5008615d9224803f1bac8a6401986b60fca008c2350bde260426a88df0c12233c4dc85f50bce008400c8011003e274c2ae89a509f218cc4ec85f90d3a0d0431646338bde260426a88df0c12233c1dd801f0b8a2cf43d38feb1dc515762f7898109aa237c30485e700224ed4348895f128e08641f8855c8bf3179c2fc870111b61bfa316c6e90a064612304c8b103c6245a300c70119d117be1f08c688bbf0d3c32f91368abb17e42f385ef0bea37c44988669040e292a0ebc3c903ad14e651d8685110a20b425445218ef208d226bc0d716e513560ef891689a716f429944d185760d6c1ed832c89231c7ca6d44038b22175a200c4011dee03c47bc440181ee03b478043ff81da03c477a43fd9dfe03dc7bb4309874e36246e142ef81b20bb6277901880e701cc2f385ef0cd10a962e3855480e7134c03985f50bce0ffc1fe848109fe0a9434e82ed061225cc4c68685004e17d42f786b30d56468476982ee861313fc270830909aa2152184c1e507521aac9688906854b01cc15282ed930e079448e42a58d5617d41fe83ff090217bc359874109c201cc00c801f054a0bbc070902f05da036447d42ed879a12443b58cc3112619fc9144073803e01cc00c830905da03842fa85e7080221fc1de867f0d420fcc15683cb18e2407448e80d712a11006176801f00e600642ed830901c213842fa85e70d3a1004638840309a2036448e440381b2241a200d1430e7a464a176c0730bb613fc269407385da0ffc1fe807304aa1002039c2ed07fe0ff403984018902029a039c76f0bea179c34e85ef09c2173c2e8807305de06f401384d508060ab435b8401123a077c47244d589c2277c26889b080e717442e7876f061201ca201c403135a1a2c4a444038d0a1a1c49e407389c217d42f3869d0bde006400f86b301c201cc200891d01b236f439e8dcc8803007c00c80e10802100c268890701b246ba268c6851246133624786ab07b20ec606c93ee80e701cc760430986120c4e1f885da8613179c1ff80110bf20ff400f83f107d6134c24384ff09a221941b0835f0352133439183130e0a00a41d891ad06110ec6266801f0b720c2698c83b111921c4c18443b1876202dc0ef8906876317d42f3869d07fe3f3c1d88fbd0a863f52269c2ed014d13461ff801900220ff40468486899b0ffc20184cb8b8e155a248c1eb03ca22fa189c3fd0806) (q (ReplayFast.packedGroup 6 0x17cc35048b789fe3cb2454c5bd115122c61e494409153185c30a875891470d7c391489f805a4ad2226c02d08be4a8a204c45308990cf622b840886230cf418848518b162142446c5b311f91b4610186d08f1700f43c5455d87b61572325c5b30c9507de1e181f68d1f185434748738b82521a107c613041d0e661c683988cef0df456b44b9897219da432c0051c2d218e0028e2e90c30014710485f800a38ca42dc0051c710f3e0028e3c861f0f3c187428d86ea0a3242cc64f1b7521561de8a5e8d670f0435942bf872a0afa3a5c3ab0e951fce1eb87f290a3165c6a6413b91b604ea422c33921410e661cd83988dbf0b0c36f40c78792071c34d80c71b9e4d246ac44c5898a075a40fc5110a652026160816525f9200e3a0946e8f7b037c3b947398bee17c496243cb8bee17c435a85e903fe17ec0fe87210cd20f2c38990e5222208ec8ce43cb92961ab45c042e9924e24a4356872127cd037e17480df10390ba606f82e90e72200c1ee83cb0b8a0ef42f485fb03ce07c4478891911361ab427e81d3167a491c33f87bc90070fa411a42e981be0ba40f681e711751ef6382876081bf037c1f088a501be1ef41f082b28f7b207c39c83df01be207c63083c903a6200c3de81e51211200e0f288f28f7b037c40f8c6110060f2442485b70ec219fc62981130cae02bc37681e5259e3b8c47740df903e1ce41e583c90b6e21443b7898310aa31840e9884912ae25d43b086ed0cfe23dc06f83df12ca0cfc15c8d1f0f7a19744bc80a7263e13fc40440df91ee17dc2f8894d01be1ad442280d720552156428876f1149214640f83c910322124452881f0e720f7467782ae8f631ec445948498bd217ec6308cf6908b260c356894c903f517c00b801d01c207fc100881f05560f743bb481f8eee21fc33f83ff0ec640ec478481d903a23dc0f98912903b079c0f2897c9027231435688e09013260c4b786ab09ca491a403c1a70ab11fee1b087fa877f0efc17c480386960d0c4aa44038b12100a3fdc20303fa0be409c8ea28fef1c242d993d483af17140eb47c78d0e4ff238bc6eb11e51c5638b86eb0e291ee60ca819d033e3c1a3d8c1e312311eae0ca819d03123c123cdc96f03de22a23bbc7770f3623da3d3c5b528091e6e0f588ba8efb1df40ef891f0f2f1a1c477477d91ce1a1c46143ff9232077c47043fd87fe0ff22e9c4ff0ba51dde0f281df11951dae27f85da8e9f517c1554739837a1d041e492168e67036c06c88f08e57003c00e80c9274a0332394c8a30dd622da38bc9630dda26fa38ac6e912b11c3e49280b511811c3637d930a8de71cd4396913e899f140c2828479099d1b962268f448dc7004c00480ca8d77056419f871507a247b2304c5a90f090986275842d09bd097e12f82608a1304148d6437d96ce0df40f28cc487c7185c438437d8a1233841f188cf19b2158466f85c706f914260f38b6686fb0df41f1ca4d03c62d9a1beccd90b7217541be8cd309fe15bc665437d8b721b8c6308c8d037a17542eb848f0c12308c1d58ddf19ca1d041e4876f19d6195c62981d3198a49cc0898cd9079a16741a586ed0b4e14241f188071012210c3f7837d28e9182635d860918b91aee35d82ad19891b8e27085d48d7707945b342258b8e3332015c02b0472015c35d82248da3190436d83588d9f022c04480228023028402180108d8b3c0c7af46bd8b8e072235bc047098e10a431187608cef19dc0528498802300447e646b380225092346c0111b391a06008937c8cb7004475f4129802204a2322c0111b6d0e6600883988c7f00443be46398022475a308c011236117f600886f28a9300448d9454180224aea248c01125010536008814c86b300442fe40238022008a19bc77104690cc65e881e716210cae0208422845b495c198822c861b001429e85430a8a38e41958dfe85071d0c2c78595217652d2118d20d0f01024e9e5855680ab163c2ca8f29298d00ce02a80330462024a133c703260214ca118c397000a1d0c1c487410e7a08c417c92ff000a0e5c1c482f90b0e1d042ca85330e0508c694f8e6702b711740534093806653c402a406380c6024c60886851831024e34586871955018e6568c1b0d12330202ac66f00aa029c6b988452992018c2328eb080ab025c01980551d6200147158e6f0712163c1c88587072e024c0d182f91bde46b42ea82cb0b9a32845648359038a1eac6cf8ecd267e394419783071915024e2c780a70066015475880051c5639bc1c48587072e024c74385d5035e173494f82fb1d920b3427d8cbc8127115c7584055800a0e241cb8093299601b4762815b00aa0be409a809082b701b40028e2b1cde0b2c6078dee82072d9c3438b6880ab0e242c385950206068c6f791ad00aa3a1c299851d0d5632ca081cc0f035d024e74e80051c5639bc1c48587072e165404981a305f237bc8d682cb00aa3a1c29984450a3a327202acdef000a38ac1cd83890082348c02a8ec1097a367c14381c504ce2ab2049ce9d000a38ac73783890b1e0e441cb85951c12155c0d780a70a8a00f4222935d1d0e0cb4728929f060a0bec76482cd1911018e07880f71b9a367c18085e1020500ce0db803280ab161c2ca933c80a71ac43558c7a8067001471e80551d5a056c76780330cb637ec0318e970c261114141880f2526014c7328065255a) (ReplayFast.packedGroup 6 0xdce254857f06e60ec4490437386e616c40dc83b107f60fe43cd890b28564faa3cdc3b107f60fe499089110ffe1c4448d889523fd0dce1d883730b5a16a445e89050f36242a1b9c3fb07f20dcc42187ff10fa22543de836f0ff50dce1bc83730f7a21f48dc87fb876222f42dc931f282624423dec3b1117a19c49f688f511b6242a395c3f707f21aaca27457f876223e41d8891b09de0ec448d887f0cfe0fdc1fc86ab09b220c443386c889530ec427084ff0f7a16dc3fd887f0cfe241425481b90e5512a61d8881307ea0fdc1fc872f123602bc355857f0951204e1d888bc8ff70ec447c47bd8f7a24123e0c5b127911ef61fa83f707f2248448d85ad0d0a1aac252857fa5de13621d8c57f07621dbc1ec83f901b2136c0f2898489b71aac27793ee8763136c1ec83f90bb6138427f83b113551c5635593ee8d031a049ce46cfa8621a0635593f489b7126c2bf85b703760fdc1fc871501b2136c419883710521a043e085af0b4e078c0f287bd0ede4f4c36747bd914e25dc9fb88cc8eef47d4253472b87f60fe42d780b724a515fe0f1857e8e03223ca0945d38b6a174a2bfc70103ca06ec2bf872b0eee4f7434881130f361ec449f80d9261226f23d8c3f507f60fe42d486e910351e6e348874f0b1a13fc46d84131b021e5e70d87f68eef1ddc3bed43111261e4427787168eef077c471472b8e0207942bf84ff261d15fe2bf871589ce13bc4d5457f83760fec1fc857f12e222ac39587170e2a1824419457f83760fd41fd83f90b5a210c41384a5094e1a14057898522ce15fa3a7c5b523e11ce60dd83fb07f2210c3c2887d111e390c39687808e6726f409988e28e031c042e389cb286a224c3c883f707f2036426d84ef13b90ec635583b08e031ccc2ea859f0e011cce1fc84e107ee036426d8791112650c44ee470183760fec1fc870113b91cae467857f8afe1ca62d885ad11a515fe0dd83fb07f215fc3c8871787ee0fe406c84da8e2b06ec1fd83f707f2267c2d680d9232215fa387c68527b10b3e34282ce8e031ffc44a94308d9f0fd443f83bd0cfe12a4057916711b222648029141118d1ace1db92a88d3f036c06c8b448d3b184c22f889e8d272fac5d5868917f91a061fc83fb0f09196e34981fe86931b2c9178b7c86870d0c1a4833f147118fe2db876082bf010c0af81448c770f24a0846119ede451c11e910e8c03151c2a1906c8bfb097405645fb8046050c0a480bd190117de02494228be30f140ea45e98716486a2a4d1d109de48c2008d06d0a8641ca007c00f002114e600786ce8923003c3594461801e1a021ffc00f180d0f3e007865a8253003c09443c1801e21621d4c00f0c210d6600785fc85d3003c2a4420f801e18fa101c00f109508060078490829b003c0a641ff801e0d62011c00f004507f61eb91d883f716e498f40e387861c12070d0b11e7a08e487740df84a23f92039c237220d015e89e90f5047642da00ec63b1c96429c12090da802f4f94a1a400f801e005c4c181e51231005e00783ff001e037c4ed801d139e005c3d885b903fe080c46789bb27da21f48dc8561138a171c48c85d727ae1e041f883e9198e25a200ec1e71231005e06f800f13b617dc2f885e90bf60e841da83af11c2258400b8df103e21fec459401798c21ec2007c00f01be005c4c481e5123d005e06f800f002e27540f3891e802f003c06f801711ce077c48f4017801e037c49b85f70be217a40ff85fb037a0eec8b3801712a61ad4356801d07b625ac071891f043a035c7fa401d855e037c4a9893704060f3c9ab4017837a0eec2dc801d07ba0ab490b8db10066163c2dc91f0801f037c0078773001e1ddc06f800f01c2098c2fb85e9040207f41e286910d3a0a1c40e85e90bee1a7403983a9015e07fc00b81fd05d20b1c63088530f361a1427c8d5b0a72437c8868f6d047600e410781ef00ae11840fd42e980e60ba434281e512050ba62f485fb0e0246940f7871503a61ca2039c5e90bf625bc342807311b61802039c5e90bf625d437f807281c3003c06f80e105d21c3c49d86870bd217dc34f85fb07821806300895687830f04452470f8e1e1a1c0f288ee8e1f17a42fb869f0bf607940f7870f0e021c5c8d2470f8782226a174c00f0f7903863bb800f81be17a42fb80e107721a7c007801d077603241f783eb03fe07f43be94910e1e3f3a070c2e90e66485c39c80e111e223b41e7c72b07e20f3a399c5fb0bd217dc39c85f101c60384174874f07e21ccc6ee474f91da1cac478473981c2037c2fb85e9055a1a7c39c8797004d1ce606f85e90bee0ab434f80e105d207fc90b873911da1e5c4318e55046e39ca39cc0df0bd217dc156869f07e20f3c76e86871249038639c82e9002e007407081ff04021d3a39cc2e901be17dc2f885e90bf6038c39c85f70be21ad406b81df1092485c0de88131ba521263568dd48e731ce40f3894e8e73077c0f188c5114206f49ee87fb0266212490b87150e6637621e5c3b318650ba62fd85f107ba0f6c39c83e907960ba21e7c5f10bd207fc73283cf047619a4767472b8bee17c40ff81fd0d6a1ab439592171cea395c11b8e308e57217c73b82371cb10f061e081310e562222464c34b23f9230e059804902f1230629b9450864f17043b04321864e0c841cf48bf80ee266218bc751062d044616081109177)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e3c37485a517320ab427e865f0f8e2cba276c4ed0f0e07945cb478783e613b23bec3c518b5105e20b8b5289db340c0f38b7089d313b427483368e67481c988886c89d3079c0f68a8f03ce070c46784e916822cbc5c783b304a24fb439988850efe1f8c057886d17311686062877e89d31a4427485030ee2039c029918a89db31942d08d0303da2b7c2768c648eeb13ec70f474d987a500c60a473981b2036c5a0427984e609e41cf473396822e1c43c8b2e867704bc06194ac8387070c53a81e31735070e0e1833b03ca281a395c74324d51ca602482168d9f2c0c8c48aa4838707bc19d40078386001a26ac1c30f0d0f2e0f28a8e86770cec52986cf09aa29cc1e589ed055a48b451343cb940e1a441e58a2689ab0cec53385ad14e61a1426a89ed016e376c9ec44d5867629cc26a8a5314ce1c068b380af0bcd1b3e19d8a310d9e1be64f681df140d1b3e1498a670d2209c4513433b867618560f481e3151d16fe356868509f249fc364837106de472219dc5bf09aa18540f1869122ce02bc5cc8b2f0d0e13bc355901d0d920ddc19d88688d0311e4298461583c613548b380af17322e1c2f3c6850b5a12ac413882d237222142f391d08c1302bc2f845bf83c62dc22d0c271184d13b6348829319e9135626a84ed14e207bc68144ed89aa07c40f98a5289ab135419b42938e560a4a26ac4ed09aa07c453986ab055a289c27bc3b3238513b626a81f114620f5c0f689ed09da29cc3568d2516521a1c5338691144d13a627e84f71a6113560f88a74898f13145cb81e314e113160f381f1140d129e3898b62882f1bac4644411830651c42ae43fb98a6003c32b43f9a7c24fb21fbd1bf0e950fd610893c711850b3e20b879483870b3c0f681c2879f0ef41e741c3838624541ec8700859f0b3c0e18915059e070c25388af07ea275c1fc897f0e7216a430a89b687eb070c16784a7115e104446e8cc307ea26542b2856f138226dc37c813309890fd620881c3059e237440c86e119860f242e284a7115e0fd41fb81e512fe233c8fb89b70cae314c8a08561098e044c0918967286e27041fd87130b42456421980c4894f05fc2df4411859e070c46e84110c12275c1e481d30e5222ba208c1c3059e245430489d711ba26dc2b88561115e27046298b3d094e044c091895d08221bb42d083fa894f0b3c0e189b70ade26542b089c10ae222bc48a83d90c12275c46e865718a62cf4089812312ba1bb41fd85a10d2203142538945086606cc1d5855b06721c2c3b4888f0fde135416b871b0572259a26ac1c3059e26dc4ae86ed0ade265446e83c90b8a0fd41fb84d5090e455c1bc870487f70fd41fd84e90f39182616781c3122a070c3a387750b7e0fe616781c311ba0fec1fc88cf136e15844e0891503761ec43048113111e3dd49eb87810b061604a0b89668c2b070c16788dd119e07944bf45bf83860b3c0f188ae859f1b3c167877c8ae719042b6c3790cd110460b58410894f0224208c657018b02fc062802286f3185c30a88b0859f0b3c1bc85731172233c3404379a7ee1cca167c79b0ac60b3c4d0837903e207cc456897b119e4ed44da940312b50de62d283fb07f221f442181bb12210b3e2e685a507ea0fe4167894306f2221441684a7015e17c42df856b13690de62e682cf12860f142d283f507f20de425380af0be2073c2df89b50ada500c456813112b50de62d283fb07f2209c41691b9108610441bc874d0e5a1da23cdc7330b4a0fec1fc877d119e074c70183a10dc21d3443e8843037607cc47c477d8ad6079c48547338ae61cca3bbc25103f90b3e34582ce8e67079c44e472b8f22224c7f6472983c62452380c1c30e02274209fc5c50a1a1bec09f85348d9f079c45e45a389ce129a2d0c1c30b4226dc2d389a68b4316842d1899e89d306ec274468183e6262a252c3c90b8a1adc0eb804b063610a430f88b086e730bc2ed41c383860dcc2cf41c3838624440e18373132612944e3459f8aca029a274c3fb09d113c63b784c289d30fe442144a587ee0fe427486ce859f0fd41fc85ad100a4fe20e1c4f106e6171c0e185b92831070e27885c703860dcc1fa83fb07f2167c16788cd12da25c40dc84f3016e1dda167c5c709e20dcc38b84a503be1a041678920894b171c278859f06e6234446988e3094a19fc342887f11d1129627983f507f2129441488691fdd1c5e2db876f0bad167e2cf85d703861c5c3b788cd0b5e25c238bc72911d216bc4d744f18b8e16d42eb85d50e6613c43be81c307f60fe447c876f117a24840dc87c10e5513c62e3871709e203e238bc5c70b6a175c2ea87170e6513c60e188f9077613c238bc4e10e2e1e445c1473386e600cc2da85c7038626143b789dd0d02238c0de91671eea12cc089891b0b3a06ec28687b113791a060ef891a83871fec40e8681103a070c2b787470aca0f843b989bd1402271a0e1c1c313ba314c41887330f3520c62b7881d86e6029a07cc5b501f2175240dc5c72681107e1d48023083e14ca340c4e90d01204e019859c8d030fdc1fc86808ff707ac0f288bc8603193418047bd8ade029a3cdc1ef11691e16020806d011d13c62ba856f113a074c48544d989ca1362167c3f507f223fc48288bd09e20b3a1d8d31f0632176a1b9c3730762246c1e68701a3a220d4395457f8f0a1c02254c4e527dd) (ReplayFast.packedGroup 6 0x21de78688771e8501ce03990da913317847f048878b2e218a3e5c1bf0f9521de0cb904c90db01a475445f18a1a17c2431c59528c60e7a161c2590585217e00283b904e64ee242cc46908ba3d1a386c5bd0e191fee37e87fa909714342aa8077268111862e08460906b0104936469580de47ca1a8c16b02ce20d21a5c6950f4222c21a1c34b06860d421a5c343069521260b8816f0045210e219848686ab03645a3434b86aa0d2c51b4351948a0d4464148378d0a1b2241ac6930cad20ce16285ed26f120c62c19386905b17843208429090d2076a11880b8162121a402d075031a3d0a3fdc41d29291f1e01e81d68f83006c28a93c48f5f02f42d2434182da0d022d2c16b0b491a4e05e86928f3b0b0440145f1878a160c28a85f1235a030c0a4479b80da51823c9c4990be617ac390430f8e260c3a26bc5cb09ae240415684d703da079c5408a9309fa3294356889310d61b2c32f8a7c89af135c3c982ad20b91e4e26b82ad03ce07cc3a4c3c503a6177e2b58b6e8b4b059c011457d82ce048c0d744d783ce07c434884d713f20a4c50145238a820e7a26bc4d7119e079c34885230ad62e12291c4d7119e079c149856b167d13b601185391945135e0f3869103e62db41b4c29316750b0e05e80ad0b0a17c2150c07101d209543b782a11602077c5cb42a1857a01c60748071103209542e28ae706d2233c8fb82a1058612e61b989e8858703a40388cee8543233c150823480e30da4074825518a6048c2e2872f23ee233c0de87410ede135c1af84ed00e20314142c1690e92363c161871f0a2e293c25c88b080e303a412a8369119e17148fb872f0ede01c426b835f19d60a142918d47196e2fec6228d3b1a5e0d3c10386ed0d1242bc3a890b28a47079c9f944ed80e20aba26bc0e904aa1dbc2e2836923ee233c1508d47196e2fec66e8d3b098f0cfc32f8f0a898b36c4051839f081e0a8c45885e511750a860f393d080e303a412a876f06d2314c0918ceb0b8a1cbc8fb88cf037a1d0405e8023098a0f6c1af82ad02d23b8c140935704f6293c43b86d70d6a0a8438f8379066601c403584c703ce31e426b8bfa898f2e6458d8b4116a61ab42ef44c581d209541b485c50ede47dc15684c5196e31e45fd914b19b913160f38b1b16c62d048a58b5286d303a42e282550e5e0ef427684c715ce206430e8c2d1df60da415784c5046a0dcc2e281bd0e8218ec6d886a1014619d441d44ed81d233bc263c0e904aa1dbc26344b9897217221d1c01500120522142cc25050a22c216cc6ab14e5095612a879b0b4909561d184ed04aa07940f78b99165e281c630921f16a50b561e682d484ab03a4629811309da34145b881e314a631849fb8c9519fa1bb41ec879309de0364355901d28624fbc2a4867f111e12342bc857d0cba330c16c82550a461014983479387462dc41ec8c2719ea1a2480e43a389da1e4c0f281ef1732281c6308b5307460d2c40547938d2234145b88cf50f0f13e4266474d89fe104c24146cf8452487226ac4d50fa51a4e06180228c13197ca06944b0e7d001e991800684df02e4344826e89d31b640868516882f1a6434a81fe87971c4c66f42bd83ce07b454741cb8e262f3a0e1d2890db6493a074c0e9079603a420b81cb1892070c6308cbb057a233c1dd8d3f17fe36143818207069e1bb485983f121c5105e0748d4903ce2e6a0e5c2bd055a03a40e583cb960a077c5cd41cb81d2072c63e42bd81d2341c0f28b9a83971a441498d3281d30f2c074841709d20f740e181cb057a3dc430442bd87de0fc430481390579072e0e586098d26077c5978b1b16f62d4a17ec5e520c9072e0e183b706c2072a176c5b50b9e13fc40941cb85da1b843d788870f26072c08982bd836a4c3415d82bc85db0bb444387930396044ca1782fd057b0af40d781b50b6301a40be42ed8d9e4fac69e41cb876a16c40e581df05d913a61e582ad01d3182420b84e901d21a4a176c0b5165d03a607280e909fe039c39c805305d903a6073873900a613bc80c902f04aa077c33780e9203d1b3e9f592071879182620b86930c1213e40ef8b868d27077c5cc4609876a077c5a092d5170d105e27481c30796105c34986cf151e2c0c27786ab01b246d430446cf919e31848b393dd0d221e1c05781130d9e32e469e8c4717fa0ebc61593ec8d9f1e1c3678b2f28661d32367c687244e0ddc80e46938796105c3498af316060ab45598aa5076651f2349c4e90796105c0e185b918c20eec34982ad1b551a4e46787030f0e0ab43e080d90d4640cc81383f100c61a4c1a790008c130ab4559441789d20f2c20b8abd1fda224c43586b10d9d12ae3568348882f070c4678c610e063184467878701ca1ce4073805320550f2e25581eb0956070c274841707961a4440281e50ff5105e1e683cb18c21f1c8f1879d082d12ae2d284ab038613a46308691192a309c1d786091a0912ae67a84ab15be1ec468244ab99ea070c27484ab1a0920160f28b988ff750ec59747c783ca1f065c38ddf165d18263438b4d16e112ae6308c95075e16e42d68685147622144168ddf0956182461347b1876a16c43428dbf1475105e0f284168f3b16a42d68d268f3707ac1e545a595be077c5b844e989d20cda27bc6ab09ed13a627683e103da079c27485a503851e1e37586e9195d16965478b1b119e)) (q (ReplayFast.packedGroup 6 0x238208dc2f50235124629b8e4f090b193c2ad44618bc2178c23044098b861a9c24843358dca12142048334922701ac046491185760edc14e84d0916b22d42ab490f8a1a31b200cc3b7003124360f68a94921715ac596490982d60a52483c35d02da1c7419986510ab508b611684d092071aac36448fd8bda4fc2162c6dd058923ee05b80b5182123e61388c0c91ef1ba456348ef8cc21b2a476c69118250f2e38883ca91d30964989441f8b76107a16ed4030dde046416e424782ca5152120c2471e4a435c12090a491bf437c1f890ae801b0034004817c83233cec0c8904a848f237c11d82471e61237e88182391ec9219e43388df048a08dc87f48dfa1a608fc8514867a26a42bc11d90ec90a7214c433823f04923cba433d0ff047a3d8242cc86710b223ba433c45708c611947a44853a26a3cec12090ec88a33d6c2288f50903301dc0ba4675966219d45aa47f3845a0cb20a1c00902851a6634c86f711611fae0d982f103591f9e03a81b284a3094438887f2824f0b0409394148fcb0a2c426477786b60aeca04866926c219042ae415d837205723b6d0e107e242c23b1c37910e91c3e35587768e0300540048e5e8ceb081c58e44618d2e1182022c3c90b8a488c022465987ae23f2285c50b27be1db2187c6ad061e3b422d3c8c50cdd15e614887e710ce484226dc3ad0b561bb432c44cda736080c88b428f849e0a3c04e4295824a04d401142258b8a47dc9fb8cc313d2206205dc7e5099a089433a822524fa02ec1b880dd052a1ec44f043718b8e1c5a112c0bb0b4e29ac50183d9044a1dbc35580d9286229b498484db111e28942bc91bf0ce228f446d8a6527da0dc40fe82ad145d169e8b380af017608943b7848f05261c046ef85e70b4e28aa380ca7b141a0f6438046a181b603644fc423387b2214a05dc0bb01d208cc5358a6d0d4219d446d8a03147a0f6416c85790e03036426d46a1817608cc074856114c919d64f581df140508ce05d823314f623a43f545a7855a28d2119c0bb04660374074868509f219d44f0870f0b4e221233ac4f90d0a50d444985a790d65034437423381761c0411942d98dd60ebc00b423389f223dc91d8a1e81bb28340ef89f2817721fc33f80bb14d61d8c50140bb8ede21fc05d80dd24fa08cc15686ab01ca039c81780ed05023f4a119c0dd00521bc443f861d0ede0a2c35080cf11da1c7c33a8fd51fa61c4416c40dd8ede33bc8b3802910fe18743b785b7077a1d046d8828b26ea028c11982ae8177169c93e876f005221fc1de874101760ab407380dd07b6187433f827710de009445c883890df278c0ef89f48177169c014887f0c3a1dbc1de828b0d42215406788ed0be619d438f80bb07ba0fcc170886f1db236943558a1c8b4f1dbc6779167037a00a443f861d0ede16dc1de87411b620a2c3508855014619d4359823301ba169c51545d98b6e1dbc2ec43b5876a0ecc4f240dd8e461aac8d487111205034662c91bb200902ee07388df14e6282c05d8a350e221ac406e8fd1205a034496f48df8d5646a438888fb11f2237c503457f891e06ec1ec857e920b0f642fcc5f92825240e3898a488953123c35584a8899b240c5288a5709f213344ff490394ae07941e688ff8d56152432f89f48fd7377c51545a78fd628d22bfc5a70afd23f6356848f09ca23fa3f2ca690a4223f414987e491ff03749f7430f9126474c44887f9061d23f653b8a6914521a2427c80b90d564074364837706de28b246fc4e511bd23ee3888a2691f31c4451848f78e2229d247ac38504ba36c22bfc50b0afd1f961568a32830b50343f2818482bb0eb45114007800e0572479c87f0502459a119c1bd07ba0fcc9c28dab04660aaa304c89111261e3c435860891e30f1c34c86170ec123be8ad845f1eb51e7612b83df0f391b9624286e491db02e405b89e491d30ab447448eb8d261eda474c293146903ce057868701e64c440c248e78b7a1bec86748e386b64dfa324c2730c91238612e88e285a70dec16948298f960522363cceb25c2314a271c4e311c10fe61d983f889eb123c1e984da89c7079c0f884d713ee02e4505868909ea1aac2718827105246e443491ff0e621b1a472cb330d162e82471c3df255118f63428a94869b18f41a6931491c3079c0f88a0291bf09441ea848f0d5e298246ec5cb25b523660f389f691ab1a2458548d387ae38a2468c0b925b919ee33d8498916f1a143448b3490a70f5c4fc467b8cf60e7a359c3db0d65214620988b68f0b11c43c2421980ce214a0ebc59510a1011610c8049008a075a3e3c03b0f8d00661ed8018919b0104214480b901600723afc8ab115a0232291c75f0a45232e1bc8666916b22d42ad48c5918a19a245cc3db0e55013e0d381a5009e1692166c2cd208d08ae11588b891931bb45ca48c7875206d2269c50d09a5231621886410ab5230e2c0934c917b160c2c085569177179491f48b98e3a0cca45ac5130e41023e28688ad1156023a459c64d0fb522be12c80ac915b010401e8532915701a4036940e914b144c45248a7a6864f2c199411182de0442452c71b0dbd2286133853490c7156c28992348ab30e7c431875f0ab1227e0da831b090d227604a889d1e6e08e4874489d84863caa039c04128ed015e02b8073047e0914853489b812a226c122823721f9226e895823b21d1) (ReplayFast.packedGroup 6 0x89604382250e8e0942112c087002e0d7c15688cf044a021c62981230cae0d7c2e283bb2282005c76d88cf0a7a06f412982850b41094e04388cf002e0eec15691410cae314c09185c51db614f40de88f51b6222e405285c8844b01146018c4d1a96334438182d283f33c747058fe681bf1dec079401783f2318400b80df044a233c2b08c54844b005c0fc8c6101be31440f28b3681bf07e400b8253044a233c63083d7282615844498b511966474c06b85bf01be23b46534225802e07e412988cf18c208942b08cb4844b094c14681f9005221fc4678c61044a27a2146c1f911e6094e0fc8c61002e0dcc129828c86e7318447c91e305631584649428d83ca09c459142538d2231840f28293169d07f62b08b5083f3011400b81f90ac207f2128c3bb0ee245020fec04503fa233c6588b3d1a8507f612881fd008a079459e8b9e84a301146858b3d192d07f60228e0c83cf526434386851869074603380c4810f0114290407f8882021a028c657079217140de84c4802f522402880171676233c2b08b3e802f014403f88cf03ce005c0e888cf07b215846049413241a1d2a00bc01703a1079e2b08c74802f1a4446783af0ac2005c637407f80a20ac48f181e680a301441b988cf03fa01fc46781d1194a158444783f7165901fe467807f03fb15845c9407f8d22074446783af25a615845c24051851a0dcc46780d703a201fc028856104a23102028c1d100fe4f740919167015e07f4062805104a507f646780d703760ebc2b086ad25a607f461a837b0c6501fe46783af0d2201fc2b08d2b002f1bac2d6801680ff083c0289167017a1a449ee8123025e02bc46780d7075e158435692d3162a01fc667835f12150dce0e882b123c6055c34891e30ac2515c679428d808a07440fcc747066d07ce0ac87191fbd074615988cf03e607e411284d7056607cc0fc8225119e135406b81bb07ae0acc0f981f9044a07442e18f7502461dfc05f802300a202bc3489435111e224444988950ff2474c3df86bb176a053c129837d189e0f6c1af828d28e5094e03f84ff01ca039c97442258ede0dca0fcc2b303e601144678253008a1a44467823501ae07e20f9c2b3119e07cc11284ab09af158463b44ab856607cc11288cf095613562b08b9489570acc0f98225119e15846a286591a5908963b78cef044907ce1598045119e07cc129c56118e507ce02281f3046b15845c841f3808a07cc2b08d2883f315840228d410e1e30fa0f9c561008a350427c84ab0cbe2fd20f8c56116dd079e2b08c6280ff035c3568b1500fd055e2b08cfe80ff035c1ec8b6b0d5a224c44a81fd014e1e948e9886b0f7e07e412984fb11de03fc14886cb03ba01fc992815709a903ce11a804583e622a493d88a9008a135c0f381f126d2237427e84e30d221dfc07987c089fb0ab441644d7915207c4271869125d609c43e041e7915241720c2c2bb077245041af937f035e06d442f81690c71011602281f111521e72022c045115249ea022c185115223740f881e709ae23142e589fb075613f432b84e3017e011467583bd0d8a1d24439890d13fa0ae49eb833f265e223c32e87ef11b2029a486c1e703e223142e589fb11ba21244fa85a70ad51d260f391488d8b237427e80710e2248cc32f9368895b1c443624185895a41740f38749030923a61568c1291b3498471b91e0818f0ab406348c5830a27da271c4e31153135c0c2482d830a172c0f389fa8f83061446c479d83ce28321aac0db06a91dde0e185e88dcb036c59f46b1a036150c806417580d205d22e6c56d0ad516ee35886ab1689072e38881ca883f16ec20f43ad86ba1b9216ec3ad05b9158e1db87768a9316a4a1441c3a9da070a27bc91f2529102646d840884f3001413c42c5837e1e72087c10f0589030606088e883870e4c0e144d3837e1f0215ec64d105907b63558548830b079c27b8185119e245427b8185119e247c0f685cb277e2dec48683bd0b7a4fec2b5866f057a24841f484d3055d0af60c284f703da233c48f93bf16f624341de85cb0b7a4fec2b582bd07e219bc2de87df11521f9446281a524c10af62b182bc89a716f49fd8741277e0d3c1038e190b9a158c04a82bd23f211e428684d3036614c409b816d0b4a103c70e490b8a72476c011402f8de600ba2b5c65f040e307486d41ed8b9613dc0c288cf03d906160f3890b0ad6172c0c281e716a22e4c5ca8b7b163106160f3891709ee172c022856b172613f45c98b510cae02bc58c81850cfe22c46618a4f0ada307248bc56b03ce245a492ccb5040e2fe2491c1d10efe02fc2764921840e0d3c85b490d83ce243248fc1e7292d07b60f381ed150508c611893ec85a70d3c103865f216645e489c426985a609a22e4c5170b91177e103834f1c0113de27b81f303ce2c9a27bc1e703e62dd42ef84f716ed177e25693f70bbd1c561ec8714824f059409345bb838216ea48ec14b037e4eb22ddc5bb0b3a125420f491ba11215148b64919869e3cfa470c135011606d22e5c5cb1232236c47049198b9612b2470c1e70bbf07cc2ef45cb8b96079c93d88db2291172e48c87470b96238248cc91911b6079c59e90aa9233079c48681e70ad6158c15e870d122f07b4546491583da29fa470c361076e1dc461648d191a23c8459544858a6e12149bc46e585763b5414a86a78382))) (q (q (ReplayFast.packedGroup 6 0x4c6a0ccc5e12379065e0cb81a103323c120cbcf11032e40d247ccab10d0e2be245bc8b716561a1c5c648e591ca2e2a46acab711aa2bda47ac1e1261923ce27e848b83be172a17cc397000a0be2142c48b050906461f8819091df00f401d94ac83370fc4079419384e219d20c8c1910336064c78448ed89de139c26648dd8d22177246cc017026219ac03848c988fe1402373c47d0082109a22ec45d101a1b9c2bb44ab87860aec3a8877906b64e22118cb57046212aa022c04528b102ee02280ba80bb011402e48c5808a51ea45cc0451bd922a60228d3690e701145044859808a28a2421c045168520ce0228b088aef01142bb482d808a2b523fcc0451a511fbe0228b908fdb01146a147e1808a351a3e0c04515211ebe0228b888f5301145b247a5808a2d523cec04517391df60228d088ef7011460b4749808a32a23a2c04514811b360228cbe8d97011453846c5808a27ba361c04514f11aee0228c208d6f011462646b5808a2cc233ac045189519660228c3e8c73011450d4633808a2fea304c045178917e60228bac8b97011458e45c9808a300a2dfc045156916b60228af48aff01145644521808a2fd227ec045154d138e0228bec89af011460044d5808a31fa266c0451a69131e0228b06898b01146a044b9808a338222dc045173d110e0228d208463011465e85b9098a30640f18a43098e32e42e385d708861dbc22d8cc1196612e41d98230898f078c00b8a42898b01ec0f18a4289731c2c3818713191a011465e85b90b8e17540f18a4306be05b411291f90365116e5ab845b1932233c255c1df1595116e5ab83e10887079464c43ffa31a479a1fbc677112250c4542437982721bec29a437386e60de411d906f0a8a44821e4c245047e42921d2d10321ae08dc89c437d832a37ba1bdce090a8a3a721bcd0e70a8a41a21b9d38b21510d4e37186c286a3011468581e303be296457283378b7247dc0f842db8b8e1d3a16cc7430e8a07fa16bc2d7152e02e455042d7816a02dc5d342c3808a1f8215bd2f320010ac60228abe855339c4449428d882636043a88530850b2164053426984d22d443748b5884d31bac464425182062c92112c22511ae44e439a9198844b1b8439688d70e7644ea107c68916d907c603d82b483a712f48d34157808a19d203dc1d3055a074c19d8691002e01c40ab85b9263e083c03d8500824304845fc86eb1781048637486ed178d01ee00b807102d6005400981210866022427680e500f5055e129804503e208940e9833b0d22005c03888cf06a2314c32b834b0ae6017409180bd0046055ca1b8ee282af01141af871d28fe1ad40ab41f1844a074c19d8691002e01c446781f1117610a41288253808a0cda128cc530cae15cc09180bd0d2614e442141f186760f141af91410afa13b40f88770844b074c19d801700e208940918253008a074c13488cf0e06334400b807102420cec34888cf04a109a60228691002e01c41a88c530cae048c34981210a0e156c02e866f00da51640738f6301fa45f20abd45902ae423c0ec901e84a7008c07282c284a30114211850700ba19bc8bf9161014e110c22d917325663d92112c77d078a46b40e787af106101ee3d4807a83fb1334222912083a7021c0e985b9002e2b6403841d3802e01c4043820f078a16e43be869103a61edc98f85c70d6e0d2c3a08013002e01c40de8501093204842198089057a121c1bc83fe83e302f432b4157808a2d0c1498b88802f055c00b81f107ba3dc459e8c610ee107c60f8815718c2037a0f8cb3d02af005c112815704a2233c12981fd0d2207c4467826907b20a3498e8561196509a66608bc704cb197c11a4253802e089412881f1119e055c129826504d2018c14283d9051a0ecc5a685f919550a362b08c12850b018c6608cad0cbe13e4a1a922f0d9909965878ba3178e24145df4253802e0ab4128c25304a21a440ab826516460e941548353161d09960f2825384a21a440ab8c0d1696094c64d80d926123262129c15727ee0ac2128c157044a094c128930f09c2099414281e516ae507c5914285998232b43c38b5884a3094c0ab93f704a207945ab8b23190a2d3a134cb591646377c5a74265993632446ef8c0c84a7055c8f1825303ca07f2129d1e304a32d2c648857f1925079e0de88f5270a36ac1cf82a3106648e42f4415782ae233c00b822503e24f7408981e704a20ebc375856104ca0cfc1298b9326a22c62132c37d179a2dec1568c1e84a70ae419f87ed0d7509461288ba1172a2c842638b6884a350d444887f90d76158466d41e7919e07c438182ad06be079c26a86eb0ac22e4c59682d3163107c6467876f10fe00a415684b883cf06ec9ee81230226459c4678aef055a0d7c0f883af0dd61584a1a83d9111e1fbc8df928f03ce168476a82b705b60dfc16b8265069e2ea20f8c0af286a223c3c687ef0ac2310c5fc83ab124a0d3c1344157a912089412881570e8e1dcc0f8856505b2029c2d485ad0ed633ca128d1e30569055ea4482250b72055c9fb8133155e1dcc6868b77261e175c2c58533097a1e1c67d4157856a08942dc815703e20f1434885611a0233cc5ec84f90e2250d41a78608844b08940228cbd178a197c5aa823587b207b2112c225010e233c128804504690946022856119ae2fd41a78aba80a33b6c3b8805118a5) (ReplayFast.packedGroup 6 0x479419341fd8b0a4d1a0f3c831263d07862f08df882272e2c08981e30175044e2668113046231840f34113899a044c1f0833703f9044e16384cd19f2084c1b88d390dd6078457b93dd119e044c69585a90ce201ec4418c390fe22d745f7421399f234c45c585611a56233c0ef8af683fb07ac57b41e795ee07860ef8b8a8293143428a814883a311d421d41918bb60c642ea415787e23ce2094c54f0f261672050ca7f156e0f641028a9680a3151426f401f855a007c627865f046a2cd200fc2ad0322007c1f783dd00a2197c050916727ba16e4467801702461c0c09480e9227239e42e3931f0cde1d3c8fc938103cd01461568191003e0fbc11886eb02ae19543318c3100a24f742dc88cf002e2ccc091870301d2248c06c8dab056d055e11886eb055a01449ee85b9119e005c0898703188203a42a49139263e308c8fc93808143064405081571572077c59a41578dd6055a050c65f03a244e47378e6d1c361c0c47e91350142241405380830aca3ce4074843b0b8e1af48db849303f90746337883d281645140e891cf227d074605086c109fe44c20c8c34f0462197c11a8b22803f0ab41ee8b7907e60e84028865f003e306c55c834f227a19bc3b580cf1d9630ea00fc0510cbe356c00f87030252466c8a6866f069e1dac60841298dd61ba4609401f80a2197c500812902ae0d3c00f4157955a077c591412991fa4d8c937913d0e6a4672054ce4f0fce4de2050c8b703be2ae43428ab080a32adc0ef8b32804b094c17780f303360ab41ee8191004a18e4050833111e6314c59e8051119e005c09786570246182405f85210c660cfc27686ed00ba347a050c0f3055a17e43a083ef03360f7416e84d709de1aac050870b246647fc02e889310d61b2434484e3091613f400b89230c6502866c788f30cae03142e5878709c50096079874107de066c01281e1014202a41a78101046209943d240a981420784079874107de066c01282ad069e1d142b182bb01521464473829d0e0223d442240a183c203cc1f7819b004a0ab413580a10cbe08d443940a98ac604a2050c0f30e820fbc0cd8025055a04040ab80a103a200940cd874101e60fbc08082ad0cde02a404582131e3603dc7ca40a981e619bc1ee819b07de1d0416e8025055a0b94485825d01e61d0408083dd03820e7c41e85e901520bf42e0839904be1a5c368833302da0a6a1ccc4cf10b90bf6476850304260252172c29f00be4d8414b82290c2e3b7c01142dd837e20246be8246814303cc012819b0e820fbc0808157055a07449c180f30cde0ab406785c10e820fbc0cd83dd01420b7406481c104ba125417291f908fa132402f893285cb06cc190883d05550b76021803b036902860cd82ad01424c1429c804303690a6e15082132169074632f82132159055e0cd8025055a314c00b812300e205b4115856d15c2055c32f906f03a207647fe41d18cae0a7c31d81d11e3109ae3a092d90202231427b8c53119e005c097865702461e7426287e10ade05b4053906109da07640508fe283c303cc0cd82ad07ba078496c84f718a62cf402888cf002e04bc32b8123017e13143f084ed0ade110a0f0c65f03c109262bf81df0f49078611a81e08427055c0ef85bf040e15fa0e7c82d03be1ea20c8c191039e4b5a102c65f03d9073e0e7865f03c607869b687a8839f078c2e5419183d20bbc0c8819b004a0ab40f1817f01e6172c0408357039e172c2bf85bf098e081c60e8027907a009a0e7c0f318a633ac35a92db02ae1e9478d8c1d0f16078451f87630ae61b3a0c8c0f303d2078c2e5819b0ac61d041f780250f8204a6353937f057606f40948911053a01a478c4101875a4dfa013c6ab216100960cd82ad004a2a2498b9179238e43249e380f307de36140138101032219d42638231016a073c08c84c5265a4d54454419195124f1c08090c9238e45e410281910d0e22e42df877b265a196416e86ef18ae0464124905883232a249e3810122f2064435b877b0ec216f4687865883232a249e381012192471c8bc93170d12064436688a910664cb405a87ed0232073e7c18f7f04923bba0c8c3270ec21d242de87f90dda0b4a080c4d70bf21a2434384e3064e1722013c2ad004a43248bc93171512040426b80f3055a009498b8a8907de471c8648191004e45e408093c704d6172419381cf09c504060808852804f2a2401390c9238e45e400285f910b2214c0d5821304db0a5c190426b8e8e3614864917915120814135885304da13f2135ca8921924c5c080c29f07f900961298025076e0ab41ee8d9309ee364c080849b019e073c10ac5bf03be1ad20e7c4f909361a2405c875a8203364c002810108c20c9c25f821521ba0b940048c2906120e7c355829b080104063d781df0b5900961db82ad07ba016c531810107e6073c01284ab0cfe081413584f6804b0edc080805b039e0ab453180090c4219fc00282051fe60bf401284fc85fb077c35a839908b500960128c2905f909b605a826d0f1a1f8c4348885240e37842e44399816a523c9ec426b84d6498c198426b8cbe13bc80e932f281a0ddc1b786bb04d621a217ec3dd05fa06641cc82ab0d664de248ad1c127b11356351802e85df03cc1f884d51086245402280e501ce0bba48ac4e11086135402280e501ce0d2406c890d8e7a3ffa482c8510b1a)) (q (ReplayFast.packedGroup 6 0x104e99984370509102618c925e828700540a141ab8b66171c40d850d238a1934299924d001206aa1fcc457014d0aa634880ba81c71f7c071875885230a8412a8ae701d10a3e286884b2682059c20f426195c6077c5ba425196da077c56d4233a0fe151c8ba41ed8cf616720acc48703ee13fc18d40db81b2036c58641038b8e122a068c6a3097e0ff2041c1ed14160364041810301a201c2081c0bb02b213fc01981ed22ce130443f8a7b0d2228ac04181bd0b8e040c1fc8a6e83db1aac05d815909fe029c27080830552477a0acc08307a60c0c2dc81ed0baa171c038817718b21c8c38c889511fe1efc0ac900501ea42220f6c1ed01060c0c505823300e205dc38c81590e464222119c0bb0d2228ac04185c726420a3c53783f914f507b60f680d9141507b650581ed03e713ac05341ed81060c0c8b380bb0b72122403881770e461c440ac80fd03e6481478a4083810602ec34881ed13ee0f641028a0e83db020c35580bb04a21024130865f09de07b41a49233046627f438582290ab9094604186ab04a227ec27783490cbe2842128c0830d5602ec348825104c3020c35584c713ea224c27780d910d61b24984867f10fe287a128c3bb040e0d3c6c2856b107a1db2041c0bb0d2216e45058083014e122427f80710ed61dbc2b08a6f11b62414209879681ff0984053408381761a442209167015e4f740de84eb01b2025c5158a4d143a19bc33180831ae63bf407f82af001e1e8c48887d90bbe290a081c4b3236d03e65b380f916c20944081868516be0a4422085a882072d9c07c8b6108b6221443587a9264213840818a850b8238fc59c41038f52040c5b3445ba7b22a1434888db16be51745a4425196ce1d1c592825108b622149ec874b150a236c5a4445b90d61dd41488ddf16bd0a4614887a881f32d9c3d4874708b603e459245a9855a16b459c445b8f52040c54293eb110a21ac2e382ad1672116c2d6874f16bd040e8b386910b9103e62d486e916ce171c081948110fa22148dc886b0eea16fc542916701f2172605785e716bd17065b3887d23720ab459285bf816a4a9439945ad814e19741eb81ec8b4722dc472457f81ae094a0c6d06f031a3ce22bcc897263d092647d824886630cc485845758e460892292c7df0bae348c7eb4197836a1ee405d41818302063c0cb4335814e15549208334843706b410d450f8cba029a271c6f10a1d12e62508e10846b49b411a8424891313fc98f442d8b6e035a211c5930a2a22bc0114407885a029a042c085014d07de24481f687c309ac7d0849d1f490f0e19a80a681af0f8452a85dd0ade4bb40c980d718a60f0c1738ee28787195c0c983c30e82101a06bc27103c6035c3878858880f06f407983e9073e4d5c127827101ae3daa1f0cb3d02632404158813087ab101c05341f18e5e07c2138c02504e21ad21ccc5cb03c623cc31c8b3d276a01742e484e30bf221e4012433b8aea029a16fc16328c90ac613880248523171c07c428f8ede30bc2ec42798bde1cdc396919c849302e4562421d81722bc405a8c3484371eac05d42158b1a175a095c12b2909080e21294af084507de1cc80a6839f023404b806d090106ae8f28623040614942498424826308542ee805d82620174479413180ba04c4124834f04361f040c9865f03560d7c156802501ae039435781f6835701740c981cf0356009210dc193004a017432f81df026209241a782890356073c1af80e509720f840fbcffd1d1e3ffa0d5c289043a12e427786af0af104c602e88f300ba0ab409881ab00ba05a401288f309a2060c0c9821b0e160f5c35687671126474c435829101ea48420d5c05d055a0d8407981ab004a064c2b1822d02da0a84147805d03260ab4479865f0ac603cc76d802505760f6c1b0877105be1ab42b081f71d8609e43f7428f91e6197c90180e509721abc80f422d85760f6c11641ab80ba0ab447981318562073c187819280bb0cec348807b002e04c44448361055a01c405e8a190b4a13b401181ab00ce19bc281805d11da12e480b427985760d7c1ed83b9194a224c8e986ad07aa1acc13c825b049e09643248dfd051e3f9414a835903b205a4323908e89ef0edc47144cf899e08c225cc0d901b6210a161c0ab073d064e0c992da83771d1c129419383261e740f280250ef9064e129879d0376064c25c87130f02223c27b8b3d00f608c4469867483270b0c96d819309ed0b0e96d857f11b213da0c9c2c300f6064c01242c383e20b0a2bfc19b010d15be14480248adb123c2d1456586ba2362253c711094d1526587811914f914865498b030fea19da28cc6ed15fd13f69e7814689bf1794a5e44d791fa4d8a267c6eb0dda3512266c2d90c89131ea1889f4898b2a7ca1844bf897e13145d88bf0898b1a1c3428ba6897f044c5d7868b180912ae0f8890089371c4c568448b90f6175a230c46120c2063478d4461831e0684787445d8d7a213ca07445b89f21ab441b40b9816e02e405044518a3a1172221c6970cb50e661cc846508c6112c7a943e190861abc3ce439988a211a42299168867f1aac0894331a26e08ec8774327833e062483843198b061e2217ec60122510bbe2a1854521210b960e38772856f43c411d83a4853715a45b8426ba23244b424f8fa884bf4ddc03b8794846b188c31f41b186ba06c2109d42d0846) (q (ReplayFast.packedGroup 6 0x1c1b0819b046206a49ee85db04ca197c133830f00aa2b1a132cb0f03be2a6202ac15d08fe001c1b0819b04620154132426782ba001c1b0819b061e099c1a2826506260156451847509fe0d7c0d38055043e0224045836103524f742e383710132132c45a83e707da145444388990a72148c051824900c63f0a132c15d000e0d840d3819b06a611d4119855b178609945a943538bb6079c2b082a0868b47e4189430f82ba0224003819b034e06a408a88a305a20c3c11993b723f21e7a187c5b301d20a841de85250bb50b4623a84710f3d099e0ef8b5082bb001c1b081a903364f740d3835f02ba0dc41a9836504ce0b441a287bd190e32d418793d718aa223c8df920711d10d163de8ac685a3066c003815d06a60d94274837106c206a40d3826727ba0d7c19c82d10f7a2b441a28afe85a3066c003866f02ba0d4c1b284e906e20d840d481a704ce1c0c168905903be09a2168c19b000e05741a9836509d20ce40d3835f03520dc41b082670f7a01f41e382690dd60b4466d87130f0222443ec824c878f066c003866f02ba0d4c1b284e906e20d840d481a704ce1c0c1f8919a84cf16cc8e2850d04ce206a1b2c353034e066c003815d06e20d840d493dd06be0ce41e385c70a1e347c54d8bb906ca2f521e3c6e1238a04821b2d1fb0dd6220c3c7873f0e161c4c3de934117990d4e0d3819b000e06a49ee815d06a6171c27d8007033605742c1943c86a7171ca0787bd15f905761b2800703360d4c45183610352069c1af866f266608cc1e385910b1e16d49ee829101d20a8434b83bd0052176c29287050dae0f941cf87bd049e32bc66a815d15f50f1e38b80e886cb143c1ca859f17f90d4e003819b28720cae2cf80e8862b20c49e942e5962648ec5ba424b950e02dc5b6421f838206fc29c420389be4dea0fac2e5056906ae1e384171ab104669e981178b0620c49e584ca8133171c2ed85d708ea38b2003c4ab000e02bc04c80af03ca099457140af849629f204cca87079a081454940078406022404581ab0956066c0d381a90bce16bc00380af257e033c98c80a303be07ac58980990b66045412a8117080a05842b68319104e20ac29a91b90f1e1b84a3c835d0e222d2c48c8260822f16cc0ef81eb162605e47938533063211d423f82610f622ddc32f83c70df608cc18a8364822b16cc0888aec813307ac0ef80af022a095408b8b77013209849258b5a822f07ac3d88260822b159c0f581df0b5e06e4247811516960d745ad82610d56142a08ac48f0b5e06e42d58c8f0f6504462e3816108e20452003c1a7033612ac0d585e704060224003816108e20c642658255016e139c7db85451f15001e25581ab0bce080c0cd81a70352001c2b385b315da14cc12a831908ea11fc0ef81eb016e0984589865f1f1a15147dc400783be001a04cc08b011206a408885410a7207040d387410b6e0f1c98f831508ea156a003c0070a3a12ac0d481eb0356179c05b8b13040602240cd81a70672146c2b08f8504aa49e42e38f7b01320d742428f7d04763e0c23b847f022b0c642ab409983d62d2c26d8375040a2dd2003c1a9095606ac2f38561000e02dc7c0400784aa077c1018089034e05fc08a81170232071428f8f871f6a49e47cb81f503d62c4c5a5835d143212145ad85391f3e026410f800684070cac2f7820300da02440cd85b3115a14342df432b840601b4048819b065616cc456850d26650cae25585bc840706ac25581a90afe0d4c101832b0b5a47e41ea45ef8f7a159a1eac5bd0bbe179c1ea856783be159a2f3c1eb04a1177e82781c51f65177612881e51515170656e81e5151916f62de87bd03ca2b722d6c4ab0bb1092e0f28a9c8407069c0d48203049616fa101c19b035606a402082030b7d16162a38f888aff069c0cd8319099616fa224c449089611148ae4449a2ae0fe48b5438fa2c211148b940938b8e0c6404981e6842b161410a41ab833612ac0d381a9071e15fc2e082db0cde483c16d803303ca077c1308a9d09d211240d585ac8b83066c1c782550bba1e9c2e085da8bbb13fc2cf45d9872a172e28785c9955207ac5ed457f871e066c2bf84ff0ed61e9c2e0d30f0d364daa2bfc19b241e12ac1c781a7035215fc2dfc59f04a915fe33780330b5211240d5857f0b7b1ef4546457f83d61ef45b741ab8b8e06aca07438f833612ac0d4857f03ca077c1c782550b3e13fc204856115b90e3e255819b0b6a069c0d4931f05b60e3c25e824b0b5b1ef456e45a9872a143c58f457f8956066c2da81a7035215fc98f82550b3e158420485768aff13fc1c784bd0b3e1ef412a824b0aef2a342b3c1eb16dd12ae19b819b83360d7c1ae84aa833715fc0cd836489f74f2c40344f3a2361114893444188821992275c4410aed11ae22093aa881b1104206442f888210ba053c46b014d117e22f80a689d3198405344e389e6029a263c4fb014d116622c80a688cb119405344c18ace029a229c453014d112e22580a6888f111c0534445888a029a234c469014d119e23380a688c7118c05343958cc6029a177c3950eed08ce1778232845b0d6c116410186ba04020f8cd5503e111762e3845c869b05fc1a643798b7a0de20e1c3950385122e2de84e28913153c27442f987120be222dc6190dcd115e216944c85a70b1c16942cf80120b3a21bc2d90d19) (ReplayFast.packedGroup 6 0x1594381413ba70205b408c4085810a4f4c0b6835d114e021498f855b0e36241c280844302761dca221c44308ad0d660b685c706ba229c2ab85930ab6046448382f5274e0eb41ae80e71ca63acc268838d0ee619f41ac41b18b8e0d740b68139281e229c0d845658b6e4f4a0e8d3210b8e05b41af9469268206cc32681d08a8f1dbc19b454198c201ea15bc2b7216514ce15d835b076e482c27b45258a5240a20f6c2c303d9148e0de83b707b60aec3599357014636c2290d39d0d5648c214dc1e303de0a6a28fc5c70a1a49c423d87088a33457c2fa917a89c7131c27181128a0f02840ef85a28267168c0ef81e3014204cc05d44dd9bfa1aca25cc33b0d4111c63de822288cf17444094459a0320764843445588aa119c33984591e71115688a8f3708aa44aa233cf3508ce445a216cb13163e319c58b442183b2420220ed2590555101e21c83c287c345542298f4c876b1d449d440eb88e2117c075900887331464566437f8b8e14dc46084ca841f2c9c1078b7485870b0c2ce428b832e200414240e38bda178414580e2866b22ec2a78553066909ae13584b907c104c62f1841d0931028646a80a10d1223e2042c1310b6a09d42d9808525860f6c1db835b0842025c1f985d10cde0a1213ac13102da0d7408b81b282770d7415d83b709a2375c0d9813526b904c6042813081bf16042c1837e810b170c2dc8565017610b42c4858703c6037c09d87af0d66141c138827704ea02141cc437fa58e15520eec37f0f7607721bfd1bf0af60dfa12dc4c70d56143c1a441c78be60a8c12d40ff880e45a206ec50b038e03fc04180dd0d0e098c1da86ab09de2d3491589e081bb142c0e3852101061aac3b2889310d6037428f887e81ff071c0418523038e020c05d84f101d2142c35584ef0a4a27845068765111e224c8df879127d64f64111867f01fe0ab435040ff89ba03fc24688508a4b0f64102886e8a4702840ef89f685634dc401241c7838e0ac442c41c78d9602ec0dd86c301ae071c3a2850b0dc21aac388876511221e3c48c86388a43020c37c451f8cfe3572285ca570326020c93e44fb84ae0f7c78f882889cb02ec34884e5055a12f2272c0e701ca1a8493e86ab205d130e257852c897b02ec34892c28957246c2a3854320f9127e24f85470a863f6a251c2cb20ad12863c18484893f40542a28fde88e3117c2348fb2888f3da40ad8f4e882f105c80b844b201d105e2318db320190fb61f6900702b6403a1f6c4451b6640221ebc00728350f56381822487a7408c8cb92f4878f0f1c39a872d20010f1e818873b20050ece2228fb2872b039497a4365917608921abd0132042111c80543538e220a8200bc01700e109862d483950a1e077c554424d84c207941264207814a081a023c047097a4b021a7c5670b810d1612e825701910bf66d9844522c50b567d6873d1f8d0b4e3b98f590a863dca126c1eb1525081e2598498810312ec99d40278226009c5bd874b10fa46e4a188b16804f044c0138cfb17e20d3c16a40278226009c5f8865f040e098c16387031a5a1bb416983f1233645e48714027858e2fc4089826307ea15aca05834f040e1a8c46f8081004e438a040c11317e2197c1a78207058e1bb469682fd0176020412687d723721cb48ff402782260fc401342fd84c6233c06788f907ea02d47ce83f11f290046008854505f9021605d8085012e0d141a98f4709423d2a1a9c49f09463d721a2c0bb010a025c1a28ef3093a3bc21a2c0970176021477a41cf839e0a12059c0b32432016c3f4431383c6020a118c5b904610c3e0f481e3151508c600b93d300e1088e11187ef0462281419b85768463088c0f78b6e84472c643f78231165a0c3c5ca83bd00521dbc5c9822327ba4d246168efb16a2293c2e6422384460c4c502430f972608c459683b31632088c502835701021fbc32f8d5b170a0c3c2b48b8f05b6025c79c936b1ed10c3e1118a050fde19bc16d8569171d08c611882ad167d08c65c98231172a088c502830f062707a4546430f8d22515c5c242318fde21fc3b784c30cfe0ab45c28ef9167d088e5c987ef1632197c1118b2d046209945a8820716f62e542db802910fe2bac5778a4f286e2d84426871321b109961db8361185908c632f87ef0ede2e545bd868716a2318454684ef1229088e58c82ad167e0f5c10241a789ca240a0cdc0e70512019431782230fa62084217853d24b1057627f928280ab0ee48a040078336001c0ae81a70462015208ac55b08ea079a02ac19b000e06a40ae811500aa228c13283f104cf176c9e7847b0b1649c2132c36103524f741af833904ca1dbc014887f0ed627a4156869f0a422bf40ef85611731099638183f10bb611fc13c41158336001c0ae81150cbe0c3c1b081a704ca228c18984ff08ea11fc11980e9005221fc42a8a4f247a0ab407280530e72407a132c19b000e05740d3823187e2026208ac05502ba06a40cd800727ba0d7c19c811514fa2a6c1e88abb0e261da4552888f06e20b6c8df8aab28ba2a8208ac05502ba02240d3819b000e0d7c0d4833903be2c4415c83d3022a1dbc1de83710b6e176c2928b1b0ac22c6208acb21280e488458c811501d101560cd800706c206a49ee823100aa197c1324055800e066c02a876f06c208c40d493dd06be0ce4133830f158e2b349648ac280ab))))) (q (q (q (ReplayFast.packedGroup 6 0x18c487940f3804a04f42a0800f055a0d9c1a180c70176098c079862b0bc2190c326843104aa05dc015c1810e52063423087110c0e41cc7a090f302aa00aa079c025027a150400782ad06ce0d0c06380bb0e8216e407985c70866054c1a584d32541054e01285c70e8216e40de86990a1a122c576859d03fe125c17440f3804a15040bb80f2827b00942a0800f055a0d9c1a180c7027a055c465815282af009409e854106ce0d0c32181538a02115209ec025078a129409e8234801f003c62983df04ae003c0a981570ec60fec1554157804a054c3c58541001e0b141e28157027a17ec77180770a5e02f20abc0250a821b1a0a9c00f19d600940078541055a0db41998573018e02ec1a683c50e8206f412b83df0e560c0c131815709f61a6410b817303560a1c3158647045619fc1558255147e3c64216815320d241bc78890610c0e00aa0b9c025037a003c3a08541078a055c27d82ad06da0ccc2b980c701760d3416283df04ae1a4c6778ee30a5e073c07985cf147e22ac20e415798a6003e01283c50b72003c8d6412389ce030e2778112817b121c1e1400f804a003c06187b6801f1a4400740878e9a0092007c0250a8202ec156825707be0f142dc81d5017a021c43681051092003c12a88190556496401282ad0a8202ec0ce82d2810f0094156834d0a820db40de825707be0f143958333065a0e5c16084fb0bf6048c2f480f300da021a091c025078a16e40ea82ad069a15041b6821901e70674a4d408788ba204202ec899109900960798123010e017443981bb0d8600940ef86c48247211c07982530ef1035e06680d7003e020c03d80bf098203a205fc0cd01ae007c04180bf0246025c33783130b523c4c7b4818702ad048e06680d727ba1a0c00f80830b7202fc0f1866f0b8e16a42eb83f1033e3ce2066c0d7003e020c2dc80bf07760334156819302e6171c2eb80e70b760fc4193886d024505ce03d80e902e6035a0c9c0d7003e0c4a0bdc4df268905ce00f85690105033606b807b003e020c066856901d1048e0cf8f3c819b035c00f808327ba459c02185b9017e0eec0de931f0b8e0b6c93985d70e4e03349c283e907e2028c09181930b3a0e7c8f98513081e0abc24282ab246e48d443a8224824705ec013c19f1ac5007e06b93dd22ce010c2dc807b077606f42a0823118c2233c00b931f02460fa41f885c724e609c416d84ed0e4e028c15b817302da045423f847b08ea4ef42ca816d0e06229435183f107d20abc98b822b0c5213346be85e9003e046425f9109231e066c8bb401f855e1a8c1f88121099e007c43380630d12009a15bc017008609d444382b183464ef2138c7030b8e0fc41f48467008a074c44380a30b4a008c0d9947f00da47e4138425380f61dc205fc07b04a60674041823107e202fa13ac70324e606f46d886a30a02028c13a40bf833a020c03e80170b724c7c11881730b9e459c9ee80430a82233c630807b077606f40d985a5017e028c3518703008649cc03e850107d209d6443859d072e001413a855508e610c4236862905b109d645d82bd05b21c8436c81ec8327171c8b393dd008616e40de859d0a4605220b9c01706be4e0206bc25300f700940798cc30cae2ba4012865700f617143a083bb037a18ec6d888810146035c1ed8b7910760aba06bc02501e608c4629865700f651242e283bb1b62028c440938501061d743a081bd081e05cc1cf83dd07ca0c9c0f185ba80f733bc012c07b0ede4f34012407b8ede15bc3b7819301ce009497485030ede035c13a807b11b909d63b782b0817f1dfc1b5882f017e0414970802302d6005a0fac61f1199074628a84ca82634b9c7d34127824e04c40fa8773008a05b41ed81b30cd60744044808b045a1fcc16082af00f6052a0fac35f0ee504c63b88127808a05b407982b306be02640d94119856e0f241d240858bce1772022c045023200cc098812702da171c2e881f5000e229c335940f099600f404285930a2a24742a381f103a6140433780c528fe09c613885a904ea048427484ce84eb0d5c6d9842084e309c439d838e84e313cc8378ffd03b209a20fac1310a0204640b681b306be049c0fa41198232280402e4119826205b408c850504624f4c18a81ad0366037c13a871d204a493208cc16d0232017602e8086842711a422f9164826304c409dc5db01e5017602e82b0826305b4098813b03660d7c06f931f010d04ee0b68093027506c6890845b222504ee0038127032619bc263820a826305b40988007114d04c60b6934302620ccc1af81e70ef104c6019816d0e3a15442a5924d002600243378285027606cc0d6835f026212d425b87a7010d04c64008425026214b209dc13b1d5e11a46b6413b88ca118c6b84127808a049c57781d10361049e09d81270ee506c6022803302da09c43814127808a0cdc2e3813b02da16dc3a887530baa140409381b104260d641808a4f0876132a109c04104250c0628a83591c2a00ec0a583d6836305b40d687eb0cde4a7c8128a4f249a0f0a093c0450b8e16dc2ea8501066e00cc0b681270a1a206c0d8940f0de21bdc20f871d06024f2c9a181ff0cce00242498217236e35d42e58d7101e2372a1acc045006605b4138c7eb06b238ea022c16d010e017401282710326141414484c701ca01140738458827703cc500813b06ba) (ReplayFast.packedGroup 6 0x118c1c743918722112c1fc915287230e448ad439d8016004c048439b9f621cf47e4435186a22dda1c8c44522d10e3e6d9815b22a10dee7fd873520350b5630c830c8493026c0e09214843b046416b82d483eb14341a541e7843a1bb412441a98432031c04d805d043206840fa837b02760a140d481a303ce4e9c1c78301031a07d40d1855703ce193410c809b018e1a8c156812711764cac390438f8432026c0fd820b06fb139c04241f583ea18741c8837d000e086404d80c703420e3c64f86a4871f36841be41f586fa001c0d78219013606840fa80c7071d0e461be8007035e086404d81a103ea031c381838f80ba22641c7843b00f21cec224438f89020dfe2a9822486fb06d409d83f105890dee02587fc86e304ec176847311790d3e3de834e86db0b04459825280f30db4225807886db4454222911e84e34794112402584e200920e8c1d100490dae2a3802486cf1504012436388ce00921aec51f00490d661bf802481330264012411182220092168c2d10049099e1338024822f045c0124231846200921abd4690049045608a8024862b0c5401240b3816600921a6c4cb004905760ae8024869749c40124343a872009219bc4f100490cce204802482b3056401242db85b60092041c0830049024e0498024865b1fa40124327a432009210ac21500490c7e20180248633174c0124103820600920fdc1fb00490c4e27e802483cf079c012431186e20092186c57900490c0618c802483fb07f401242f9a79e00920c8c19100490bb69e9802485b30cdc01242d38e2e0092162c3b100490b0640d8024857b1d3c01242b790a20092154c7a700490a964468024853b1fdc01242838d7a009212bc76b0049094e325802484874714012423da7ba0092014c029004908d6a5880248457522c012422998c2009210cd31f0049085e577802483b721fc01241d5a2ce00920e7ca01004906ee6358024836f4c3c01241aba41200920d0d3210049066e98d8024832b225c01241938e1200920c7c88b004906362e38024830f16cc01241818ede00920b9c4ff0049055e2eb802482a71754012413d8ba20092083c5cf004903be2dc8024818f16dc012409b8b6a009203cc3f9222501d61528024802300942c785870bae16641ce859508ce004406680250e82163c2c38ace802300942c7839d0b3216542c385d708ce0bb4002839b0e861d04008817f0ee600ac23f84790d1e11cc0db81b3036a041404d856302da4f8c01382a1063e00bc0a580ef00ea010c03c8287097d026e2c785951cb6155415080ef00ea01e40e5885b1d563a542b080590d3901e6121823d10c20c3443240759cd2150c73d402b804a1d042c785870bae0e742cc859508ce1dcc176802b00ea01f41f8889f013501d6012802b0e82163c2c385d7073a16642ca84670ee60bb41f8807508f6031c73787430b1e0e443a083970b2a1cec39a8ec91d9a42ec03c40c787221d041cb94f1296a0a0c03cc079065a05b40d182f909ad01e63a0919711763c9c09c930280eb227ca788d72805700942c7839d0b3216542c385d708ce11d40db81b3087e52d4a6e8e6e804f4f8c34040158a360d3a008c0250b1e0e742cc85950b0e175c2338011002a11d423f8027004a0be401e858f0b0e175c1c885950f16244c2ab8eb305421c8ca5a837a804f00942c78587036e175a00ac0250b320e742ca858f0b0e175c17680bb0e8200540ed8026802b00942cc839d0b2a163c2c385d705da067405d4011804a16641ce85950b1e161c2eb82ed017600141cd87410056065400a82df028e33b414381e9033a0042015c0250b320e742ca858f0b0e175c17680bb08ce1d0c3a0847f08f600ac1be8f2700ea01e438394f1004a163c2c38e250bad01e6012858f073a16642ca85870bae0bb4002839b1c8e0a1a03ac7410d4601d40f480a080eb06546f9402b8176163c2c3800507360e743a0859505be051c676828703c623442d18da2802b06746ab40118e8202843518d76801f49549cf4009804a16e41e291ad004a004400483c504ae003c1ef87cb11d5003e0088009078a003c0de93790bda0a8c14e4011804a150415683c5037a0e5c1c8802a801300942a082ad001e08a41a1836300f2004401283c50b7246b4012800f0a820054004807900ea05242654015804a0054475402b86da095c401839f0ee600ac1a68e7c802b009400782ad0a8200549ed8515020e0414063937907be0b14a54831d0ee604f401540c7804a171c32786510abd003e0128541001e0aa2015c77309c9003e0128541001e0ab41b380c7005621dc09e91f302ee28041d1402b855a00ac3b9413d900a06840c78f16818f031c0128541055a003c12a8691017607bc0f18b5b06222d2a079c06d24ed031e012800f018e15042dc85c701e600f40a485570f364c7a079c025078a5072063c0250a820f142dc85091d3d00ae007802b018e00943e385411cc6023403685f10995031e01287c70a820ab41b38343011a01b4008402b804a00ac2a0800f055a0d9c1a180c701e6004612a81770e460042079c0250a8216e407988f11cb6169c35e86c681e700942e387410a8216e40de80bd094a1af4a34812900264772015c0250a82003c1568367018e02ec13185b9027a03cc2529377083211b40588f19263e0d9c1a1825502ee1c8c0e5802b031a)) (q (ReplayFast.packedGroup 6 0x1cec8b0870305620b1c0fc90f9046e0c1400187c3041200c413183a31f65000e03086b9272e0884001828903b2039480441f9800e06bc24883ad1ca5074e00381d3222d07160039117038a154c0e9c73522c507160039117035e4d2439d9160812301ac0008301031a071420580910aa90716205818d00d600040a980c7060201cc08880070aaa155c88990b90f060f8c0d190f722ae0bfc11b812080b70634035800100e60c0402d801508ee06c62aa855702da396a048c61b26f500560488481011606340a980c70b12161c09d8111000e00540d785a50aa606c411286252726492486e91cb240106c60fe80e5023f0abc13d88ae802b024408f8481086206340a985890276068c08a801505661c8445d86db10be437200ac091269207f40d4832703f604440d890c9055a0df400a917e836306340a980c70b12161c09d829505e60b8c12e9372823f022c0c68153018e161c003866b024e0644156821105e60eb2048c4810862022c0c68153018e16242c381a903f60444003809102da19ac093811507be1c6c0c880c30646047c26e82f50759047e09d87030c520fbc26640c387be2024175814a812306a40488481031a054c06381fd064e0c04003853d02fe0d6408f85530362030c28d84eb107e1f34235833d0072434a0d8d17b2256226c87e9085060a2f4c5e5868517a9030e0e281b110ce127406141c5a26a44e424e92e325e2044a0d8c0c3093a146484692bd16fe2c4418290fe823f0c041ac81a9012206340a981fb000e14f40bf88310346029c01bc51d006d029e824823b207900de01b846b102a210427540918c26182c869405b80d600040fe807303520c9c18081fb0222001c022839d0122303c1ac9319007e016c20584e3012a44ac87e90551f7e08fa03cc2cd0945016e180818d0aaa01e4336805a80d701cc088800700d251fc036808900d60114053839107da41fc0ec8470814f19541f680a702b641dc0d890f6814f056c889400180e60444003817f0002022c01d803d008a06bc053811f208a410c205815b2091047e29e811f0caa074c2a984510e62447208fc11f0aa619bc890411f823e444c2059116823f19bc0d5913b0a3a3f6424d40a7800e000401e81af007606ac0458045007e1384039811100fa047c29b85530816071411a80a703f2441411fc2370a3a2a8a0fcc51d03f1029e39e81ab22c6029c2ef90f9104a0c1c1fb4235847609140ad9051207e0c1c11a423ba0b641041838237046b2c440ef8a9a838b06ac11d81c52072056c81e41c5a20a071411a423b9f36056c7cb4235847642f411a90be8477056c28e90d9060e2b4211ac23f060e2a6a08fd1f9023d07e60ef8222823f00f401d81ab01160114039811104c2016e8a990531f7214740e28aa3068e2b42000c073000e14f40bf809108ea11fc08f81a303a608d48a990530a3a00dc275883f0f9a4974235861303f2182c861939322de0b1c02d80011f7108d60bf853d000e01cc0d1873d03a7444c89084512089047e048847f08ea001c0d7811f2692074c1d8912083f307e48a9860f22e507e6302860322ad074e39e8234823f024423f8475000e4ce40398091023e0b242f0809908ea156c088800703a61cf4873823b0e6e449c9d391230fb6439c318906d0bfe0c0c99292370d72449442b81f8859311d40e88539069a165404c855b000e06bc0c682bd08fe087c08884911ca6097494482b10c521d5435182ad0ee50ac617a8ff083f31afc22041d38bfe0634048847503a2001c0d782bd00e611fc088853d02fe454c890907f03a607e487d8061060a0ac49ca82210c6e0a2497c9170856300e43e787d10f8a4c8c164820d089e000c13182c722e607640a587030c76403a0fcc475000e11fc890809903a214e41a685950ab606bc039821f02221244729832904ba4a2439d917302363fc20e9c475000e11fc89081d10a720d342ca85930132156c10f823721f61244729832906460a7c6be83ef0749047e23a81d10a720d3428985950ab601cc23f821f0222001c08f81d322a6448483f8613007207e487d84911ca60ca412e8839046b1cec8b941f9846e018418281f9272a088431b828901ce45c20fcc7cf0f8a083422782c70e0a45ca0e9c09908ea156c0398111000e074c0fc873d21ce08ec39b9127274e21c4971912306d6076c89286bf0b9107e623a834d0a2601cc088800706061cf4303911320da439c01c823b264a1cdc3e791270f8a4f0c38241d388ea074429c834d0a2616542ad8073043e044400384911ca60ca412e88390e7a0ec208fc47508fe001c99c4111831a061c0d0850d115622b41a582b1012101ce0c68073034222ac0b04073808201cc3138235061901ce22d811f0082001c03e8111218642a40398045073a02440fc85a500d6418c84e81b183b208fc1654073831a047c22d811121860af40398737218904460c6811f080a001c08881b103a60af403983b18e6e449a0e9c405023e001c0d880411c16118c7fc911f03a603b47d1411188b6047c020873d022201141ce8e0b01221694807806b20fe076487d823705970c1458841118e7a116c0c6811f000e022423d82bd02220c0403981a302da230417f917320a643ec16582372945047e020806d023d0e962fe935705690e8e06480cf014a0c9a1c8c55b0c82063445a438f8722) (q (ReplayFast.packedGroup 6 0x8640db8021284e16c20dbc03f00820d848f4808902720c041a593b7030e14d437e81d304320b4410f826703f6025c156818501ce1f7439185b10ca60fa40858436808300fc09c81fb008209543888229024605e6126923b00c1025e10d8007035d01060c382ed0e1a1dca01fc03f02f2025c02080330b3e0a8201fc03f00824d9c1bc84bb060105e609c81b506c21dcc04b40af80d60a3a04bc18705da034c195403f82720d2c180809723f204e40fa809726660d2c2c5800703f2381c01f817909ee1c8c0e883cb039613a40574179827205e437d81870696162c3b98156812f04e40fa81ad0cde101a020c501030e06ec04b9367027206dc180836125ee0d2c02091e883f705cc19941f984aa0b4c07441f1833e41ca05ac1f1017202d457c41f1817230ea008c3890021023e337808e83cf1cdc82f41d983b2150c2c241d99f2215147dd41d3830e04e494841d185fa45640ad9174838b06cc48481b4836307dc241804b05a906ae0638218832b060409d412d83f6005a03cc079293903fe0f181e924fa18f4545408f850a05cc0d580bd03ea023c129850d030e063407f8493092a12c4259812d028610d410081d50ee6073a096c1f504a602f492682e911fa076c961408f84a61bd42868187025a04e43fd890f031a05cc047866f017a065407f81ab835611a422f8e84835735c40ad8d64832b124c24a81ff086a008a0aac187025a207a06fc0d90dc9033609882ad1d1e04ec8fc866f077211e40aa852b01be033407485690176015404c8e5b045615840ca80d904450656816872d20550266a05926f06c20262066c66f019a053206fc18d0206055c72d83db01be0fca0aac13b23f20ab4747813119de076c68e8151880205362dd81df0d562b02098c2ad01c9047e08f8f571b663d9a08fc45308d245d207cc9ed01f22b4a08dc50d288d045e063814c8223084c22340a1814211141f040ff86c6055a07cc15502a22a3a062c5d901fd025e33780f9018a140404b828481f30314280838f0352104a062c0c507e214048ea8187036e0c041da40c5a74620d40cb40af8e220bf48ba4061815e07ac03040c38d5a2eda053c18d030e023a050c3e108be3d5204cd1e9231901ce355824c80c3077c5894033800210ac0c6809b057a000c28688ad06ae0a0c019806a80b70d5427a8c5e806f018423d811100e6024401b818d057a001c1568091034608f406783dd00620b4c000842b02063dc41cd87832192016a01bc061006e00c404585a504ba001c15681a3047a06341ae83dd05120b4c15e821f0112000429e83ef00220e7c04c84a10152463446b4099813243749248364813318bc0678099232e031402d87311f5d026611282ff109d0246030847b022201cc01b8007055a0f74018818d05a60af40458089000210ac08a81d1116a12448cb88bb0782437400f92bd0e6e0872039c007043e022c000842b02da19ac00f81d1069a052c2ca891080c300c4045800108560634180855702da018201bc001085611ec088807302da00dc015810280e711ec0888007043e022c04480010856063404c81d1069a06bc09e85390b26165412e8073090a1acc00f891c80e7001c0d7847b0222022c039801f018501ce000842b03a214e412e811508f6044400382ad07ba00c40c682d3057a0224039919711760aac86e92bd003e04c402dc6a311a20b5c02d8866806f11ec08881a302da1e0c015818d057a001c156823d019e11ec08882d307ba00c47b8870321920e6c0f3821c8057068c001808b0b4a0004215803100c211ec0c682d3000e05fc01585550a2600dc91b86ff044900de215818d0aaa144c9cf823d09c20b4c15e853d01220a24156825d019e02b406782250dfe09fc2ff8625014e028431a80c5006e445a062d10500ca10bc41187d514ba0d1c11340a1a26e3f1486a9101046e0b5a048c0e5045e024406d869f06aa089418b811f10ce1a1419f913706920d1c07c409181ca408a015c0010856000c045803100c204f42d2818d05a6001c10f80890a9e465c250802b072a0974921806987ba04f4155925107de00442ce402b8a9e022c2d28031000e087c0c6802b01da16740988497040d01860c68153060212040ca88bb0aa900c6000842b031a11fc18081b0800700040308003034601a4215866f241e0f5c1f6826101da0eca001c003006201140c682d3000210ac2ad834d0e16024c28084e1116a19bc0308091033227c470a4091855a039413083ed004b48cc34f4003800600c40c682d3000210ac1a685970b26024c0e88117045207c41dd88ef004901a60b38069034607ec0d580c50a01000e001813a80e7218c1a6406b831a16942a7824880c3010421391e508b60114000842b117618b4112405b83be028201cc01f05b100c616c834e80070bb404d8500800301cc03580010006016c0ad80610caa1204302818d02a6031c2c48587035204ec08880072266082c2a9870310e206bc16382950c4a0ac404a81f90072226c10687c9102e103401880a302360fa4162406183fa06a4193812280b7000c035800100e6001c02d800701ea03ec39e8fa1257a3fda02dc73d222900c639e826a800701ac00081fd00e606a4193805b0122454c8ad84e30352457c0e290bd0c1a001c88b818d02a6031c2c3813b03f6044429e817f0116074c2a981af20f2) (ReplayFast.packedGroup 6 0x3c00f803506be06d433785630006005c1ed8247004e05cc04382cf0295009e01a835f001e007c10b81b30006005c0b481b50cde00dc04c8041013a1b7c2b185f707de03a41ed824700ba00bc2838131050e010c0a58187004e12b2020c3ef054e4d8414b82ad0c32120c00881730642033c1844037803e00d41af866f0006005c10b83db00aa450412b8383019e1a8c197830b008d00d6001866f006a05cc12b83f1054206d40d9810502fa06cc037801f095900d63378003002e00d409d8479006e033413287e503b60264115804718524a74020814b1c45011e28383fc8083000c00b8c29253a052c9d94037819a033a01ac003002e0fc401a81b302c61b8c0be403587e206cc0c0805d0132000c00b801f006a0ab40184035907a000c00b803502a1007e0018202801f007c3218003001e22fc0d940318a0e00ba012c26d054d003e33784730006097c337846f08e6065404c829d03fa190c426832706c2000c04b800ba04a2662001c0030cde000c188800b030e00fc0d0850d08e611e401380750da6094a005c00305b6010400783610016508c1f883eb07ca0c7c1b88161019a00c44278e1d055d002e001800f06c2002c012917907e200c616d823102760dc40678479009d0096001800f05b60fc4066400f800600c416d8311036a026402e80250c82003c0978043185200bc0238506801f000c012864106220b6c02e80310132003c01780bf0a0d003e0018037004a190418882db0062026423c81b5024606cc0b3865506ce0ab4098800f02950096188800305b600c404c803708f206d409181b302ce05b432a86690bca012402b8367055a04c40a58721001f003c01283c680af01240018031036605b418882db006e063402b80ef045207541dd823107d209d202bc0030cd2179401881b302da0c4416d805d0132141c390802e8093000c334861b006206cc0b680a906220b6c02e8099036a238409780431852011c2838f2302420b5c7e54047855a039c0a84037800600c40d9816d05b606d409183010362190c01b855303520c4441e8099005e12fc156813101b6016c80c40378cd20d6430d889c8057033c35184bf05ae3f0c39e8fa880070c4402380370006011c015823107760d9c07780331b620754051823d0346001c2be8229037a01040c6804907d21562024c311009100ae023831100560114024c12702da0242015c047062200ac01bc001085606340c3803f0a1a07241ab81a3114100ae0238007000210ac0198311006e30dc067827b055a08bc1e983550d3e037c06d86e900ae197c08c802b232e156a01bc0470092022c0448007000210ac1888037055a03942118075232e014e97a80ed25c900de0238037055d0126001804780920d8418883f1017e073c023826903be0282023c31100920d841f881cf0e0604ec05f806b00a63d9407b80f11f8e011c8104053809202fc1b0806b01620d7c1f882ed0b060d6418881cf0e06090418f813b07ca0fac029804104c211b41a68103029e0694427839f049e079c06185490445030e0ef8aa115322a6c5548aab01b20ebc15c83d10d0a0772035c0eb00d606b40248311017a0d7c029836106da500429b804101ae0fc41f583e5063e0c54523864d073e0a6406882ad04ee09cc9ab81c70c5209041fe81ff2696100402dc33f176e030c342805a81a3033c8e3824101a103ae02480bd06be0d84035836d062209a40ef80d701430e6437588f680d7012405e8361062206942a981f50e060fc413c40538092026c1f882ec809301040c681b5036605ac024803f076e0a54035809b05b60924176854d00a602f41c5812a80d70284024803f00d606d40ac80bd233e0e04029948c814301240d985530a9a08a40b681b50622063411282f711823c6405080af94fa2c8458f87b1162d02860ef8a9b15422aa406c84f4809301240d981b5020a0104188818d0e0602840ea812d06ce04bc93981cd09120892050c703020a052c025837f0179012605081b302d606d40828041062206342d082db009204dc05740498e06052c0258043009230a405e93431e32048413080eb1ec901ae280828a80a706d40d9816b052a04d41db816d0082049402982db00d609c2092c1c1031a02f4142854d0aa604f4112840f058502860d9816d036a014c05e8553044a103c2a6816b008206340c381cf118e070405083e9039d014e0d9816d036a0c6c02582250a9e014c0c38139039e213c1f481b30b4a0704020818d01430fbc1614053809622ec21440418b0e004410c400f86c2003c029804101ca16ec06c831106c200fc1e383ff0c2e1bfc16d8513024601d4239837a80830104007c1550ac61cc407383610452049405091f9001e0712050c2190136048c39a912e801f06cc0b580e50622039c007925501420b6c04c81850d3e0f1a0c2c4e101ca0abc04c88af078e34741aa86f30e260d243428b5e824b039c0c291f9024906161a9813a824b19bc1b081b3024a01dc934825e824b0d840da8125036619bc114848302e605f4371806f0801058609d810327620c520aac73101ce0d8439a913680a703942dd80d924c901063888052807f04e401f81fb012e01041b091e911c202240db816102aa07d401081850b6106ee8ca873d228d00861b083b7004216c20dbc03f00820d8447091e9076e04e40fd8097030e)))) (q (q (ReplayFast.packedGroup 6 0x5c00e82ad0036035407a80ed0042007c156800f02760fbc0ca800b000e000c899820b001a49641779363007e078200fc66f107a007a010c6a3019e141c7e0401f8016022c23e800f03fa000c00b82bd065a230c02f803080370074156800f02760fbc1f4819503fa002c003801b0246026c0a9858f0b22007c010866f08fa473c4614021a04608940338299241e4af41cf818f25061054994401f801e002c00d81230136054c2c781fd003a0ab405980fb02760fbc0ca8003000e1c8c26f810126f64c0c97a920525c9006e00d86a9003a0ab4007813b07de0fa40ca80030016001c00f806705320e9c90792bd004a008439184df0e5643749bd871f09020664154853300190086001800b000e003c0ca801d055a04ec1f483ef00361aa400f8067257a009494e8c29241e0a840fe84ab0346008486480952266502c23e8079065a018c26a4025a182266c899401f803e01b4860899b2045007e6e38dc905421ac4177872309be0e7c16e937b006e14e420b401b803a000c005800f02760a840ca8017000e006c00f901901e64964358401f855a019c90792bd2556007c35185072305007e0fe813b02ba063c154909f08b6082a00dc01d055a003c0fe813b0016001c09180fb0036019c90792bd255605740c782a91f56427c22d92e68037003c00581230136054c2c8858f003a0ab407d800302760a841f783e9002e001c00d923724b221d4811401b9ef200ec1a280c900620e7c00d81c3275e127c19085b0803b000c007813b0542005c07380e5029a0abc00f9019003a048c04d8152803f03d434f80db242248bc3b2401d8b22163c2c0800f0006002c00b814d01ca039c09d82a107d207f480c812301f603047bc828126ae13240268025006a112c0858538801f000c0058017000e003c0c0821703b60ef410a801d1b4234741f9838d07ba039c07280ad185a363419b83431192022400f814d00560364486802e805706041de83f307ba0534616833701ca039c01592cb066100ae06d8a7d162e02dc7bc401f852a0efa007c0030016005c003801f02e611fc007802b07420ee42838041017202d44688b4d02250106067839a8057003c005801f08fe00aa01ac0e7004a15147ee402b8016001c61682ad2282000c074801701ce1c8c01a401d87063b1a007c01f02e6002c10f8011000e0fa41f78107027a003c00e81ed072600ac29c87cb021606ba015c1070022002c00f821f07d20fbc0b9813d001e00740f6859d005611fc0458003002e001c00d80a50082052c17380528083041c008800b003e087c1f483ef02e604f4007801d03da0e4c23f8003000e06bc2d886b3064a0f5200ec00b043e001c001801d0a72145c01b9298803b042408681ae801f0fbc1f4800b003e087c008801d0a22003c29c839f006f096412e82ae803b00fc015813d020e002c00f847508f6087c044800301d200442ce834b0a62068c1d484d7014a0072007c393007e00ac1f7800b003e11fc23a8173043e000c0748011002e001c2c98511021e14e405680cf055a09ec01b8529001e4a24112403781ce000c0058017000e06bc1928035829a1c440dd400f834614a400781190e760dca015c10707de0fa4005801f08fe05cc10f80890022000c00b800705320e7c07292ab253a0ab414f80690d461b7428b803f07ea141c433802a80630f741a282aa805f039c0a6901e804b039c0a69010803f000c195401d83b203b424f400f81b64bd2006d13309ae082a005c00f001600341f881110006003400583f102761404451835f06c2003c25d80b103b6007c94f88fd035a10f43d6811f003a072a00fc00d07e2000c451800f04f10036005800f000606cc21c80bd03ee140404d84bb0b3e0a42005c00f001607dc05e8173001a0fc41f78107027a227c0da81b30096041400f881d001e002c05e800d07e206d400180170366041402581f702e60fbc083813d113e007c0a5852707d2060400885751216070429681ed19da0294055884f005e0a1c283401f800600fc8cf842905f614cc2f182bf0932004c0be400d801e002c0fb8173017a003401f83611ee2467c44f8380801b0854007800b03ee05cc05e8003002e00341af80552282227c0da81b3019e1ed41c2804b02ca242c05680e5053e3c6416b92e4801b000c391831f001e002c0fb8173002202f40018017003e06d40d683eb07ca003413c9477004a076c37893e9073e19e43ab4025817a07dc13c8623029e0f941f5831f002223f4a3387ad073e093c0fb81731016030c057401f801e056413c400b8006005c007801f0276095c236802506c20d7c01a8097006e00c4151840f0bda08ac00540378006228a018c3e507d60c7c09d8011073e0a6401889990dc6409411580372722010495783fd02a20ab409940418be651aa01bc1db0cf20f3a018c3e50276004418f85eb006208ac47e875703b500d61af83610006003c0d28077087e26640be810d069600c65278278804b007c00193af036a06cc0828077087e05f41ed832f0706450200fc00307e206cc03b8999087e06d40828181275e05f4007855d11fa0892007c00f0b06162c0ab83f10366000c0da81d7020a0fbc00b82d30b2e16543378027057a007c28b883d00ba00fc2fb803502d2009401882ad259a00dc06d83c6806f0534308873501c1009e2f292b8801f) (ReplayFast.packedGroup 6 0x5e00480d7003200240038181001e05fc0a38143030e06842868011067600fc00b82df005a4e4401d83fc80330124003c00702fe016c009c0d70011001e00480d7000e004c004835b0001004e19d825702fe0024003805927324bec00982ad045a0002009c00700b205fc0af800927324bec0098029006e00049b180348027009c00788d10b461a8c7c78ef503163ea2003c33b00b200240bf9399000e00648f94007804a001a007c04f00960cec007847b04a615a400e400f801205fc007802f00564f6c009804d0f1600f40a2891300f613448cb404d82fe00bc009800f0056002402688710c4a13dc8cb402b805e003c004817f002600aa017c00f005e135c026c055001100be004800f0e461b4c0bf9365005e1342015ca4f0055003e0bf800f005e0134004800f0002060c02a8702809b003c0c38051009315a4150400f8676003c14184750095003e007833b022a05fc731400f86760024024804d0e06060c0b7800906b60edc0bf80d71816003c9bf404d8676002403d81db0356187423a855b00ea05bc36a800f0e0a368427b402b8e061e841de8181022d00060008027094d00260278009007e0cea004c02703de2db402681e9150e013c14d813f169600ac00483688057009c5b68b75164e083c1d5901d034e0ddc0158868809b009c0f7804d0ee6095c19d404f804e00c62b88222804f077c027825b03ca013c0f1802701b20f6425480310176279c16d801480630104018404f83c6009c28580030499009e01c81bd01de03640f181e50042142c05d84bd09de1c541ec86ab009e12341a4874118a64074029850f0cfe0b6c01388b080571e341374013802600aa00dc0130035016e009831280b3004c17c40578026064202ac01305a5014e009859c80a3004c0ab402d80260e9c016404f8a1629649848a20809b2ddc5ba801f16d9012e0098192809305c408e40478026060400180a70a1a0a941c3808e8087039425c901e8083004c15e403f8026066a01dc0ff017500de06380e2806b000c208400f801e4252018c0030061009e36a85248043000c041401f8d5613e4342901d06de49fa00bc24304a6106c23691ef003d004e00b818d002600540f481e30006008493e93bb14f9008606b8012802f1c440c68013002a01c430a4013806a004c010818d002e09542c685810b1609340398765111e224c44a91bf0f2200dc2cf8561044600fc5a591fb06a2009c5b6825702e60a32013c1b90b5e123c013853f0ffd00de0f58035802600840c68017150e2a4c1e68023840a29f2006c00d036500860c68013002e0954126807309de03641ec91d1098a224c3c880508027004c0f184bd0569004e0c68255002615a44ff4013879a295c0f788fe800f0624003400b830e00fc0c681a1002200d401b80230042002c16d91f3002604a4425400b8a1a061c0c6859d020a00ec425800a8077063445d833509861092010c023006a00dc01f869527fe00ec33780208077061c0c6803f05b602ec95f801b1b12067c6b04023806a00dc0d0818d039e14340c381f504861bf401d81c1037e166c011884b00ee1f6c2f586410102008415b801b032d00ee00883b7030e1674257819707ce0b840f64037807e4c9a01ac1a1002214340c683b7030e0d6c1ed82bb006a21244878141032d00d60e082c28067068400882c106ae1934286818d24260edc0c3843305b611b410d825302821f6c173802307b607040f6403185b20942000c001002a000c2b4807103d203e2000c00302ee1c8c000801507e207c2017d3db02e900b6928859c8057061c286875e804f123c26c401f82360d3200ac00301b900060009093005e422c00381730cdd0006017908b000e05cc0ad8db308d241ec8418f17009a00043c24007804e424c0188015206e00ac78b8027212600bc845802d08f641ec39e9075000e02ec406880f252611d4841862f0ad21cc4217909900ca389c8354015805a00bc845802b1e2e11d40139093007a003c05d808d0ad21cf400f907505e20052015c07d0436009c849802f211601f401580bd063600c639b9096805b00bc280908a804f00bc84588c91e2e00bc8458501033a00bc845847920f611cc05d8003005a00c4320939b212e250428d88150e762104013866920ea13ac30d853d20ce1c9411c831d20d500c60189082805b00bc845847920f600b4239908300b2113403f90970f324e6c9498f99213100c684c855b0a860952017c4e1027500ae78b84691e2e05cc10d802b01ee3e4a015c04300563c5c07e908a80573c5c2348e1302e600ac84c8737212e00bc05d82310e7a1b8c065816320ea266c05282f1031a073c2a581cc805f067478b402b88e61cc48494025831a0c62010c0251b660082012cd7108a63a6a010c4691ad1007e03882a101d2050c0699398803b095401480e880370fc40ab401582920d32007c1a3001b000c16c806100060b64126800d0066197c001948304a9003600182d906fa003c00182d9049a0034030865f000e06bc00a84750036045411982548037000c38582d902f1005600380892266082c9a4831b1136456c3278015013d003e001800d011611fc29d802706020d3412a812304fa12aa006c00d08560004999400d801a140401980030b7d0036049800304aa04b433781f30189002e01184950a01000e001800f032a)) (q (ReplayFast.packedGroup 3 0xe412683cd040a0182005c4e102e6000400580390a16001628780048017000c12685d90a410026001802709c20b92003c00300ad00160018001004e142c29089fe8007000400180bb008219bc00080270006142c28784c70042278405d80150f7a088c0238a0d0d5648ac4fb82ad01ce010a000c04f030e0004007800900361ee2000c33b004e005c0008031001e002400580328003009c00480070302005c002801302fe000401f81e924fa0c3c00f8a94800300240038017000200d426f82bb06b6004c1db818102fe4e6443892fb05f613448658d7d24ad00161db83970b0e0014008804b043200041ad817b0069) (q (ReplayFast.packedGroup 2 0x93400283cd03d6008a002c003004e000401c8007000a05cc0428293049a002438882550e261c2c5ad8a8704962cec0b68341058200345a58b1304460ce4102837509b500160018027000e140400080090e261c4412a804500162d6a000c001000e138405d850b02e60012004c0070002000c004800b0176) (ReplayFast.packedGroup 0 0xc01380010072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32483 : (runProg 6 (evenMask 217) (s32483,get4 s32483 0) p32483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h60 h63 h64 h72 h79 h80 h84 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s32483 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,Z7125,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4927 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5408 u84 84) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z6242,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z158 8),Z3875,Z7367,(R u8 Z158 8)⟩,⟨(R u88 Z1137 88),(R Z5059 u79 79),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1865 u108 108),Z5579,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2736,Z6536,Z2736,Z2736⟩⟩,⟨⟨(R u1 Z408 1),(R Z4216 u79 79),Z7619,(R u1 Z408 1)⟩,⟨Z1359,Z5178,Z1359,Z1359⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5736,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z2994 u124 124),Z6744,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4536,Z7806,(R u16 Z566 16)⟩,⟨(R u93 Z1484 93),(R (R Z5273 u79 79) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z6022,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3319,Z6907,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,Z7160,(R u65 Z32 65)⟩,⟨Z957,Z4955,Z957,Z957⟩,⟨Z1759,Z5449,Z1759,Z1759⟩,⟨(R u113 Z2555 113),Z6368,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4066,Z7495,(R u65 Z221 65)⟩,⟨(R u88 Z1181 88),(R Z5079 u84 84),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1940,Z5612,Z1940,Z1940⟩,⟨(R Z2783 u120 120),Z6584,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z485,(R Z4247 u79 79),Z7699,Z485⟩,⟨Z1400,(R (R Z5206 u79 79) u84 84),Z1400,Z1400⟩,⟨Z2156,(R Z5779 u120 120),Z2156,Z2156⟩,⟨(R (R Z3047 u124 124) u127 127),Z6800,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4599,(R Z7845 u64 64),(R u44 Z585 44)⟩,⟨Z1500,(R (R Z5308 u79 79) u120 120),Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z6082,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3359,Z6982,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,Z7221,(R u65 Z65 65)⟩,⟨Z999,Z4986,Z999,Z999⟩,⟨Z1818,(R Z5490 u120 120),Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z6408,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,(R Z4126 u84 84),Z7531,Z283⟩,⟨(R u93 Z1292 93),(R Z5111 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1966,(R Z5648 u120 120),Z1966,Z1966⟩,⟨Z2843,Z6656,Z2843,Z2843⟩⟩,⟨⟨Z505,Z4345,Z7725,Z505⟩,⟨Z1419,(R Z5229 u79 79),Z1419,Z1419⟩,⟨(R u44 Z2193 44),(R Z5843 u120 120),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6837,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4675,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),(R Z5345 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2363 109),Z6132,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3467,Z7011,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3813,Z7309,(R u1 Z102 1)⟩,⟨Z1091,(R Z5017 u120 120),Z1091,Z1091⟩,⟨Z1834,Z5532,Z1834,Z1834⟩,⟨Z2647,Z6444,Z2647,Z2647⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4174 u120 120),(R Z7563 u64 64),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1337,Z5143,Z1337,Z1337⟩,⟨Z2030,(R Z5698 u120 120),Z2030,Z2030⟩,⟨Z2946,Z6692,Z2946,Z2946⟩⟩,⟨⟨Z536,(R Z4454 u120 120),Z7756,Z536⟩,⟨Z1451,(R Z5251 u79 79),Z1451,Z1451⟩,⟨(R u60 (R u44 Z2245 44) 60),Z5986,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3209,Z6869,Z3209,Z3209⟩⟩,⟨⟨(R u16 Z781 16),(R Z4904 u79 79),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1606,(R Z5376 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z6182,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3530,Z7082,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,Z7131,(R u65 Z19 65)⟩,⟨Z905,(R Z4932 u79 79),Z905,Z905⟩,⟨Z1733,Z5424,Z1733,Z1733⟩,⟨(R u49 Z2527 49),Z6272,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z176,Z3879,Z7375,Z176⟩,⟨Z1148,(R Z5063 u79 79),Z1148,Z1148⟩,⟨(R Z1869 u108 108),Z5592,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2750,Z6550,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z441 65),(R Z4226 u79 79),Z7624,(R u65 Z441 65)⟩,⟨Z1374,Z5185,Z1374,Z1374⟩,⟨Z2083,(R Z5743 u120 120),Z2083,Z2083⟩,⟨(R Z2998 u124 124),Z6759,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4546,(R Z7811 u64 64),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u93 Z1488 93),(R Z5280 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),Z6030,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3326,Z6923,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,Z7165,(R u1 Z37 1)⟩,⟨Z979,Z4961,Z979,Z979⟩,⟨Z1763,Z5459,Z1763,Z1763⟩,⟨Z2574,Z6378,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z233 65),Z4086,Z7513,(R u65 Z233 65)⟩,⟨Z1193,(R (R Z5084 u84 84) u120 120),Z1193,Z1193⟩,⟨Z1947,Z5620,Z1947,Z1947⟩,⟨Z2787,Z6594,Z2787,Z2787⟩⟩,⟨⟨Z491,(R Z4266 u84 84),Z7703,Z491⟩,⟨Z1404,(R Z5212 u79 79),Z1404,Z1404⟩,⟨Z2172,Z5797,Z2172,Z2172⟩,⟨(R Z3051 u127 127),Z6807,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z605,Z4604,(R Z7851 u64 64),Z605⟩,⟨(R u29 Z1504 29),(R Z5320 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),Z6092,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3413,Z6987,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,Z7242,(R u65 Z69 65)⟩,⟨Z1009,Z4996,Z1009,Z1009⟩,⟨Z1822,Z5497,Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z6416,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4144,Z7541,(R Z294 u72 72)⟩,⟨Z1315,Z5122,Z1315,Z1315⟩,⟨Z1971,Z5666,Z1971,Z1971⟩,⟨(R (R Z2864 u24 24) u64 64),Z6664,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z509,(R Z4356 u120 120),(R Z7729 u64 64),Z509⟩,⟨(R u60 Z1423 60),(R Z5235 u79 79),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2209,Z5855,Z2209,Z2209⟩,⟨(R (R Z3179 u61 61) u64 64),Z6842,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z684 16),(R Z4680 u120 120),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1536 93),(R Z5353 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),Z6140,(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,⟨Z3495,(R Z7026 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3827,Z7321,(R u65 Z116 65)⟩,⟨(R Z1116 u24 24),Z5024,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 Z1838 44),Z5546,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6500,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4183,Z7580,(R (R Z352 u79 79) u103 103)⟩,⟨Z1344,Z5151,Z1344,Z1344⟩,⟨(R u39 Z2036 39),Z5710,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u60 Z2958 60),Z6704,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z546,(R Z4498 u120 120),Z7770,Z546⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5256 u79 79),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z5994,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z6873 u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4911,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u88 Z1641 88),(R Z5383 u84 84),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2510 113),Z6200,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3540,Z7087,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,Z7141,(R u65 Z23 65)⟩,⟨(R Z930 u84 84),(R Z4939 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1737,Z5434,Z1737,Z1737⟩,⟨(R u49 Z2531 49),Z6286,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3883,Z7386,(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1171 u24 24),(R Z5068 u79 79),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5599,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2759,Z6560,Z2759,Z2759⟩⟩,⟨⟨Z455,(R Z4231 u79 79),(R Z7632 u64 64),Z455⟩,⟨Z1383,(R (R Z5196 u79 79) u84 84),Z1383,Z1383⟩,⟨(R u109 Z2116 109),Z5756,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6768,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u16 Z576 16),Z4566,Z7835,(R u16 Z576 16)⟩,⟨(R u93 Z1492 93),(R Z5293 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),Z6052,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3335,Z6930,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,Z7170,(R u1 Z41 1)⟩,⟨(R Z985 u84 84),Z4973,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1799,(R Z5469 u120 120),Z1799,Z1799⟩,⟨(R u49 Z2579 49),Z6386,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z256,Z4104,Z7518,Z256⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z5093,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1953,Z5633,Z1953,Z1953⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6608,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z497,(R Z4296 u84 84),Z7709,Z497⟩,⟨Z1409,(R Z5217 u79 79),Z1409,Z1409⟩,⟨(R Z2183 u108 108),(R Z5803 u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6815,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R Z615 u108 108),Z4616,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1508 29),(R Z5325 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2339 45),Z6102,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3427,(R Z6991 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3767,Z7255,Z88⟩,⟨(R u29 Z1044 29),Z5003,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1826 44),Z5510,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2617 113),Z6428,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z298,Z4151,(R Z7545 u64 64),Z298⟩,⟨Z1327,Z5131,Z1327,Z1327⟩,⟨(R u39 Z1983 39),Z5675,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2916 u61 61),Z6674,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z518,(R Z4408 u120 120),Z7733,Z518⟩,⟨(R u60 Z1429 60),(R Z5240 u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2232,Z5958,Z2232,Z2232⟩,⟨Z3195,Z6848,Z3195,Z3195⟩⟩,⟨⟨(R Z719 u80 80),(R Z4695 u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5358 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2475,Z6152,Z2475,Z2475⟩,⟨Z3503,Z7032,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3835,Z7349,(R u65 Z126 65)⟩,⟨(R Z1121 u24 24),Z5042,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1848,Z5554,Z1848,Z1848⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6514,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z4198 u79 79),Z7585,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1349,Z5158,Z1349,Z1349⟩,⟨Z2042,Z5715,Z2042,Z2042⟩,⟨Z2978,Z6721,Z2978,Z2978⟩⟩,⟨⟨Z558,Z4519,Z7783,Z558⟩,⟨(R u29 Z1470 29),(R Z5262 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6006,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z6882 u64 64),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4917 u120 120),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u88 Z1650 88),(R Z5388 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2514 113),Z6214,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,Z7093,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,Z7148,(R u65 Z27 65)⟩,⟨Z934,(R Z4946 u84 84),Z934,Z934⟩,⟨Z1752,(R Z5439 u120 120),Z1752,Z1752⟩,⟨(R u113 Z2551 113),Z6358,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z194,Z4051,(R Z7397 u64 64),Z194⟩,⟨(R u88 Z1177 88),(R Z5075 u84 84),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1920 u103 103),(R Z5604 u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2778,Z6572,Z2778,Z2778⟩⟩,⟨⟨Z478,(R (R Z4238 u79 79) u120 120),Z7692,Z478⟩,⟨Z1393,(R (R Z5201 u79 79) u84 84),Z1393,Z1393⟩,⟨Z2136,Z5769,Z2136,Z2136⟩,⟨(R u63 Z3018 63),Z6793,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4574 u120 120),Z7840,(R u44 Z581 44)⟩,⟨(R u93 Z1496 93),(R (R Z5299 u79 79) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),Z6068,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,Z6951,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,Z7205,(R u1 Z45 1)⟩,⟨Z992,Z4980,Z992,Z992⟩,⟨(R Z1813 u103 103),(R Z5477 u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2589 49),Z6396,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z263 8),Z4115,Z7522,(R u8 Z263 8)⟩,⟨(R u29 Z1255 29),Z5100,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1960,(R Z5639 u120 120),Z1960,Z1960⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6620,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z501,(R Z4308 u84 84),Z7720,Z501⟩,⟨Z1413,(R Z5223 u79 79),Z1413,Z1413⟩,⟨Z2187,(R Z5812 u120 120),Z2187,Z2187⟩,⟨(R u60 Z3067 60),Z6833,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4656,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),(R Z5340 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),Z6120,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3460,Z7003,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,Z7280,(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),Z5010,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,Z5526,Z1830,Z1830⟩,⟨(R u60 Z2639 60),Z6436,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4167,Z7555,(R u39 (R u8 Z309 8) 39)⟩,⟨Z1331,Z5138,Z1331,Z1331⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z5689 u120 120),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u113 Z2933 113),Z6682,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z531,Z4442,Z7739,Z531⟩,⟨Z1434,(R Z5245 u79 79),Z1434,Z1434⟩,⟨(R Z2238 u108 108),Z5966,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3205,(R Z6855 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u16 Z729 16),Z4704,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5366 u84 84),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R Z2485 u80 80),Z6160,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3510,Z7054,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,Z7356,(R u65 Z130 65)⟩,⟨(R u88 Z1132 88),Z5049,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1856,Z5572,Z1856,Z1856⟩,⟨(R u113 Z2714 113),Z6524,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4211 u79 79),Z7591,(R u8 Z366 8)⟩,⟨Z1354,Z5163,Z1354,Z1354⟩,⟨(R u8 Z2046 8),(R Z5721 u120 120),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2990,Z6734,Z2990,Z2990⟩⟩,⟨⟨Z562,Z4530,Z7789,Z562⟩,⟨(R u29 Z1475 29),(R Z5268 u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2299 45),Z6014,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6897,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4923 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5401 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z6226,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3575,Z7119,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,Z7126,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4928 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5410 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z6258,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z160 8),Z3876,(R Z7369 u64 64),(R u8 Z160 8)⟩,⟨Z1138,(R Z5060 u79 79),Z1138,Z1138⟩,⟨(R Z1866 u108 108),Z5587,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2743,Z6540,Z2743,Z2743⟩⟩,⟨⟨(R u1 Z420 1),(R Z4218 u79 79),Z7620,(R u1 Z420 1)⟩,⟨Z1360,(R Z5179 u120 120),Z1360,Z1360⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5738,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z2995 u124 124),Z6746,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4538 u120 120),Z7808,(R u44 Z569 44)⟩,⟨(R u93 Z1485 93),(R Z5275 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z6024,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3320,Z6911,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,Z7161,(R u65 Z34 65)⟩,⟨Z959,Z4956,Z959,Z959⟩,⟨Z1760,(R Z5450 u120 120),Z1760,Z1760⟩,⟨(R u113 Z2556 113),Z6369,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4070,Z7496,(R u65 Z226 65)⟩,⟨(R u88 Z1182 88),(R Z5081 u84 84),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1943,(R Z5613 u120 120),Z1943,Z1943⟩,⟨(R Z2784 u120 120),Z6586,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z486,(R Z4248 u79 79),Z7700,Z486⟩,⟨Z1401,(R Z5209 u79 79),Z1401,Z1401⟩,⟨Z2161,Z5781,Z2161,Z2161⟩,⟨(R (R Z3048 u124 124) u127 127),Z6801,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z593,Z4600,Z7846,Z593⟩,⟨(R u29 Z1501 29),(R Z5314 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z6084,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3394,Z6983,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,Z7238,(R u65 Z66 65)⟩,⟨Z1003,(R Z4987 u120 120),Z1003,Z1003⟩,⟨Z1819,Z5492,Z1819,Z1819⟩,⟨(R u113 Z2604 113),Z6410,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z290,Z4130,Z7533,Z290⟩,⟨(R u93 Z1293 93),Z5115,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1967,Z5653,Z1967,Z1967⟩,⟨Z2846,Z6658,Z2846,Z2846⟩⟩,⟨⟨Z506,Z4347,(R Z7726 u64 64),Z506⟩,⟨(R u60 Z1420 60),(R Z5230 u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u44 Z2197 44),Z5845,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6838 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z671,(R Z4677 u120 120),Z671,Z671⟩,⟨(R u93 Z1533 93),(R Z5346 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2364 109),Z6134,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3488,Z7022,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3816,Z7311,(R u1 Z103 1)⟩,⟨Z1095,Z5019,Z1095,Z1095⟩,⟨(R u44 Z1835 44),Z5535,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u60 Z2648 60),(R Z6446 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4175 u120 120),(R Z7565 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨Z1341,(R Z5144 u120 120),Z1341,Z1341⟩,⟨(R u39 Z2032 39),Z5700,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u60 Z2947 60),Z6694,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z537,Z4462,Z7757,Z537⟩,⟨(R Z1460 u84 84),(R Z5252 u79 79),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z5988,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u63 Z3229 63),Z6870,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4905 u84 84),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5377 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z6184,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3531,Z7084,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,Z7134,(R u65 Z20 65)⟩,⟨Z906,(R (R Z4933 u79 79) u120 120),Z906,Z906⟩,⟨Z1734,Z5426,Z1734,Z1734⟩,⟨(R u49 Z2528 49),Z6274,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z182,Z3880,(R Z7376 u64 64),Z182⟩,⟨Z1167,(R Z5064 u79 79),Z1167,Z1167⟩,⟨(R Z1870 u108 108),Z5593,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2754,Z6552,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z446 65),(R Z4227 u79 79),Z7625,(R u65 Z446 65)⟩,⟨Z1377,(R Z5188 u120 120),Z1377,Z1377⟩,⟨(R u45 Z2084 45),Z5745,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2999,Z6761,Z2999,Z2999⟩⟩,⟨⟨Z573,Z4547,(R Z7814 u64 64),Z573⟩,⟨(R u93 Z1489 93),(R (R Z5281 u79 79) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z6036,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3328,Z6924,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3674,Z7167,(R u1 Z38 1)⟩,⟨Z980,(R Z4962 u120 120),Z980,Z980⟩,⟨Z1765,Z5466,Z1765,Z1765⟩,⟨Z2575,Z6380,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z239 65),Z4087,Z7514,(R u65 Z239 65)⟩,⟨Z1200,(R Z5086 u84 84),Z1200,Z1200⟩,⟨Z1948,(R Z5621 u120 120),Z1948,Z1948⟩,⟨(R u63 (R u39 Z2795 39) 63),Z6596,(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨Z492,(R Z4274 u84 84),Z7706,Z492⟩,⟨Z1406,(R Z5213 u79 79),Z1406,Z1406⟩,⟨Z2179,(R Z5798 u120 120),Z2179,Z2179⟩,⟨(R u60 Z3054 60),Z6810,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4607 u120 120),(R Z7852 u64 64),(R Z612 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5321 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),Z6094,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3417,Z6988,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,Z7243,(R u65 Z70 65)⟩,⟨Z1013,Z4997,Z1013,Z1013⟩,⟨(R u44 Z1823 44),(R Z5499 u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2614 113),Z6418,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4146,Z7542,(R Z295 u72 72)⟩,⟨Z1321,(R Z5123 u120 120),Z1321,Z1321⟩,⟨Z1972,(R Z5668 u120 120),Z1972,Z1972⟩,⟨(R (R Z2865 u24 24) u64 64),Z6666,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z510,Z4374,Z7730,Z510⟩,⟨(R u60 Z1426 60),(R Z5236 u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2229,(R Z5864 u120 120),Z2229,Z2229⟩,⟨(R (R Z3180 u61 61) u64 64),Z6843,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z696,Z4687,Z696,Z696⟩,⟨Z1553,(R Z5354 u84 84),Z1553,Z1553⟩,⟨Z2435,Z6146,Z2435,Z2435⟩,⟨Z3496,Z7028,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R Z7331 u64 64),(R u65 Z117 65)⟩,⟨(R Z1117 u24 24),(R Z5025 u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1841,(R Z5547 u120 120),Z1841,Z1841⟩,⟨(R (R Z2677 u84 84) u120 120),Z6504,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u8 Z354 8),Z4184,Z7582,(R u8 Z354 8)⟩,⟨Z1346,Z5152,Z1346,Z1346⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5711,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u60 Z2959 60),(R Z6708 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z547,Z4506,Z7773,Z547⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5258 u79 79),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z5996,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z6876,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4912,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u88 Z1643 88),(R Z5384 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2511 113),Z6204,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3543,Z7089,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,Z7142,(R u65 Z24 65)⟩,⟨(R Z931 u84 84),(R Z4941 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1749,Z5436,Z1749,Z1749⟩,⟨(R u49 Z2532 49),(R Z6292 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3884,(R Z7387 u64 64),(R Z191 u84 84)⟩,⟨(R Z1172 u24 24),(R (R Z5069 u79 79) u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1905 109),Z5601,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,Z6562,Z2768,Z2768⟩⟩,⟨⟨Z459,(R Z4234 u79 79),Z7688,Z459⟩,⟨Z1388,(R (R Z5197 u79 79) u84 84),Z1388,Z1388⟩,⟨(R u109 Z2121 109),(R Z5757 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6773,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u16 Z577 16),Z4567,(R Z7836 u64 64),(R u16 Z577 16)⟩,⟨(R u93 Z1493 93),(R (R Z5294 u79 79) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),Z6058,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3337,(R Z6931 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3682,(R Z7171 u64 64),(R u1 Z42 1)⟩,⟨(R Z986 u84 84),Z4974,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1800,Z5471,Z1800,Z1800⟩,⟨(R u49 Z2586 49),Z6388,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z257,(R Z4106 u120 120),Z7519,Z257⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),Z5096,(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,⟨Z1954,(R Z5634 u120 120),Z1954,Z1954⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6610,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z498,(R (R Z4298 u84 84) u120 120),Z7710,Z498⟩,⟨Z1410,(R (R Z5218 u79 79) u120 120),Z1410,Z1410⟩,⟨(R Z2184 u108 108),Z5805,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 Z3061 60),(R Z6817 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4649,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1509 29),(R Z5330 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2356 109),Z6106,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3451,Z6995,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,Z7259,(R u1 Z89 1)⟩,⟨(R u29 Z1056 29),Z5006,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u44 Z1827 44),Z5511,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2626,Z6430,Z2626,Z2626⟩⟩,⟨⟨(R Z299 u72 72),Z4155,Z7552,(R Z299 u72 72)⟩,⟨Z1328,Z5132,Z1328,Z1328⟩,⟨(R u39 Z1984 39),(R Z5676 u120 120),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2921 113),Z6676,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z519,Z4414,Z7735,Z519⟩,⟨(R u60 Z1431 60),(R Z5241 u79 79),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2235,Z5960,Z2235,Z2235⟩,⟨Z3197,Z6850,Z3197,Z3197⟩⟩,⟨⟨(R Z720 u80 80),(R Z4696 u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5359 u84 84) u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R Z2482 u108 108),Z6154,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3505,(R Z7033 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,Z7351,(R u65 Z127 65)⟩,⟨(R u88 Z1122 88),(R Z5043 u120 120),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1850,Z5567,Z1850,Z1850⟩,⟨(R u49 Z2682 49),Z6516,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4202 u79 79),Z7586,(R u8 Z360 8)⟩,⟨Z1350,Z5159,Z1350,Z1350⟩,⟨(R u8 Z2043 8),Z5718,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2979,Z6723,Z2979,Z2979⟩⟩,⟨⟨(R Z559 u79 79),Z4520,Z7784,(R Z559 u79 79)⟩,⟨(R u29 Z1471 29),(R Z5263 u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6008,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z6883 u64 64),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4919,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R Z1655 u80 80),(R Z5397 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2515 113),Z6216,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3568,(R Z7094 u64 64),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,Z7150,(R u65 Z28 65)⟩,⟨Z936,(R Z4947 u84 84),Z936,Z936⟩,⟨Z1753,Z5441,Z1753,Z1753⟩,⟨(R u113 Z2552 113),Z6360,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4054 u79 79),Z7490,(R u1 Z195 1)⟩,⟨(R u88 Z1178 88),(R Z5076 u84 84),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1924,Z5606,Z1924,Z1924⟩,⟨Z2780,Z6578,Z2780,Z2780⟩⟩,⟨⟨Z481,(R (R Z4239 u79 79) u120 120),Z7694,Z481⟩,⟨Z1394,(R (R Z5202 u79 79) u84 84),Z1394,Z1394⟩,⟨(R u44 Z2150 44),(R Z5770 u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3041,Z6795,Z3041,Z3041⟩⟩,⟨⟨(R u16 Z582 16),(R Z4575 u120 120),(R Z7841 u64 64),(R u16 Z582 16)⟩,⟨(R u93 Z1497 93),(R Z5301 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),Z6072,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3352,Z6953,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,Z7207,(R u65 Z62 65)⟩,⟨Z993,Z4981,Z993,Z993⟩,⟨(R Z1814 u103 103),Z5479,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2590 49),(R Z6398 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z267,(R Z4122 u79 79),Z7523,Z267⟩,⟨(R u93 Z1281 93),Z5105,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1962,Z5641,Z1962,Z1962⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6624,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z502,Z4326,Z7721,Z502⟩,⟨Z1415,(R Z5224 u79 79),Z1415,Z1415⟩,⟨(R Z2188 u108 108),Z5838,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6834,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4658 u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),(R Z5341 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2360 109),Z6126,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3462,Z7007,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,Z7281,(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),Z5012,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,Z5527,Z1831,Z1831⟩,⟨(R u60 Z2642 60),Z6438,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4170,(R Z7556 u64 64),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1332,Z5139,Z1332,Z1332⟩,⟨(R (R u39 Z1999 39) u47 47),Z5691,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u113 Z2934 113),Z6684,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z533,Z4447,Z7742,Z533⟩,⟨Z1440,(R Z5247 u79 79),Z1440,Z1440⟩,⟨(R Z2239 u108 108),Z5974,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3206,Z6857,Z3206,Z3206⟩⟩,⟨⟨Z741,(R Z4714 u120 120),Z741,Z741⟩,⟨(R u93 Z1580 93),(R (R Z5369 u84 84) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6162,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3512,Z7059,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z139,Z3868,(R Z7361 u64 64),Z139⟩,⟨(R u88 Z1133 88),(R Z5052 u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1857,(R Z5573 u120 120),Z1857,Z1857⟩,⟨(R u113 Z2726 113),Z6528,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R Z4212 u79 79),Z7599,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1355,Z5172,Z1355,Z1355⟩,⟨(R u8 Z2049 8),Z5723,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2991,Z6737,Z2991,Z2991⟩⟩,⟨⟨(R Z563 u79 79),Z4531,Z7803,(R Z563 u79 79)⟩,⟨(R u29 Z1477 29),(R Z5270 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),Z6016,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3316 u120 120) u124 124),Z6903,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4924 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5403 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6232 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3585,Z7120,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R Z7127 u64 64),(R u1 Z11 1)⟩,⟨Z883,(R Z4930 u79 79),Z883,Z883⟩,⟨Z1712,(R (R Z5413 u84 84) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6260,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z161,Z3877,Z7371,Z161⟩,⟨Z1140,(R Z5061 u79 79),Z1140,Z1140⟩,⟨Z1867,Z5588,Z1867,Z1867⟩,⟨Z2748,Z6546,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z434 65),(R Z4219 u79 79),Z7621,(R u65 Z434 65)⟩,⟨Z1368,Z5181,Z1368,Z1368⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5739 u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z2996 u124 124),Z6748,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4539 u120 120),Z7809,(R u16 Z570 16)⟩,⟨(R u93 Z1486 93),(R Z5278 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),(R Z6026 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3323,Z6914,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3654,(R Z7162 u64 64),Z35⟩,⟨Z960,Z4957,Z960,Z960⟩,⟨Z1761,Z5454,Z1761,Z1761⟩,⟨(R u113 Z2557 113),Z6370,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4078,Z7498,(R u65 Z227 65)⟩,⟨(R u88 Z1184 88),(R Z5082 u84 84),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1945,Z5615,Z1945,Z1945⟩,⟨Z2785,Z6588,Z2785,Z2785⟩⟩,⟨⟨Z488,(R Z4254 u84 84),Z7701,Z488⟩,⟨Z1402,(R Z5210 u79 79),Z1402,Z1402⟩,⟨Z2170,(R Z5784 u120 120),Z2170,Z2170⟩,⟨(R Z3049 u124 124),Z6803,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z594,Z4602,(R Z7847 u64 64),Z594⟩,⟨(R u29 Z1502 29),(R Z5317 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z6086,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3395,Z6984,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,Z7239,(R u65 Z67 65)⟩,⟨Z1004,Z4991,Z1004,Z1004⟩,⟨(R u44 Z1820 44),Z5494,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2605 113),Z6412,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z291,Z4134,Z7536,Z291⟩,⟨Z1304,Z5118,Z1304,Z1304⟩,⟨Z1968,(R Z5659 u120 120),Z1968,Z1968⟩,⟨Z2852,Z6660,Z2852,Z2852⟩⟩,⟨⟨Z507,Z4351,Z7727,Z507⟩,⟨Z1421,(R (R Z5231 u79 79) u120 120),Z1421,Z1421⟩,⟨(R u44 Z2198 44),(R Z5848 u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6839,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4678 u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1534 93),(R Z5347 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2365 109),Z6136,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3489,Z7023,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,Z7312,(R u1 Z104 1)⟩,⟨Z1102,Z5022,Z1102,Z1102⟩,⟨(R u44 Z1836 44),Z5536,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2651,(R Z6448 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z4176 u120 120),(R Z7566 u64 64),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1342,Z5146,Z1342,Z1342⟩,⟨(R u39 Z2033 39),(R Z5703 u120 120),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u60 Z2949 60),Z6696,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z541,Z4470,(R Z7758 u64 64),Z541⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5253 u79 79),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z5990,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z6871,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4906,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u88 Z1637 88),(R (R Z5378 u84 84) u120 120),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2508 113),Z6192,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3534,Z7085,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7137,(R u65 Z21 65)⟩,⟨Z907,(R Z4935 u79 79),Z907,Z907⟩,⟨Z1735,Z5432,Z1735,Z1735⟩,⟨(R u49 Z2529 49),Z6278,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3881,Z7383,(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1169 u24 24),(R Z5066 u79 79),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1871,(R Z5594 u120 120),Z1871,Z1871⟩,⟨Z2755,Z6556,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z447 65),(R Z4228 u79 79),(R Z7626 u64 64),(R u65 Z447 65)⟩,⟨Z1380,(R (R Z5194 u79 79) u84 84),Z1380,Z1380⟩,⟨(R u109 Z2110 109),(R Z5748 u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6763 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u44 Z574 44),Z4548,(R Z7817 u64 64),(R u44 Z574 44)⟩,⟨(R u93 Z1490 93),(R Z5283 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z6046,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3331,Z6926,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,Z7168,(R u1 Z39 1)⟩,⟨(R Z983 u84 84),Z4969,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u39 Z1770 39),Z5467,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2576 49),Z6382,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z244,Z4099,Z7516,Z244⟩,⟨(R u88 Z1229 88),Z5089,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1950,Z5623,Z1950,Z1950⟩,⟨(R u63 Z2796 63),(R Z6600 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z495,(R Z4277 u84 84),Z7707,Z495⟩,⟨Z1407,(R Z5215 u79 79),Z1407,Z1407⟩,⟨Z2180,Z5800,Z2180,Z2180⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6812,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4608 u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1506 29),(R Z5322 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2337 45),Z6096,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3418,Z6989,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R Z7247 u64 64),(R u65 Z71 65)⟩,⟨(R Z1015 u24 24),(R Z4998 u120 120),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1824,Z5501,Z1824,Z1824⟩,⟨(R u113 Z2615 113),Z6420,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4147,Z7543,(R Z296 u72 72)⟩,⟨Z1322,Z5125,Z1322,Z1322⟩,⟨Z1974,Z5670,Z1974,Z1974⟩,⟨(R (R Z2866 u24 24) u64 64),Z6668,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z511,Z4378,(R Z7731 u64 64),Z511⟩,⟨Z1427,(R Z5237 u79 79),Z1427,Z1427⟩,⟨Z2230,Z5954,Z2230,Z2230⟩,⟨(R (R Z3181 u61 61) u64 64),Z6844,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z715,Z4688,Z715,Z715⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5356 u84 84),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6148,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3498,Z7029,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,Z7344,(R u65 Z118 65)⟩,⟨(R Z1118 u24 24),Z5027,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1845,Z5549,Z1845,Z1845⟩,⟨(R (R Z2678 u84 84) u124 124),Z6510,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R (R Z4190 u79 79) u84 84),Z7583,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1347,(R Z5153 u120 120),Z1347,Z1347⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5712,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u60 Z2962 60),(R Z6712 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z548,Z4515,Z7774,Z548⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5259 u79 79),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u44 Z2255 44),Z5998,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z6877 u64 64),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4915,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1645,(R Z5385 u84 84),Z1645,Z1645⟩,⟨(R u113 Z2512 113),Z6210,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3563,Z7091,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,Z7143,(R u65 Z25 65)⟩,⟨(R Z932 u84 84),(R Z4942 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1750,Z5437,Z1750,Z1750⟩,⟨(R u113 Z2549 113),Z6350,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3885,Z7390,(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1173 u24 24),(R Z5071 u79 79),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1906 109),Z5602,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,Z6564,Z2769,Z2769⟩⟩,⟨⟨Z466,(R Z4235 u79 79),Z7689,Z466⟩,⟨Z1390,(R (R Z5198 u79 79) u84 84),Z1390,Z1390⟩,⟨(R u109 Z2122 109),Z5759,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3009 60),Z6777,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4571,Z7838,(R u44 (R u16 Z578 16) 44)⟩,⟨(R u93 Z1494 93),(R Z5296 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),Z6060,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3339,Z6948,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,Z7177,(R u1 Z43 1)⟩,⟨Z988,(R Z4975 u120 120),Z988,Z988⟩,⟨Z1811,Z5474,Z1811,Z1811⟩,⟨(R u49 Z2587 49),Z6390,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4107 u120 120),Z7520,(R u8 Z261 8)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),Z5097,(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,⟨Z1956,Z5636,Z1956,Z1956⟩,⟨(R (R Z2835 u120 120) u127 127),Z6612,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z499,(R (R Z4300 u84 84) u120 120),Z7718,Z499⟩,⟨Z1411,(R Z5220 u79 79),Z1411,Z1411⟩,⟨(R Z2185 u108 108),(R Z5807 u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6829,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4651,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1510 29),(R Z5335 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2357 109),Z6114,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3454,Z6998,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,Z7266,(R u1 Z90 1)⟩,⟨(R u29 Z1057 29),Z5007,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1828,Z5514,Z1828,Z1828⟩,⟨Z2628,Z6432,Z2628,Z2628⟩⟩,⟨⟨Z300,Z4156,Z7553,Z300⟩,⟨Z1329,Z5133,Z1329,Z1329⟩,⟨(R u39 Z1987 39),Z5687,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2927 113),Z6678,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z522,Z4422,Z7737,Z522⟩,⟨(R u60 Z1432 60),(R Z5242 u79 79),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2236 u108 108),Z5962,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3199,Z6852,Z3199,Z3199⟩⟩,⟨⟨(R Z721 u80 80),Z4702,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5361 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6156,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3506,(R Z7036 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R Z7352 u64 64),(R u65 Z128 65)⟩,⟨(R u88 Z1124 88),Z5045,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1851,(R Z5568 u120 120),Z1851,Z1851⟩,⟨(R u113 Z2708 113),Z6518,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z4203 u79 79),(R Z7587 u64 64),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1352,Z5160,Z1352,Z1352⟩,⟨Z2044,Z5719,Z2044,Z2044⟩,⟨Z2982,Z6726,Z2982,Z2982⟩⟩,⟨⟨(R Z560 u79 79),Z4526,Z7785,(R Z560 u79 79)⟩,⟨(R u29 Z1473 29),(R (R Z5264 u79 79) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6010,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6887,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4921 u79 79) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5398 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z6220,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3572,Z7103,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3644,Z7158,(R u65 Z29 65)⟩,⟨Z941,(R (R Z4948 u84 84) u120 120),Z941,Z941⟩,⟨Z1755,Z5444,Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z6362,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4055 u79 79),Z7492,(R u1 Z206 1)⟩,⟨(R u88 Z1179 88),(R Z5077 u84 84),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1936,Z5610,Z1936,Z1936⟩,⟨(R Z2781 u120 120),Z6580,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z482,(R (R Z4240 u79 79) u120 120),Z7695,Z482⟩,⟨Z1395,(R (R Z5203 u79 79) u84 84),Z1395,Z1395⟩,⟨(R u44 Z2151 44),Z5772,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3045,Z6797,Z3045,Z3045⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4593,(R Z7842 u64 64),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u93 Z1498 93),(R (R Z5303 u79 79) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),Z6078,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3355,(R Z6958 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3725,Z7209,(R u65 Z63 65)⟩,⟨Z997,Z4982,Z997,Z997⟩,⟨Z1815,Z5488,Z1815,Z1815⟩,⟨(R u49 Z2591 49),(R Z6400 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z281,(R Z4123 u79 79),Z7525,Z281⟩,⟨(R u93 Z1286 93),Z5109,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1963,(R Z5643 u120 120),Z1963,Z1963⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6628 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z503,Z4336,(R Z7722 u64 64),Z503⟩,⟨Z1416,(R Z5225 u79 79),Z1416,Z1416⟩,⟨Z2189,(R Z5839 u120 120),Z2189,Z2189⟩,⟨(R u60 (R u44 Z3072 44) 60),Z6835,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4659 u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1530 93),(R Z5342 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2361 109),Z6128,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3463,(R Z7008 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,Z7285,(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),Z5014,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1832 44),(R Z5528 u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u60 Z2645 60),Z6440,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u39 Z320 39),Z4171,Z7559,(R u39 Z320 39)⟩,⟨Z1333,Z5141,Z1333,Z1333⟩,⟨(R (R u39 Z2001 39) u47 47),Z5693,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u113 Z2939 113),(R Z6688 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z534,Z4451,Z7745,Z534⟩,⟨Z1442,(R Z5248 u79 79),Z1442,Z1442⟩,⟨(R Z2240 u108 108),Z5978,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3207,Z6858,Z3207,Z3207⟩⟩,⟨⟨(R Z750 u47 47),(R Z4715 u120 120),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u93 Z1581 93),(R Z5373 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6166 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3527,Z7064,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z141,Z3873,Z7362,Z141⟩,⟨(R u88 Z1134 88),(R (R Z5057 u79 79) u84 84),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1860,Z5575,Z1860,Z1860⟩,⟨Z2731,(R Z6532 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z4214 u79 79),Z7606,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1356,(R Z5174 u120 120),Z1356,Z1356⟩,⟨(R u8 Z2050 8),Z5732,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2992,Z6742,Z2992,Z2992⟩⟩,⟨⟨(R Z564 u79 79),Z4534,Z7804,(R Z564 u79 79)⟩,⟨(R u29 Z1478 29),(R Z5271 u79 79),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2306 45),Z6018,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3317,Z6904,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4925 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5404 u84 84) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z6238,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3589,Z7122,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3614,Z7128,(R u1 Z18 1)⟩,⟨Z894,(R Z4931 u79 79),Z894,Z894⟩,⟨Z1723,Z5421,Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z6270,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z165,Z3878,Z7373,Z165⟩,⟨Z1146,(R Z5062 u79 79),Z1146,Z1146⟩,⟨(R Z1868 u108 108),Z5591,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2749,Z6548,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z440 65),(R Z4220 u79 79),(R Z7622 u64 64),(R u65 Z440 65)⟩,⟨Z1369,(R Z5183 u120 120),Z1369,Z1369⟩,⟨(R (R Z2082 u72 72) u120 120),Z5741,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2997,Z6753,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z571 16),(R Z4540 u120 120),Z7810,(R u16 Z571 16)⟩,⟨(R u93 Z1487 93),(R Z5279 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),(R Z6028 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3325,Z6922,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,Z7164,(R u1 Z36 1)⟩,⟨Z962,Z4960,Z962,Z962⟩,⟨Z1762,Z5458,Z1762,Z1762⟩,⟨(R u113 Z2558 113),Z6372,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4079,(R Z7500 u64 64),(R u65 Z232 65)⟩,⟨Z1186,(R Z5083 u84 84),Z1186,Z1186⟩,⟨Z1946,Z5618,Z1946,Z1946⟩,⟨(R Z2786 u120 120),Z6592,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z489,(R Z4258 u84 84),Z7702,Z489⟩,⟨Z1403,(R Z5211 u79 79),Z1403,Z1403⟩,⟨Z2171,Z5796,Z2171,Z2171⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6805 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z599,Z4603,(R Z7848 u64 64),Z599⟩,⟨(R u29 Z1503 29),(R Z5318 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),Z6088,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3412,Z6986,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,Z7240,(R u65 Z68 65)⟩,⟨Z1005,Z4992,Z1005,Z1005⟩,⟨Z1821,(R Z5495 u120 120),Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z6414,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z293,Z4143,Z7540,Z293⟩,⟨Z1307,Z5120,Z1307,Z1307⟩,⟨Z1969,Z5665,Z1969,Z1969⟩,⟨(R Z2861 u64 64),Z6662,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z508,Z4352,Z7728,Z508⟩,⟨(R u60 Z1422 60),(R Z5233 u79 79),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u44 Z2199 44),(R Z5853 u120 120),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3158,Z6840,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z683 16),(R Z4679 u120 120),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1535 93),(R Z5350 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),Z6138,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3493,Z7024,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R Z7319 u64 64),(R u65 Z115 65)⟩,⟨Z1114,Z5023,Z1114,Z1114⟩,⟨Z1837,Z5545,Z1837,Z1837⟩,⟨(R (R Z2675 u120 120) u124 124),Z6496,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4182,Z7579,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1343,Z5148,Z1343,Z1343⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5708,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u60 Z2957 60),(R Z6700 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z542,Z4495,Z7761,Z542⟩,⟨(R Z1462 u124 124),(R (R Z5254 u79 79) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u44 Z2251 44),Z5992,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6872,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4910,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1639,(R Z5380 u84 84),Z1639,Z1639⟩,⟨(R u113 Z2509 113),Z6196,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3536,Z7086,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,Z7139,(R u65 Z22 65)⟩,⟨Z908,(R Z4937 u84 84),Z908,Z908⟩,⟨Z1736,Z5433,Z1736,Z1736⟩,⟨(R u49 Z2530 49),Z6284,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3882,Z7384,(R Z189 u72 72)⟩,⟨(R Z1170 u24 24),(R Z5067 u79 79),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5598,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2757,Z6558,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z452 65),(R Z4229 u79 79),Z7628,(R u65 Z452 65)⟩,⟨Z1382,(R (R Z5195 u79 79) u84 84),Z1382,Z1382⟩,⟨(R u109 Z2115 109),Z5754,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3002 60),Z6765,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u44 Z575 44),Z4553,Z7834,(R u44 Z575 44)⟩,⟨(R u93 Z1491 93),(R Z5292 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),Z6050,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3333,Z6927,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,(R Z7169 u64 64),(R u1 Z40 1)⟩,⟨(R Z984 u84 84),Z4970,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1789,Z5468,Z1789,Z1789⟩,⟨(R u49 Z2578 49),Z6384,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z247,Z4103,Z7517,Z247⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),Z5092,(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,⟨Z1951,Z5632,Z1951,Z1951⟩,⟨(R u39 Z2797 39),Z6606,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z496,(R Z4280 u84 84),Z7708,Z496⟩,⟨Z1408,(R Z5216 u79 79),Z1408,Z1408⟩,⟨Z2182,Z5802,Z2182,Z2182⟩,⟨(R u60 Z3056 60),Z6813,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4615,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1507 29),(R (R Z5323 u84 84) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2338 45),(R Z6100 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3422,Z6990,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z87,Z3765,Z7251,Z87⟩,⟨Z1042,Z5002,Z1042,Z1042⟩,⟨Z1825,(R Z5504 u120 120),Z1825,Z1825⟩,⟨(R u113 Z2616 113),Z6426,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4148,Z7544,(R Z297 u72 72)⟩,⟨Z1323,Z5128,Z1323,Z1323⟩,⟨Z1975,Z5673,Z1975,Z1975⟩,⟨(R u49 Z2895 49),(R Z6672 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,Z4402,(R Z7732 u64 64),Z512⟩,⟨(R u60 Z1428 60),(R Z5238 u79 79),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2231,Z5956,Z2231,Z2231⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6847 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4694 u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5357 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2469,Z6150,Z2469,Z2469⟩,⟨Z3500,(R Z7030 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3832,Z7347,(R u65 Z125 65)⟩,⟨(R Z1119 u24 24),(R Z5038 u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1847,Z5552,Z1847,Z1847⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6512,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4194 u79 79),Z7584,(R u8 Z357 8)⟩,⟨Z1348,Z5155,Z1348,Z1348⟩,⟨(R u39 (R u8 Z2040 8) 39),(R Z5713 u120 120),(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨Z2965,Z6714,Z2965,Z2965⟩⟩,⟨⟨Z554,Z4518,Z7782,Z554⟩,⟨(R u29 Z1468 29),(R Z5261 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6000,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3306,Z6879,Z3306,Z3306⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4916,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u88 Z1647 88),(R (R Z5386 u84 84) u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2513 113),Z6212,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3564,Z7092,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,Z7146,(R u65 Z26 65)⟩,⟨(R Z933 u84 84),(R Z4945 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1751,Z5438,Z1751,Z1751⟩,⟨(R u113 Z2550 113),Z6352,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3886,(R Z7396 u64 64),(R (R Z193 u72 72) u84 84)⟩,⟨(R u88 Z1175 88),(R Z5073 u84 84),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z1917 109),Z5603,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2777,(R Z6568 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z477,(R Z4236 u79 79),Z7691,Z477⟩,⟨Z1391,(R (R Z5199 u79 79) u84 84),Z1391,Z1391⟩,⟨Z2133,Z5768,Z2133,Z2133⟩,⟨(R u63 Z3012 63),(R Z6778 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4573 u120 120),(R Z7839 u64 64),(R u44 Z580 44)⟩,⟨(R u93 Z1495 93),(R Z5298 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),Z6064,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3341,Z6949,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R Z7187 u64 64),(R u1 Z44 1)⟩,⟨Z991,Z4979,Z991,Z991⟩,⟨(R Z1812 u103 103),Z5476,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2588 49),Z6394,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z262 8),Z4114,(R Z7521 u64 64),(R u8 Z262 8)⟩,⟨Z1254,(R Z5098 u120 120),Z1254,Z1254⟩,⟨Z1957,Z5638,Z1957,Z1957⟩,⟨(R (R Z2836 u103 103) u120 120),Z6616,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z500,(R Z4306 u84 84),Z7719,Z500⟩,⟨Z1412,(R Z5222 u79 79),Z1412,Z1412⟩,⟨(R Z2186 u108 108),Z5809,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6831,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z618,Z4655,Z618,Z618⟩,⟨(R u93 Z1527 93),(R (R Z5336 u84 84) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2358 109),Z6118,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3456,Z7001,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,Z7269,(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),(R Z5008 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1829 44),Z5516,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u60 Z2633 60),Z6434,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u8 Z308 8),Z4165,Z7554,(R u8 Z308 8)⟩,⟨Z1330,(R Z5134 u120 120),Z1330,Z1330⟩,⟨(R u39 Z1996 39),Z5688,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2928 113),Z6680,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z525,Z4426,Z7738,Z525⟩,⟨(R u60 Z1433 60),(R (R Z5243 u79 79) u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2237 u108 108),Z5964,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3202,Z6854,Z3202,Z3202⟩⟩,⟨⟨Z722,Z4703,Z722,Z722⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5363 u84 84),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6158,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3508,Z7039,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,Z7353,(R u65 Z129 65)⟩,⟨(R u88 Z1125 88),(R Z5047 u120 120),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1854,Z5570,Z1854,Z1854⟩,⟨(R u113 Z2713 113),Z6520,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z4210 u79 79),Z7588,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1353,(R Z5161 u120 120),Z1353,Z1353⟩,⟨(R u8 Z2045 8),Z5720,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2989,Z6727,Z2989,Z2989⟩⟩,⟨⟨(R Z561 u79 79),Z4527,Z7788,(R Z561 u79 79)⟩,⟨(R u29 Z1474 29),(R Z5266 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2264 44),Z6012,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R (R Z3314 u120 120) u127 127),Z6896,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4922 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5399 u84 84) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z6224,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3574,Z7118,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3647,Z7159,(R u65 Z30 65)⟩,⟨Z944,(R Z4950 u84 84),Z944,Z944⟩,⟨Z1756,Z5447,Z1756,Z1756⟩,⟨(R u113 Z2554 113),Z6366,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4056 u79 79),Z7493,(R u1 Z207 1)⟩,⟨(R u88 Z1180 88),(R Z5078 u84 84),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1937,Z5611,Z1937,Z1937⟩,⟨(R Z2782 u120 120),Z6582,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z483,(R Z4246 u79 79),Z7697,Z483⟩,⟨Z1396,(R (R (R Z5204 u79 79) u84 84) u120 120),Z1396,Z1396⟩,⟨(R u44 Z2152 44),Z5777,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6798,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4595,Z7844,(R u44 (R u16 Z584 16) 44)⟩,⟨(R u93 Z1499 93),(R Z5305 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z6080,Z2329,Z2329⟩,⟨Z3357,Z6961,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3726,Z7217,(R u65 Z64 65)⟩,⟨Z998,Z4985,Z998,Z998⟩,⟨(R Z1817 u103 103),Z5489,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),Z6406,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z282,(R Z4124 u79 79),Z7529,Z282⟩,⟨(R u93 Z1287 93),Z5110,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1965,Z5645,Z1965,Z1965⟩,⟨Z2841,Z6654,Z2841,Z2841⟩⟩,⟨⟨Z504,Z4343,Z7724,Z504⟩,⟨(R u60 Z1417 60),(R Z5228 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u44 Z2191 44),Z5841,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6836,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4666,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5343 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2362 109),Z6130,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3465,Z7010,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3810,(R Z7291 u64 64),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),Z5016,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1833 44),Z5530,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u60 Z2646 60),Z6442,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4172,(R Z7560 u64 64),(R (R Z347 u72 72) u79 79)⟩,⟨Z1335,Z5142,Z1335,Z1335⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z5694 u120 120),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z2942,Z6690,Z2942,Z2942⟩⟩,⟨⟨Z535,Z4452,Z7754,Z535⟩,⟨Z1445,(R Z5249 u79 79),Z1445,Z1445⟩,⟨Z2241,Z5980,Z2241,Z2241⟩,⟨Z3208,Z6861,Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z4716 u120 120),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1590 93),(R Z5375 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),Z6178,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3528,Z7066,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3874,Z7364,(R u8 Z154 8)⟩,⟨(R u88 Z1135 88),(R Z5058 u79 79),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1863,(R Z5577 u120 120),Z1863,Z1863⟩,⟨Z2734,Z6534,Z2734,Z2734⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R Z4215 u79 79),Z7618,(R (R u8 Z376 8) u24 24)⟩,⟨Z1357,Z5176,Z1357,Z1357⟩,⟨Z2067,(R Z5734 u120 120),Z2067,Z2067⟩,⟨(R Z2993 u124 124),Z6743,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z565,Z4535,Z7805,Z565⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5272 u79 79),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6020,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3318,Z6906,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4926 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5406 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z6240,Z2522,Z2522⟩,⟨Z3591,Z7124,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32483 ok32483)
