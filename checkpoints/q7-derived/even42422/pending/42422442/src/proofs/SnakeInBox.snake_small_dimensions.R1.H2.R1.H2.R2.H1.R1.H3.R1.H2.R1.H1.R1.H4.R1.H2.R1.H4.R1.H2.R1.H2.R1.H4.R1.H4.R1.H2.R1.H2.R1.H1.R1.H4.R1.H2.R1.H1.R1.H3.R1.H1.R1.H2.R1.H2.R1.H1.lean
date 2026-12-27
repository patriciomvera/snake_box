import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s28079 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878307490654584856) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 7084360466799689891884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6912794631) (lf 1130534359494672422) (lf 6912794631) (lf 6912794631)) (node (lf 15638257865) (lf 96768163708966) (lf 15638257865) (lf 15638257865))) (node (node (lf 4899151881) (lf 963875879145463872) (lf 4899151881) (lf 4899151881)) (node (lf 131403519221927) (lf 7084369478396991160372) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707800064226900869260) (lf 9530572808) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023543) (lf 17181802604) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465157) (lf 7084369463003828371480) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638441930791) (lf 1008918475173527628) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798001593970114710) (lf 96766418878476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3391773) (lf 891820483057057848) (lf 3391773) (lf 3391773))) (node (node (lf 10330573028832560988168) (lf 954848891365916700) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559197) (lf 1130533258775068692) (lf 12953559197) (lf 12953559197)) (node (lf 140752589652176) (lf 7231862348601457147924) (lf 140752589652176) (lf 140752589652176)) (lf 3457359))) (node (node (node (lf 1597575) (lf 954870333855924252) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 7896071249239915102252) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 138001863180344) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307900154029) (lf 11811881008) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7453250302387237781643) (lf 963886881576763476) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362477615) (lf 7822338320538517733428) (lf 4362477615) (lf 4362477615)) (node (lf 5704933395) (lf 108860778528776) (lf 5704933395) (lf 5704933395)) (node (lf 17181884660) (lf 8560081973902582349860) (lf 17181884660) (lf 17181884660))) (node (node (lf 117110136316053) (lf 8265096191712208519192) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220161174) (lf 137997836550152) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761931) (lf 140746884317196) (lf 761931) (lf 761931)) (node (lf 3211559) (lf 140753058463800) (lf 3211559) (lf 3211559))) (node (node (lf 1279072875734867980) (lf 900815587817930792) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12953575599) (lf 1130537656955863062) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 114359142121492) (lf 1990851) (lf 1990851)) (lf 3490139))) (node (node (node (lf 10000343173) (lf 123158389325864) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 963864886713696300) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044949476249747652) (lf 1130534361507938372) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040935654) (lf 2097208) (lf 16040935654) (lf 16040935654))) (node (node (lf 918820095354028164) (lf 7895909108658213191704) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1466419) (lf 900819989488533558) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 747672308692598792) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248813248) (lf 1153051257985663012) (lf 17248813248) (lf 17248813248))) (node (node (lf 47832446984211) (lf 7379472334386467536924) (lf 47832446984211) (lf 47832446984211)) (node (lf 499755) (lf 137998104985612) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 1163352) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178809) (lf 140750642413636) (lf 3178809) (lf 3178809))) (node (node (lf 1351843) (lf 918834384642424872) (lf 1351843) (lf 1351843)) (node (lf 140750441922736) (lf 16846225512) (lf 140750441922736) (lf 140750441922736)) (node (lf 15638241445) (lf 6125057705276382412822) (lf 15638241445) (lf 15638241445)) (lf 3309929))) (node (node (node (lf 9597689991) (lf 1008913530995081268) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 7822284274044454305838) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 17181925584) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 1704024) (lf 16443662547) (lf 16443662547))) (node (node (lf 149536802701320) (lf 7379472332187444281368) (lf 149536802701320) (lf 149536802701320)) (node (lf 93089501971846011145191444) (lf 7896161332227578953792) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106488855) (lf 140746615619592) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 9002902911963730853926) (lf 3211529) (lf 3211529))) (node (node (lf 963870386017198214) (lf 810733703289798684) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 2056363) (lf 138001998004294) (lf 2056363) (lf 2056363)) (node (lf 14832803997) (lf 130855843512430) (lf 14832803997) (lf 14832803997)) (node (lf 3195205) (lf 1062977069367787624) (lf 3195205) (lf 3195205))) (node (node (lf 1026919682631049378) (lf 112158642372648) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115941660810297348) (lf 137999715860516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 1044949472826425366) (lf 7986798631) (lf 7986798631)) (lf 3391869)))) (node (node (node (node (lf 548871) (lf 107212585287704) (lf 548871) (lf 548871)) (node (lf 57727112241189) (lf 7896017206044386557996) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023044231) (lf 138000520904752) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 13960003622) (lf 16040960235) (lf 16040960235))) (node (node (lf 110511187370117) (lf 105561572532288) (lf 110511187370117) (lf 110511187370117)) (node (lf 7010555477762724118670) (lf 8264961099116549947444) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7449698375) (lf 9002677715489687502856) (lf 7449698375) (lf 7449698375)) (node (lf 13798700558169410289718) (lf 17181868148) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 83418980840614172431630340) (lf 7379562404179991855128) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 30239992635415) (lf 1008923972731666518) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348809) (lf 9395961868) (lf 53332287348809) (lf 53332287348809)) (node (lf 3359007) (lf 108857557303352) (lf 3359007) (lf 3359007))) (node (node (lf 84122707067016) (lf 783720896249823272) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564735) (lf 140754333892628) (lf 1564735) (lf 1564735)) (node (lf 876611) (lf 8707601874500905631764) (lf 876611) (lf 876611)) (lf 3408215))) (node (node (node (lf 1597587) (lf 107212853723164) (lf 1597587) (lf 1597587)) (node (lf 57728185999369) (lf 7822320301741961707564) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745161) (lf 127553751547960) (lf 57730333745161) (lf 57730333745161)) (node (lf 1067481769849749676) (lf 134152230699056) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1946263557) (lf 117656200593475) (lf 1946263557) (lf 1946263557)) (node (lf 4362477613) (lf 8265096207105371308084) (lf 4362477613) (lf 4362477613)) (node (lf 16309215443) (lf 129751499767816) (lf 16309215443) (lf 16309215443)) (node (lf 2056435) (lf 1044925280483213348) (lf 2056435) (lf 2056435))) (node (node (lf 117110136283269) (lf 1008889887871205400) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813353) (lf 137997836812296) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810635) (lf 10067492886) (lf 1810635) (lf 1810635)) (node (lf 3162411) (lf 140753863868472) (lf 3162411) (lf 3162411))) (node (node (lf 990878240020267148) (lf 1008901980485435432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806208975238779568176) (lf 11812429872) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852597349) (lf 9003074038853966594068) (lf 7852597349) (lf 7852597349)) (lf 3408225))) (node (node (node (lf 11074117765) (lf 918841537910636588) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416781) (lf 7822230230848925761582) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044949476249731208) (lf 138001997561926) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040902830) (lf 127556503011396) (lf 16040902830) (lf 16040902830))) (node (node (lf 95667109314694) (lf 783709901133512728) (lf 95667109314694) (lf 95667109314694)) (node (lf 16308936883) (lf 8265096208204882935862) (lf 16308936883) (lf 16308936883)) (node (lf 134705007206597) (lf 8707610875103090622472) (lf 134705007206597) (lf 134705007206597)) (node (lf 3285391) (lf 882796790993584166) (lf 3285391) (lf 3285391))) (node (node (lf 84023517546404981246148614) (lf 8264916049926136627228) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1414164371881738282) (lf 137998105247756) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 794717) (lf 16375726196) (lf 794717) (lf 794717)) (node (lf 3391803) (lf 1044949476047650886) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 900825483422728232) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 16846323828) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 747680005273993238) (lf 16443547845) (lf 16443547845)) (lf 3408241))) (node (node (node (lf 10134610055) (lf 918841538581725238) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488486540) (lf 8265042160611307880494) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124504285601153036) (lf 138005084799064) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9224480056519836713138) (lf 16376266868) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 8264916047727113371672) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 963875881829974080) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713788998) (lf 1153030365385375752) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3457291) (lf 8707908129171172032550) (lf 3457291) (lf 3457291))) (node (node (lf 31337759301653) (lf 7822284264148849655836) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575925) (lf 138004682358894) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 91269397528596) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 140753864622196) (lf 3162439) (lf 3162439))) (node (node (lf 1368103) (lf 1008923970718318632) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 1130537657895387172) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 91270471270436) (lf 15638257863) (lf 15638257863)) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 878301993364799516) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 7379517379178834346028) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 138000521166896) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 130853024677926) (lf 1941613) (lf 1941613))) (node (node (lf 900803497552822404) (lf 109959619084355) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781505959783715618958) (lf 7822284277342989189172) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 22415261766) (lf 936831194992132104) (lf 22415261766) (lf 22415261766)) (node (lf 16577781943) (lf 7231871364596804927524) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626131) (lf 8265006119719660945432) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 1130485978969063432) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332377) (lf 17181016076) (lf 53332287332377) (lf 53332287332377)) (node (lf 3490079) (lf 13959364664) (lf 3490079) (lf 3490079))) (node (node (lf 10268868744) (lf 918828887084204072) (lf 10268868744) (lf 10268868744)) (node (lf 8523358271) (lf 1130500273559961622) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 891794094777892884) (lf 1990885) (lf 1990885)) (lf 3211609))) (node (node (node (lf 2483101701) (lf 107214597963816) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 7822338316140471222316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 138005084799032) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 13288128568) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 702645107438092312) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477609) (lf 7379562420672666271798) (lf 4362477609) (lf 4362477609)) (node (lf 1744981) (lf 6125057697579801018376) (lf 1744981) (lf 1744981)) (node (lf 208914994659388) (lf 1153029267752779812) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 7822230218758660702340) (lf 900805692213231644) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772715033) (lf 1130534357481406472) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827019) (lf 82472902262806) (lf 1827019) (lf 1827019)) (node (lf 3440941) (lf 9002902928456405270596) (lf 3440941) (lf 3440941))) (node (node (lf 19193643030) (lf 900818886352863272) (lf 19193643030) (lf 19193643030)) (node (lf 1441187619047669808) (lf 13154607172) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 108861718052886) (lf 7315693637) (lf 7315693637)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 1008913530458210348) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307602444) (lf 7084369475098456277038) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15772262603) (lf 1130537660177088582) (lf 15772262603) (lf 15772262603)) (node (lf 7315726385) (lf 17181474884) (lf 7315726385) (lf 7315726385))) (node (node (lf 11678113926) (lf 900803493189976088) (lf 11678113926) (lf 11678113926)) (node (lf 8929043885775664726162) (lf 1008906380545622070) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 990909030104334484) (lf 8560081958509419560968) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3350935) (lf 1062940778772758566) (lf 3350935) (lf 3350935))) (node (node (lf 118207768879239) (lf 7379481341585722294300) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056381) (lf 1130537656284774412) (lf 2056381) (lf 2056381)) (node (lf 6241820701) (lf 96766553161776) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 140750776631366) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044227608610) (lf 918844280247222312) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630403) (lf 2097403) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 82469278122006) (lf 1892455) (lf 1892455)) (lf 3309941))) (node (node (node (lf 13355901063) (lf 100064014393398) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060967) (lf 8265060175009817395246) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510062301381) (lf 1130537662458789992) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852433461) (lf 15838576728) (lf 7852433461) (lf 7852433461))) (node (node (lf 7748434236364146507923) (lf 7822203197156533583896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846776247694688404) (lf 7896161336625625464904) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 118211661586583) (lf 140746615881736) (lf 118211661586583) (lf 118211661586583)) (node (lf 3522833) (lf 1044931877552980016) (lf 3522833) (lf 3522833))) (node (node (lf 48932092846103) (lf 7527172387765978988572) (lf 48932092846103) (lf 48932092846103)) (node (lf 4094074925) (lf 1130494775867523092) (lf 4094074925) (lf 4094074925)) (node (lf 23623114840) (lf 108861583835156) (lf 23623114840) (lf 23623114840)) (node (lf 3342663) (lf 140753863868504) (lf 3342663) (lf 3342663))) (node (node (lf 88859811120682653817520134) (lf 6715398563727063498796) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 137999849816102) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 108862657576996) (lf 16040911015) (lf 16040911015)) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 900827138327379996) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 819749698637578284) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259987013) (lf 1130537658700693552) (lf 57729259987013) (lf 57729259987013)) (node (lf 893005) (lf 11811618864) (lf 893005) (lf 893005))) (node (node (lf 1197998185629450251) (lf 1008918477656555596) (lf 1197998185629450251) (lf 1197998185629450251)) (node (lf 3288719405) (lf 7822320306140008218676) (lf 3288719405) (lf 3288719405)) (node (lf 15034097868) (lf 91268592222216) (lf 15034097868) (lf 15034097868)) (node (lf 16577896681) (lf 8707610890496253411364) (lf 16577896681) (lf 16577896681))) (node (node (lf 99516339658901) (lf 7822338305145354944536) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802505322663) (lf 747682759421771784) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691792317210438565912) (lf 891789697939456012) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3260709) (lf 129749620555832) (lf 3260709) (lf 3260709))) (node (node (lf 1286173) (lf 94566456066088) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 137998776336406) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 140747420925972) (lf 1892547) (lf 1892547)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 116553870016547) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 7896161321232462676012) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035269) (lf 138002669535300) (lf 128107132035269) (lf 128107132035269)) (node (lf 1040495) (lf 15838576696) (lf 1040495) (lf 1040495))) (node (node (lf 95118293049477) (lf 7084252369413516525592) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879694508) (lf 8265006136212335362102) (lf 11879694508) (lf 11879694508)) (node (lf 48933972254741) (lf 8560027915313891016712) (lf 48933972254741) (lf 48933972254741)) (node (lf 210015244697662) (lf 1062939679261392932) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 3691192343) (lf 1008892084880736284) (lf 3691192343) (lf 3691192343)) (node (lf 35737953443865) (lf 1130484879725854732) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056403) (lf 1163320) (lf 2056403) (lf 2056403)) (node (lf 3506479) (lf 140751448604740) (lf 3506479) (lf 3506479))) (node (node (lf 19193643030) (lf 1008905279020367912) (lf 19193643030) (lf 19193643030)) (node (lf 106115624304816) (lf 2056400) (lf 106115624304816) (lf 106115624304816)) (node (lf 6778560549) (lf 129752439291926) (lf 6778560549) (lf 6778560549)) (lf 3309923))) (node (node (node (lf 4764803079) (lf 878307492533633076) (lf 4764803079) (lf 4764803079)) (node (lf 97318390243469) (lf 8264961095818015064110) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 138004548681836) (lf 1679437) (lf 1679437)) (node (lf 202317388120112) (lf 129755660517446) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 18253709320) (lf 83571339755544) (lf 18253709320) (lf 18253709320)) (node (lf 31339638464533) (lf 7822338327135587500096) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653250196) (lf 74772696727560) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3514795) (lf 882796792335859750) (lf 3514795) (lf 3514795))) (node (node (lf 819738705199775878) (lf 783712105525526556) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1466539) (lf 137999716302884) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 17181032504) (lf 15101305045) (lf 15101305045)) (node (lf 3506497) (lf 1153055658313941062) (lf 3506497) (lf 3506497))) (node (node (lf 99517413499013) (lf 109959619084328) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042086981) (lf 882795697320525860) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274535) (lf 936857584211116054) (lf 7047274535) (lf 7047274535)) (lf 3449251))) (node (node (node (lf 1677795335) (lf 900827140743299136) (lf 1677795335) (lf 1677795335)) (node (lf 11142328850567662002214) (lf 954858786970566702) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 130306960629957) (lf 1130537662727225452) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443547861) (lf 2097240) (lf 16443547861) (lf 16443547861))) (node (node (lf 46732801122323) (lf 6715425574329711493144) (lf 46732801122323) (lf 46732801122323)) (node (lf 1098981675319459988) (lf 8265096220299510841420) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 999917328870719638) (lf 9530605580) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162391) (lf 1062963873080770608) (lf 3162391) (lf 3162391))) (node (node (lf 48932092846089) (lf 7896125283639350624284) (lf 48932092846089) (lf 48932092846089)) (node (lf 499757) (lf 1130512368053829652) (lf 499757) (lf 499757)) (node (lf 123709958095056) (lf 129752305074196) (lf 123709958095056) (lf 123709958095056)) (lf 3457357)) (node (node (lf 819750800901554310) (lf 7895990184446622285868) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 137999850078246) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 129753378816036) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 116561319460899))))) (node (node (node (node (node (lf 155653) (lf 918817891968114712) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 7379508371979579588652) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217821732469624815622) (lf 1130537658029604902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241481) (lf 11140530214) (lf 15638241481) (lf 15638241481))) (node (node (lf 4899282953) (lf 963877535526600768) (lf 4899282953) (lf 4899282953)) (node (lf 131404458762415) (lf 7379517383576880857140) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898132620) (lf 792711608869978120) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826975260759) (lf 135255903092846) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 46731190509573) (lf 7379517368183718068248) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339772698647) (lf 8265105231896812109908) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 9395699724) (lf 53332287348821) (lf 53332287348821)) (node (lf 3473693) (lf 114362363183160) (lf 3473693) (lf 3473693))) (node (node (lf 10330573028832560971784) (lf 8265105201110486532124) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12685058221) (lf 1130534358286712852) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 7305649324896429572116) (lf 843877) (lf 843877)) (lf 3391829))) (node (node (node (lf 1204363) (lf 963877533110681628) (lf 1204363) (lf 1204363)) (node (lf 31339370061833) (lf 8265006130714777223212) (lf 31339370061833) (lf 31339370061833)) (node (lf 57730333745221) (lf 138001997414456) (lf 57730333745221) (lf 57730333745221)) (node (lf 130307497500845) (lf 127555160834096) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1155085) (lf 1008922877850550356) (lf 1155085) (lf 1155085)) (node (lf 401455) (lf 8265060178308352278580) (lf 401455) (lf 401455)) (node (lf 14430150867) (lf 13959757832) (lf 14430150867) (lf 14430150867)) (node (lf 16510779624) (lf 882795691481956388) (lf 16510779624) (lf 16510779624))) (node (node (lf 99516339626117) (lf 954846692342661144) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107986125593821334) (lf 1130511267736879112) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 190221686292554) (lf 8707908114877520871436) (lf 190221686292554) (lf 190221686292554)) (node (lf 3309863) (lf 1099008059235991608) (lf 3309863) (lf 3309863))) (node (node (lf 10478164998020038557708) (lf 918829986595848232) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12819292335) (lf 16845668388) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 1044949472692207636) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539291))) (node (node (node (lf 11074084997) (lf 10939777064) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350181) (lf 1008900882987483180) (lf 33538393350181) (lf 33538393350181)) (node (lf 936859236700815496) (lf 1130537660042870852) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407344877742) (lf 108864805060676) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918828891447050372) (lf 8264843990133075312664) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3691421747) (lf 7822338321638029361206) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 7231871349203642138632) (lf 134704470319301) (lf 134704470319301)) (node (lf 3187075) (lf 1153052357497307172) (lf 3187075) (lf 3187075))) (node (node (lf 5838659591) (lf 7527046286976412385308) (lf 5838659591) (lf 5838659591)) (node (lf 516147) (lf 1130512367516958732) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 15570419816) (lf 1810525) (lf 1810525)) (node (lf 3211577) (lf 1153051260133146692) (lf 3211577) (lf 3211577))) (node (node (lf 1368227) (lf 954863182198259752) (lf 1368227) (lf 1368227)) (node (lf 140750441906352) (lf 15838961772) (lf 140750441906352) (lf 140750441906352)) (node (lf 16443613413) (lf 738672806019235862) (lf 16443613413) (lf 16443613413)) (lf 3342697))) (node (node (node (lf 10134560903) (lf 98964502642723) (lf 10134560903) (lf 10134560903)) (node (lf 6936768500368374268044) (lf 8265006131814288850990) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124504285601153092) (lf 138004279394392) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16443662515) (lf 15570960488) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 7527046284777389129752) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 8265096213702441074752) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254295) (lf 936856483759947784) (lf 65426915254295) (lf 65426915254295)) (node (lf 3260681) (lf 1153030367398641702) (lf 3260681) (lf 3260681))) (node (node (lf 963870385950048390) (lf 8264961085922410414108) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056347) (lf 16846028942) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 140753058775144) (lf 14832738461) (lf 14832738461)) (node (lf 3260741) (lf 1071984268622545000) (lf 3260741) (lf 3260741))) (node (node (lf 1026915284114751620) (lf 963886874261880872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943859833552900) (lf 1130531060825522212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 1107999867609726998) (lf 6912794663) (lf 6912794663)) (lf 3416479)))) (node (node (node (node (lf 548875) (lf 107212853018652) (lf 548875) (lf 548875)) (node (lf 31339370061863) (lf 8264952087519248678956) (lf 31339370061863) (lf 31339370061863)) (node (lf 1035945575462789314) (lf 1130511270421233712) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906726091) (lf 11140792358) (lf 15906726091) (lf 15906726091))) (node (node (lf 83572078723204) (lf 107215269642304) (lf 83572078723204) (lf 83572078723204)) (node (lf 8781505959783715651750) (lf 819754096684089396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 183625824419910) (lf 1153002877594271752) (lf 183625824419910) (lf 183625824419910)) (node (lf 16577880279) (lf 17181884534) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321931657363) (lf 7527136356769936703512) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638307581975) (lf 1130480481410842632) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348761) (lf 127552744914956) (lf 53332287348761) (lf 53332287348761)) (node (lf 3408159) (lf 1044943972181000248) (lf 3408159) (lf 3408159))) (node (node (lf 10268885140) (lf 810742494416699432) (lf 10268885140) (lf 10268885140)) (node (lf 4362592311) (lf 16845553686) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 7305658332095684329492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 107213926793256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 89464347826477860678565896) (lf 7896107278036934131756) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12101460469257547055112) (lf 138004279394360) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 130307833036972) (lf 135251742343216) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 3020136461) (lf 117660831432790) (lf 3020136461) (lf 3020136461)) (node (lf 4362477613) (lf 954862085505450036) (lf 4362477613) (lf 4362477613)) (node (lf 14430134419) (lf 130851011411976) (lf 14430134419) (lf 14430134419)) (node (lf 2056427) (lf 1062939679261130788) (lf 2056427) (lf 2056427))) (node (node (lf 6641530511650192507012) (lf 774704900767809564) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 1044920334828765192) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056413) (lf 792716007319142422) (lf 2056413) (lf 2056413)) (node (lf 3195179) (lf 936857587298123844) (lf 3195179) (lf 3195179))) (node (node (lf 990895282651873428) (lf 95665967710248) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11806208975238779568176) (lf 16845766704) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 91269531746326) (lf 7047258181) (lf 7047258181)) (lf 3440993))) (node (node (node (lf 13221601413) (lf 954857684640227372) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 7896017207143898185774) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 1130531063107223622) (lf 1663051) (lf 1663051)) (node (lf 7449976937) (lf 129755526299716) (lf 7449976937) (lf 7449976937))) (node (node (lf 9597698182) (lf 810731499300388888) (lf 9597698182) (lf 9597698182)) (node (lf 12282388627) (lf 954863185017077814) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 9002758780282980319240) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293443) (lf 891803990382542886) (lf 3293443) (lf 3293443))) (node (node (lf 100615582834835) (lf 774704906270769180) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564861) (lf 1130531059214909452) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 16509943926) (lf 6510321693) (lf 6510321693)) (node (lf 3473723) (lf 1107999870830952518) (lf 3473723) (lf 3473723))) (node (node (lf 29140078370853) (lf 918839882200645672) (lf 29140078370853) (lf 29140078370853)) (node (lf 614467) (lf 16510050422) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 7231871356900223533078) (lf 16443547813) (lf 16443547813)) (lf 3457393))) (node (node (node (lf 11208351879) (lf 954870335600754742) (lf 11208351879) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 900815591442022446) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285601103884) (lf 138005219033176) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2007157) (lf 16510484598) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 774702707247513624) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573477) (lf 1008911878103760960) (lf 134702322573477) (lf 134702322573477)) (node (lf 12617969311018801217558) (lf 114358336815112) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3375377) (lf 1153049059096592422) (lf 3375377) (lf 3375377))) (node (node (lf 48929945346069) (lf 7896071240443822080028) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575917) (lf 138005219229814) (lf 4362575917) (lf 4362575917)) (node (lf 193520556802136) (lf 96766955749396) (lf 193520556802136) (lf 193520556802136)) (node (lf 3211591) (lf 1099008059235991640) (lf 3211591) (lf 3211591))) (node (node (lf 30239724216359) (lf 117656200593448) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377247941) (lf 1130538757407031332) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 96768029491236) (lf 15638257831) (lf 15638257831)) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 864776894858919964) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 7822239236948668891180) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575395639430) (lf 1130531061630828592) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893035) (lf 134151559610406) (lf 893035) (lf 893035))) (node (node (lf 109961364447366) (lf 109964250038344) (lf 109961364447366) (lf 109961364447366)) (node (lf 8781505959233624260750) (lf 7896071253637961613364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085556937) (lf 675614716802023432) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577650871) (lf 7305658340891777351716) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670547) (lf 864774699795087384) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968418983) (lf 10402988040) (lf 135801968418983) (lf 135801968418983)) (node (lf 48933972287513) (lf 8707610877302113878028) (lf 48933972287513) (lf 48933972287513)) (node (lf 3522847) (lf 127557308317752) (lf 3522847) (lf 3522847))) (node (node (lf 1286299) (lf 954857684640038952) (lf 1286299) (lf 1286299)) (node (lf 4228309039) (lf 137998776074262) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 81369766494228) (lf 1876163) (lf 1876163)) (lf 3277145))) (node (node (node (lf 4630585349) (lf 107215269134376) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 7896125292435443646508) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 138005219033144) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523735147) (lf 1703992) (lf 8523735147) (lf 8523735147))) (node (node (lf 95118293049483) (lf 6346382606463792283672) (lf 95118293049483) (lf 95118293049483)) (node (lf 401449) (lf 7527136373262611120182) (lf 401449) (lf 401449)) (node (lf 46734814781461) (lf 738665109437841416) (lf 46734814781461) (lf 46734814781461)) (node (lf 208914457788476) (lf 891802892078989348) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 7822230220957683957892) (lf 918820090991149084) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953542185) (lf 1130537656016338952) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056415) (lf 11007016996) (lf 2056415) (lf 2056415)) (node (lf 3457325) (lf 1153030369411907652) (lf 3457325) (lf 3457325))) (node (node (lf 2342934) (lf 918833285130780712) (lf 2342934) (lf 2342934)) (node (lf 1441187618913452080) (lf 16845930564) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315693605) (lf 13959872534) (lf 7315693605) (lf 7315693605)) (lf 3539297))) (node (node (node (lf 1105927) (lf 954870335063883822) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 7379517380278345973806) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 1130538759688732742) (lf 13758980235) (lf 13758980235)) (node (lf 1657385143260479536) (lf 13960265798) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 95667109314694) (lf 918817891967893528) (lf 95667109314694) (lf 95667109314694)) (node (lf 1482805) (lf 7822320312737077985344) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364884) (lf 1153018270757289992) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3416479) (lf 1098969576328593446) (lf 3416479) (lf 3416479))) (node (node (lf 118209782161559) (lf 7822203199355556839452) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564851) (lf 137998776778774) (lf 1564851) (lf 1564851)) (node (lf 761933) (lf 1044931880103510064) (lf 761933) (lf 761933)) (node (lf 3375425) (lf 8781695123058330501190) (lf 3375425) (lf 3375425))) (node (node (lf 88255274378863047984037892) (lf 954873077803057192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 1130494776941264932) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1044917583901818902) (lf 7449944167) (lf 7449944167)) (lf 3342709))) (node (node (node (lf 13356032135) (lf 107214598553654) (lf 13356032135) (lf 13356032135)) (node (lf 11142112670088899674150) (lf 918829989951537198) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 130306155323589) (lf 1130538761970434152) (lf 130306155323589) (lf 130306155323589)) (node (lf 13724904574675183108148) (lf 15972810840) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1220629) (lf 7895990173451506008088) (lf 1220629) (lf 1220629)) (node (lf 1098981675319574692) (lf 954873080621727816) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804116164759) (lf 8707908112678497615880) (lf 135804116164759) (lf 135804116164759)) (node (lf 3358995) (lf 140749299974192) (lf 3358995) (lf 3358995))) (node (node (lf 31337759285257) (lf 7822320292945868685340) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074909) (lf 1130500273425743892) (lf 4094074909) (lf 4094074909)) (node (lf 141302345490641) (lf 13959856148) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457353) (lf 1153055660864077932) (lf 3457353) (lf 3457353))) (node (node (lf 100617059360903) (lf 7084333445201925619756) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 1130511269750145062) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 13959987236) (lf 16577781959) (lf 16577781959)) (lf 3473791)))) (node (node (node (node (lf 1138823) (lf 918820090991370268) (lf 1138823) (lf 1138823)) (node (lf 57727649128485) (lf 7379562415175108132908) (lf 57727649128485) (lf 57727649128485)) (node (lf 40136939708425) (lf 1130538758212337712) (lf 40136939708425) (lf 40136939708425)) (node (lf 892973) (lf 107763951239216) (lf 892973) (lf 892973))) (node (node (lf 9597722763) (lf 1008918479804039244) (lf 9597722763) (lf 9597722763)) (node (lf 3288719401) (lf 7896107282434980642868) (lf 3288719401) (lf 3288719401)) (node (lf 15034097864) (lf 96766150443016) (lf 15034097864) (lf 15034097864)) (node (lf 17249001705) (lf 9002758795676143108132) (lf 17249001705) (lf 17249001705))) (node (node (lf 117108525703317) (lf 7896125281440327368728) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968320663) (lf 1130494775062216712) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691760790363645214744) (lf 8707754992490189996044) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3309861) (lf 135247849783352) (lf 3309861) (lf 3309861))) (node (node (lf 1279055281468375052) (lf 810743593928343592) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 8523341871) (lf 1130531059885998102) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 891794095985967124) (lf 1892515) (lf 1892515)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 116561319460904) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 8265096202707324796972) (lf 15772016811) (lf 15772016811)) (node (lf 114912455598217) (lf 138001863344196) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523735087) (lf 15972810808) (lf 8523735087) (lf 8523735087))) (node (node (lf 112710479093893) (lf 7379400274593406222360) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995961004) (lf 864791192469504054) (lf 105564995961004) (lf 105564995961004)) (node (lf 64327403610133) (lf 9002749773083725561864) (lf 64327403610133) (lf 64327403610133)) (node (lf 210015244632126) (lf 140748494929956) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 5838675991) (lf 85770363011100) (lf 5838675991) (lf 5838675991)) (node (lf 11511025036863824265240) (lf 10403020812) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1728667) (lf 13154500676) (lf 1728667) (lf 1728667)) (node (lf 3391797) (lf 1062957271447437380) (lf 3391797) (lf 3391797))) (node (node (lf 303139) (lf 98964502642728) (lf 303139) (lf 303139)) (node (lf 1153027620231151792) (lf 1269848) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906709733) (lf 130851950936086) (lf 15906709733) (lf 15906709733)) (lf 3178857))) (node (node (node (lf 2617434119) (lf 900827139937992756) (lf 2617434119) (lf 2617434119)) (node (lf 130304007577765) (lf 819750798149206062) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710789) (lf 138004682899566) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986913395) (lf 130855172161606) (lf 7986913395) (lf 7986913395))) (node (node (lf 149536802701320) (lf 6641602569237720039448) (lf 149536802701320) (lf 149536802701320)) (node (lf 64325255864357) (lf 7896125303430559924288) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 1044909887320424456) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 1153029267886997542) (lf 3547567) (lf 3547567))) (node (node (lf 963853893275631750) (lf 7084360458003596869660) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1466523) (lf 137999850520614) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 107761669701700) (lf 15101305037) (lf 15101305037)) (node (lf 3522881) (lf 127557308317784) (lf 3522881) (lf 3522881))) (node (node (lf 125906229502117) (lf 954875276826345512) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943860034904130) (lf 1130511269615927332) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927751) (lf 891795195497594902) (lf 7449927751) (lf 7449927751)) (lf 3187075))) (node (node (node (lf 2751537159) (lf 918839882200670272) (lf 2751537159) (lf 2751537159)) (node (lf 97318524510375) (lf 8265105211006091182126) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886822541) (lf 1130537662861443182) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443547829) (lf 135255500439656) (lf 16443547829) (lf 16443547829))) (node (node (lf 29139004497941) (lf 7084360455804573614104) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 954875279644983372) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 8707529812508821061644) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326231) (lf 1071971072335527984) (lf 3326231) (lf 3326231))) (node (node (lf 10330428896601853558792) (lf 8265060165114212745244) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499741) (lf 138002669142036) (lf 499741) (lf 499741)) (node (lf 140752589668572) (lf 134150351650836) (lf 140752589668572) (lf 140752589668572)) (lf 3490125)) (node (node (lf 1035927981531652258) (lf 8264925065921484406828) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5839069255) (lf 1044926383417786406) (lf 5839069255) (lf 5839069255)) (node (lf 1908841) (lf 134151425392676) (lf 1908841) (lf 1908841)) (lf 878296495538143256))))) (node (node (node (node (node (lf 155655) (lf 954870333587488792) (lf 155655) (lf 155655)) (node (lf 31338833174565) (lf 7527082324569524437036) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023060679) (lf 1130538757541249062) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108541542600) (lf 107763280150566) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 79791760605869319544422404) (lf 1008913531800387648) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131403519221903) (lf 7822239241346715402292) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 140747018928136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826975031351) (lf 17181818990) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46732801187861) (lf 7527091320773662916632) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508519) (lf 963886876946251860) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106603593) (lf 108861046964236) (lf 48934106603593) (lf 48934106603593)) (node (lf 3490077) (lf 140750642249784) (lf 3490077) (lf 3490077))) (node (node (lf 84122774184073) (lf 963856090620674076) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058205) (lf 1130537656821645332) (lf 12685058205) (lf 12685058205)) (node (lf 827427) (lf 738671708655091732) (lf 827427) (lf 827427)) (lf 3424597))) (node (node (node (lf 1335435) (lf 1008913529384468508) (lf 1335435) (lf 1335435)) (node (lf 57728186064937) (lf 864785694911365164) (lf 57728186064937) (lf 57728186064937)) (node (lf 48933166948361) (lf 16846028856) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307833233612) (lf 129754184122416) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1946263563) (lf 116556688949315) (lf 1946263563) (lf 1946263563)) (node (lf 3288703017) (lf 918833288486420532) (lf 3288703017) (lf 3288703017)) (node (lf 16309199059) (lf 9127526408) (lf 16309199059) (lf 16309199059)) (node (lf 17181884648) (lf 891802890870915108) (lf 17181884648) (lf 17181884648))) (node (node (lf 117108525670533) (lf 8265105198911463276568) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220062870) (lf 1130512367248523272) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827037) (lf 1153051256375050252) (lf 1827037) (lf 1827037)) (node (lf 3326247) (lf 140753326932024) (lf 3326247) (lf 3326247))) (node (node (lf 103914386137229) (lf 954858784151683112) (lf 103914386137229) (lf 103914386137229)) (node (lf 105565935550638) (lf 11141341222) (lf 105565935550638) (lf 105565935550638)) (node (lf 1876069) (lf 140747421188116) (lf 1876069) (lf 1876069)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 13087260712) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 6715425586424339398702) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044945627757707400) (lf 1130538759554515012) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131407344877742) (lf 13960249412) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918828892453707914) (lf 702645113209454616) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12282405043) (lf 8265060179407863906358) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 747672310840082440) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 792724797640802342) (lf 3195139) (lf 3195139))) (node (node (lf 5838921751) (lf 7822194192156302082076) (lf 5838921751) (lf 5838921751)) (node (lf 516139) (lf 138002669076492) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 15838855276) (lf 6510321749) (lf 6510321749)) (node (lf 3277113) (lf 1153055658179723332) (lf 3277113) (lf 3277113))) (node (node (lf 1400995) (lf 963870381587218472) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 16846258284) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 7305649325995941199894) (lf 15906676933) (lf 15906676933)) (lf 3285391))) (node (node (node (lf 11208302727) (lf 98964502765620) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488486564) (lf 864786794422992942) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249052438445024641036) (lf 138004547862616) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577880275) (lf 15839395948) (lf 16577880275) (lf 16577880275))) (node (node (lf 10109185075051545919507) (lf 7822194189957278826520) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 93091568025196665124454420) (lf 954868682575216704) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 47834326425623) (lf 1153029265873731592) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293449) (lf 1044949473900167206) (lf 3293449) (lf 3293449))) (node (node (lf 1253401) (lf 7379562406379015110684) (lf 1253401) (lf 1253401)) (node (lf 9224227824150015983770) (lf 16845488216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 140753461428334) (lf 15101321431) (lf 15101321431)) (node (lf 3293509) (lf 1108013065641574504) (lf 3293509) (lf 3293509))) (node (node (lf 1026919682161262724) (lf 1008922871206674472) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747322053) (lf 1130533259848810532) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 140747555405846) (lf 16040927463) (lf 16040927463)) (lf 3441021)))) (node (node (node (node (lf 548883) (lf 878296495806578716) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 810742499382820908) (lf 26940786663433) (lf 26940786663433)) (node (lf 963880284776317062) (lf 1130512369932877872) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040943819) (lf 127554489745446) (lf 16040943819) (lf 16040943819))) (node (node (lf 900803497552822404) (lf 918844288233209928) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781442908838841073806) (lf 7379562419573154644020) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 22414966854) (lf 82472499068936) (lf 22414966854) (lf 22414966854)) (node (lf 16577880247) (lf 6494001601647080685604) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516071190675) (lf 7822284261949826400280) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633159703) (lf 137998239858696) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106505241) (lf 129751768203276) (lf 48934106505241) (lf 48934106505241)) (node (lf 3440927) (lf 1098987168514752568) (lf 3440927) (lf 3440927))) (node (node (lf 84122707067016) (lf 864785690750451752) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362592303) (lf 1130493676490096662) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 7305703368091958116372) (lf 1892581) (lf 1892581)) (lf 3473751))) (node (node (node (lf 872488965) (lf 107214061027368) (lf 872488965) (lf 872488965)) (node (lf 3154485291) (lf 8265042159511796252716) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614661) (lf 138004547862584) (lf 114912455614661) (lf 114912455614661)) (node (lf 1067481769849749676) (lf 17181311024) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5167620109) (lf 123153758814275) (lf 5167620109) (lf 5167620109)) (node (lf 401453) (lf 8265105214304626065460) (lf 401453) (lf 401453)) (node (lf 16309182611) (lf 135249057988616) (lf 16309182611) (lf 16309182611)) (node (lf 208914994790492) (lf 1098968476816965668) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 7822122132367603810436) (lf 810733698323644444) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558569) (lf 1130531058946473992) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810587) (lf 82472902000662) (lf 1810587) (lf 1810587)) (node (lf 3375405) (lf 891820484265033796) (lf 3375405) (lf 3375405))) (node (node (lf 990895282651873420) (lf 819754091852234792) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441187619047702584) (lf 1269816) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 96767089967126) (lf 7047258149) (lf 7047258149)) (lf 3473761))) (node (node (node (lf 11074183301) (lf 954870334929666092) (lf 11074183301) (lf 11074183301)) (node (lf 90673421184014633310388236) (lf 8264952088618760306734) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 630859) (lf 1130533262130511942) (lf 630859) (lf 630859)) (node (lf 7449976881) (lf 134153572876356) (lf 7449976881) (lf 7449976881))) (node (node (lf 95667109314694) (lf 819738698689347608) (lf 95667109314694) (lf 95667109314694)) (node (lf 16308953267) (lf 8265105215404137693238) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 1153012773199069192) (lf 134704470204565) (lf 134704470204565)) (node (lf 3318163) (lf 91265371144230) (lf 3318163) (lf 3318163))) (node (node (lf 118207768879251) (lf 6715398554930970476572) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548467) (lf 1130533258238197772) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 2097294) (lf 6241820749) (lf 6241820749)) (node (lf 3506491) (lf 1044943972181147718) (lf 3506491) (lf 3506491))) (node (node (lf 29140078338053) (lf 1008911876090232872) (lf 29140078338053) (lf 29140078338053)) (node (lf 680003) (lf 16846340214) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 8560036930209727168534) (lf 15369543845) (lf 15369543845)) (lf 3482023))) (node (node (node (lf 13355835527) (lf 963877534855512118) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488437388) (lf 7822338317239982850094) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 1130533264412213352) (lf 114912724082885) (lf 114912724082885)) (node (lf 7852679253) (lf 2097360) (lf 7852679253) (lf 7852679253))) (node (node (lf 12013723795) (lf 7084333434206809341976) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 7822338331533634011208) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419557713788950) (lf 1044949471886901256) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3408145) (lf 1153051258119880742) (lf 3408145) (lf 3408145))) (node (node (lf 31337759301641) (lf 8265006121918684200988) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575901) (lf 16845537300) (lf 4362575901) (lf 4362575901)) (node (lf 193520556802136) (lf 9932570644) (lf 193520556802136) (lf 193520556802136)) (node (lf 3260743) (lf 140753326932056) (lf 3260743) (lf 3260743))) (node (node (lf 88858040197222780681601030) (lf 123153758814248) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747289221) (lf 1130500274633703462) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 11006312484) (lf 16577847527) (lf 16577847527)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 878307490923020316) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 7896026213243641315372) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 1130533260654116912) (lf 1646665) (lf 1646665)) (node (lf 7315742797) (lf 135251071254566) (lf 7315742797) (lf 7315742797))) (node (node (lf 109961364447364) (lf 954875276826345539) (lf 109961364447364) (lf 109961364447364)) (node (lf 1450033) (lf 8265006135112823734324) (lf 1450033) (lf 1450033)) (node (lf 123159329734856) (lf 1153003977105915912) (lf 123159329734856) (lf 123159329734856)) (node (lf 1112522164304265398) (lf 747687704002871332) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 117110136283283) (lf 7822320290746845429784) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968418967) (lf 16845438984) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287234073) (lf 1062926485121597452) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178789) (lf 17181573176) (lf 3178789) (lf 3178789))) (node (node (lf 1269907) (lf 963864884028997672) (lf 1269907) (lf 1269907)) (node (lf 516151) (lf 1130511268676403222) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 1044916484390191124) (lf 1925351) (lf 1925351)) (lf 3293529))) (node (node (node (lf 2483134469) (lf 109964249595944) (lf 2483134469) (lf 2483134469)) (node (lf 11611234443) (lf 8265060173910305767468) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 17181925432) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523735143) (lf 720952) (lf 8523735143) (lf 8523735143))) (node (node (lf 112710479093899) (lf 6420169582758764707864) (lf 112710479093899) (lf 112710479093899)) (node (lf 532529) (lf 7822284278442500816950) (lf 532529) (lf 532529)) (node (lf 64327135158293) (lf 7231862342004387381256) (lf 64327135158293) (lf 64327135158293)) (node (lf 1711431637323710524) (lf 8560181053094384680996) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 7822230220957885309060) (lf 954848888546983964) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953542169) (lf 1130538755527983112) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 11141234726) (lf 1826971) (lf 1826971)) (node (lf 3359023) (lf 114362363347012) (lf 3359023) (lf 3359023))) (node (node (lf 19193643030) (lf 954862082686615592) (lf 19193643030) (lf 19193643030)) (node (lf 141300197744817) (lf 13288824902) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564549) (lf 10067050518) (lf 7852564549) (lf 7852564549)) (lf 3162467))) (node (node (node (lf 1543577607) (lf 1008913530592428078) (lf 1543577607) (lf 1543577607)) (node (lf 97318390292621) (lf 7822239238048180518958) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772246155) (lf 16846028888) (lf 15772246155) (lf 15772246155)) (node (lf 202317522370608) (lf 13288276038) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 3288440841) (lf 963853888912687128) (lf 3288440841) (lf 3288440841)) (node (lf 31339638579237) (lf 7896107289032050409536) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098995421161226388) (lf 882780298319167496) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3449251) (lf 140748628885542) (lf 3449251) (lf 3449251))) (node (node (lf 118209782145171) (lf 7895990175650529263644) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 1269902) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 1071953477867782192) (lf 6241755165) (lf 6241755165)) (node (lf 3408193) (lf 9003056051943247773766) (lf 3408193) (lf 3408193))) (node (node (lf 88255274414891845003001860) (lf 963880277192015912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728707) (lf 1130500274499485732) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 140747555143702) (lf 7986815079) (lf 7986815079)) (lf 3277175))) (node (node (node (lf 7305658333200028598407) (lf 900825483422728227) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328842871013457958) (lf 7896161322331974303790) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 114912724033677) (lf 140754334580840) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662549) (lf 16375513176) (lf 16443662549) (lf 16443662549))) (node (node (lf 29139004465171) (lf 8264925054926368129048) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098981675319574676) (lf 963880279876485192) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804116066455) (lf 1153051256106614792) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522835) (lf 1153029268558086192) (lf 3522835) (lf 3522835))) (node (node (lf 48929945329673) (lf 8265042150715703230492) (lf 48929945329673) (lf 48929945329673)) (node (lf 499765) (lf 137998641856532) (lf 499765) (lf 499765)) (node (lf 141302345474257) (lf 9932832788) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375437) (lf 1153055660998295662) (lf 3375437) (lf 3375437))) (node (node (lf 127005875364007) (lf 7379481350381815316524) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 1130512369261789222) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 11006574628) (lf 16577781927) (lf 16577781927)) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 918841536836894748) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 7527136367765052981292) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745223) (lf 140754334122032) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315497005) (lf 108863462883376) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624254603) (lf 112158642372675) (lf 13624254603) (lf 13624254603)) (node (lf 3288719401) (lf 8265042163909842763828) (lf 3288719401) (lf 3288719401)) (node (lf 123159329734856) (lf 9127264264) (lf 123159329734856) (lf 123159329734856)) (node (lf 17248985321) (lf 1153012775078117412) (lf 17248985321) (lf 17248985321))) (node (node (lf 99516071190661) (lf 8265060162915189489688) (lf 99516071190661) (lf 99516071190661)) (node (lf 855784546461073558) (lf 1130500272620437512) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12691792317210438467608) (lf 114358605250572) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326245) (lf 17180590136) (lf 3326245) (lf 3326245))) (node (node (lf 1279072873654419468) (lf 819750793317302312) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1040447) (lf 1130533258909286422) (lf 1040447) (lf 1040447)) (node (lf 1990891) (lf 8707754996888236507156) (lf 1990891) (lf 1990891)) (lf 3440987))) (node (node (node (lf 4630814725) (lf 117660831105064) (lf 4630814725) (lf 4630814725)) (node (lf 15771984011) (lf 954857687458938924) (lf 15771984011) (lf 15771984011)) (node (lf 128106595131529) (lf 1130531062973005892) (lf 128106595131529) (lf 128106595131529)) (node (lf 909359) (lf 16375513144) (lf 909359) (lf 909359))) (node (node (lf 112711552966797) (lf 7526974227183351070744) (lf 112711552966797) (lf 112711552966797)) (node (lf 12886352046) (lf 7527172402059630149686) (lf 12886352046) (lf 12886352046)) (node (lf 64327135043605) (lf 1153011673687425032) (lf 64327135043605) (lf 64327135043605)) (node (lf 1720444884563640382) (lf 8707908128071660404772) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 47832447000599) (lf 6420241642551826022428) (lf 47832447000599) (lf 47832447000599)) (node (lf 11511056563710483300376) (lf 1130493675819008012) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 2056395) (lf 13288718406) (lf 2056395) (lf 2056395)) (node (lf 3424565) (lf 1071964470836396100) (lf 3424565) (lf 3424565))) (node (node (lf 319523) (lf 864791188308672552) (lf 319523) (lf 319523)) (node (lf 140750441922748) (lf 2056280) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443580645) (lf 135249997512726) (lf 16443580645) (lf 16443580645)) (lf 3211625))) (node (node (node (lf 4764917767) (lf 918841538447507508) (lf 4764917767) (lf 4764917767)) (node (lf 103915728511117) (lf 7379562416274619760686) (lf 103915728511117) (lf 103915728511117)) (node (lf 42336231399437) (lf 138005085552756) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679219) (lf 135253218738246) (lf 7852679219) (lf 7852679219))) (node (node (lf 18254004236) (lf 6715389545532692463640) (lf 18254004236) (lf 18254004236)) (node (lf 64325255864341) (lf 8265060184905422045248) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 1062924286098341896) (lf 48934106587207) (lf 48934106587207)) (node (lf 3383707) (lf 891803991590617126) (lf 3383707) (lf 3383707))) (node (node (lf 963870386017198226) (lf 7822230220953321111580) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 2056371) (lf 138000521609264) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 140750642856004) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 135253889826904) (lf 3547567) (lf 3547567))) (node (node (lf 125906229436549) (lf 963882476215304232) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926090784102505085681668) (lf 891802896575283236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927719) (lf 8560181045397803286550) (lf 7449927719) (lf 7449927719)) (lf 3219847))) (node (node (node (lf 4899020807) (lf 954868679756505152) (lf 4899020807) (lf 4899020807)) (node (lf 105015240155303) (lf 963865986225324078) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132676) (lf 1130538762373087342) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443416757) (lf 17181769832) (lf 16443416757) (lf 16443416757))) (node (node (lf 46731190542357) (lf 8264952076524132401176) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796967) (lf 8265105227498765598796) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108003719927611542) (lf 8707538819708075819020) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3424537) (lf 1098975073886994480) (lf 3424537) (lf 3424537))) (node (node (lf 10330573011789929414664) (lf 918820094346887196) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953559221) (lf 137998642118676) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942032) (lf 135249863294996) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359055)) (node (node (lf 1035923583015338118) (lf 783720901618548780) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6912925767) (lf 1130531060959739942) (lf 6912925767) (lf 6912925767)) (node (lf 7047028777) (lf 135250937036836) (lf 7047028777) (lf 7047028777)) (lf 878297595049787416))))) (node (node (node (node (node (lf 286727) (lf 83571339976728) (lf 286727) (lf 286727)) (node (lf 22542605918217) (lf 7822230229749414133804) (lf 22542605918217) (lf 22542605918217)) (node (lf 118210990497927) (lf 140754334040102) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 108862791794726) (lf 7449976939) (lf 7449976939))) (node (node (lf 110511187370119) (lf 105561572507683) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384938639) (lf 7896026217641687826484) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 81372987424776) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 65427854778423) (lf 135256305746036) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 83418980732527781374738436) (lf 8264961083723387158552) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424767508503) (lf 1008922873220038740) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106603545) (lf 13959790604) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522845) (lf 114362497417272) (lf 3522845) (lf 3522845))) (node (node (lf 84122707067016) (lf 1008892086894460956) (lf 84122707067016) (lf 84122707067016)) (node (lf 12684992669) (lf 1130538756333289492) (lf 12684992669) (lf 12684992669)) (node (lf 942183) (lf 8560027921910960783380) (lf 942183) (lf 942183)) (lf 3359063))) (node (node (node (lf 1597579) (lf 85770363232284) (lf 1597579) (lf 1597579)) (node (lf 57727649128457) (lf 7527172396562072010796) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 16845045816) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307833233580) (lf 130853695766576) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3020005387) (lf 116561319805012) (lf 3020005387) (lf 3020005387)) (node (lf 3288703017) (lf 7896161325630509187124) (lf 3288703017) (lf 3288703017)) (node (lf 14295916691) (lf 127552476479496) (lf 14295916691) (lf 14295916691)) (node (lf 17181868264) (lf 90165859516452) (lf 17181868264) (lf 17181868264))) (node (node (lf 117110136348821) (lf 963853891597418520) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558581) (lf 138002669043720) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 9933275156) (lf 1810643) (lf 1810643)) (node (lf 3457321) (lf 140753461166136) (lf 3457321) (lf 3457321))) (node (node (lf 846763051944411276) (lf 963865983540641832) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 16845684774) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 9003056024455457079316) (lf 7315726437) (lf 7315726437)) (lf 3375457))) (node (node (node (lf 10000375941) (lf 878300894926897196) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416805) (lf 7084360467899201519662) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044949476249747592) (lf 138002669551686) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040935598) (lf 13154058308) (lf 16040935598) (lf 16040935598))) (node (node (lf 918828892453707908) (lf 774702701744554008) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12148170899) (lf 918834387998048310) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319253) (lf 8560036922513145774088) (lf 134704470319253) (lf 134704470319253)) (node (lf 3219847) (lf 8560081975002093977638) (lf 3219847) (lf 3219847))) (node (node (lf 47832446984199) (lf 7895981168451274506268) (lf 47832446984199) (lf 47832446984199)) (node (lf 417835) (lf 85221547114508) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 15973073006) (lf 6510321741) (lf 6510321741)) (node (lf 3309881) (lf 114362497564742) (lf 3309881) (lf 3309881))) (node (node (lf 1466531) (lf 1008906378532012072) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 16846274670) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 8560027923010472411158) (lf 15906676901) (lf 15906676901)) (lf 3375473))) (node (node (node (lf 13355786375) (lf 918834384642531382) (lf 13355786375) (lf 13355786375)) (node (lf 8707655931444491223180) (lf 7822320302841473335342) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124496039062568972) (lf 138004682096728) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577880243) (lf 15973613678) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 7895981166252251250712) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 8265105220901695832128) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 936857583271591944) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326217) (lf 140748629147686) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 7527136358968959959068) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 138004279705704) (lf 1548349) (lf 1548349)) (node (lf 15034212566) (lf 82473304375316) (lf 15034212566) (lf 15034212566)) (node (lf 3342661) (lf 1071986467645800556) (lf 3342661) (lf 3342661))) (node (node (lf 8412526040113556504708) (lf 116556688949288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 1130534359360454692) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577798375) (lf 1153051257046138902) (lf 16577798375) (lf 16577798375)) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878300893853155356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 7084369473998944649260) (lf 57727649128487) (lf 57727649128487)) (node (lf 1035937878814244998) (lf 138002669371440) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9224444023324234301610) (lf 129753513033766) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 109960357789828) (lf 954873085252239432) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781505959783715651726) (lf 7527136372163099492404) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 22415261770) (lf 675614714654539784) (lf 22415261770) (lf 22415261770)) (node (lf 16577781975) (lf 747687701855387684) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108257235091) (lf 7896071238244798824472) (lf 117108257235091) (lf 117108257235091)) (node (lf 93694038668630720082395158) (lf 1130484879457419272) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287332425) (lf 135249326424076) (lf 53332287332425) (lf 53332287332425)) (node (lf 3473695) (lf 140750776483896) (lf 3473695) (lf 3473695))) (node (node (lf 10268885128) (lf 900814488306286632) (lf 10268885128) (lf 10268885128)) (node (lf 532543) (lf 1130494776001740822) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 882786895388934164) (lf 1925349) (lf 1925349)) (lf 3178841))) (node (node (node (lf 1409359877) (lf 98960543219752) (lf 1409359877) (lf 1409359877)) (node (lf 3020251147) (lf 900814491930394668) (lf 3020251147) (lf 3020251147)) (node (lf 128106595147973) (lf 138004682096696) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307430383788) (lf 13153894456) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 5167751181) (lf 123158389571680) (lf 5167751181) (lf 5167751181)) (node (lf 4362477609) (lf 1008905281033994292) (lf 4362477609) (lf 4362477609)) (node (lf 8929188018558074372242) (lf 17180983304) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 208914994790460) (lf 140748494667812) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 7822230220957885309074) (lf 864776894657396764) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953558553) (lf 1130533257969762312) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827027) (lf 891795199121473558) (lf 1827027) (lf 1827027)) (node (lf 3391789) (lf 8560181070686570725444) (lf 3391789) (lf 3391789))) (node (node (lf 8117414155484147122316) (lf 864790088797028392) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047702576) (lf 2056248) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852630117) (lf 10066788374) (lf 7852630117) (lf 7852630117)) (lf 3490145))) (node (node (node (lf 13221666949) (lf 1008900885470511148) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307651596) (lf 810743598894448686) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 614411) (lf 1130534361642156102) (lf 614411) (lf 614411)) (node (lf 7449944113) (lf 135253084520516) (lf 7449944113) (lf 7449944113))) (node (node (lf 11678113930) (lf 864774695634141208) (lf 11678113930) (lf 11678113930)) (node (lf 16308920467) (lf 963870384271835190) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364932) (lf 792708304966385672) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3326211) (lf 1044926379994841126) (lf 3326211) (lf 3326211))) (node (node (lf 100615582834823) (lf 7084333436405832597532) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548459) (lf 1130534357749841932) (lf 1548459) (lf 1548459)) (node (lf 761941) (lf 140748495372324) (lf 761941) (lf 761941)) (node (lf 3522875) (lf 1098987168514900038) (lf 3522875) (lf 3522875))) (node (node (lf 55528894341157) (lf 105561572507688) (lf 55528894341157) (lf 55528894341157)) (node (lf 1614019) (lf 2097307) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 114359276077078) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195253))) (node (node (node (lf 11208417415) (lf 1008913531129298998) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 7896125293534955274286) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 1130534363923857512) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852679221) (lf 15570108504) (lf 7852679221) (lf 7852679221))) (node (node (lf 14161207443) (lf 7379481339386699038744) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 8265060189303468556360) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104419007622332438) (lf 1062924286098604040) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3457297) (lf 1153055656166457382) (lf 3457297) (lf 3457297))) (node (node (lf 48929945346057) (lf 864776898818342940) (lf 48929945346057) (lf 48929945346057)) (node (lf 532541) (lf 1130493676355878932) (lf 532541) (lf 532541)) (node (lf 23623114844) (lf 107762072190996) (lf 23623114844) (lf 23623114844)) (node (lf 3293511) (lf 140753461166168) (lf 3293511) (lf 3293511))) (node (node (lf 88859811084653856798556166) (lf 6641611587432091074604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167502018) (lf 91269867438118) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911047) (lf 107763145932836) (lf 16040911047) (lf 16040911047)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 900805692213452828) (lf 1335429) (lf 1335429)) (node (lf 31339370061861) (lf 8264961094718503436332) (lf 31339370061861) (lf 31339370061861)) (node (lf 48933166964805) (lf 1130534360165761072) (lf 48933166964805) (lf 48933166964805)) (node (lf 893029) (lf 17181229094) (lf 893029) (lf 893029))) (node (node (lf 1138699) (lf 954875284275494988) (lf 1138699) (lf 1138699)) (node (lf 3288719405) (lf 864790092957876276) (lf 3288719405) (lf 3288719405)) (node (lf 14027423944) (lf 90169080578056) (lf 14027423944) (lf 14027423944)) (node (lf 17249001717) (lf 8560036937906308562980) (lf 17249001717) (lf 17249001717))) (node (node (lf 86321931657349) (lf 900803496814116888) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015642742935) (lf 1130493675550572552) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691792317210438565960) (lf 8707745985290935238668) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3195173) (lf 127550328864824) (lf 3195173) (lf 3195173))) (node (node (lf 1269899) (lf 1008900880973791272) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 138002669158422) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 1062930883168108564) (lf 1990887) (lf 1990887)) (lf 3342681))) (node (node (node (lf 4630618117) (lf 112163272884264) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 918828890439909420) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 1130512371275055172) (lf 128106595147913) (lf 128106595147913)) (node (lf 909415) (lf 15570108472) (lf 909415) (lf 909415))) (node (node (lf 112711552835723) (lf 6641530511643681980440) (lf 112711552835723) (lf 112711552835723)) (node (lf 106114751783085) (lf 7896071254737473241142) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327403610181) (lf 738665111585325064) (lf 64327403610181) (lf 64327403610181)) (node (lf 210015244697710) (lf 1153030367264423972) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1237015) (lf 963856087935942684) (lf 1237015) (lf 1237015)) (node (lf 31339638497305) (lf 140754333794312) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728715) (lf 11812323376) (lf 1728715) (lf 1728715)) (node (lf 3457327) (lf 1044949475913433156) (lf 3457327) (lf 3457327))) (node (node (lf 2342974) (lf 963869282075574312) (lf 2342974) (lf 2342974)) (node (lf 141300197728433) (lf 16845946950) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852564517) (lf 127553416003606) (lf 7852564517) (lf 7852564517)) (lf 3195235))) (node (node (node (lf 2617319431) (lf 107214061682734) (lf 2617319431) (lf 2617319431)) (node (lf 103915728511141) (lf 7896026214343152943150) (lf 103915728511141) (lf 103915728511141)) (node (lf 1053954476615417994) (lf 138004280246376) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 202317522337840) (lf 127556637229126) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 149536802701320) (lf 1008889885857480728) (lf 149536802701320) (lf 149536802701320)) (node (lf 33538930286629) (lf 900825487046672448) (lf 33538930286629) (lf 33538930286629)) (node (lf 9003002017000365523092) (lf 114358336552968) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3482023) (lf 7305793449980110340134) (lf 3482023) (lf 3482023))) (node (node (lf 118209782145159) (lf 8264925057125391384604) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056383) (lf 2056334) (lf 2056383) (lf 2056383)) (node (lf 761885) (lf 1107982274886811696) (lf 761885) (lf 761885)) (node (lf 3473729) (lf 1153051260267364422) (lf 3473729) (lf 3473729))) (node (node (lf 88255274414894044026257412) (lf 1008916274136809512) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 137999715598372) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 1153029266813255702) (lf 7047274567) (lf 7047274567)) (lf 3342711))) (node (node (node (lf 1122313) (lf 900825483422752832) (lf 1122313) (lf 1122313)) (node (lf 11142328850567662002218) (lf 8265096203806836424750) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 130306155323533) (lf 1130534364192292972) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662517) (lf 16509747288) (lf 16443662517) (lf 16443662517))) (node (node (lf 46731190509587) (lf 783709906502271000) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098977826827436180) (lf 1008916276150272072) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108007568553951430) (lf 1153055654153191432) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195157) (lf 1044949474571255856) (lf 3195157) (lf 3195157))) (node (node (lf 48932092846101) (lf 900805695837372444) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094009373) (lf 1130511268542185492) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564942032) (lf 127553281785876) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391821)) (node (node (lf 127005338427527) (lf 7822203208151649861676) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412670172895966150788) (lf 138002669289510) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 127554355527716) (lf 15503777959) (lf 15503777959)) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 954848888547205148) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 7822284272944942678060) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964745) (lf 107762541953080) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315497005) (lf 13960085552) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624270987) (lf 112163273293900) (lf 13624270987) (lf 13624270987)) (node (lf 4362477615) (lf 900818889976905780) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 107761266884616) (lf 5839167571) (lf 5839167571)) (node (lf 140753999134952) (lf 792723698129174564) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 117108257235077) (lf 918817895323631640) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220161190) (lf 85221278416904) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12691792317210304249880) (lf 1062926485121859596) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3162407) (lf 1062977062656868408) (lf 3162407) (lf 3162407))) (node (node (lf 1279072875734867988) (lf 864786790262095912) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12953575607) (lf 1130534358420930582) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 8781541973183208931348) (lf 1925315) (lf 1925315)) (lf 3473755))) (node (node (node (lf 9463472261) (lf 123151745089571) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 8265105209906579554348) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 1130533261996294212) (lf 128107132035209) (lf 128107132035209)) (node (lf 8523735087) (lf 16509747256) (lf 8523735087) (lf 8523735087))) (node (node (lf 774704907278172292) (lf 7822122132363240767512) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12886352044) (lf 7896107283534492270646) (lf 12886352044) (lf 12886352044)) (node (lf 102762974726248130400632852) (lf 6494001586253917896712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248821441) (lf 1153049058962374692) (lf 17248821441) (lf 17248821441))) (node (node (lf 5838659603) (lf 6715389547731715719196) (lf 5838659603) (lf 5838659603)) (node (lf 516157) (lf 1130500272888872972) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 1704078) (lf 1663131) (lf 1663131)) (node (lf 3424567) (lf 1107993268392230980) (lf 3424567) (lf 3424567))) (node (node (lf 352291) (lf 900819985864507432) (lf 352291) (lf 352291)) (node (lf 1153027620231151792) (lf 15570526312) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638241477) (lf 17181098006) (lf 15638241477) (lf 15638241477)) (lf 3260777))) (node (node (node (lf 4765048839) (lf 954870335466537012) (lf 4765048839) (lf 4765048839)) (node (lf 130304007577741) (lf 7527136368864564609070) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132458639373) (lf 138005219770486) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577896691) (lf 17181491270) (lf 16577896691) (lf 16577896691))) (node (node (lf 18254004232) (lf 7084324427007554584600) (lf 18254004232) (lf 18254004232)) (node (lf 64324987297813) (lf 918839885556187200) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254343) (lf 1098953083654176776) (lf 65426915254343) (lf 65426915254343)) (node (lf 3178761) (lf 8560181054193896308774) (lf 3178761) (lf 3178761))) (node (node (lf 7896026202252887867526) (lf 8264952078723155656732) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1400987) (lf 16845488184) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 108861181329478) (lf 14832804045) (lf 14832804045)) (node (lf 3178821) (lf 17181573208) (lf 3178821) (lf 3178821))) (node (node (lf 810742502000967812) (lf 1008918473160097832) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 1130512369127571492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 114359276339222) (lf 7986798663) (lf 7986798663)) (lf 3375485))) (node (node (node (lf 2751668233) (lf 954870336271843392) (lf 2751668233) (lf 2751668233)) (node (lf 97318524477583) (lf 1008901982499110958) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 1130538762775740532) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1103514964915290292) (lf 135255768875116) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46732801155093) (lf 810731504266543128) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772796951) (lf 963882478899740748) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553853078) (lf 90169349013516) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3375389) (lf 140749300236336) (lf 3375389) (lf 3375389))) (node (node (lf 10330573028832560988180) (lf 8265096193911231774748) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559213) (lf 1130531059751780372) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668560) (lf 17181081620) (lf 140752589668560) (lf 140752589668560)) (lf 3408207)) (node (node (lf 1035927981061849222) (lf 6715425585324827770924) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839052807) (lf 1130533259983028262) (lf 5839052807) (lf 5839052807)) (node (lf 13282128667113555558440) (lf 17181212708) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 864774695835664408))))))
set_option maxRecDepth 524288 in
private def p28079 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35ae1d7846b8f5e1ec43ac446784660adc14743c388ce148423543c18aa618647d4413589da1b54386412f825e005409a409587860d2c1e04093812a004404948c9809e0fc2363c023003a032a362c00f0d8e1b123e8c60d08ad11be04e846f0185034603880d08dfb15bc35d86f79f1e1e9a209c2b71fc50a163ec86fc81a30f4427a85f3082501f62df83ee80f31704302400780ae016406a80071a7a3874703805300f101ee2d681d280ab232431f88d8800f035402a805700a6001c6948dab1b5a01e613f80d0800f035402b8053000e01e470f8d3f050a034203cc00701aa01ec03c807d00ae014c37b82850fa238442f7902d206e10b470247d180a617dc831900f01a20c6c6a18d471a96175481b8645085a182469d8ff91a890a163e88d35050a38423e8c28104fe351a37bcd371c02389c1eec28701a1001e06a805700a6001c70f8d3f1c1209fc083c1c30bee07f2003c07b00f201f402b8053020e001c37b83dd20c603446a146f7a08638321eec1c30bee09fc6a1843307ba4172003c10700f601f402b80530dee001c0688d34800f014c2fb80d1000d1bde08380d500f601e403e80570dee40b43e846f784fe17dc0298007800e40da1eed04503fd001e0e1842d1a8234ec003900d07ba34cc2308d271a8a013412d85c703c5041e1e880d500f601e403e805700b2014c70085f72086104c81b8e231c42136c21685d31c36001c37b81071bd612c425b8d6b1c52039c02682ef0262414c0a9901aa0c7070c2f581fc8def002400086f6a0c30b341b2505f8cfa1a8a82ec3d1086617a4208505b858a0c7a82cc04f0261415e1b783aea0ab41243a147938fb61eea364c6c90f26146a81cc193207141160a988d0a05f1f143a241f9838607e2816c0531c16410c70683d1205e38442f7841309ea41142ea8e148fa340b421687d10c96383a817c053208638342e983d1208a104c2c685950be63854817845908c2001c7078de904b618a2822c053208638342d584db09ea411470a50538bee0f4406a807b00f201f40298d37050e410c2098e271c46136c27a85ab0ba638847159045a05e116482285fea0a30f3c0e080510055413e217904088f3171423c83f68fa311cc24b4109a09e17fa002c00500020422366c6cd0fa1413e82487bca09b173402883f29ff71e943b24107897200140008106821304247fd851aa0971e44824c7dd0e2d411e19388caa08b1efc36484990f2615a428e5043886641062f490368f8712e448a471d81d20d92003c5d30b56001c000900d0bfe02bc3e181d30da31b4438e40a1832e02821eec4b907b940fe13e827b06c90f7600480010b56174c1ee46f78b560f762ff8ff707c1041e28d83dd0f221f7405686f7020d3fe62308ff8a07b1efc81dc7c50f25027e04f80caa07315041a881ae881b0f44206503787a2103a815c3d12055408617585cb0cc619fa36dc7130ade1b6c3d94709a0421c2281ac48d20671b5c3874fb38f4e15ba3c0cfb30f0140c63048640a05f17547fc502d9a76386c13f8e04a05717dc20750298bea07fa076c0ed02b1409e0738158a04b124c2bc47058aba1c12811c387035540863f787a6a03f0494089802aa03b043c08f802aa03738748078e00835715840d550198abe134280bc5f3202b0f4420950138f1615ba808c3d10bee104a802c1932009403e0e185f7040140362e98ff8a007064c801477d8fde1df27fdcffb0ded402e3ee8760a01317dc0ff47878fde1e1a803c7010f511b5e36b87808e5f1f8c397478b9f4a1ea236ac6d50f1540162b19003870206b2800c7650f4a1c6a7ffc37f1fb50f76004800107ba3ff628d87611ff71f743c84f838ac63e0a7fcc009000216ac1ef85ff1fef1d843ee87bc8fdb065c06546558fda19527fac73d0fb21f927f9c5970b3a19027f8c58d0b1e19027f7c6d90fd13fb605186111fb53fae31c8fe51fd3195c3f6c7ed0fde1f1a3e5c6d70f953f1e1bb8fc69fcf3e3c3ef4fe58c721ada7f1c37f07713f861ac82929fbf02ec0d64fdd838a071c1b24fd99fb20eb27edc23304d13f667c286ba9f0f18e47c34fd7869e0a4a7eac4530a813f4e030808f0026032a7e8c6d70dde0372394c7550e031f8c38046c38d861ca4118473b8fc61cea7e7c3d307aa15027d3cfa70cb13f3615a83ae9f9703cc33584d29f93186c1274fc78aae3f1630d86b29f870b147e0c23307060d927c5c557033d1f267d287548dbb0de430d86550f8e1f2436e86d30efa1f847c54fbf870a04641d94fbd835a06a41c281309f77155c3584fb98b920fd27dbc7150c931f6c38f46478c8e165432440cf819e006c0684fb58fee0eac3adc6db0eb51ed636187b50b153ebe7d786ba9f671f343f94fb1829e063a7d7c7f30e6f1f3439b47358fde1cd27d6c0e700553eae25184d29f5319543598fa78f923e963f187e09f4701840654fa1856a3e7e1c78f9d875e3e6e0db8f998ea63e5e3f787089f2b18e41ce8f938d7606dc7c8c7f50e231ec43884f8f8fde1fb27c6c7ed0fe61b7436b87df0f023e2e3598521091d3e261be83b89f0f0e4435d83af1f0b1fb43f787529f07064c05e8705870e06b236cc6d90e093e0606e8f7f8e021f8c37641ab8326046c0d543b3832606aa1d8c3b3067e0ec27bec54b06da067a7bdc38f03693de6197838b07613dde307835f0a81) (ReplayFast.packedGroup 6 0x1de23b9c7cd0ee51c9e3e687268ddf1f34377473d8fb21cf2379c7e30de51ba63f186e88eef1f8c3bb472b8fde1caa072c7ef01c91e663e287d484631f74118458b8f72162a291c7a30a451d2e3ce85228e931e7c291472b8f32148a37ac7a10a451bce3cd852286931d2c1a446e98e920d22118c72b0461039637980e48d971bd407240998dd20262007c6cb001d1b3e367800ea1db064c87650d980be436218cc41f06310be61e882f8a13b070484e44a58d5212920e9c5b303a51f461e987d09ff3087c7fc48c9879e2322209c3a1082511e61e7847880fb0f3c03e51298bd601e2382c1930e0903c60ca80f08cd31aa433441fd838607f20fdc1c303f5115e1e98456834f064c0d341a9832606a20d7c193035d079e0e081e683cb07040f241e1838207820f1c1c103c50fc61e783f087ef0f3c1fb460f8d56183a208c3d108210b460e382d0895f0f5425741df8382077a7ddc37b1f750fce1e783f287df0f3c1f7502980de40a2882c5f32209439e03590e6a01f01cc807504d879e4132893c4b10a3d449623a83f2a2470d641aa831ea243128c27b51178846445a0f8c5d9037a41c40f8426d80ca070c13f81fc84cf099c1a7826ca23f019c80a474d8a460d243a687a0a06f17cc81b50c98076432288ec023017d1e4e03385ef206d1c7e2eb871f0f26428223dc5c508f53f0e1d18fc28e9b1ec43a6511b85a604c2392c7510e4943ae10990ea8ed3149c27b471f837a0f2438f876903e2100c17d84db02bd0f7e01b80af07bd44661d3833ca22f00ec7f18ff721914456109908120e341c42ff51138116444600980cca053070c18d90288df71bec0a447838fc61e0a864c3c70b564322885c3c9221503be806854101de12ba808c0732021426607585408997132c84c43e1878e0f82887c1bd03e143ae0de85d921d5080603781c306360802886c02f02ea0212885c4e10805433e0de90cea21316a4850460b8c161502883c6090c4941ce8398084a20b0f4403884f50821440e2af84d2a20317a4207c3d100ce103a3dbc21100ae17843db50ff8bca181287ec5b5097a19ca87dc211060a3ea484047458e8a1f1437150ef89c20f2410885e321de43e618190d8a1ef010404650f587a217a421b840ea013070c80447b7a102196c34487b70e4943ce34983228123061404844d98082022a26ac4d50a4e1362874c05f21d11bee37d87510f2d43c634984fc87eb0f3c1fa50efa1a6100a876c56103511f6e29b853109ed1be61ac82888b0b1f6c37c45838b0a160c875c30303e111ee1e7804b08f543a686a90d3210306f484047618ec212e43ee87910a3d439e13f9062a1cb16642cd802aa1a7434c3b7447b88f60fca871c153031d0c6602c90d486270c4c18c83648faf10bc30247b78ea21f5a3b2c7dd0f6e162a0ffc1c303fd1b363668764a103178484046458c121912870c7010e15437e11d8364a0e741cc3b050dd834a04ca86dc03320d543660de85e303e1435e13780d2a1ab0f242ef84df080542f63e085fe84bb3ea485e425584ba09541b250d38f4a1c8a868c5a70bfd433e13881eea0d70f1c2da84b707c113fe1e8843120d513f627e852f09fd40ae039902aa19b128c27d50cb8cbe17242d150c989720f827dcc3cf1f71431e85080590f821b9604283258f4a1b92191c32306a60c92862c03f1df53fe60dd8ff8a17b06f485e50c384de191a860c0150022056285fc01102b541d60de821103de41d404250bd8bb2016c0f8440b87a2102a17cc06d081d0bde17c834d05ed42ee1ce90b98d723e467c881b4a16f156485ac5650af140260399008a167046c2b084d28c5f124c3174d6d807e022c00d80c282c305846b681751c6905860b981791ae905760b0801d02b942c685890b31bee087471b50b3844208a46f650b1994e327410f8c96a15f070402481de9ad70e3c6b550ad866e0ca41998900a15742ac6ba8e3502d236d2855d0ab1ada05c46b350ab82ee05ac6d750a981ce04aa317c5590af118ae317858f0c55429e2a980af1c22187c12790a58fce1cce3e68732a14706a40738fbca143175c2ff509f8d2e134a13bc22d04ed42762e681e6a137092c5035099898a150284bc6390dbb0ab436e5095813602fa849c3a306394246073815a9ac318f46b04faf9f5e09da0e9c1bb006a092c0e9508f81ce04c2846c12705e9032604d80c89df7026c0614ef99df23bec3258ef6a10f044c84342018bea0802845c6bf0afd119e1d084668b030f3c2ac855b07ed15fe2c085250afd1d3e1a4875d0e9d1cfe3ec873ea1130f3c2e483f70ac213341d950878ac20eca0d6c193035912962528668a10b1dac3e7c7dd0f9d420e04d80ca838b071411a802aa1030c140f8507f87420ee283ec01f0b4541ee1e4805f080541e61628364a0ef070c2f885a2a0eb192436f47178e2e41ce3ee86e0a0e319243dd506f8ed21f6c36f506d98620b645c247858fb21e12835c04507e941a62d186a90cca15023f0c1bb2002075a369c7e10da6419e3d4856ca0cb0f1c1ef505d8e2a414e3ed8768a08b0c144df502d8376074a80dc0630119403635486610a813fe616c85ad007207527f1c5ab084617fa7d4c33b0e3e1f6c3a040c781ce04b2062c0c50026031a6b5cd6b0ad938761ca81390369386e1cc81b6871b0e3482b4e1186f2187c3594dad8ade)) (q (ReplayFast.packedGroup 6 0x12fa849c1f3212549a61c886b8a4cf0dd433886b0a4cb1f7c931cf8f24c30e7492243ab86660eaa92fc2c505e949762988482a4b7120c23f92598b8a0fd292bc6f50fd10eae15883aaa4a30b0c92852558f921aca32ac6390ca91abe30c86aea4a714dc24144638ea2118a928c6712451493e09084d2a4971574925524d8c32118a925c7050766011c059810b005548a61ba92290d6149262e483f2a48f15741d944a79f1e1aea078c4a701e1491631c86baa4873e94358524184c648fe2e381e4a47b046417a523b8f96195a90ec37f056e487291cc4a309f148de33582f4891f1134247523582420bd2919c63b0ca948c624b857e9f1b3e3435d46558caa1aea8aac5ed22a91e061cf83b8881717cc205448b8f02122a917c44d244d48b60a283fb206a06e2915c0fb033d48a67fa82e2a44f1aec3c0848ea44b0d6413252238946133a910c35504c9487e09383b29e7f0f5c2828f3ea43b0e841df521b8aba44da90cc6850d71484e2b2857a88cb484c23252178ab215ea90acff121fd484e3bc8702a42317cc20747518ea21fa2907c5cb03c148361cf8f88a41701340ef5209826e1a0419052078dae1232902c5c103c1480e2ae9002a40315740d651ff80e210328fec39f077947ee377870ea3f3015c20f85e3010a41bc20151ad8b7246b27e4c18521211f5e10b8140889f05dc25c803b1ffa0f821a4c5c10617010c0f14309886e3f22121c5bf0fad09068de82db20a9050601e91bd200241aa04cc1bb07921b8436f90490c92414c81690d90806090c120830b061205041a486c5089e02627d6c0691f5947de075802aa3eb178c0f751f381d20b42069c28701a5001e0038084a0e700cc0bc907320d544f625e913ca3e3136c0b151ef8dae1d221eec06b07b947b619291eb8f8247a62ec85fea187430c0f751e78bb23f8a8f2c04903c5478e1da8364a3a317348e847178e2e0752886c5b92219198e33182d0a1bb011c86e51e18b9a01448c551df83fa3f0c0ff51dd809a172c17781e4a3b71e2427451d980960fc28ebc5ad23591f462e6805107ed027604e87d0a3ab00cc04251d38ba617fa8e8c05107e9473e13f80c8a17b0c9485e51cd885a1eda8e5c5b920ca40b422c823f1df547262df84390f6d471e028918ca22b013c88a47b780961eda8e2c4690ef21d228d8c5bf2361433e2ee90cea38701cc82751bd85b646f28e0c071208146fe2dc9064a36f17a48db51bd8b6e0752228c4510c1d46ee1628320a0ab415419d518f882a463a8dcc323060626fa8dbc43305f146d62f48604a36701bc8c651b1885e0fca8d7c06101361e628d6c035048a40b28d5c03b05b207528d4c05b0606443a8d3c5cb03c9466e01e8419233607528bbd1770f79469616283a30641468e29284faa3430534078519f829607128cec5c103c5466e82487bd214146662978578a32f00f42dc919505b21d9c36881d4a32b12e41f051938cfa13528c8c2d91ff2415419e518f8b7240b480083e0a31b17ac2e0918b83fe07f40f28fc303c546262e681e4a30f0dfc1dc835504d14616022843b011d460e2e681e2a30309640f1517f82d645f602e84e10d931b243b6517b8086077a084cff90b5a04228bcc065011545de82481d4a2eb019c21b808ea1eb019c87a517388b2125a8b8c045087a023a4e2c323060627128a0c119070a158c1d9511b80c2420a886c03d07c20754258911aa217176410a81ee890f015c10a910c890312042948486a1af19243cc90d9004645023ccc5e300be192486b81ee80bb017488546898cb641ac34487990ec545be2708dc2a2db0e7c1dd516b858a0bc28b4c5f503f908ee11d85a2a2cf13341fb51658d3615fa8b1c20b21d1458633e84cea2bf1794322515d8ac644da8adc0670115456613782b8a2af09bc11f82b8a26b435426f9134a2ab3fcc34a51538e023df2875c05b21d51d863b0875ca2a317bc80a514f8ab213428a6c5590a81452e2d585fea293156c23e51478f7642828a2c5ab03e1450e80587bd1fc5450617d815ea27f16a42ff513d8b6a0f8289dc13b02722afa89cc13d080544de1c083b2a26b1db481d851ca26701940474e9f859603c2746ce8d1d523a3c1078e9ea263158c0d4512f8a6215e2896c06520e944ae1f983f10b92134a892c2ab1f0d44562668fb8a213019c2064fc980ce3f2287dc5eb0c0943e622980a097bb2f745ef8540a1df16ec30250cb80c6056a32fc6a70cbe1a92864cfa51f8d431e35f8094a14f0bec34a50a38aba06a2750c52f09a53a367468ea104163a5a746c213044a3a3283ac2810be207f27efc5f708213f262f4841081df3f3c0774fbd80ae41d27bbc421218d1fbe0c990a28fc7064c7de43df878e0f7a3eec5d922291f6602b90fa8fab017c87747cd86f2429a3e2c6ab1eed1ee61bc8fc88f6f0f3c89247b180d6023a3d7c03f01151e96030808a8f47107488447a1860a1eda2c1c05b0b051e7e1e790ca8f3b017c87c407b837601ea3cdc5631fbd07460dd81d083af06ec0eb41d5837607521edc3c707b50f8e1e383e283db06f40f644038792100a0f7c1bd03dd1d7621190c88d971d7436547138eba1c4a383c75d0e0d1bc63ae86f08deb1ec437a477b8f621eba3a8c7b10ef51b3e3a886ce8dcf1d44373400f8f4a003a3cac7a50f291dbe3d2876e81331f3404c47798f9a) (ReplayFast.packedGroup 6 0xcb442053738c46076c301867b26e54ece2b181aea76304849b853af855e0aa44cb53a785164e9c14753a59cc637cc1048e089fbb0ecc9d281ac84773f7411d8364a75b01248ce53ab871e06da9d4c06d08894e9e03581fea74b011c06153a3835a0ecc0238efaa74307ac14d8e00a73f41f42d1802701994e761b28fdd046e168a9cdcf9907514e6630c8e80a72f326c9ca8e00a23f112488f8440a72b01940fc53938c3239929c8c4991cd93f162a78fc4a71f049c0d7538d80fe037a1c6c29f07194e2e0578468a6cb187c9b25389846e11429c3c75b07594e167dd80f30cd613529c1ca9527030dbc7d0537f870e02f4134537d9f8e261a9bdc2370c1d46060249180a43f0e1490f5379828a06d27d3c6191f4e49ce30c9272a6ef048426a5375824e4dc2950c55725414dce1f385cea6e30f9426a4fc79f8e155c7f792a0a6df0ce41d8536d8b464d9c0fa831ea6d7186c7405369871e0eba9b3c68d0d22168a9b2c0af049d4d8e1c283b2a45b0e54916533188324cc29abc43f21f5434e2f190d28f8710943e152cf80ae4b3a966c41f25994b1601a92c4a33716e48cd476188461d828a2c42322894d3e33e9356a47b15849a7522b89464a528f3c385247946561b9922a800f00b400346c38426479a243c429090d00ee01d9194837f06fc3614231837e08c290cc39724314cf61bd933ca39f01ac8e751bf807a46fa8fac05f23e9499e2a79266a1b7109486d513d807644f27e4c0631f91487e2b0921e8f37064c3cd5361870206aa8b3c5c922cd460e02891829fbf01cc7ef509d80a242729aec39d1f2e3e3c9ae535fa4c21bdc2b7535d9fca06d4340813709f54d6e2a3856ea6b304940d75357858a423291bc37b0aae1c047d2819f246e3eea9aac54f01fa0dec0cf53538aa24a829a8cf971f1e06d418386b8a6671554999534f824e19f4269524b870e492a9a6c54b0ad92d1e5a48b470a8104d609a81b4a69706dc8fd80dea69304ec0da53478ade4cdc3d353458ada4d0e37b86b8a68311342a68522a67f1494297924f8cfa493a912c383244a0bca99ec55703414cee26f8d30a673037437593379f2e06da99ac569019e126c69f5333815a0682998c0330b563ddc2eb85ab214200cc3de87bb2016414c1f0850725b14cbe01885ad1eed442e02b910aa21b402c824910ca2cf013c8b3532d807a16e41f0514584264512995c06301ce06140af50d380ba434c8d453298bde1902993c5690d814c9611f807aa6470c0c0f8532197622eec20b8bb4a63316e498c531f82c6062a98cc03d26314c7601e85b920594c6e0359082a0fb008483e5319a0ca400481652d588724b52372d1ab02e61b9438d47c382ea1f0a8d5c5b923554c5e304931588e61892989c5ab20c94c362168c28a1fb404c3594c2988e641325fdc04926192fbe02692749657014493a4b1f88b218aa58ccbef16562c641098b1e8d9b1b3487e4bbf975a08a45df4bef97f630a410a8bee97f708a41088bfaa623054c0c5530f830a022a986c5c704c2078a985c441011d4c260219274a60f14d429d9305886e13da981c5350a5a15e2980c5bb23694bfe2ca8626a4eb096c93a52d7899a4b5a97ec1751eed3ede7db902ca5f70a4c15c52f9807e023a975c195032e4baa97bc55706f61aca97acf990759041e03981068c8b17bc32247d5883e1f528d6c03d0b724bd48d652d18b8a011421d92d093eb268415389f4a5eb400483252f38b761892978c5eb21dd4bbe0a9869306414bb6020818aa5d70704021802aa5d30b6c4c552e784c6189a121c5e904854b96235856ea5c716ec31341e7809a079a970c5e50c814b7e25b883aa5bb0c943e0914aa3af086c8eb52db809e42a296cc05908054b5e1778132a5ab171496852d38baa17fa968c47307e54b3602c821d25994b3e10892cd82f20212872c195032e4392965c5950c594b2618289aca58b4b140e952c78fc24192513c941015a289a962c71b064a001a961c61913214b0602b90cea57f06540cb81e30382164c01552bd871e0eb295dc13b03651b2626f86c921a947862fb807323c14ae62e285c3099d4ade355860d0a814ad62a5922aa32704a48c941e785de079a959c3cf07a611f2958c22d052e0e6c7d752af8a964a84803856ca55b152c95092aba00e15ba954c1b70e1215c2953c0bb035d4a9629b853109f54a8e0db82518e1215b2126c25106820932950c3770156068294fc49b09014a762ae857a9feb046417b42e79fea0b9a94dc5fb0d4516762e186270523167433f41e78b96079a146c29106aa0a3294cc11b21d949de1c292769c23151c3698e10a4af495c3595297826e06e294ac11b09a14a4e0a8818ea52315747df4f859f0a1ae2947c5f503f51f3611682970f993ebe31d8faea51b0e8415c528b8082023a944c61b1f1b0e747c6528787420e04942c6bf07794a0e14a90c6a503149c27d46bd873a1a1435e527f86fa0ef293ec06b03f112fe25f87e4a4f718ec93cc39d0d753e3631c8f8ca4ef04640d352758b8e078a91bc0f3246d49ce2a986b281d703ac332c665095d1af60a28f910d791cc603781f886e30dc4161832903960b843988250a4e3171c0f047398e221ce2937c559242549b61cb9244a4d70e041de4299845a0a6412747858aa63842398c73d0e6111a622684688afb15942be44bf8f0a))) (q (q (ReplayFast.packedGroup 6 0xe241a983830d82385c6b18e4110aa084c745896d1cfa1a648f34c9986f64cca641c6c1056638b2393c223044e083476741f9a70207e4a0d8aea83f70dec7c541f984560e7c39381fb272a07e2457c4a90d1619dc9dd4855a83a48dc1868c828e4f08ac1cf942b193207ec15980951c32380418282131c561a6c71141fb84560e7c1da942b0e4e07ec93e93950bd622ba393c22b073e3264115839f28560ed41a983831c2e1c9c0f58a7e8e4f385c42a8e411ac60c0c10982111d161c9c73e8caf0d32061417a4135893e04d2115c22b1c1f4e047ca8aea9bab0e747c892789ac7385c1828e409ab318e4742422b882608aa6abc2c50639354e1c181230172069a6a8c08b0f5e01040d34d2b8fbe3e3c90c4c8597da2c841128b2c99071c2c0da4bed963a30241148c1283f307a40fd928f03f249f42f5806f17da5034a1d4bed85462fb44e38d2b1aa20c1c6ab4bed990635441148d52977f501c5d4c06302b12c666048bed04222c72115d38104562c641c183b914c622144e6829b175638645d48bbf058a0d9464283210bea07f40358d36990b38645df82c500de07f42f58e23043e08a46f58c9b03b2467ca054bbf83d207ec9cb85eb0452388a58cc3830772298c1c183b9110a273414d93a1175638645d48e0115720844162831d1936018ca05814b27c108ae15e822b163237541c183bd058a0e0c9f38c85064217d4346869b03fa019483e93e9177e2c4a642c2c503860e0c037906320ea07f40678c85283e42c40ec825304b643941b28bc51782192c5e34c858b320b141c1814b1ab242c40ec825904a600ac8728c849ab30e0c0c282f103b2096412992eb005632161b2853d01412c6611581e9251e49f40fc806f163207ec2f5939527a632041148d429633271c9eb8d29060e352a457cc851ac608a46ac422b857a08ac6ea8383077a0b1418f8693063a0e0c34d8697115e0bd47e48b189bab26a4a1a89ec9b5735648898ce09ad30184888808e845708aca15885590aa3266a1b8a5890ab215447a807f175b0cc409c8daf193a2e96860895780c6022a42acd690726380c1988f93125108ae11582bc81af3dfc06b4727873a37540da83050e221fd47f242eb8d021a82115d27f285608ac0c580f302320bac52c8a7f12ae0e741bd8f8b0dfe3e5c7c79351036a3f941868e0285d70e0ca1b8d691c062e9c5d28dab060e385434d94291c1908aea15942f09b60a5409b814d02a232646b4885514b229fc1ce81b50e1e1c4439387f51fca1a041828bad175e4f841158191193a0ba41038dec845701dc0c2822b05ee37b434e82091c6d08ae0e482eb253608aa6b4c1eb286d32661c18e03174a382c6b48c99286535a65d2938b1c0605940c2808f286235a420a851d0f221e3c80587cf20a6383ca1282f69c1f1054169825b05d6383c70985af097644f400286731c0a161c21884031c0d50bea1d9437285e07ac5d2543b94b229ec53f9439873a48640a28f90a85f0e0ca17943703d6380c5d38dab060e385434d8e0d031650a610f94291bd150de568943587323e4aa17c383285e50c40868fc902c601a469c9433992e094c1b28b1504222e9aa18c38305ea0bc434e825306ca2e9c5d78213178150be163816300c601a469c8c9983220ba464bcc97043a08446f44c979932081464b542da85a084c1088ca6a85b38341148c98a85726a44e389ed07263e4a457c383058a4fa418f93e70d221a5c32182f30382094c9b38365115e215431d8bc6a717380c0ec938b284b50946f4542984a6509e1748364a84b087c34e8e0ca2270184889540b8706018ca05808aa8473b54666821d1d39508610f8de8a83f0e0c8bc940b83b2502aa0ec6b9246e1fc2a0dca630c761b04a005419807e098a9f0c38306ca4f8408e81c4a82f01940ff541580360302a09c4150bfd3e4e31d8f92a82312ec358540f896e3c129c7c561271d5036947900f03f201bc27e53ff858a4f9c7e186a927fd502e02082f0a813502419c832f138d5026483832d11ad501e16380e705e150161b786b0a807033c6a654018c8e3a129ffc2c51f860e8c355936ca7fb19f409082f69f0f0ad47c353fb8bda1a529fcd0e126654fde87081b6833703cc090819f033615440558a3aa7eb149c27c49639f8e258a9f9c151080e13f2904cf971f1e3f9490481b4a477149c29b8484838f071c91d53f1979e2f447e153ab9f2e4eaa9f7cfef26794976292925ca7db0dbc7c353eb8a863efa9f4c6ab046e0d929f3c38303b619ec17953e580c2023a9f1c9fb1f8e255a9d9c0bd27651ca63948f8aa7c30e0c1b282f103b207127e8cfd10e1d4f7e0c8818b00c6023a859c4a321654f767d286b2a7b706541638fc0a7b3155c1bd93d5033d4e2e0ec811d05ed1d463c2875127154a9e09192a69aa3354493e8ec4a7af34e493e8e02a7ab3fbc7dd53d3819e34e29e8c06f03f94f3e088812300551ca639483aea11b0e1484653b1a76225fa9c5c5530c3e4e2a9e6c55f1f9d4f2e7cb8e1aa7933a1473e864b1d014f1e1ac834f06be08ea9e2c0cb05254f0e0a28924a7830d641a782f2959b241c09d8acca77f153c35953bd8a9e1ad29ddc2c90cd11b36366913ca7730bcc17a804d03c528d630d8a34a76f19ac33e86b11f76153c4bf4afda4e62bf27cfc36f1f3d48ee163802a8eaf48ec3ab53b590de) (ReplayFast.packedGroup 6 0x51ae1cd81b6a8b30dfc8fe497f81f625fa946d20f24e242bc84e920b0751344694683bc849f066c0e5822f01464014a2c422f9a2242bc6ff417b82f606d2053c22f014e093aa34c0bb0351519e34584a909ed41a62f99068a8cb0e541ce8ad0a8c70dd435a546181e60b8aa2fcfa524e5517634986a0a8b73fc488354598c563a0451ac6191469515e1b68fa0a7f34fe40db539b864e4e6aa26cf9927154efe54a839928993e2e9df8f8aa8a7157c2429453090551562e386249c4f3894713864b1c4507a61a382c103d209caa29c3e509354de61bd9378868b0adc1bf8344859b0b3418f4fd987223f62334c435011912b62568668a8a31344269867907e5513e24d8e6c9e7f1a1479f40ff8ce2153c07f9228a89b3e6c1c6544b8c761af29ebcf8b1f7603cc9eb497f81fe25faa24c37524e5511e9d78fef24cd4e1e1bd87f10fee1ee49c354458c7218f453f5443898e04baa20c58d0c8550fe1658320a87b107c2f18fbca23b17a42d150dd808e447486e53d78cd63eaa0d8c3951f2e06c23dcc37b27ad1b3e11687b88203186c156865481eb03d408086ce9fb708cc7ed826528770124a1bc5c103c912961668675094950be13d9122a4fb186c93e542d808607921a2cfed04f31c2c26b427584f20d1413a54098d26054c879810709f94f5e3808fa51f160b747dd53d58b7a19fa9dfc2df1f754ede33c86a6a75f0dcc2a88105033d4e2e1c583ac9fdb0dec2ab87011f4a3fb29bec04102554de664c8fef24e54cde1ca93789fdb4cf47f686b2a6373e3c3409268a57f179c34a527d815649f495052218e02067a8c4c0512311483600a801d0115444e33c85a29f2310d427c4e2d9f2238da6abc3d5079e133a677c4751c5d2efe1c89244825b00440964ab9851e4c6c14549fb80360044061497b804e006405f4963873a06d2427c03f2265135e1ce81b68753157c242853709ad08ae1c28ab883f33e6c1d4419b92f6066c1be896313f60e8c1de920d058a07e45df8193243e437c9db884f277e38b46ab831f0d261a5c17a8fc9045627b45838b0900fe186c2838cee9c5b064c81f861b1789213e4fd82c50746064c86f81f910a2213c99b8a43283e08ac9eb903f22f22c525dfc37d12c627ec1d1920d03360b140fc937d271608ac9ea82f505e607cc13d804d257e45e41b28b15178a186c99b419b86fa258c16281f903362ae608c8faf24ed066e1be896313f60e8c9068295058a07e49be920927161bfc0cd82f492f707e415f8e2c92c725ec4b181f9275e2ae415f8e189573502455c8911066227324bdc97b1f2a2b424bdc1f912c627ec1be83a1077225ec7ca89ed125204e4198807f0c3636bc64e8e3926122efa5d6c3311b5d25ee50b88e9132e4cdc5d6496383f2258c8a0897b2702288c56e861f0d8218ac740497b92c649dc051914102320e144fd81f907420ee414a862b12f6290c4f68b0106f2186c9398fa71c721f9c10f922092f7062c09b839d036a1c3c37789758146064403b80e092c707e4889942d03f23e2414a89628337066c4a4897b12e9066e0fc837b033550b64fd81f90742444e9c08a231572444c4b64e2da75e38b29fbc067011d4edea1793d4a71719ac4fd83a3058a07e49be938b241225243ef8fba9fa308e405a90f892c7258c9fb909725363f429bed37d148525d637f87c7254224e44ba861b276317f432c497b86f21bfc3ef92a1276e1e1430d897b27621aca9d7d3af285a288a9cac61b272950ce251943187ca4062a17c5c30c4d50b615289cc83bb048c0ee82f6a85701bc14653bf86f224a449092090c364efa329c7cb0ca550a617893e103c550962e38626a83f0b1433d867726d9437e35590dea7170de4162866b276e4e2c3ef9209130d5076251855f07ca133a7e8cfd12815444e88992a0a763153c9d8541b9f1e49e2a0ad39700de0a22a05c395036d501e2af8faaa7ef3e545215397851e0a249c7c5f103fd4cde474807f132d4a9e2b18385254d4796255854086d70dac1d741e983d20c720bfc70d050a05fa44cc899113600aa093c67d0ac2049a7d7d3e123ca0bc24fdc1f913f64fa49cb8399070a0de47d793370c361cb43ef82990d66028c2a7938f160d3ebe11682971f5d4efe3ef93bea7d33e5453f5209873a48229f1c785214a4f4a9f0c2f10b960bd2378c6f101c14f5e1c2812305ee01240d3539586f2093c85286b4824f049c7d549fba72a27ea9eac2f30b8e4ee29e9c0af0c3e09320bdc70d050a05ea9e5c04102594eee1c883aea72f07e49cb81f927c51f263e483ae9c5b1b04716439387260e6c56853a1a7961bac06e5397a72a0a8c9cb9435130d4e5e11680ab25421c0c39987b8a72b50d4521538ba7aa4a824b1c963142d4bae10f8ec6a537261c0558a4299633304658821f198d4a3e29c852b09a149f638192218e6609328cfd42d193a380c10a8e36a27b0a8c1cd9232a2270e549fb4f938aa23e4a872c7af007e505285cc0f303213e4e07e819e9f2308247014f7f80c201941444e01829e424a6b1d2210775320e2cc859f0c8121562f8864283d707ac9eb422b873a0b1418f8d570d0204dc85c419d815a06720fcc22b03f20e849c083a315720d4c4e68855122201fc09c83311b5e502c64e4855a70208ac0fc83a1139a215413e8c8290ab4e0411581f9074227341d18ab915d6)) (q (ReplayFast.packedGroup 6 0x37cc79c8f691dda00f425b8f158fc20f8a776cdf31ed20b6c78a4ec18d3616ec7404d639e4a3b041028eec93bb3b0410e8f24918f1c0c2e086030d36231c04989a59e3a269475d49d18bce01948b485bf0b76170430185910d321a6c42782b7090224dc24d48c78e061a6c2e08f1d1d76081477388c7134b087467848c78c0640a497691328e070e9c2df85bb0b82180c2c785910d32179c34d89d108b21c0c6b18937118d04b600e812c926f156c86382b9295652c4909857b074224dc298926b090a02fc86e92f90321231e04989a51e823db475d861b263252cc46349a593ba186c4c789a5118d358e4e889a78ab60dfc4d383bc992b0dfc6b149a7873e52b24d2c165012626940bc84251e0926966728ce1082e05c46749105192924de8fe86948e0717ec34d85e70d32163c30185c10b7616fc4e885a5200203fc2a4870309624d7ca474703874e277430d80ff24460dfc6b18549052a0adc94f80a3017a26942af84d5099e03cc25187030a1224c42b7837b200e068a381c937134e0dec0d187030f96195c31d89ea934b2694a1a948ea447263c4c985090abe488c4ca500188b23d047b890011e8219c478e8ebb08b20e9c01e81d50e321c6c8178ffb237e0cf40b2935d012633c29aec41b02da3d448828de4a0033aec7b88f1d007a46f47afd00107c52746a5a89d10c323db430c83a713bb3dcc7928ec11e860b6c01e8141082e46f47ab8719220a40bc6f3817106792746a5b89d113be276c2a48f5f0a122774251935d13c13d7e24e8f5ea96f52dc33894bb296226caa5dc61929733db425b8f42a96f52dc30c8f72a96f27444ef850f1ee152d6a5594b7296252d44d989db0ce23dcc30d8991243a268c4f086430c763dd2a5ad4ab296252d44da86191e4a3b0416d8f72a96f4e644e854b587ae18647a154b3810233c2a58d48d24fd52be2ac9222a9571564a55535d899e14949ae54ada4261a52a55c4cf0a5e15ea75bceb7082e3ac2a54c139072a333aa53c5591f554ae62ab856b0f163eea80ec0130022022480e460ba5721894355860aa1c307ec87081b486d70aac1b55235858a48d2a52c36f0556186c92a836aa6eb499c33884bea0c70dcc0cf41e180d6418a0efc1df03c200442c681fe8aab1d6c1d8419d8aaa067294ac56125294cbe110932ea69f19f49ba52cd80624b3295ac385269d12b61b992b4859f0b3c256409980be026238fc05f0e3d435e03490d6a39700f48e544a7872e129a92bc36f24ad271609b89c4a1fb152487e51f78d2613da8c9c67d1aae464c8b091f709a9528e88a82f0a943054c8784ec7821a3b1aa4fc5c907ed52761c79348a93701bc84854998f5215baa4bc071082102fe00d8011017d4d769ae8fb28e131c242b754958bee168a67ccd371902035467c549391d614545175491a05213da11ec23d0c1d523e4ec850f13cd4d0e9a1856ea91b0d4c1a582f2990b008c00a80c297db32145f6507f86fa41fa9e7c4271e6932166428223044e30aa14fc833053e20b2393d3cf07650a6e393829aa9170db40d054898a8e151456c5487a20a1a8aa42c36f277518b62e3862c9d8f12ac7635483a09a0fbc46485c905ed52062de85c105e551ee2df83f4a73b25bc0568ade99b7260428888c4998f331c486850b15c1331e2888503121d33061c887c8854b0a9470f47278e4e331c10782251981331e3938cc70416336a0e3c385038e0bd417981c1279d4b2e1b792bca3431b6c0d94ec7858e4682754c58d2595094612881b29c5b38b46f64e9787064e72747cf471eb610846754d0780ce3346021808e8e131c240da4ccf84a206d265fc04327c932e602d9322996332e46678cbf041208846584ccf997208a41098cb0997f32cc10a8e8e997332e465f8205043a32c265fcecf040e336a65ccea91d2e084465c42a59a0e0354651429b85363b147638229197d0a6e14d8cd10426333a14dc21504223bc214bd47b054a0a6c14b898c854b27cc152899e8f930dbc3e49404a8ff0e3c9a3547d8ef615c2a3dc2a9053e0abc4c45113803a004409947f38cea444a329c6530fe5407680e8190a8f349eca3bcfe724e551d67f386b2a8e718f46aa54718b860a461488624a8d3053c0f98322a76742bc90581a6835f046c0d74acda7662b32915c56124551b9601986e4a8c315840d653c380d2056a9d9c13927854a6e05c8117034d32263388105191149f60098011019548be021808a8ccf126469f42d18cce0b421d2c3a506c9334e1ce8cd2a27b170c33f4fb58ac6045ca344dab9f6a4862669c639245d307630d865495d7186489e46af8cfa48d2160c151045f01840c740ff83363e5455789ed056603fc57581f986d20e3c19981f883d70e1c9d941b1827206c207fc22f03d60e047ca89ed0566066c557837501fe4d847c191fd160e2c0456894650ce24ce416183290d5e028c3f281a70e7a518207fcf95045e07ac1c0819313da0acc0cd8aaf125201fc19b8dab04660adc1d08c1d19a60d9416080ff160e4d647bf808a9b57066c55789ed12520cdc03f8daa83d73e544c389ed03362abc1278a4306fe27b40cd8aaf243a47f453f8ad1065207aa127c2b3039649f2117c22f03363e5455789ed049e290a117cf9513da290c0cd8aaf03964a6c117546f9f062a8a9acc561070e02e49ac546da1064e5a076c06f01d9) (ReplayFast.packedGroup 6 0x308c02f8bf09d632fdc02f8c469d5b1aac35481c1079e17342d14dd787a21aac35481c11bae168c2e885ef2296379e3278c409bcb193c63b4dd78b8e172c6eb85d90ca22ffa6ebc651227e31e26d2c64f189d358e63292d118a935762d585a91885353e8e884930fa133de123902c99eb01946684cf18c3243f2674c5ab08324282672c381034d337e25b85b50ce532f617491f2992b0e3c6d64c8b86f2186c87e4ad58a924d1a509c37f1fd907e60fc8a12926303f40fd90071fd51d0e01985b107c1161e10290d28a3745f427085870a3619cc3e787908e83018c02080908b070c0c19d87410e8619242c147438e861d043e7864912612b4e7d490d89437105408f8a138bce18124d3c9a719e205dc64549a782f205cc6d249a5a84608441028cbc92e709648c1493782de138428d48bb84b24eb2287c43f0c09075e2f1907a823f047c0fc85bf0b761a6c45d81d71e86105c7ab41d79176047c0eb81f90b7e17042d286990d363adc7288417007a3c3c7ac91bd096e1c6c30c850e926319cc2c391a89177179c3f08603081d047e3f088bb023e1a6c7a8411f8d363c7434d86991ee21a6c2e0811f03ae1f842f386990c0616fc7a089310e2a192438c902f126e3aec01e8093057a0594137824123ea0beca0b8ee6926f3dc478e8ebb1dfe0b6c01e809302ca090419e82fb0542505c8fa8ee692631a6c34c85c10b7616fc0eb8f41126224dc75c8f191ed6259601e91bc926f3aec01e931d048e3bcc8de8efc92631a6c2e085bf023e075c7a082bf047e4c7475d47e18b7e1a6c3f08f410d361f84678869b0c0607e43f08f1d03ae170434c803308363aec9ae8f7104820bec6f247e183ae07e42df85bb0b82180c2d286990d361f8467a84251e851f863f0841f084a3c140bc8f331e8a3ac488280311bae090417d830320123b6a3f0c61b0c3232f467b8ce5096e4c7401e8f5e83af07e42df85c10c06179c34d893103ae32544d28425082e284c65e8693040a508c674807303fd075e34d86990b7616fc3f08f41078e24c42e085a50bce3aec7b88f6d0376085c102803d05b61864309861b1dfe3b9c0eb912d282e1c5438d8f6f0d263fec18483e31ea219b42ed87b48fc324c42df85c10d361f847588217040a3bd476d90e71ab91f864b2861b0c3224c40fc85bf0b82169434c85e70d36105c77689730d26505c49b87e1236e353a4b9c4170b4a0c247778f151eb125960fc85bf0b7617042f3869b1e86358c20b806503fe3d5c3498308926307e42df869b1e3a3c142128ce103f21a6c78e85bf1e0a105c30185e71dc5240e6f68e03040e327245dc603220121de01e81d690eb3ab475184b71d4d1ca631a87b483f31a6c2f386990c0617042dd85bf023e17ec39488750d0207e454f89b105623dca0fcc6030d36179c34c85c10b7616fc08f85fb0e5221d4340887713b20ac40fc487790ee3dcc14a82a105560ac44d0898f070e3f6a43bc3911ee649a41589387126121d6546858f0b4a21d456b8ff10c723b0c16d8f7490eb2b5c43b88751e0a3ca47928eaf0cde186430991bf0ebe1ed431a86411e4d1ca62d2872911762ac44e482f701e64f041698973066224247fa93fd12ca2b4c2ab837b134e186c50d922507060a5413580a31f02068a45dc9c90d260b1456a93e705e6286c66f861b1eda3d5c6b184e12052379a394c2d30b4a1a04800872912e63ce47c2833912060b1448b93e705e60e4447083850d72186c45d87f11f4a4bda7c2c6811ee6276279cc32d065e23424b9cf051e4a3abc30c861b007a4b1a394d00105ee03cc7fa93fd1f0a0e2c4b9836f0e5125ce4988973065a3ce478e5169a5563df27f5c50326993e163408f850d263fac5605001852a0aac1589225131d3e162c886810d2a0b149f38f73145e2bcc30d89a69ee70e447c294849ed3156c9094de59ea244148048de506063b9a79cd40f1e513bbe2df85c11d763ac475b8425061232f2771c40f1e1d337e1a5834d220a3f7c18e4cd599aa12dc66f4ec18ab2133a37bc56f0dee3f9264acf3919c9284e5098cbd040a3382509d42319ca3f7c20b8ce894230e04a3049dd8aca48e24e8c52f0aed269ea5c8f72918f444c9454703817e4be208fc7030b761704301869b023e277467a80930d36025434d85c10b761c0c08f89dd19ea3b044e88d628fc300f41028a111dde1c6c25b850f9ff60f8a08fc69b0bce164476085fb0d32169430185c10b7616fc38188c70fc2047c4d3850e9423075c10282db1ddd24de75b8ee3040a3c3a287c69b0c06179c34c85a50b2217042dd85bf0e06231c76085fb0fc2047c64a829501fe15242b787ad0dde4a7c05180dc823f186c49b80ff0a92047c2878a2b0a0628a49b0929f1282028c1bd92ab0341143e340869314224004517411f8c3603fc2a484590d0214242878f69023e28e43498a13147a40061cb9342823f13549b0811f253e02fc0474ccd8abe133a3f0c459012633343f08f698c36020c6728cbd19c233dc78ac03d096e0b6c78a47e18126186c3f088e0999b024c30d8681192a333464a829508b21f847f58916999b0adc0498ccd084a3ce6758821d1e093b0646385bf0b82180c2d286990d363ce476047e180fe339465e8ce119ee00f425b83db066e1f82666cce5197a338420b820519d2041c6664f398c361864918849d1ddb)))) (q (q (q (ReplayFast.packedGroup 6 0x8345de804304da47742e591a705a62d4c2eb875d0ebe414c02e84b903c614f4295822502ee00143b08569173e306c77f8259090a12625cfc213173e1a5c6034b53987a2dfc61584b918ea00160bb84df000a1b22136c20d04da2f023b6c063030a48ba136c26d1862084c1128c0318323bfc8968c790c9631ea136c26d0a2f2e9c1098bae84db14e429584cf04da0834351426d8bae2ef456985f52052145c02e8b93044a2e441368b528a2f14e41fc8533177a40a427c868115a61db481d8b9f1ed63e2425b85169f13308461f82251fb53dae2eb864b0ca23dac25b8c41225a302a7b5cef5175d2e7e8148b93044a3dac5c8864b225a2e7a28bc4e1160a145c2a486f69ed72e4477f8b9c9deb05c48be4ee785f6136c995456b93b2275c2a4856b0f4e1ea47c78fa50d721adc19f864b0d65334611489d91ee6272265fc5f504222ff241ac6490d561aa441a89d90b4617d42f68bf3188218fc8fa4c8393a619c44d84af1a41a04c242ac31f04224112419c6490f7633a23eec05f0fb91f1e355828110a91d165978eff16391a266168229165d146e25b8619112d0eee31c88aa841b2bc434487c7041a14cc1fc85390d0213dc2e086ab0d5214ac0e086010b4641f40138019286e464c1dd8c0b1822137c45084b9096e2dcc8ee8c18877714cc1fc85390d0213dc28d84df0776309a28dc2b310790eee1a883570772320a106c7c715e21a242e08ad30d561aa41a883570a56070430085a320fa009c00c9437232608346058c450d360eec6418c20841b0b4c03b835106ae00cc3a2869b0d320eec28d9029106620b4641820d17e120ce6088c1916324b7a28dc8331906304460c8b9102f216d425b851a9907088c41648339862309c5c985b5096e05bc28d482d856a20ca3a2c2d300b2306c635882d03fe0bec619822302f20cec3a28084905b306c1b08357180a083464182a3051620b259bcc7b23ba2e0a3e3c8bb1dfe0a5457885c10bf61aac354852b038218042d1907d004e0064a1b9193166e18e432b941b0f8d2cde44f88a70c3230fc63284b9096e2e048ee8c7895e31a2459b8af10b8243fc03b8ad306c20d5c894828b13420acc58c49a193b218ec4d04b378b8243fc5e34af19176125a4e2c27113411a264e28af11dfe2fec3558b23161632fc9708b29006e170456986ab06c21aa41ab81c11662176c5868601273e4e9c17d8b370d361a7459a8b3309be1a2265fcb1d0b822b4c1b0835721fe44a45988b1b051609c44d0820b16412bc64e28af1165d2716021843f197e024c047805300c6059429983f915a614e40fc9129092e126c28088bb0ad22714608913518352bc659185b119a23dac5998b230b820fe456986ab0d5214cc295853903821a042678b2909ee12dc26f8af1114218042d14cd196462b4c8ee8b0f16521a645908b3509be113a569cad31dea2edc58a8b6b883e2ef245dc53d0a563bfc45d848496c714f4295847f17f611f25aecc47164e107c62a4ad39dea010c569943723122d747618c4a96bb3bd45699189008650dc5ae841917812d767618c3c96b73dc48264ad399a22b4c0308b6295a710540498cd100c23bd45b08cd102ca0b4c031806516b610745ae8bf917320c0c1098ad296bb3bd47734b5b96b62f04668806500c210541b0835106ae170487f829309364a1415e4b5b99a20184299806300ca3bd429c8f891782179c2808b5d138b2d4c5ad8b5f16d6082c27389c49f130d5c1b08cd100c2019414480210d561aa40e085a30b82076c6098f89052d334620a8cd09e0b493c8e84ef5882a3bd46838f049ee314f42958b2b12e6120a77acf711f523bd461e853307a2070429586ab0a7a0d8c2e6906918e63e145fe918905a630ac04087d89ee33bd42148feb1d5a17bc63385cd0c96193c7b88b2b18c93fae7878c410c96193c61f8fdb9dfe302a782cef5164610545938ead0bde2cc48c185cd1f522cb41b08351261a1edc78282689deb3bd421384150846341c5944ef59f523bd459684151a0d3ea60e085c116c93e1635586a907a2525263acc730d2e31d27bac6ab21a23dc43278c5b262a31da7b8c6ab182a4c546074f6f8d5217d418d86948c2b18541ed4b699fee47a25b3d0530b9a2da45a791cd0136319c627879900ba01a45cf476f97fa015c6098c6f219e1c8c06a8b4b0ede17742e691cd18c6312c02e8b9b18260d841ab828b16ce01a406a80c916953db65b3806901ce41440af809b02ca2d2c631802d0c7a50f27b5cb350d362cda5b2c6ab0d520f4488e471f805a10847bb816502f21c7c0348b649ebf05e45de417382f205cc5be4f598b4e3dda7abc02d005e2ce27a8c0690e3d3d1602892d69e873c145984f4198fa3ce63258e7e9683108402b87bb0f821924829832503de100c13784db16be01a486b80c902ca001c5a04f338ba23bfc616864b185e43443dd864921853ca631c8a6a9e4f1e8c6134f258c9630ba78cc46120c93c563258bc51dff1aac77f4f0f8d564ca2782c6ab0c962cbc77fc25b28493bf621391d49deb10946314ef398c610845944eef861a2e4a776ceed1652312420d8c3a9ddb3bb4591841f186d3bb620b842516493b9e613841d1845379e6f38c0a9dc7193c62d4edb8d1e13da75dcebb176d3b0e7618419083a30ea761cc49084630da75dc41d17793ae60c290269d6f) (ReplayFast.packedGroup 6 0x2354a3b92188ad700dc75685f50bda0d448c4835d05ea17445698c63165a312c6378bfd1dea2e6c348868f1ed9015601b8ead07b617d42f6820b087210ec5698bed00aa1dbc5964055806e082c21d843917da3ab41ed85f50bda10b48c4835106ba0bd409085d10b9a2b4c2b58f750f76192402a8bf5189e4b04606405586c20d5c1458bab006e3ab42e88ad30f7601643248055180203545b34055a19e2fe40bc80548ad72dcc58e43db806e082c21c83da841700dc8c4835106ba0bd40908ead15a630a4049820b106a181c82f8037230630a41b083510b9a1edc1348093052a2b4c41b86810ad61a9a41bc0371d5a17b48c18c2906c20d442e687b71e8609a23b2c64b166115ae1148cd111a21afc0bc856a8c0f0d441ae82f50242024c41a8c2d20be16be2f68f24841700dc8c4835106ba0bd4090918318520d842e687b704d2024c2588ead0ba20b4c5698fa90bca179c2f5820b1642308c6168c27185e30cc5f883c90c0e0c640de876b186216bc32d876484170d741ab85e70bd60c7c41c820b106e26fc46889a1065e0adc4e448398a6614e427b8b1b166a2c94594830509be2afa41bc5eb0bce1f0c108805917f230140bc86c8906b0d441ae82f5024230ac6318b2d02f2234465f905e8fbb2cac60747d9886244223d1cc4f18fa137c633462d981a306c26f8c1089bb196c86a90850ce50f6e82f9188841717942f385eb18fa319c6178c01031b05e43ec40798c96313a01bc18d07b6137401b80790c5a312a03ccfa9164a10fc105403789ba0f6c0c687a31896063403c8601031a308c2e080370d561aa40e085a30fba20d4606864d0c82313a41ac5c1031a30dc45d9181106e11845a147dd831a088c1088c0d17ea439c5b0407995a601e43e1cc2306ae0d742f385eb18a621545fa47a39f5213745e0464380c64c3a26ec4dd031a2eda26ec4dd1e1e2f1a26ec3db0c9600da106c26f2215082e02193e516c100de0c684dd186e313477f8c0d0416312c6d28bfb168600dc1058c4b0b563bfc6068ad3041a1164989900b0f7a2d841ee8bf5041e47a2105ceff181a2fec5a185c704160354592420b981a2b4c1b08357087e4d5c87f8bf5189e0a2c4d0820b184513767d484dd18da2fec77f8b4b18260354316c62d16591376355932909ba3bfc61f8c770ba618b459780330c8630fc5698c650ec631e48ee911717011d8e8a1906a8c873bfc344862d886a341a26ec1c109ba18b47c285c7205610d45a9462d9756083c5d344dd9bce2b4c0e084dd0c5a37942e38f851bad18b62d58ad323a6305a26ecad30f7a402c26e8c1517f62cfc01b931308b2083226ec7bd20162b4c3278c7717f62d3c01b8c670eba41ac59b43db8d562d8c3b1818d188e3ea462b87c3184a06346238fa918ae0f6c61c85ab15a61aac2f787dd0ca2190c607825905022d145fb8b6904d90f6e61c818d188e3ea462b8b6307b62d143168c5908c2137462e87a30c3626423eec2250452084c6078b27225a2fda316c6ab0c59137661c84610cd614ac29c8c55099e12dc30d8a3087b706346238fa918ae01240f185cb17f631645b183db18ba30e4295853918aa133c25b89db0c3e264a1edc04903c642bc1a8835d184a4f841148225164e303c1ed84dc8f87192c62d418d831a2ee23d1c5cb03c6010c6128229164d1db635592e08ec7515462c461598f22fec5a844dd84b235b21edc119018909b601b8f18841b1aaca2a418d95a62ef40c687630bae08342e591dd176616ac88b8b7504da2e1c34b8b8884db0fe435586a90a6614e434084df0fba13dc41e89eb16e241dc31c8b82841b1d8c2eb818d177a08341fc8ad30d5214ac29c81c1099e35741ed8c430bfe1eec3df9053205e01745ca826d09762ddc3b684451646320c18c92d905a6311426d8507184220d419d858d214d09b662185390a56133c569835106ba274c222876d16ee09b461043db8ec606345de93310bae2b4c1ed84b709722ccc5c2876d1fc62e843dd905300b90f6e3b18d5d177a14e429584cf0bae063410683f915a60d441ae89d31072111402183db0eda0bd40f289b50b8e137488b8b8489bb175c1e487a30cde1ef43dd91170f6a402c30a8b8087b7279c2eb83f90a6614e427c89e309be138426e8ba1227e1ef480583db0aa6113437987f11fc91d8e1068bc084db0bd416e89b4831b2ef410683f915a609b42228aed187a2cb402c876323ba4a3c5bf87c302ea12e40c686c9185631cc108902917f91d8e1068aed187a09b45968033177a2b4c63884b721b61d7c3b1876720a640ec3738319126e31cc5cd902917fa4b3c6154aed95da08341368b0496e7193c5984b53965e089c60a4b0597da2c8477f82150d122fc432587c7185d2bb62eb820d177a0fe4136844515a614f42958229042608945f68b2316361d1477f8b050b9647748c0928f161e121458584b908c22bb2582cb23166612dc77a8b1120521a8a136cbbd041a2b4c021826d23ba469c1698b53173e2c145ba8213044a2dc45b98eff225a2e043258b82973f2b4c1068bbd008609b48ee91a705a62d4c6108f89042608945f98c0b225a192c6204b0595a608345de804304da47742e591a705a62d4c947875d09721d7c8298b9f160a1a5c61a4b0587f21aac35485330a7213dc61984df21aa22845828eb720ee18e46174b9f95a6)) (q (ReplayFast.packedGroup 6 0x3d431b84010921185623286070f521c047d2933d08c24bda303c5570add16be2ab856f08ca0f3c3d484bd0c2a225a25ac0290042006401393791131119628f837b0aae00a40108019079e009c25a85af0c2a1ea42b78899089a4ccc05684648b5f12d4303851f0e8a228a25ac6070a3e13fc2ab83d5096a3eec3f486d90ef607ec07994310ade228a25ac51f0c0e19ac3b788a30aae15bc3d4870103f616bc1e784b502ee38ba25ac51f0c0e19ac3b788a309fe12d435685570ade1ea438081fb01e63f1c42681990b3200841e788050eca20ec42f8383246e0d6c1ae91df032238bc702843f042639223b7c55f1aad1d96169859300320794169802900320f3c3b287cf05b62f6c6c08bd90edd1f3e0148019079e363c6108c1f0edf4f34099476585ba0b7c75146078a3e155ca2386730ade1ea43808fa503f63eec25d85ae896b155c29286070ade1e9c3d487011f4a07ec7dd8765096a12ec395859f0b320f441e78f2d0912190479e476587a60f3c2ab85250c0e15bc3d48fa525ee1844380933d0146121430a87458e3e225a303c51f079e0f5433994471146181c6ab471f86f633c228fc6ad0a3e0f3c2b9857517662ec47e746c981e607ea356c3cf1c8911fe249847e877f0df41df468987220eb223fc55b08fd19ce0cd88608c2b1c047d2938503f518267f792f6897b1c047d281fb097a3eea27fc59f0b3218243f888930c8213fc31c8e728c13498444945ed879e0f542ac85ed0c0f13442f8c66b01e64f622f6c3cf07aa3b022d7c3cf1c8d11fe1e983cf256611fc30880a327de4bda2b5c4b709724f6228fc3cf1ca113fe7d28701079e3eec0fd866b01e612ec26a888e89bb19248299139221d13261bc861b0a921aca261c2b7142512562d8826c84d309a4730447388e636c42718e5c88e7138426f8dbc87b70c646b784b71af50c6625d84b91c990a767378e21044a38d2134ce63083a394a0b9c43d0b7e43fa090c4730b860fbc26484c30c1615cc24a41158c1251043124055853a48ca01bc03d07c100160e086a90d562b4c01b83cf0b9a462475682d300aa3154612800509621f447b88c0f022a315c09090771dc504861e786ab0a7a0d8c299852b17ee048427f9069164e063462f412197ee089462390e90c9e317c2f68c5a822b015401b800509621f447b88c0f184a31547568ad31f52179c2f58c4718be458c5fb400580aa309462a80371d5a17448c482d315a614cc1ab835d0a72045462b8fa90bce17ac6238c5f09ee0c7c7588ef50d9200145cb817916f64cac593411580aa309462a80371d5a2b4c08a91dd16f605dc0908c5b0bde17c42f68c471d621b2462f412180aa3154612811523ba2dec0bb80371d5a17448c482d30b9a2b4c3188f15181e08947ba87bf205e40ec19e851f074e15a43608c60822b01546128c55006e3ab42e8918905a62b4c62e85a9022a316c090913f0c9608943ee8c588243015456980371d5a46241698c5518ba16a408a8c5b06a20d7417a85fb184a17443de87bb0f9e414c339865b18be17cc2fa8c4717ee3ac477a821303e2193c0eb8b9705f6303c26d932b088e2d6a08ac5ef0be217b46238eb109ba317a02ac03706320154216811480ab00dc8c4805508e619f43e841158ad60f6c0b98121022a00dc8c4805523ba19ac75685d1230617341e78ad30d560d8435483510a660d7429c867d0fa207ac23a8269052a3b6c2d7822904262c6c83b8f428b5f0b4c2d786150d1227a42a485110c0d1a2628385030322235a30ac9eb0a0627b2303c56f19821ea419e8fa5205e1ab43df90d08b5f279449a8549246e526218cc055006e0c648c4456b806e4624295853908763c1404943db806e0f6c8e8843917810f6e01b91890cfa01520b9c115006e01548ee8ead15a62dd41ed8b2102e605d46158fa90bce17ac21c87c318663adc8e884b10d910f6e08a80371d5a17440288ad30876024c683808f23a205946118063096245f45c94173806e462402a8173184610b418cc67d23a105ce02a91dd006e2dd4590802f022a05d42e683cf15a61aac354805902e630cc18c86c90ee212c437387d1090e02142398bf10d1241dc792417380b200dc7568ad30bda17d46178bf1042a193c7998c08824300dc8c480550cfa353a08ac0372312015433e803700aa309c8ee91d10fa210ec21c842d08ea11cc5948c63189231947ab817304523d6202ac0371d5a17448c482d323062b4c1b0835100aa47443e8843b087211d42398269022a30ac6318b2d169605e4016820b17fa08449678fbd0dc609bc81791190579045601b918300aa1f4423a836106a211cc134829523a210e421d8ead022a04843a2420b8bea1a8a090c6a30bda1d9208acbbd15a600dc75680551a9e474421c87d108e6045411485d123120b4c0bc86a70d820e9c19e8747205e0c943df8007227e434430a4115985a16bc3514055806e3ab42e8918905a62b4c258820b087610e42168055164230ac6138c31184616a402c84dd186617d45f882151e4e1eec8298b4100ba2e4a02ac03704160f94216843908760d448c4835d05ea0454090908d09623ab42e88ad307b617d402a89730ad6181c5998b29164a2c6c2d48ef504262c447a88b0c8c0f08a42fa860702f205b46348c4917f22d245cc85a90e3d181e46988d911621a44347837b119a) (ReplayFast.packedGroup 6 0x3f3240cd44d266d2046a4e8f992579203e09d8dbe90171524a544805856a15241b78c948ff3517c3aa47ed8a1604ec667446b88d60eb23b7c1930ac63f3a3b2c399269516662cc859300420064162905b05e600148c547458cfa4dda25ac4b510a2164c2cf86270c36008401380cb1a8912d607a88250b3e164c7c18625096a19ce24c8e648b433f9c93c446386fa497a1ead2730c321f9c3bc83c28777106c653427584ea030423188850a920eec1e783d501ea205494a887f24ce1fa43bd856f1109118e1dd82d3018216642c98021003216841e783d503ca118c42080f5104a4a54451867f0ce238f46fd8217040a072c7148e1310a20adc0fe44638a920eec1ba846301ea15bc3d48fa524ce1ac4410866b0ede49cc40e461581ea20a2231c59300320eec16981e507a216841e783d5252a19fc30a8463108a229c33885031c7a22ac19494a110e5118e1dd859300320b4c0f285a107aa0f3c94a867f08c6185673a8e3505b637d2231c39d0a92118c2b787a70f523e5c7c78fa5036a3f9493384e31141118e1ce83d108c23e5c7c781b51fca04dc34084fc88c315247d943bb88c60eec30a846304ea0eec43c885b26c204648a0888f08c622342cf8593079e189430c8e4b08c239c21ddc6730a9203d41e883cf0ade1eb43778765088601dc1dd880b0566037a1ddc3cf07a211042cf859307aa4a543a28e6d0c4a1a741dd47658a9215bc3d38f8f01ea030424c874524c220a23a2d1411f06322c42346ad992e240a13ac27506de03041e983cf0d5a21842a480f5101e15bc3d48fa50d661844678861b10ba211c2b180bd09091ab63b2836f01ea1ab43a2880a8fbb1ea43dacfa524cd1d961b782750d5a1d942a483cf07aa4a543da883b0f9f404c93347b586660ac41d8476581822184420874586664af2356c27501820f3c1ea87551f4a1ab43668861252a499c45146cd8eb21dec14f46ad8eb21dec07a80c1104a0a7e2a4856e84eb1ab407a80c1079e0a7c41288230a9209d43aa87591f4a1deca02856d0cd6140c9bb882084eb0a7c07a880b06de09d4196938a853f1ab4014802107aa48f408c86cd053e19ac8f382c5263d1b361698673818219ca14fc6ad06de1524a0287e90fd61dec3ad827527160cb441e883b0a0615b213ac0f50d9a09d4a42829f0562202a14fc2c5074e00640c9838502320bc4a1480051f860abc14f427586de0e9c07a827510161c26157936884eb0b1400c8193070a0464a1482f1000a3f0c13a88568d9b1ab41b780f50182164c00c83cf07aa21bc408886d0a924a5408c886b0a0615b43d48fa5280a19ac7fa81e303d633c443446ad86de0f44a5086ad10e60e4441886cd055e0eba366c6cd0ea51ab61e894a106de1d142a486ad108a0cb4384474586de03d406083cf07aa209494a93b511464e2c3aa8fa524ce19ca384d2e527151ab62a4836f074e030435694050cd61c249c587531f1e49a434086c10d411c262a4838b26a23eca356c3d129421f7c3f5875b0d5a1b34196884507164d42366cf8f1f2e0f44a50887324d21a0427e81371ef51ab69c583ad072221ca337c4e71ba119763f68b548caf0adc7ff4637815e343230ac0f51031182633f86a68bdb186430d88488b5f0e74913456b88e636d225ec56509f1118e25e85af083a15ac1e784631c9116be1e7856b07a2390a2b5c4bd082e108c1e884631cad147e2d98cf68a37091c98e44ff8d8239e225ec3d11caa10542cc85930c0a0f3c73784191c8d12d630c889a84bf11dc12f80c28967391c72a841b194912561ca870888c312e46bc43bb879e39847228e650a3639a2060c0f50b3e164c06083bb0ab61574312939310390eee060857f08c2167c2cc83d1079e39847298579088219042b28e670d3639ac26f83ba88ff008401380ca88cb1a746ab446188ca167c2cc88930c8218e473340c188c2119407a80c11126167c2cc849508fe19046ac449588c21194449859f0b3212ca230c0f508ca03042cf85990926118424a889f0967190431c8bc688c303d423280c10926167c2c986250c32118224ac021004e11fc0658d4c88c33a045e2847e8183167c2c98019079e009c0c98bb110324c0c24980c1103a189459d8461178511961e883cf0a3e12549908464892b0f445db841908c62f02232c46508fe0f44231826888ff0f4c1ea85730aea1502232c51f07a2397c20b8e7881eb03d41e883cf08c611947218e49083a391a232c0f508c6119420b84191cdd119607a83d108c6395c2118e5488c710542cc85930c09100630481fa878b0e6456a4275871a222a0dfc55708c64bda07ac0f5037e09d445194470ce509d627f847f037e119413a84010ad60f12200ce610aea39e213ac0190332009c27f847f0182119420084bd0ad61c2c13a849509ae227a24ac4650aae118422e92f70fbe1fa436c81fb09661caa200c4ff08fe06fc1e2d379112d09d61e983d5168e34742b98d20837f17b40df80f5096906fe1e783d5203217c43b740f58aae15bc30a85af08ca0f141e983cf0f4e1ea43d687b30e6a1df43808fa5097a1bbc3e581fb267a3eec97b80f30146125433586110ebe1d9c1d484850ff214ac2968fc70c26029407a866f0cba217c41d82b3037e18f413a80df042a195a0dfc84d06f6214c0df84c31f861d3c43f838b10d503d62da86cd0f6a))) (q (q (ReplayFast.packedGroup 6 0x4b220ddcbc103762f4210cc00506ba0d441798c2718d2087434441bb800a2e8c2b38031037616fc12190ff0c0a17ac1458219043a081c5f8428b96d62eda10cc35d06ae17ac18f85390a6613dc4ec87c313aa26fc34287a318d630cc602863f02f250f20ddc00506ba0d4434e82f30d5614ac29c84cf043206ec2dd93010c4a189c7768459047e320c98c8c42843308745d741bb8a721a7429584cf000a0d741a882f30ace0c345e4803103760d5c1ae82db0b6e46f464189bb105e26d438a871b1dda19b47fd8f0f043205e486d8505119631144db87a125de40245f9421998ca319c3098728842f2f041508bd105561a74002836106a214ac29c828b0b7e16ec2678265042e304460c8853163a302c25b84251531085e29c852b099e001410b8219061a11ec5f08be917b61094641430d8a7214ac2678c31061a320a23dc47b048e319461f8c79084a1f5a23dc98f13160b6c621842518d1086610b800516422c5c40692e91665085e00282191642085c58b428b8516166c302428b80321aa435590ff0d360aac34e85330a722d942d184f70bd617b423d92e30516214c3168b19136d0a2e23d836106ae17ac14585390a6613dc40086e516ba47244048219133226244ca863b0f450866002821904462f5a372c5eb06c20d5c145880113ea1f0c31e87e08bdb0d841ab90ff05160aac34e80050d560d4477685ed0c4a189c1318477181e1dbc6178be718ce31ec3eb8c408bdb0d841ab828b000a0d4413285ed10a61ff43fd86e48bdb26c450182a716310c366138c21084a2c82155c00506a20d7415542a197822f44002835106ba0a84155c69d05e50a865e88bc10542018c34e852b0a720aac2df804507ea024426942ab80c61a7418685390a56133c5d98bc9177a12dc54c841720822eda150cbd10d3a0c341ab8351077214cc295835d0a721a6c19084fb0d8215e42f684cf05560a8454b8a81151a2a4c54886850a0a31aa150c30910ae0a82155c5390a6613ec1ae8357064230245c88c1110a2306a150c00506c20d4415082ab0eda099450448578a721a7429584cf000a0d841a8862d05421db413282ab13fe280c5068a071e7e28123b6c6ab25e50a8600286ab06c20d443b682a10b7611dc97342a1800a0d8429e835106ae14ac132848505422ae415489ee8bdb0c248e4847b25a220245048a01056a18b2186c69d05ba010434d85ed0d3a0d5c1ae8321109a0d5c429835107720014186885517450c3629c853309f60d741ab8321184e2e4c5f88c33061a138c15a8ab690ab0b6c5e44853800a30245ea82db1831214618384e3150d0b76002885117ae2fa416e8b6e90a341b416d82df16e92026002880917aa2cfc1258c14909b17aca0b4845800a2fac16c8b86908318e4555483589be2752416c1f50c8120a60028ba2904b00142d685a917d1208e593842918a91ec603287b104fe444240ac52b0a7244aa406c005162e091c5974809800a20344048be4901b091c1228b4c88f700141b0835104c611ec41c480984922cf2400cb310c9a2cba3fdc7fd1002091c3fd89c517fd200629c852b099e00145e9884704e2299a3fec5390a56133c4c78a29108e1fee101821916351f86002836106a2099429c853309ee305c5988c670f461b9420f8a2a8fa718f431c8a7c8edf18f479446e5800a2f9c1238c768c7f18fc4ec46d18cb616dc66f87d30da2186c43b468985b626c22f6c063012116661ab835d0d020c7c8224593866a20421c6c38d1f3251aa2b8c2b51b59159e2f387e10c0911fe0e5824c8757331c1d543bd802a42fa1d5cae315ce141c488427586d20eaa00cc275003103d693187a68033210407a8567077a20a42a4836f00310ef62b88823077900662b383910032164a1dec567077a11fc1c880190a920dbc2c9cdad056220b22b8c66b0ace152480994048acf0ef407a8019100220542858511110621fc093882310b219ac1ba8549096b404c35843bd896a006444585710f4e3e3c2b383bd0d75159e00c839d111512d62a4836f056a35aa23fc8090a22229a232d1530f510eb61b4833507590f4e2a4935e879f0db434443bd803218e444540c1843a1b9200cc019018212d42a485ec804f152c9af402185664e3200cc019004e008406580c11f06199a1bbc39f2375078e09c8494803303d406084b50032322c406402986ee3e4a00cc46507420f4c0608275079e12d423f876f0ac60e040c985930052008400c83b302620ef40f1808b104a42c434e869b0b32159a232c0c104ea0f3c3fd80270042033425a88350a2235021e9c0c109320f4a1e8c39d26910f3e3fe856108ca008413a801901160f4c06083d1079e111424d47fd870218523fdc7fb10124ac43fe456787a200a4010815909fa159a415ce8d1056085c10d82031d9d20ae422820525d52096645882a8c2b344404a45eda6be18522cfc9a51c8111f636984c887a717b423f83d30ede20921e9c5ed0b3e164c1e983cf0a4a189c23e48498da61aca314c3810f0117b62cf85930c5217b4732447f88fe2d5a423c00517c22f6c25b8be890730d8441c48459d8a08247784841818212d241ec37d22d920eea3a927886d70e3c1b54839800a099241bc33f24e520d61e288529063394c73084e11b6520962cf8593079e25ec3138480904715846ab482187020ee240ec38f06da) (ReplayFast.packedGroup 6 0x1aa435581c3006e01e42e485a3222a14e429985f509ee0864048883518460b645bc4091908a30ca03cc01900aa048401b81c30bf61aac35480790b8a082c2d1407980aa16b4090821903e217ec03c8c2d189a31e42eb90a105b61ef43dd904920a61a8c0ea805d00022e7420184db1edd01e602a85ad0242086401b81f100f202c416e85d72142013c3dd87c120a60c9402e8baf05b64b345d08b3300de024203cc00506ba0d4417980550b5a04840f8861b03a2280c82488390f7a1f1c8508078843300dc0f88055000a0d441ae8be1184e16b410f8219189242843de90491ff22df488a82f3037626c201bc1f1024201541368c3b205600145f08c27043e16b43548c492336428416981bb0f7a402c8248037237e4c74258867f0b861874632426d83e2048402a8bd1043220a45d98baf0b5a087c0a0826d05424cc46288299007a16b4354900b209200dc8df931d03aa12c4169867f0b86187462642a18b5a1aa45928b332336428416987bd2016412401b91bf263a12c433f85c30c3e2cba136c26d176d0a663de92d30d2e314a136c21f232e05042d685d72336428416987bd0f76402c829803700ba12c414c884f04d90a661458b8a84db1aa45c28b390cfe09b42e18b808517039c0c2804122190866815812083e3048402a81f100aa048410c902b0bf631247798d630c96194463387c718210866214841d20562c9462392d1189a01e43e38651181907c68158ec2824301545e8800506c20d8c1a8835d0a2e07c410c882305320a84145847b162e2ca459984231646172488a81210f6e0bc45878b2f161609ac1d3447b800a0d8429e836306a214cc295835d0a7210a42138be118d230ec2e4911502421edc1788b7d18ca09ac5a383a785b2092c4c542a1984e10a45904299963610a45fc428b800a0d741a8866b05e6145c1ab828b162e2ca416d841d05422c94882831d16220c0c4d6428b800a0d741a8866b05e6145c214842117c2312401881bb237a18b438a91050c9243ac5cc425d808e472a10cc055000a07c428b8bd1175e09745948be117f208642cc829884bb001428b8b15174e2e8c0bc932f0b3216b45db8bcd220a17b210bd21109f107c602a8bd103e220a42d6828b04ba1d045de869708f630145f88b710baa3fe40bb91170e3241248c88bf320761ef41d380450b9217fc36083f5083a15a42588bf5042e146223dcbaf04ba1d044148bbd05162db42ec85ad1ff205dc16c91170e32412481787bd067647a4182841d0d2e314c62f8c4525a23c3c7a042998d2e31aa12ecbbd174e20a41458baf171616b429985390606016c875914526461c8420e90491ff21a5c27d8bb3222a44245bc421789b647fa0f8c055000a14f4299852b0a7220940f88bd717c22f4c109821705ba1d045c6830300b645149918bdb083a37cc5ee8f0f25a22f9c3258be4842f00145eb8bd304262f8410b8b8d02e20c0c12e4217800a2fa45f0835d06a20bcc2fd853d0a6614ac29c874109a62dbc25d8a99083a1a8c8828bdc83e301542fd821708f61d0416e82990d4644140f88c0309762dc214cc52b0a720d743a084d305ba00141a882f30bf62a64a43862683e301542ec821708f60a2c412800506ba0d44179862723d22a7c3de87bb209219240ea81d1006a0de430d800103de07c414c863b094e1cb2313c00506ba0d4417983610a5614e4761841d008a311c628901b25a2061462684d3102a2de423a84bb168609ac84d447b851617ec2958539184e2fe40dd85d90d464414624805f233630ec022901b030a134c5be92591ff2319438a864903de192c137864718cd085e02a847b042d17b65d38cb9171511ee03385fb206e1a8a10bc21700a90a2e10f820917e1085e75d8bb7175e2ef45d38587171501565e88bc10d3a01540b9c173105106ee61382db18d105ce42a8bae8163314416d8c2280ab2f0410b8bd103761a7434d80b1000a0d741a882f30a5614e402a85bf008a090c1fa84d30e8211ec0b9828b0b374f946994173808a05cc002836106a20d5c8e493e504d64bea145c62d0a660d5c29c84f706ba0c7c2958579051511ee29983570a561a7429c85bf008a0fd426987410d36090c27b835d01620c7c002835105e64b542bc93e51a6618b4145c47b051611cc4db447b95122a0c2848a8685170a2c5f88eef18650a2e1028c05060e2e3a02ac35d17822f4410b81bb0d360d5c34e80b1063e00141a882f30d5614cc2958539099e0a2c4da8aab150a0e5c23d86110b764c0431384f700aa2a9c5488685065a30ca02ac055056e292223dc5390a56133c002835d06a20bcc29e859b08f50a2e1ae8357063e00141a882f3108e17b431684b71862300c1458c7e8c5b0d741ab831f184e2fe41458c6a8bdb0d741ab831f18422fcc1458c448b37186430d8aa1140e121404992f9017a231c031818a88f714e429584cf000a0d741a882f318ca30b461f8c7917ca2ffc25b830d840a26d2058c00506ba0d4417983610a7a14cc1ab852b0a7217ac427941725e2181413583210b7e1d04267848505ba40e41558c3f169a02c463284b718f102c6503895d01622a82155c61b0c3228120ddcbc117a200141a8835d03762c8458b8b290ace1a7459a82f316660b6c15085eb25e2181459785bf0da22c8a150cb35000a2c5c590835706ba2c6c18f828b840a)) (q (ReplayFast.packedGroup 6 0x39fa04cc5ef08b900e66a58d7d00720184036806b195a397470a802f1cee22ec20f809920de075a01cc0391ced02163268e7e80732f2c01c8dfd209e397444b8e151afa0214656802f02ea107c04c86e3207639ac21c849b23a215a48934099a59e38fa042c051087a4f9201ccd7d007238548738e2b1cd6472421c8d0f01aa32b402293e4807307bc0e98cad007239ac8e48d0f0a3e02641038057010a4b1436f8e7f0f32004c96a451f82ea39da0e9c06122e1017e7358d4b03a632b402f8e5d236e1e4c73d845d8c9e3a0a0e9c1d308ba39ea0e9c05f1cba19440e9864f1cfe09bc3228e8289bb10b473541ef83de397222ec05f040739746a581efa36e39aa0e9c2032216192449b40cd884a39da02fc1ef00be32b404cc41f1ced017e0f7805f1c9e105c73b405f9cd602642f1805f04064b448e48e7f1a1e074c066871483df02642f1805f040611746568e6b09ba393c96891c91cfe343c0e987150c920a8c0f744dd813211746568e6b087e0fe410188d3120638fa22ece6b08ba117e06a8d0e88bb00c404c82032392393c2dc845d0e2a1d7c28f902d237e39fc11f8b1e88bb178c02f80cd8c9207bc13780cf1a95026673d80cd08ba32b406a809888bb39ec066864f040639ac26e91d70e2a1c6c32890531ff639fc0eb92d11c9e46b4996845f08ba123c24f91ee819b033473d44dd9cf60264066c41d1ced026668785ad0bc6017c1018911195a00c449b86492216352c137809b019a01a46de84dd0132021249bc0310b5a1c54156902c922316b41019147235e352a481c28b1afa23568cb8e768517178c02f828b0e421dac8878ee703ad234e1018e7711a313f423989d49197192c74148c7918e38548968e831c7e087c6fe93091e71231e1098e3e80bb175c67491170f7635f4829864300ba36f245dc06900da11ca458c17502de35f43938dbc9157047c9db48a78aa6113429148a38c322032450c6a114361a9a44fc42520e5057e00a801102bd226e25690070f8522661b687530eaa3e5c3808f7b02d6067a0d2c1a521b906ee0dd8876910700148f040b18162220a10cc0050431225e00291c6912700148d9488f800a46322bec5590af9190e0208642911b0e7c82d45a386aa168a2e0c5c1285920e61a888389117070c7c248858c424e223c9c4350f25220e0028bde90ff00145c64879800a2f8a43bc00517c10d0e0028bd48133080c04c41e9868607a223dc3a308f516961d185a48c3f0e1430f45a386c2168a439c0a3106b0e3c41a486f823607aa3a2d3fd23061d12235c46b0ad909c669b8d4704e234d2436c5b70f3d21ae1c7939b266d1b6e36d8e1a90d30da42b8486185464e8242fc373266521762818cce8ca7194c93c485b871e1fca303c60727561e9a42cc5092699215e38087a910a5215633588548aef4a042bb4247871e5292012c08d19d5007e0128d0d003e33fc1238d0090ab03cca5348538a221a22428c37919e1213e28a94a88967365c6d482db1b11082e10584b290930dd47c3484789be397a421cf95108521163808fa50f723e2c6f6459386d2164a41ac2b5267120962498576904711cc72a8e7709ce36d240ac15321e5203622691c490131c443fa92449003124c2bf424b85b23fe40bb905484933234122c1711949009600f8df9048a389200fc24b049237aa00bc025002e007c0e081c3192e023c4008017003e07040e18c97011e081410f8e0d087e3822400cde9042637dc21f8df2804b007c01280cb1a711ff605780ad12951fee24c849b08721212070c2b301c11fce97a81b48923153c37943fb87f612423f0c0e707651f5e2a2935e8f8f142c2b647c38a164d321d7c36f24aa0eba369c5450da6499a3dbc7011f4a4f5a3d8c4d325b6133a154c2a929091e8e7cb8f7a82ff05fc0da47a18e023e940fd8fcb0d611e7e018820700ae3edc887476d8112021c01547298b56015c10a91ed1df9034e03580d28e4f026c02380188e13165416285970b1a11ea240c481213a37ca372cad5067e43f2368c36f0e111a262a2856c8c7f1594890462d9d42485a00cc0191f59189e00c901c8c3f006439341c78032071a2f6c0191d2d175600c87f28b4b0064a0f423b803208ea2d1c019278d166600c93fe894f0064925447b80324db21d3c01926cd0a8600c901e838b00640e24299803241da136c0190b4500ae00c802a8443176402b85ad043a00c4110910f04da0214195917723d109b62d690bc844317642d6821d20e10866026918c8417082c6508417193d082e212841f1c8507462a488488243153c9ba4055808a0fc201bc0370242074402a41f1800a308c10f8bde83a300140e88bd7043608846048b210f622d7a0e8c005043e08941148bd5162e1ec45ac4037824240ac01b407997420b6c5c940378032086401b81f10242070c02a80050d5614f435485330a5614e403c8bdd0bae02440e8820b0bea168c3cf85a505ba42843dd905300ba4b642018b8d162e014c18d8eb8841714e429e80050a6614ac5ee809109ee27520e8c121043201e429c853d000a14cc2958bdd0122015401b81f10bf60d441ae81d10d0213dc54d94a30d4507460908079000a00dc0f881c30d560d441ae8beb0bea1e7c17989b08123001426d84df09c22fac7b78b8c80f300dc0f8800506a20d7403c911505e226c400c812103e2) (ReplayFast.packedGroup 6 0xb4727802f195a00cc3de900b22e64c4a024c02d1c9e006473d85ab214217fc72e80191cf6176428f402f9cee00bc00c8e7b009239742eb802d1c9e23443a091171af900be00c8e7b005e37f410f8e3e805f00bc67a8e148093147c017c02f1bfa010c069402f803239ec104802f0f7a0122017c02f1cba00b4727803d003239ec104900b20924c4c03d8459047e016473f8ea905f2352a02cc0191cf608240168e4f007a412403d900b0c3a4c4a024c02d1c9e00ee2d591e8805f017c715802d1c9e00f400c8e7b041201dc735802f03ae00ec39091f504de0ae402c9324807700f42d5900b20924c4c996807b089a153424f83df0de2148a017c03d04121dac3b890490e4a01ec8ab91f4803301ac6be80491bfa00ec00c8cad005e38540168e4f1c7e081473b8085086e39742c3828b1b7902160248dfd005e385471f820500d635f401d8019195a1d048dc8dbc80d700bc70a80491bfa00ec0168e4f1c7e081446a40499cee006465690f500d635f4024864309f901ae0f38019195a43d472e803b005a393c25c802f1c2a178c8bf8dbd1c7e018c07983490b820e0c74382f50b6a0b1c16291f1089d012671f802f1c2a006465690f51cba178c01d802d1c9e477474384b71dea3f246de403b803232b40168e4f082a39dc20b91011cb9006671f802f1c2a00b472780330092006439183250ba500660178e15005a393c019801900761d9a00cc203005e38540168e4f006600643b8803b8dce174a00cc02f1c2a084486c82fd23ea09bc3ce806b1bfa075c00c8e7f22be18f4741401980ae00b47278033037a16c43a19065093e153422680190e961b8436a92cf09d900662268dbd038200b472783c7093e0f642a6874b0daa13b401d8d7d010a013436280970032352a035c02f1c2a08440168e4f006616e4024806b0dc21b7c80590490c92414c8df932d263a07542a682d505ae39ac6a591b71cba47d486c81d7045a0c0424f844d0e99021625086cb268101ae0178e15005a393c02480330ba5016638d8ffb22e646fa024c02d019a393a017c0491bfa39ac0428cad005a393c0178d7d1a9646dc72e841b00b2030471f4049810a32b45e5845f1c5603546878d4b009201ac44740859a9617ac87383dd1c563a0c735843f21de021204cc43f25f100be735802f0bd600b47278141195a04242198e771cba11cc02c93d11c7e026444f8222821339dc0a08cad005a393c01784db1fbe397420d85eb21de39fc0e18bcb08e601bc9e88e3f043202640bc8dfd1a964b140844141805e136c21f83091cee1d04239402f9a9605040178cad1c7e17ac0168e4f179601ac87383dd03c208647158e83013237f473591b721de397473f841b00b2176c28d905d080505060178cad1c7e2f2c20a81d31cba01cc0838e77043202646fe802d1c9e0504111ce8703cf1a7474541d383a607846a541d3805e32b402c84151c7e00b47278bcb0132352c03590e707ba08647158e831bfa176c20180d50ed6343c805904904b902665e58bcd043a088c6fe8e2b009a4674a1b827d05d23f02017c02f087e39aa017c041226500b60178e7b005a32b40e98d4a805f00b46568227013100b60f38e7b085e36f40168e5d00e2413a016c02f03ce39ec22e8dfd1c7e2f2c027842f1b7a224c70a821101ce39dc0bc81c1083e352c03487271a1e00b400391f90dbe136c32490d905f6058a217c02f03ce39ec73b845d1bfa38fc5e5842f1cba1f5470a8715043110be01781e71cf611746fe8077026e063c73b8e3f02f216fc027842f209e470c8d8911507ea007470a8e87096208442c182d3213a3e0c095445d83ce39ec22e82431cb9117e8738d4a88bb00bc0f38e7b1cee38fc0188e87222a10e473540318b6e00c496682db043a1c5a0f3c45d1cba39dc0f38dfd265e08860bc8e3e83cf079c2438e1483cf085404c84151c7e117c1108e2b1bfa079c3af8d0f04b2427473584750fa2487c06241e78bb2026420a802f0dbe0c9432487c121d644fc6de8e8701ce459c0f38f831e891d7e01684150ba74b3c73b445f8ba6117a38ac06b1a95174e04c84150ba638fc70a82211bfa2fec0f745d38c9e169e74183dd1a95121e2438e2b08ba070c71f845f1cba175c03b8099082a17ec2d38dbd1cee111c23a8ef509621f422d3c02f0e4e352a243c48709bb08a471f448788ba397473b8e3f005e05e49978dfd0b9a46045f78d0f1cfe00b47ac445d89ba0262084c7271a1d02662fd802f222a1a8a017c02f1c7d00e62ec85d31c2a3a0c0399074805f00bc72e80391cf639dc22e8cad085202647158d7d0452121c6fe82210212092c70a85d305f63a0c140900e890f00e473d8e7708ba32b4114802f1cba10a46be8bcb110638542ec8487064a1f048688e7f261a39aa017cd7d1cee11746568175007239ec214802f013238ac2eb8e3f045204247bb8dfd0b4e2cac73f46e3808a10c49fb451fa056385222ece6b008a10ec069d3e51a95026604c80d3044f10ec73540d38072034c6fe85cd00a2474482f81e48133352c01c82271cba39ec735809908b9089e6568e6b007239ec113851f1afa00bc01c8e7b25fa39da28fc0391cf6034c6fe864f1d0617342d393171cfd117621682f881a7352c01c845d195a017c70a8e7b01aa193c6878e830136034a22ece7b03de4b4473541ef8ca2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ea2215c2c5246d100e215843108063e0c227829f0f4e3e5c7c7946b12c610b47f28a6f026e1a04678837706ea292a215c431085e1524a1a89550dee15bc34087a70f523e5c3808963085a465409b842a88b302f432b444f878a23ca218c3c514f910bea1a88f2885b51ac70e8a5688570ddc5254403991650d44fc43ef9fa200aa1efc377293622321ecd47d0fd10f3635f921c87971524a5243c9a76637aa1e3c6cd29090c9615b907e85fb1c2c3f88fe512c61a0409b837685f31afc8fe42d78cfa5072154c67d08c509e6347868b00f506fe0a780ba801306fc13c8009073a22b205dc0b5017600aa025c04b21110a1e1ba8cf0837f15241e683cb0e56118204bc39d2551003604b90ec801306fc143800d05fa0be400483cb1122209c1c0922d23fa21c2143c1bf05f2003419282a9028a21c41cf813705ae154417e91fd069a0a1c19042a985ae1544154432585ae0024282889085fb1afc17c42878d020a1a16bc2d705f30bf4006888885af003416b8827079a0f241e5855706490a1e1e683c9050d0b5e00681bf114a4d8400488071122143416b878d0ee60be20dfc00d115206fc006c39d001906fe17e88890aca06fc1d3c6bf253906fe1e38009074e11640df86bf1cf23944937807d07e239f40228429195d06fe1d38009037e205a1d3c6bf0aca00241e38e791ca215ec937857f08e20fbc46488950b9235fc25d8e8885530f341e482a886933e9438081fb10aa3eea18bc56521990c062718fe485ff00dc2a042fd871e09e2143c28723b50be61e383c9010210aa006c3c90796003492241bf878e0f2c0df42f58aba0e1c382801707650aa6143878909d509e61e483cb206a06da006c6390915002600484931f2a003444e40098afe1afc00482fd04f20aa441382f90aa6153c40d82f5103d0be61c7831685eb0f1c24983e51c890aa613c82f9050e154c1e583cd09220e3c17a88a5112a3e0c0db884b1f2e1d4c15442f584f20be4143855305ea0e3c1b782ff02e23e6c96542ff871e1fcc1978339066a0bfa17cc38f0e161d540da92cb02e205b41e383c905f109e617e881311120e7413c82870aa621ec1a4888126921c441804349892601aa17fc82f256a4d3c43342fd879a0f2c2ab837b0e561bcc37f87530fbe1c2c0fd8f93232a1ac470e80f30cd60bf417f813b02d24af443e94a711010bfe4b181b5071e222217ec0f305fa258c432846310e10bf61e383c902d6059c17cce471caa10c46524231856a154c30c83ae8293156c412400980120524249908b0012052422c83cd07961ffc444839d248a1fc4248828710fa155c17e4149879a0f2c006887b10060f641d3834909221dfa006c3c7079a0f2c2a9872b0eea4932005c55b204900261c7836f05ea10542b483df09b614743c8878f0b0a002421683cd07963e94248828724e6155c17c400986de50d41c7800d001600242c48639177e44947ec8dd50fe208c40a482ff0dd10f7e17a840307be154c2a78f9505f3201c413889d05f22292216c70b036d100e1c783cd0796155c201872b0de61bfc3f8870b03f606d4079813709c6062c934880688070e3c18b88a887bf0f341e58523071e1c4c0db43dd86063b721ecd36107b2155c2a9881a87b30f341e587490dae0e9e1e483cb09190d261e683c9079622542a98325a40e1d220dfc619037d0c5e1e683cb0a461bd492b875b0fea521432686ba86031fd493042fd85fa206c9b0887a85fb124c31783e5211614bc94a881285f3046c317852f28610bd61e383c91caa391c2168e6085af0f341e4813b09d5060e03f833703050b565838987288e2aba163c46d21324162150d35b0517401c42f428787960f34379427d86f643f2136d2670fd209763bd8852844f38d41838db48447066c54e42218bce001a10dc21b19b2081c753421b840a084465b42199d2a0874766420f805604ac09880b328c101360269436841b0e1c0d642038a9e0ca492841ef86a63f820f3ce5b09be39ca0f0c76f1d09074e7f492448387179c08f850e802f005c39341c1802e1db20dec0170e11050600b86268213005c30f40d5802e1752069c0170b49033600b85988193005c23d40c1802e0e9a04bc0170541021600b84a680f7005c136402b8056005e00b884280d7157485a405f86d221aa02ece7d0412385a02cc2051dd5015e7908ed504123aba024c37f250900e6249908a806718ec6b2402f82e205b4652402da012524200cc31706220d92003c0191cf600b47278007084639da003c049000e00b400c8445005d001e02b8e2b003239ec01c802d1c9e00cc00c8e7b0b5641c473b8033009232b46a5806d00b201746878221000d017602b8e2b009232b400c8e7b239e03241068e1480b300b4727803300324b7473d4057803239ec3278e8303de00640168049005e111402b8e150c8a0a1c6a54057805a393c01980191cf616ac8f48049195a00b472780191cf639dc02f8dfd0382015c01987c1064a3bf406a8d4b1162343a024c0191cf600b47278033005e39ac21a8e7700ba3972019c049195a006473d80331bfa086c4638e2a806700cc73f80191cf64c2471582251c7d00ce00c8e7b006638ac1078e150c9a169a019c0191cf600cc70a8215118e32b2019c0191cf61c5483a88ca805f00bc65680330093006426e8e7a8067012473580191cf6) (ReplayFast.packedGroup 6 0x4f44878429f8852108c671420f894645820c6c18d0d9a1b720c6c20f264e1b742a486e9053e20142b48bcf17a239e47e1856f0f4e1ea47cb8f8f0e021bc472086e10de61b6400393f30d4a18047368bd1179e3f0c169843f03fe32bc0c68e168db31a0436c86b70c622212379d40b15751bc62a4935f15ca25bc9aa89128dd34c9ca0146dda64e1b72373c853200e4d52372cab515660f5c55846e18ad2513a36fd0c1018d1b762b493908db31b0413c867b023e1a9a366c5690d820a7c33e8569283a513a14fc6cd041e201436c86dd053e152c2b787a90e02217c83180f328664d7c56f429f853e1e9c7cb84d712dd1b7636c8805041e1b742a5856f0f521c049d7935f15c91b764b4854526be25ba36cc805041e256c2a5856f0f521c0436686d90be2326454746d9900a083c4ad854b0ade1ea438087a71f2e135c36545f1a83a17c4a1946cd8ad2126c3608e6c87d71a3c1f546cb95ca2a5c9d7896e87771b2c366841907751b3672b842719411b2e7218e490842327a362c19523c917fe536937912a502de2ff80b700551ad603490268d2b0e1c1d946798c86110a33ad4a12056205227fc56909fd188e311922a8cd3149c8d14623a49242ca310c6230c4201ea2ffc5ff0055172691f85c88c8b50dc8c484448c6f0014a1345cf8b9e09e2317d05900821112313c6010c0601ea254c4a909f5187e197833515150fae25180d504f20fac66645ff838a43e22f9c53909ed17560a991a48b2b05442ca41cf8166073a2ccc15109f2019c0c4448f8a8a1662107c48f1f2a20147c183870326244c56f85470ade1e9c3d48f970efa3e9470d8e1d14ca2aec34980cd0baa158484393590766083c0ab844d091a0fe427e45d5952e499c572420d870e149c255820d076602e409845c180ce19a2247c8050b82123c1c381ab1f062a5ca4487cf15c91706402839d091e0e1c0d58f83036e1c2c7cb8fa50f4e4d6c2d8cad924ce2a3a2ccc54715f516560a6802a84c702cc1314585829a042c0c5448f9aa6123a291c1c506c9137601581c12525101e20384f8891f04647639277016600ac0a8818a88ef51c4135445181660284294820c87db033c69f4281803a0044098425d80822bc20e7c0b9005507360e681cf0011069612e8758834318f424740bf8bea1a52007c1a1001e0a5486380be8343003c0d082b3055a26520d0c0bf001e068405f85d50b810686151841314f502fe00782b509b901261b981a0801f16142e08599001e16c402480be8347156c2b9849305fd02fe2ad83a106f6155c0cc85232116431c35f92850af6124c93f834d069e14bc29881c30cd6483c1f680a3017e11dc381818f032203cc07381a50346058c33c86750e0e03243f5859508a21ad430282811962186c4ca43ed8cd60dec2ab85230be60fb4268848501e6184435a87e90db207ea1f6c3ed099a4f7a2f9c59d090a3ee488a85e3808a06420e1c6a10d4e070c2b345db8d4222840fcc1f90d4d01262c285c10742012400745b18b0a17042cc8199001e1afc90e85b08ba7184491d45c18c8e033c3e98d468b6303142e0862b0b6234922ccc00f0b0a16641d086bf250a48749358367130a4a244a34599801e16642c2cf9f09b9003e7cf800e88bf0e1c94d4431817640121a2cfe724cd003e21885d30a46003c0cd8aad16120d1451f8fc70c36260c9b08381160619c44f493b3039637ec2ce8df8868b0e8415b8821068a260a007c5230baa117c2c285490ade1e9c3d48f970e02176c95084d71481002600780088b0b17549b091410a9215bc3d48fa50be5117e29185e30baa15242b787a90e02117c4bc86190b09178e2ea93610a9215bc3d487ad1f4a1bbc2f185f3899228e49338a088bc704644ba92768bb7322c4a345d58a920e841bf82b7104217542ebcfed293117569af89848ba7174c5738c8b14423e0c4b585490ade1ea47d28fbb0cd61c040fd80f3267a028c13e861106f617545499447108a2b848c483a88bab15242b787a91f4a3eec335870103f603cc510838324be2adc1ca8ad48ba72b9c56d86190dc910c6218839d0ba615243e986fc8ba750d453d45c9a312121212bc25304ae0d922e0c5c1015e02b44a345c1946602ac4bc45b78232062a218c431161116c630c861b1465169e08b80b919c916963a982b52909162e35490608a474e0421740098012162a007c009001d10be2018523121e10bc94388c1079a3f1c4734587874249aa217c523085e249a291c52309ba100c2c385a50d7e48747e38f951481169620185998d7e033c32387d31ac911a630c84688b13153c33894628b0f3e544c2458592f2251c31580c50c6d160e1ca813901fa43822aacf812679148e26e8523080515461bc8fc48a470e0435f91fd02ba36fc09c8f95159d147e0b78dbe8a3718642a984690eea1de47c787e7106e4912276c4410be6447a26ecf9515d1129e8ec88c92145128631e86dc8917155c8ca43c7856a0f1a243c7a90f661ee42aa447ba00e0a7a230c7a9053d117e9508c991465117605194528807100c22e892515ce066c1c78aad1f360eb222ec80508060f4c574444f86de15c2201c403089e066c5568375161211741a2926313061f7c7c18afc88bb24940cd8aad147e3f1c4c1838113d24ecc19b81cb1bd9113e53d94351611100e201841307a6322c520442d9fda)) (q (ReplayFast.packedGroup 6 0x321a3c9cced1d1e1074673415b80e2056a165cfa52891057e0af90a8846f08dc2a040f18596043c078473989461ec213bc63d266e1ce413b478d872236aa3c5d033266d1e2685c81fa875f0e3c1d7422b858a08aa08ed20b22f60642086c10d023a00aa1d3c565074d1dfe2a98619093e20320ecc1d900551dee69587848ef318ec41d432d8ef20cb48234779919a0ccc47c44d38ab2134a3bac37b0f410abe15793ec8e271c4c4534467869e08e47ee40e188ce2ae493e80e08ee7191c6a347719e6e3d6c2128cec8edb22e4486810511f5045608a891d1252066c47e876ba4ca512208ac76b022a18ac3b686bf26d6238a3b6c76b022a18ac35f93988c1f02bc05688b2822b04547ca891e822b1afc30c83cd0c1e480c051876d1d0204546ac476d90c223da307c76d0c1e50d445a476da6f223123b5cf951226247c1c782308ecf073c382460f8c1e49823b1c61b12851d7e0ae880e8e9b4294153447f990a27ec0ad43ff9f2e4aea1d6c549071e4b941d643fd87fa0ffc00441818932060423f8aff0e971524128c50b0276094223fc54903ba11fa3a4c37d23f90cfe19f93328d1308e438146378e1204c20c0c4990c6e003a09ec13d030111fe24c800e854f0a9c23f46378a8e142c2b687a91f4a20dc3f641dd873a1fb20dec6930746064c1c281bd058a22bc8d286e921be01ec0aa80d327c2077401582f3047218da232c36d0a960e3c344856d08d61194667418180fe0cc40c0449987a6014424c8c8b146d1ca61be842a8e431e2c264471791c64ab445e4707a4da283a24cc0510ad2126431593928e070e8c83c468986da1c0c34492bd0dfe05c43d147039efa0db4344817725791bce9af8a1887b30f64264405d80ba13da378c6390c7a23da36dd35f11ed11960b484648db30ab49b246898a962262167c387059d18de17686368be714cc2f943118a061a22076c31101d91b36028800e837b0e8c0de467986f6211232ec37b0f6d092e10f824a8c5b15643164241843e0902310c4230ec50ac6158936e846f08d411b84568c1f0deca3b45ff855a287222ac8af0cf601ea11ec455047917e621387288b9f5024a0645c9808a0fda291c2d10a450fae0b68dde8633149c29284f8859f421c0e7408d894608040c6808c853b08d40504201808a0104268418d80c6019c91c405d840213e2028c18d00a2487402e427981d213ea02ec051031a017404a421b8322459c222405d8a920634323829500a215a438b86f1110a01742fd821b093610fc21986270c02519c34585250a6213f42b793d10f5a1f2c32c86110ff609642cf421b80a239b202ec64706fe47f4a06805d2792096c6ff42198e06086c10c421d84f20874381829d040a330c25b8cca853b32ec25b8cb4843b08741088e9b1d2a12dc748427990ea09e410d820719a909e67698ecd096e3b22129c68f023e18120cace2d02c30584109942082c337dc1028e0c80b30114a4f405780ae0164109821f1d39041e4d38ce10e0e3c7202cc0591d7d03a68e084f680a30634209805081c30adc119837f2482195a028c0cf00a102de0b08c87193a05dc65240518e42014432380e9020e22140ca9409010e0224a0680b709563b1c0a680e10d3a1a6c167862681c31c5c03b882b247e15240fe843509f2149429885c90ade028c3d686ef01c107f63238650832b06343238107110a03a4028872106fe1e04906940d0e2e2ea42e7922f00ce13f434b869b04f20fac14e937307ce152414083db21561b6c478410781d2014439086f30ad21264083869d0d3610f421b84fd0cf235cc26a8e61063217fa083c4990c8e193a074c18d0c8e07f444280510e420dfc3c0940d0e2e33e414d86ad287622bc31340518e4206340289409281a041c043808903fa02dc0ca814d0316173c07486d883fb15a4333410780a25024a06818d076a0dfc0c7819102a21c5c8cf86ad04a6013432e863680a30634390837f0ad2183c34980510bf245e408386cd00ca0114020804321e21a8c22081fd062212642cb858d05e21d222fcc18d06fe1c8430780510e2e191c34983b50de615a48799123059a018c32187af245e022c3a6826b008a17e434e8601087e13543108e6107b617fa2fcc5f90882188424c40518c1e1a4c0c683b50e4215a432387170e96041c36690f121621114223815502ae014405b84988e970b348cf8627110a199a307c7210ad250343a5920d0c8e2ea42e7825b04a60964917806709fa1a6c3078441093248ec27c87598a4a14c4242460f89fa173413c88850c1e1f4429892388b9f1c5c32387210ad21d3427e86970d361a3c34593a5093210ec44286210b9d1d3621b8435274917fe2a486db0bfd1d2ea0687210ad21c5c8cf86ad0d36096c12c8d3f093210e4219923b0fb613dc29287fa8e9350cc33f464f9cce387c3278e628e871a8c2c887278b2e1812391c2331efe023c02194188e43063420993348e3b46d427e47178a9215bc36d87a724c626aa38ace331cc205e465146519df219447b0864f1ecd194632686511ec51c260ca871c8e0f05d46cc46098cbe1822381c21b19890fa61f484448dfb1a6c22246f780ce13e237ad00d27a90836251820c8de73e0c378c18d08260fb2374c1f302ae43ca36ec8ff050e247a1f6c56909320fb2228c23508a11b66002837f04a6478a366c1070bd6) (ReplayFast.packedGroup 6 0x1bf67da9005016a1372373c545020a1b9a379c3010fbd1b9e3db856c88cb4e04645846486231f74188446b872211aa36dc47509a11a365729447152d1a261ce839914c903c60a580f08bab3e544a543019f2e3e3c1808962864f0c9c40c4481839612022b8d46907461eb401544c98a96046451b8a0d05170a2c2b744bb8752427433c449581a21bf2231cde31eba13847a5435986d20d621e5d2ad14790d66193878c844f2b5c9d889ce83d71c1c512411985a604640f541bd837a2ad208cc0cd0e8a04620dec3952872051442e8ae482332014066822727d606f41ac8227001e033408c8a2508c60e749a29439199e1a041e58a0e82330464672914113f6321411581630b6d06f60de83598e4215ba0dec0cd044e06f408c83850a9211947df8ce522820e842db85270a4a3ebc0c88137005a0d6486282930c62375424a8a188933186451b44659f2a2892231ca1f0a062882201d43915690f2e09b91a4833f0dec3808fa52822067a113c4630a92100c2b687a71f2e0f2c4a5839d268a258c3408137234a089c49f43cb88c61524201856d0f521e9c30383cb001e119416287290746482451244658ada1e9c7cb933701ea28621e5c4630a92100c06683cb0ada1e9c7cb846509ae2862232c3952545118e1ec84038a92322c201844fa6be252a201c56f0f4e1ea47cb87011f4a07ec7dd84bb09ae28f21e5c6930ba90dde1c8868c85fb0b1470081e30219091e034942a83c7065c34441dda4ee450464289fb02c5069615f9396824f2b7c90c8ab2819b049c16981eb0ad20c940d280cd0d822f3a0d2c2d303d6049c19286cd038e152440181a5101a24020e3c12705a607ac19285690d824fc42b482d303d6049c19286c1038e136c3af41c78d9a049a07ac0f50ad9049e09381c70302152436d838f06de52943ff41c7838e487c093837705a607ac1d081810ef250e40ee82c524121e9c188840283bb113c42888dc838f049c0c0849905fa1ec2093c1e303ba049c36d836f243e0e3c1e585450ae1049e0ee81e3024e003c953824705a607ac1d0838503260b1486f80d308c61f441ef82390d02071c8498137217610ae64588ea848f15241238c8b092a2372123c14519162372093c1e303ba049c2a48c8b0ade23ac3d48fa509921f5a0f1c1e30e96003a0f1c1dd05a607ac0de854903c6322c37941dd885615240ee84651172091c45944659916181c46f442b83ba0f4c2158c8b129510ae232836b9916289217ec37d1916239c459943905fa23720eec1dd0a92322c9af88ea83bb0df44058c8b0dce0774520894b0a161f0c2a494a90f5210ac50c41dd8cfa15240ee894706d603cc1549371142a213c51546e78a921b9c0ee87f312951b9e4a386e71471202e64583d3129615243738a3d0cfa157ca0e84a30eea524c833436b8a920dec1b547d78fae23921bbc18109320ddc48d4803871e0e5448047eda012505c2fa84fc8fab1b1c9e143ef84fe07cc1f747d1858a1c0c00282f28f6f48843d447b1830223ac0c08851123d1ebe86f80d28bdf377c2738f468b47404414682891fe63fc42f785a28e271c4c3d74779923e1fa470888ea87970f2c47246db9916237a227c9052872247a201c18126b624621bbc85111cd0dae955819e80bb403c02e42d7a9021a8a0f5c3c5005105f630d83790ef100a60be802905ae15249af81ea85fb10ac17e41eb8a920dac1bb85490d9a15bc3d381eb1f2e4cdc52d437785621b344068a5a86d70f4c40342d7900a0f4c53242b19f7e14ac08c819306fa0e7c162862904ae45aa014c02902fb0f4c5274029805205f42a486da82fb05f415885110a2a142c0c0817d06fa15a43668403100e0b5c3d882fd0856200a16bc5110a2a387438587d50cfa157c32e941d12a10ac62a4856d295207ac52d82b103ba1b320f5c7a90f4e0df41cf82c5085648244ac417d830215a40be850b0a22100c36681270fa905f62a4856d29521eac14282d70d9a07ac09d81dd01e605f403f89aa85af15242b687a71f2e201c1ce934512c61a0409b8377191627c2158c549295215b440589f121921ea2014c029100a23b20d2c549089d00a6409802907061b34285813b034a0e3c2a48cce834b253c2a482b1034a4d32014c8130052060414b82bb1c42142c28a800f0f6e0b5c079854914ba45a44a840298052152402883830d9a1f443e387ed29521ea41c78a510856253a0d2c42b0f5100a6014846506d606944a942b18ada1ecc3ad94a914a20ac44ce481383023e0c90f82970576388428887d4901b051424a480b90162532403cc8b13f900a64768a6110ae00a21b5c36b127900a647689f314c200a44a74803991624f23ffccf111c5174e99e92f70146174a3fdc3d911651fce4988a3c8fd3142c28189228fab322c4fb47d18fa2142c2888a748fa323c428188f28d1b152c1b68570894b1a3425242c98cfa1abc91a86a70d420b2495f47b78cfa501a3d8ca5505ae294a3d7c39903710b9e9338671020a0b9a240cdf324e212023d6c14b287d12fe1ba86710a9e1eb424f8505097d1eb633893bc8f470a7c67547a1802a00440b14215842a1e8410f82051dd11e8675e82131d31085678f8eab04123b42108c2150422084c1148cc884233ba41088cf2853f0a7c3b8479d9ce232a40ba8d78842b3c7c66e82151da11e666ba8d6702de))) (q (q (ReplayFast.packedGroup 6 0x25ba013c3d3012e0124013802512c223fc7e38a0d0d9a142c136409787a60124014844f056e0dfc2a48027004a175c4b040498a92012401385690d8203d4092813d06f6025c95680a90d9a071c2b681d10f5218443808fa503f64cf47dd80f3014619ac1d483e50dc103d6092813d0e3e0f2c2a48049004e0ddc2b78a8f0f521c047d281fb1f7603cc3359371151a142407a413d804e00941e3895a824b009c01289610c0e2a5a054c3771401025e0c0837711f501260138029009215240548097027a04946458285140d04f601385110a060f2c36692ad11b504961bb8a908153009c012895d012e144428183cb116d025e04b8049804e00942b48863155625840ec8fc7141a1b34281934d093e09f413692b90f4e1ea430b8613152e1b04335866d0f0e1c04a4581fb0152029407b83fd05d613a2013c049004e049412881af0306003c09e855f0cba118209ec1830d9a511c17e813c8307142428581c703061e347e388e0838f1424285854b0052071c3c68377050a24220e3c4db0a9600a42b48377050a0eaa0d7c251024a009c0248375035e1b340078025050e14440e381e30a2a322c4a041e38a92078a0e3c025038d0a1e0128c8b116506be2858549004a322c1e288b3035e22e2128c125004e094415081810c5e009401487170ade0ddc3d484c30f1509460c08025050e22f2092c027009200940928251288e0c44366800f051617c495694928623152c28585090fd2245c2af85d284a304940128cdb118a142c28a854906ea003c4bb81e3a83a19ac25a402784a2009c128854b089e00a414281e304a201241e5850906221e342438ad68623094402483cb0a06121c57241e384a2152c22780250052121c0f18285856e0dfc2eb4251889e00a412884130ad21b041ba85490ade1e9c3d48f8f1f4a1ac433582eb1fc90946014844f082600944b78549056a15bc3d9875b07620ccc49d41838a16140c09ed2ad11c90496012818104a1012609e802509fe04940c1854b06e615b43d487011f4a12b40249063014603cc13681d11f76183c308866b255e12ec471426d862200a20c1c4ff024a04f41ba81af0a9215b43d48fa504da0604358866b0f560a141b5928d066e01fc0c180f305be4dc40498cb286d700941ec892a84db00943fd41af882600a2092c12509fd04f60128549005206bc2b687a90f661c043ad813d06e612b40249063275e028c13681d10f724a8430883cf11ca195c3b6426d824a15242b687a9027a1ee42b486c11e3904f6012813d0d9a1b4c0e3413d804a15240d7813d0ada1e9c7cb86d307a222fa0e3cc8b128904f62a483cb038e0da423583330279071e227802500521b4c2098968835f09b40d7836b090e1a320d7c26d035e071a1b5c26d0052113c188c2b706fe10b49a6426d804a26041368311079623120e3c6cd0796152c2b687a90e0212b49d792af11c906be44d8537124504f60128311126904960148413089d00962a48025035e071c9af818119163e0c5064025835e0eb47ca8375035e09b42a4818102ca0dac0128125085e1b3422e856f0f523e94358866b283a322c0b2949329522862092c375035e15243e387a91f4a1acc3088c8b005206bc0c084590f8e1eac142850b143204f44cc402586ea06bc1368549030205940148569085610bc366845d0ade1ea47d286b10cd6507424d8c8b030250742b18165292628bc7d580810dd20494012445d991628f2215c74b035d0dae21586cd06d510ae2a481af0302142c23e8f83144906be7ca81af019a23fc2a4845d035e10ac0d780cd11fe0dd4247802904660adc9bf861121f9123e0d780cd0db911763d88912835f1de47ca845d0a8e113c1c3848f26c206bc4398ade88bb4d7c22e447b84622a9222ed47f0796113c01493470ade0e548d087a708ba113456f8ac7056e18a222ec77d09ca1caa1f6c50301e90f2e366844e878b0e4443442fd88f612b2145c3cb1301094612888c50516247a128c54b0a8e25f20f1c96f273a152c955804883b3152c2a2898080533e541e280290d9a201a014c3c507da078c53c85490052094447b4029805215242b783750f521c0487e86110abe15a40ec8959267a11743ba41e38e5200a20ecc86f089d051e1c181e305fa0b148b58e0103b100263438147001114de28186e6890f152415a84870add117629b845c8f630e3c434478b83020a1c48547799f06113a272c4e50919038611982b701c106be2b081ae81bb03748fd81b28b2342bc90581a8834f0e1c0c9825904ae07940d385911979052e0a58e9e8e4f1824393867e8ebf16540c747078f160fea0cfc557033d0b9e1b982e684af001412b4689871e1a22317c549022911c60148a4c838f05940e342c788e20b1a264c62f0261074e31c81d288cb18f44ac444f991611943839361089e1d7c2b787a724c613223afc54b0a8e250a2e9c3e50ba615ba227c75f089e152c3838c8b0ef21e361f2854b0ade157c2e9c7a90e023e942e94779a6be28ba3afc707089e152c2af875f001e15bc32e87a88ebf1c1c22788590f521c0420a854b0abe15a424d837b21fa4cf43ba86110146494a227c5490e0e11949b08c8b089d174e2e987748e8b07047d8802a8e0f322c3838f9514791326264894a8e0f322c38387298a8a1f3a390d26524cd1c1e08c854526be2832373c3730dcd) (ReplayFast.packedGroup 6 0x45c1fb84410bf60dd441d86530aa617fa072c0e50b42499a0bec4b31a660b7c16c8f22824b0214382845f016600743a24119814e046408d8049204606ac0c58367026e03d41c7885b066608c44f04119814e157401384db0326046409290a32402045c085834d069e0d44700802b02fa114c87c8181057e4f940c782a501df15cc0d180ef0cca1d0c257418189264e045128481139d05f605381250232157400fc62b0b220afc07a838f003e08c451b4125814e04640138125016a04f415f814b029e08bc0a1414b9f6a02ec047810b0321050e1d181f30df2380209ecfb500161d14297810b02950496053811913f6420c642855d004e119c1d184db03260afc55c82891fe63fc414c84af256e15cc69f4119804e0e8c26d8387010a1c147c1845f016600740f9814f28d21d140c7869b0816125c391825904d206544ec40f5944a1d4456f40a7804a029c01380f51512046454a936108262aa45058aaf0a9e049490c4119856a046207ac025014e009c1d180f510424d842098295155226e45058aaf0a9e186c1bc86b30fbe1f9c7c787331fca1a04a3487ad08622a8c31593d302433e9c10f8e3882330e2c99b8f970ea6415a07ac0a7004a4e0a053c0a7004e03341c083a126c203d49d98821052a048409e8563200a44dc05180f3023204fc30d8370827f009456492670c361d3208cc02506ea271c4f2811913d904f601282950c5628d409e81cb27c63aac1948ac4827b00944e389ed0ef6277a090c02506ea285c51d8a43023319c42a7812081eb009c20980cc814f009c0668381082618a48fe93b301ea029c0e581190ac640147da80b5226e15c4085869b07de1d142cd8cb0823300940e58a3501f318ac6fc40a7804a0dd4314829507424d844f289ed107e153c933861b073a1f7c3f3883b1f2e3e3c39986350c661ae4340868328d21eb421889df014e050c4b140f5804a104c9b08a430e4228ea066c0251c1d025e3ef8f97266d00ce15a8358804f009c07a92910066025c1c093611492293c24f9285073e29140a2868512c603e435e409781ea4a440138033148e293c94882af133500ce07a80970d7e191c067803301ea025c863829507024a141cf920301464d84948802715562a2c24f8145266e1c4c3858aa50e5e3e0c3678a0c812f046407a9291004e025c066838d28962a0204bc11901ea009c1c6929114021f3404b8a8e819b046407a855d2522009c1c380850e0a3e0c22f902301660ecc00e814f0e8a23240c78d69071a2a4454780cd1519046607a9291004e4e0454b40f5804e03d4078847081eb009c07a8118824b1fc41bc861b27b904660128165024a450493b80a302322bac31d86bd15890466012839315a22c0499b870b0e1e1ddc7d286ef0e6e1f2c08c4125804a2a24a258aae824334ac35841198546186493980db078619641a085f904e503d6013811901ea0ac411540f5804a4d845578aa90a9e2bac0be80f482330094013819b004a4efa07ad46f141503c6012819a81cb186c30c8a308093046c02490a2804f0dd47d08026809303c40df818a804f012401380f501c903e6385870d09221b5424484ee81eb03e490d80f32406028c9b083750d7e03d408c928913ed046624f92670de6048207aca7901ea27f4400861b097e29aa07cd20301663e0c90d810b01464d841c090c70d7e09648fe92310382063c39880f50b3e146c4d140f594f21dfc53940e580920dd4532809714be18647c64049804e01241c093612406486c05180f3218e1afc14a864723fa033c07a83990066039451e827715950396338854f01ca286431e93370e0e03e438540f5a436042c90180a326c20e647c180b3246207040c7813703721c2c38887771f4a1fd407a40f985863e943c1873b06ea127c338854f0922162426082e305ca116c194931881eb49ec9338afb0aa611a2072c22d2729012601380e505760a5c02440e59f06408c16980e5015302a457240e595d649ec7f385b08153153c24f870501463e0c4518ade804f00941ba82d3004e298c9b08a7714fe499c3ef8f8f24323f9452c86810c5202a415c40a78c360dd4053849f0db24f4c1a381cd027e03e407240a9804a18a414a839f0f5a4d841c08f830b4e29c44d48fa70bfa17ec53487450d4608d405991a708ed009e012802726c2408c07a4027804a0dd401381190152499c3ef8f971f1e4cdc092927b15a104961cf8629052a0492054c02501522c1a092c02507321f7c3f58f971f1e1cd40dc813703d21d3c116927b1485046601280f58942288a013c02506ea009c7c1811924ce1f7c7cb933701ea2b44a3c8ac481eb3e0c07a4119804a2c1ca3c8af881eb00943148295073e0e641ba849f0ce2153c93387df0fca3e5c7c787350e7a06e409b81e9031603cc090922905ca138c7f28b0113da087c7d340279f06009a066c3d70a0a356a054c025256228ea04bcf83052e0aec06786470c723552028d1f307490126067864728e500a601280fe804f009456e8a6315c6113424f854d23de0682012c569004e04640668029064a1b040248549004a0f2c0288383078e0b241f681bc809300a4013811904660c941c185690d822f3c5e88702804b009c08c8029064a15a43608bcf17a23f0c01285490c0e009c06683cb023200a4192880d157500962a4802700520464192802528fe)) (q (ReplayFast.packedGroup 6 0x87c5c9413d9736318c2708c4a824f3b2c2708dc8824b3c5c1048ecc82373a9c8b78ea4823301849d44117995e147c73c41018bc21e7a024c55d1f7e012207fc565001503d635486ab00f503be077892b015e24ca077c0ab015a2642072c067082102ee01293e88153009471a8c9d1b5e063c0b78114814f15749b14097804a49145214085a1c610d4a504049803e003c0139381014e02140668565001619d40248097143e0d140f54097814e007c0078085019a159400580272702012484b8ae524ce0ab430d87e70f96089a042c11b2866021404b40a7804e4e0407a839d19a628742ff8c1c8133009450592671475025e7da8189226202d42ca40858ac2046c25192990402188c2c2818b02a202ea02fc47523b100ce3d1829f279e1dc2013c01f001e009c1d3802501fe007c0078027082650242c285a7070e064c04283b5034e017c01b80332006149c292809702a21bdc0c74097838a148c1b2826b09ee198c98086a2806716140c980b304aa0b44019405f803e003c01384130b0a169c02f84dc810b00940138413003e003c2e785850b4e3e0c1c3882106aa025c24e80850166073c2ca82c10c8e00cc0c7869b00ce09a41388a68812f16142d384dd012e02cc91f9186812f169c1c38585104213741aa8262810b49048c3405f819e1142013c01f001e3e0c22f8027019900ce2ca802b09ba13f40c78409081d009e2ae90b5010a006c00e84dd092d007e013801f00660c9411584db03ba16da019c025003e4a44707401f804e029c943801f00663e0c9c08049952e425c5004033803e00cc02482ab0c560e3c23d8e7106021692024c0a710e61c12019c01f151e334c54b401f814e009c94380a7003e00cc94e857f0a5e01247c1805f01ca0da47c3809680bf157408d86db253101269c080a70aba007c013804908ce017c0d59299069627ec15f946c80bf007c02f8049814e007c38290230146012404c4033803e00cc7c180ef03564a641b380a302023e1c053801f00663e0c07781ab06ce4a64051855d0236045c080869701521a140034101a702040208bd10309aa14bc23a85788203059455d8a25055a186c99b870b0e1e1cbc7d286ef0dae1f2c12686b301b61964290932f091903be00f80971092007c0198f8301cb025c0549219072e1fc47d292670202287a054d097141d025e9c08abb15ca025c933404981521f7c7c7851b024d00ce053801f09b601240778119094e045c092803301c9049631580a90fbe3e3c90c81270dca2ac455a86190a0a3cea08cc11b253227ec092411781de012400f811702310496851818b190a058a08ccad715ca289456f837507ae02bc1ea40ef814e007c02480270aba119c077805f022f0da419380e5856a049202fc0e500bd03be0d5929902820d2c4fd8efb0349017e0f58751024d0126053801f004e0214811804901de01940308119071e017c08b8631051a0a541ac8125871e0da49b482310eaa1ed456141178d761fdc3ad8369056a0f0413a83591381017e1c78117052a017c1188ac6822f0a3431881168233029c38280a32046007c04c837501521f7c7c79219024e1b941ea40ef814e408c02484a7010a009c00f818f00e203bc1c78119052a04941ac823104162af2092c05f04162b0208cc137048e18c46ea811681df029c042818f00e201bc8118049094e1c14077829504b20dd408c85fb0d3a3e9c56c821d139504661dd8cb1139103be053808500d2009c119801f282a091c1c4863101dd045e1b482b50782017c56340ef814e408c04c86bb01cb1fc47d280a9a89216c2024c0a708be0214043818f00e2009c1c3864500920a5409b87050146037204cd02301510126119826528b6091a00fc0a70aba039494e857f0a5e007c08d804920464a64268819113f6461200fc0a701ca4a74298855d004e007c7c18fb510020afc08b93e50322063c00b85db222a1674242401f814e03942bf802707461574918812508ce0afc04c9201069a03bc00f8391035e05f42fd875326361a92077c0f501de1a041908137034103be0cd80f481330e8c4fd908315720a247f98ff10c1219fc04c86a10636063a072c027014e046407292990236062c09b80490aba408c23383a3057e2ae43188dd481cb029c2ae802709b6064c0728f831f6a04f415f81170d8e4f940c8818f029e005c04f925b006e03ba08bc143022e052c1a79200827b029c07281190016124c09e80b5240249741b386111f190396053855d004e039424b818108ce0afc08b927d1df64f9415241178746050c144828f1fe63fc490a867f0d460c6c0c5818f022e023a0c0c0e50232029c01383a3070e08cc04281f3029e51a40c786810e46018414a82930c621adc3f887f71f4a1d6c0c08369277506062d883750781039608c80a7004e0e8c2ae84db0326049423380e52146480408b810b069a0d443a28e01057e060c04f81b9054a0614190868103360e440c0926883373f940cd87f083730e8c2b985410cca12bc1908661026e1a8c2fd81a1035f0e4415a81d28343258c385819b9f4a16c49338785143d060e1d180a105120a3c306882c81cb029c2ae8027024a119c08c83a309b6064c64289fb2106164415f8ab90512168c3188ff3013a3fc414c84af0cfe1aac2a0857301ca0e4435d81818fee1d6c0bec3691f99039631580e502fa) (ReplayFast.packedGroup 6 0x19ac2ad9213017e0bec0a182991c8239e49ec8e7d049637fa05fc097017e065484b898e80bb052c3b7940080770494845814b0386052c3a4828524fe0e8433b803b012e003c342800727f6078201dc37d029649fc1a986af0e920a141d081252116136c2b292130a4e156c02e94830076078c27d86a502a2410a01dc2d302ca1a640e5803b1c6a38dc7178e03045a16ac3ca91ea80774e040c4833d0e8e40bc3ca87bf045a382c01d8e46839706548cf82ef00864f7a0c4ce6f1c1a08b4181878f1b6e414c88281d71cad053e1ca93f882971afc092c27b024a050c7e382988287052c103814301e2088c1c08f83024a0ab40a7943500320f240e581888297081c05d81430ac61afc9098097050a003c35e85870edd050e127814305a6088a0a1c24f0296050c3b5814e849f48c435f8207a70205fe7ca8ad682f71a8437a86a4812f0a6c14c817f012e487c54f4097812e245c57a817b0b262b5a0bdc097122e2bd409d814f05360a641ba855d226e02ec0798285072a0cac161933702f61c2c386873b0e7e27641708207061d05fe579824f15ea025c48b829b0532141c0a7855d226e02ec079828522760e540bf833113b10a6e04b891715ea053c14d8ad70d7e0a8454f813b13b20a9e3a4828502ba2eb2150c48b07fe1bfa14dc09715ea245c1bd88110672276204bc097049f4e0456b409795ea053c86386bf003e0a6414a809714d60e8420989d924fe28bc1278a9e84171a1414241e98a4e27420e6c5650aed069e1988a80820b26ec19a89ce81fb14c42bd4025804a07340f481050415009601280fd034d089e1138a2685333e544bb42859f2a2b0213fc08b0126019c220427b882609ce067826d0ee506be0d781dd06da069a0d7c36906e606ba0dec2b3037909a630e8762847703d411d42638c364b0a11bc445050908a611f8298844f08fc05780ab12e1078e3b4857a81fb03f40f140af815a02bc2ea421d897209ca108cdcf19ae05bc788418786de061a101c7931d1e10a420f8f4883bf39cc655816f1b75074e6dd8e7302e238ea0e4c5272331071e2398f1b0cde3c220dfc32d215a23ea0bac6a10ace1a9a054c0a9005e32340b5c1791b69059e3cc816b02ce05d46da416b994a05ac64641b98c7218f453941878ff21b4209fc6390c7a2992090c35f046d0476294912e821719a485a40f98cfa18b205dc38105f1026625184ab0261025e70d87650e1601dc380878880531afc014827f1a9900a615b811d07424a141a7834d21161afc93580290ab62004909857b038614bc04c829324fa025c9f2829b21de32c204ccff31fe2485433f86a5196245541008e01011d025e93e909527be44543ac40298d7e015c13e86ac803302ec15b81bf003200a412380f101f24d8404c87df1f1e05f41ce809681f30adc0c38029037207cc33c870b09ae05f2014c019030e0adc14a80f106f200a40f4861b1f8e069c9b0801f0392003c3f387cb2762088c2c286fd0c5607ac09080f8805300640788187039637b419482b701f200a41bc861b1f8e3e340d540298052042c0e381d282174d8408581df027d03e612880f883bf028c057900519ca07ac10e822701e6080a0e3c3b7022a07a430d90050f36028c153872d0e6607447cb8f8f0fce0e7435c92670d02082c0e3908707dd042e00f8563001e44dc08586e9086100661d0818700520edc00c40ed8d364c1200cc07f00322c4c07640198052059403f81df042203c4049920d04521a6c34e8437087a4c1c2f984fd026e2ea43218063285e006426a808b04d2004c6ea8631278908a6078819504fe34e419b8f9503b10846078807f001e04ec0b28211077a42a44ab80b68423059464682a12155077e0b2819301da3544032806700c6065434d832309fa098c2b5800e81db059458a86ad193a40fc01780ed191907262a881e2837f02ec0d282b7212e06fa0e3d297064506861d0837d058a1ebc1794187856e03c401483b72766061c90781a122f6482c90281c90c3609440dc81f3251a071c1738671191204141148da68343186c0df418780520adc0789271076e482c8bd879d034249c45e1917b2416481400281bf048e08440c381df04f600620d0d3b322f6481493882af04223f1c0d042afa4e22f0c9d9917b241600140ef827b00323f1c0c381cc854348349be429f803e0e9c007429b8b1a4bfa14cc7fd015625f2145c61b09310a261ae800505e108d611a81d12562091a143c2a30ec90a161dd829b031109f621f849684ef10f402283f484eb05dc126427388463ff43ae42719cde138472b4025804a25fa136c02528890456012811484d3009416a4223804a088a131c02515990956012946484a3009451a424d804a1d82123c02511d108d601288f4845f009428c422d804a1472115c0251511089e0128ac4843b009457c420b804a24820f9c025141507ae0128aa283d3009447e41e3804a2aa20eec025152907660128aae83a7009448341d1804a24a20e6c0251185071e0128a3a8383009446b41bf804a265a0dec025139906e60128948835f00944b641ab804a261a0d3c02512bd069601289ec8343009449c419b804a277a0c4c02513ad060e0128a7083030094580417d804a290a0a7c02515ed052e0128aee8287009454e4125804a28b208dc11b024a049c1048dd309c23c2a0a0c09109c2)))) (q (q (q (ReplayFast.packedGroup 6 0xf7c35382f30d2222ac93a919d03d6030490e815e804f4a44013433f805e33620f5d3e703d5079e0f381a6867b326c712807f04c5009601281aa85cb4424207858d0331083e1728ca51c8e083c72a42e585ca00ec1118e4286730c140034337807a0f8a17fc57505fd0cd687a8e30866701c484880b6866339c465481791c710cbe2b29009005a12f2196c69b09ed0cae7f8829284d309a42ea42e7994a084465042a7994e0b9c65242a1854215d41538e628653054c193c6930cd10c9633e945c804b03ec01241ab9f2a06aa18dce531c8a082c731431789420062188cf9503a10c3e11983a31f8618da180cf9501050a8e23684ca8107020c9c089128107020c18088ea8107074408a830f11ee191c1518295019e23646b0849301050a8e187864711ee1bc406782a31aa90c3e1e681d0860307440d78fc7118904c66728a110261066e0cd81a5089a16ba17ec56523ed0be623185ef09c6137c6ec42eb85d6138c2738d5e85d74cec69742e38102328a0d3c1bf034e26f419589ae834f42b40d342b585c60ad2173c22b193d053e49789bd13960dec0a742b585660ad47ca89ce85cb32841038c9e85c74a0c0dec1bd055a09ec170cf9502f906f615a81bc803f007c0074271856a09c216bc2b3055a0ad44c642d58536013c2f142d18e4a1e5a166c6fb04590b2690690ca82df327471a816f1b5d09fe13f80328107020c3b241c1810602040e042c386fa185202ec3a300b90aee32487bb28250ac627e8435021503664d980d912590abe411800e85370a6c72b8e6f040e3922153ce4504563982150ce791ca208ac73e429b853608441158e42853739541058e468533138469442899a8234f41038d3a850b39bc2718db681b302b406c86eb0dda3e5c380833f036d09e62b2857f0af610d49fa4277808a0fc42ac9450842f15940e48217021503f629480fc84e30acc151899e84cf09c46db422d882a08b212bc41507c100ee212803a849f109c01d422b884600ea041c083007508a6286803a844f108401d4223883e00ea108c41d0075083e20d803a8417106401d4207882e00ea101c429007504861b0812083f30d4414441f38b7e09da0f7c5570ee907ae07a85ec83cf0ce419a832f135906fe19681bf119d078e2ae90a300821f8a0f0c3bd215106c633d82d6828f051c10840e9a19a128c07441a18a2600ea0acc68b095104ae2ad82671a9e120a01cd0bb051500c607381590d264242014c0290c8600c401c84450286124c8b340398d7e034435240318d7e1a9a014c0290072422c21c8433053e1a6435f94ab006249fc1d0940280631a6432180e7009a04cc93e8d391a9234f46a08d330062320201cc6030d321afc06980390d260c5406083bd073e039c095837d107a0bcc9dc825b243a095c0afc6470a7e4dea01cc0d30d7e00e40ae86df0ab215f421c820e81a70e9c05d815c807304bc0af85590e7100a601c81e100521afc0f083a124d606c40f380c700721afc0f0921d074249ac0d881e7025e18ac1df86a10aca4774008927d2182078c06981a120ea14ec296853f0f89079e2be84330c7d078e300860301ea0b3482d831f0c4e04bca21835b03de18348a641b1877a06c20f0c6bf280507762b281e283af18e423240298d7e431c1d0841324d649fc0628029039718ac13180ef1a1906c6073815d01760f7c0954081810200ea0d7c1151f060e0435f861482ff0fec01d40af815e05fa0ccc581216906262fb80730aca40520bfc229146d05ee4e58cd3139d05de20691ff031e04b20a3c14702f20faa0b8c13b0fa500ce01984490075051e6758171192103e67208e7902ee05e46bf8fc9195d00960bf817b004a051c07880f90736076207cc37f01f105fe01280f104560e5c0ec402581e205940bf847103b203c49bc81eb0c760a8c0cc92450caa155491387f10c22028c225870128a600940fd417f81e2051c137801902f60dfc7f687f1248a07620bdc0f11f8e07ca0a3c0f103ba06640d782b51f3a03c41c781dc8287111c101803a824b0eec01d40f980321e0204bd159003100ee9c0803b02fd01769ed8146807700ec04b8f95153d00ee01d805d0286122c14c403b80763e5448b4097812e01740a1829901f204949aa92a114520c94a1a8a66824b050c14c805d007624549a988e1064a50d447740f98076245c04b8143053201749aa8af2812f050c14c805d0d92049435f80f880bb1bfc7cb817b0dfe3e5c02e84db012d052e34982c50d4a2234a4090fa80bb052c37f8f970312017470e828480bb049435f86930d4a1a842de805d21f6223202ec693024a1afc0a586ff1f2e2a7c4b18137062e01720c4c1250d7e00ec54d837d23fa275489d82a682971bfc7cb814b02f6003c04bc3d1012d05ee01d817a8297049435f814b050a00ec0c4811503621bfa0c4cf69024905ee26b89168297049416986930d4a1a842de926f0e4d02fe34982790d4901762b2869309f64a94334853b02f500ee0a5803b03f21a8201dc125029648c40a5805d243a00ec2de86050bd2049487f8699000e156c909876f03ce003a02ec03b0b7a18142f58699000e04940a580952462156c90982b90c2a025c1d0834d063e082c007403b8076052c0a1805d243a483c05f8227018a18ac6858d031a1a33fc10f8262817f049402e803b02964874907865f0d4a) (ReplayFast.packedGroup 6 0x3ca5084f9065e190c16e819501b101e604e807910ee312461d8c27037602448cd4079819a034c16e80b1030a138403c887e81a724b49bc89b2819b07c428b9029028102766318879185630f409e8c7105b640a425b830d17f9026600c85330a5615ec29c869709ee003c04c8c631896137c63940998a6614e427b800f02ca208c3218bbd16da09345d9409183e2145c10f809110ed025e00c85330a5615ec002835d0a7207e41798021830a008200bc0190a660d8c29e85390a5615ec17f800506ba005c04b843503f20bcc0208099018e008627c8020813300141ae867d05e5025e00c853d06c614e4299852b0af6068c030811480db1764a094017803214f41b185390a6614ac2bd81a3022a005c030c16d1629005e00c853d06c614e4299852b0af6068c08a82ff0d5210d421d8017251e0184036945b227a2ef44148b6d17920f6c5e382df108101b600c853306c614f429c852b0af6068c002836121ca09aa030c62b178a0aac13480fb16d9005e00c811526fa039c0af8017001d008634b82ae802f04ec5c54011803215741c383b300320044013806121220e1c6a88017082608cc03680cd074607d40108096809b16ec2e186a280430d7407a8321023e00dc0108019004e0f9c02640978e1201ce0e780e080db0064008802700c242441c3800f002e08cc0c99011038e17d40ff83131846309c2708b9280c33e0c00c8027022a005c032806f0135004600c83870aba0ecc00c8017004e0184008807300de026425e406180321d9c00b801d0956039c03081ff0d2600642b284fa80c300642b285f50bee1402026c09b022900868088024802f006400b80210826009c0668d38802f00640268021004e0e1c03086b5002e083400c85650aba064c25e806d0a81005e00c8387009a01842b28539006e005c0704061a48e0062026cf8300320084013815d0826013408a80610032009c08a80758276003a030c16b019a323a026c0190042009c1c3804d00ea025c14a8d5100c2019c04e40cd83ce06fa04ec019004e104c010800f1f0604544118681013a04ec69640bd9c6a36bc2708e30813b069c7b9861e812f006403a83870aba06b488d828d012e01d4010804d001e4554411409780ce454203ac01900420134013855d0aca01a4020809909f2170485a406980320e1c923404d8032009c1c3855d0fc22ea2018c4e31b95008600c83870aba00841d94025888a0492010c019004a00641d18027070e064c01080190e0a00640348031009a044c2588027047e157405e921724de15fc297800f2392133c34c83232462190c0ad80d3108e001a034c019006201340c9823307460e1c2c580270d4a1a9c34888ab099a08ec13f831501c202f41678115246201a42e0809a80d3046403a80971cf1013602691dd0d4d00c600c8027019a423c11983a305f608fc3218031286e1a7434d809d098a090c17e800f212201a414985e51f0640c408a80f1000e39d47058df5194a39542ef886c81e3001c19884df1be2381c65085b30201027600c869b0d3a190c25880e7004e08fca57800f02b6083c069800709be1ab4721809d1be1034e10c8e471bea027601e918e8063006432183a3004e0e1c119855d032600c418f86a306ba1334263827f0ae63e0c0d682f50a82027414940318746162c18a803121be0d94064807107d200da066c019004e43cc0078f83022a033406987a5027634c2069c16b01a5033600c80271f060454066809b82d6026a070c7050031033600c83230d360e8c0138233012e1e9419581e4812f006420990f3001e009c1c38d5107460bec119826f00a6018403382930c6204ec04b8dc31b8e370410980cc812f08a404b80cd024e374c2ec81ed0b5a0aea066cdd50209025e08d821f040a3732012c0b90e090086187908f06ba0c72006c013002200fc006401980320c440668025035609ec7ca8020804b06f4066809710420e84067864704da3552010cfc702f900261fe84eb001213a200cc021019a0e7c07081ab004a03c400c83b906fe100430d82e081e309bc13940e180fe18a2010cf9504aa06dc38786ef00420692069c33f192501fe03f8097035e1afc1d380d30197203c00740b585720e8493586bf00fd026e646824502dd025e14f807e812b06147c8407f803209bc14a80971f060604078807f286a037c0ec82cb0dd901fe03b809b00fe007c1888095052a006405b816b01ce0ef4078813101464e8204ac07f003e0254314815c812b026c03f801f02d60c4203fc09501360e0403f80970f0101fe065807f013603c405a8095073e3e0c06780e10c62066a036c06d013d032e04a809b00ee032a05ac095013601dc05a80cb830618a400c943503a102d604a809b02d605540ab84310ccd025604d809504f609443158672812b0e040658f83016a45740b882c5204e01c4037809b00ee070404b941d07ca025434e823682e3026c07840cb816a3e0c04d816b048e0c5c41083a1046902d680280b507021e6c03b875e8137026c14f81ae81370e9c04d40bb82e234a204dc0bb02ca05740b540178136032c00b840682db3d7c5d7416b80ee05bc0b6816a8307438c00f4181830250d40c142c5a00a45743cd80b501ce423c0158151003d0aa62e285c882bf12ac25e41299fe21942060c4a5073e1afc1be867d058a20f415483250252)) (q (ReplayFast.packedGroup 6 0x10c6f880411ae200b401a8089007e010433a806d109a390c2dc80f51c0e39546828205097246ac49a871b015a3fec19b406d81120b52001c08f086a10fc0018e57005a390c0c2816509b6023c0a9802d00da39542d5821d045a1e543e086c31b16505c9c785d11b3e01e43258225043e36746c692751b0501b67808f091e1608746c84003805a023c21f843502ca062c04291dd012a01b40018e3080db01b40474095812a3cbc2da8f54812b16ac2d48f308007136c70380951e5e3d346ee8f5500b60c0c25b822d059a1e44001900b04ad02562ec821300f2376c15d90ea810b023c21a843f09b6059404a80851e9a3c2c6ee812500da3b7a092c20500b60c0c0cb91a903da177413786471ea502160d7843509fa00b40b2806d010a04947808f091d9600f410485d90c421a5c78641258b5a13f426d821f0d2e00840e5812500f208b42ec87911dae3b848248964824b0f746ed4095886a10fc26d81651d663ad47528dc503623a4c036c0850fd900d606680c901e2128c0c6820103460254047402d819a00b4078818d230900b6022802d0b9a04940aa402d8dc637c401686e31c6100b60f986e31cae00d40f980cd0dc6011426d81650b5a087c0e793df2622062c21d822d02821e5401687c100da07220e7c21f019a1b8c0c281a70a4e050404e843b230a19d40328db11c0e0c0c01081cba70226f201ac1f30dc601140b28f4d0396366c0c281a71bb6050421d918500be3ee40328d191e9e00d476e41cb8dc6011407993df08763d1a0e4cedf1b163a4c7fc904b045901e603c822c836343ac0cbc2d10459057e12981c10e39006e34d84fc8027004c00d808e829f3c4c1158f108217057c108822b1e55013e03081971fa9013608980f1009a013c0a0810b0066061419381b1029e06ec0ca414f80d603c40268113009e042c0198185064e034c308814e806b00d418182408363044c02680f1009e042c01980610b8e06c2085c11300c202c4315804d0d36042c0c281c904b6098415241c981621a6c0858153009a061408980d300d6050430881bb0d5a053e15a80610a860ebc0a7404d8162013434e81c9009a19ac0e541cd860a0cea0e5c0d32622044c0308543028206ec0ca817b071e0ad43e441c9809a170c0c8811300c206c698491070c9d013602681910316044c03080f1055203340a0859901620bdc0d880430d4613d498541b1819a06c2026c191019a02c40a0804d03631a6c87a84f6809b03c4089806103220aa40d881910316044c03080f10552110427a86a3009a0a42027c04f08f1071e7888f03040e3c1a0e0c5bd023e1a820afcf351e8e082c7ad401982be0062060c0c1003106fe1728018837b459400c4027804e00620ddc32f003106c61508018835f09e400c41ad93ba00620d5c2b10031069e25e8018834b09dc00c41a3a29e00620cdc2fd003106260c48018805300a400c40ff81fe00620ccc3a70031060e0f18018825704ac00c4181842e00620bed149003105ce269801881fb03f400c4149829200620b8c1dd003105b60f4801880d701ac00c4163839a0062085c10b003105560cc80188283072400c411d823a0062053c0a7003101260248018827b4a7400c413186920062005c00b0031049e31f8018824b353c00c411ba522006208cd2850031044e85a8018821f480400c4109a4260062082d26f0031040690b801881f7431c00c40f5a1460062078d0b70031034e8458018819b159400c40c98ab2006205ac493003102c62bf8018813b15ec00c40998af2006204bc575003102462b9801880ff157400c40618ab60062029c2111cc5008635f8018802f100c5724005803214cc295857b0d7e006402980170a660d8c29e85390a5615ec17f807f004e00841d981a3000a1aac1b086a9057a189c030826517da182c12e4053803201fc00b853306c614f429c852b0af60bfc0d186ab0d52004420980610c4e014a03fc019004214ac00b81ad0a660d8c29e85390af60bfc0d186ab06c21aa41ab835d274627ec03f8091016a2082048c2bf272e0a3c7f880c880ff1aac354835705720ee414b862718120d0c10f8c1280f340f4a09402180320d5c35486ab0a6614ac2bd853d06c614e40d182ff002e189c1d981ad008e00141b0802100a6018403c802704ca0454305908f04ba026a03cc62b04c62f12030c0190a6614ac2bd83630a7a14e400b81ad03460014355835d25220bcc33d81150c4a018441c8d6c80a70064299852b0af60ecc0d680050d520d8c1ab835d057e0af4059801102120bcc0f5805303ee459c34b8bbd17662ebc0038ba717820c148a2402180fe208200bc019002e14cc1b1853d0a7214ac2bd82ff034601e4048843508764a3c01084ce8123006435486ab0c4e14cc295857b06ae0d740c78191021e025c34b821b01aa02440388098812f063c35486ab0c4e00149fe86a3205232c40b980d28123086c2fb80d480f3006400b853306c614f429c852b0af60bfc0d180050d561aa41ab835d0c4e01e40c7819101ce024403880d10d46025c0d880f511160266202831f02c5025e35486ab0c4e00141b08133227a19fc023826b0b1a405487190091962072a048c191031e039c012821b009e0bcc0994079803214cc1b1853d0a7214ac2bd82ff0d521aac31380170346001403b84350876025c04c86a300f2) (ReplayFast.packedGroup 6 0x8c03182e30601008e066852f00b23f24a18802280b30c0438a80578122015606680f88047033429283bd1f92432c011807880a73e5456f404d887201f2022c1391575010e6df8e4102d235fa01fc0130601005600a803f030500de0c98475021e03d41c282a3058d00d60308034804f0df40a540038006063a00dc0551c69000e00180890036009c8ba869b03560aba013c003010e00dc013802d202e003c05a8830804f00dc34080130086011403f801f0236009c3498591057e1fb44154045831603cc03b801305660114026805319a625ba029c2b3030e01364b38f7312f9011602281fb06f61bfc3808f8f0eaa4da47f28ade808b02b406b819c8087004c0bd838f04623e544f04037800606ac0c580130d4647740078823086a404419193a50396001c6d983071c65000e01b83f90006442201bc043092e00b4007801b006e1a6c41140378086125c016800f1046062c00d8043092e00b40078097012200dc14d826700da11b42a082a301d5010e00d80430d36011418d404383020be4007401b803602c40218435004a003a021c01b001e4424012ce791cbe13846df401b800604241fc83188027034c07d82950026006c00f8077001e010c05a843b086a10fc026836706fe0df415c917b04de0094145839d269500960128f8d015d0096062862b1a12346c270802509be33f48148e7e809b008400d8043087e10d421d8013001e03ec30a82b7019e01340c28d3d05323502026c0fb0c2a0adc06781651a86349c69d824d1a81010e021801b1fa6004c8848d3d1a8608446a0404381f6006c009830900a601342874025842a03bc6918d1b1a2e344c41991f48037008402f801b0026009200dc01b008600843508191031e00a488a820e80871a640c8818f0052010a00dc01b0866034a00dc5e90026525c0c740138026008400d80d2808700840ba401381fe0194021802d00060fe403d80210332055435394a102121a3c02c8527282e069c0c28013058645ec0ca80c50c56098c0778d171a46347c68a827519f5004e02180130112000c1fc80210212149c0d3814d09ba06140a8802d0d4e03eca5081550d1e505c2a1866b052a03f40cc807706fe104c0e28119019e02841a9806b01460bc402b80d901b60dd492186ec8027010c009807b80060fe406680c90946041489081ad030a427a009c0130087010c0c7819101a600a424b406581a6125c13e805f832200a40c7405b80be019202acdaf017a138c87a87d909da001a00ec05500c208a40b78165001e033404c804f2156010487b85c1003a04b471887e3040e33ba02ac16f0452059402a804f001d01560b78055092e05bc0b281c700ce43dc85540538b7a047c01086a0800b0d440024031a10200c476c404b8096043a012c6a50d4e102c02d8024808b011403d80610226003c0df8e531cc2014c26f81bd000d01ee022805507e6163407880e5001e05040d28741106101e634a80c301e901b65dd8211176901966538e6f0446395a031c3bd203500ee153803b0406093c723403b9cde00ec724405f85ce080c1138e54809f0334064808c809b013c01085e702e208842f585e51fa60134a2c800f05d6018c3d0808e809f083c0698021009e05d402dd1150321013e02293df222a070a026c2b90c2a0e847eb402d80060fe406680610016004c2518201035a049c01b804e802700b4009800307f23e8c144402d809a015403080cd022611b401b86c500be01147dc83f524b207cc016804f0316004c01582c100ca3fc402d80492225016e8e8948d27820a4c15e812b052e389a027c0cd0b2a13cc027402d808a00b2026c05500870184066803580420272016c1f31f721a8a00dc10900c2125a001c4db02ca00b400d8003028200d42fd804d00b619d4047928b045606ec021810b029e062c6d08df309ea049202dce330bf6110420280cd0132136c0b28e61043a35cc0c28db3036238241939416809b006c001802d1c8900d601680351c9243d4066801b000602c40a0832c806b033400d8003005a02c40a0806d01da01e422084050112033404c852d0a560474026803500b6062c2ca84f500f60ad435185cb234e40841858fc108aa4dec1418e2280f7047406781fd00d70ae412c829c80b7013402d864701a60af4328405b830a01e40a0808503761104202808900d600d426d816500f604cc0718db71c1a38dc737805b06060b3203dc185019a0264296852b023a013408682ed05d208e41b283a102b202540ed807b26f60a0c15a8ef6812b0c2c15f8128810b0334194809880f3033404c8329009a110408e817d028200d40dd807909ea3d8478993a51dca37841818619138101e60a081bb019a026433481851e263d6c9d28ee51eca368c18284b9138501b600d8003005a01b487a8e6280db02c40a080cd09ee1a6c14d401b805a03340318067010e069c293809d00360a6a001c02d02ca000c044804100da01e46c88d8f1b2643d41158d9480f3136c03c8e2f043a38d203cc3351c6d01b600180410316022433a8043005a136c0b2806d201213d487a8079010a0254092815282ab00843524153832a46ac38c903b1cde12e4117412585b2087410f8ff90e3240bc70581cd000d02560428e491c8e092c19c8e04810b35dc6ba822b1add01e603c8d811b0e08ac6c240799bde37dc10e8df480db))) (q (q (ReplayFast.packedGroup 5 0x1a840e08009022a052401380bf01d2198433f400980020084003869302aa070409e80130012009c04986050bd2049c09781068013001c010869302aa0024014801702da066c87a8106802f0084003869302aa10cc0b8400989fa058c219815e800f001c01f80210195001e00982c9007e02dc0008013077a008409e81e10182031a000c0cd001e00240488001000e015401f4007800200fc09d80068013034c0004007804236fa000c009019a000400f8647019e001c0eb8d46800f00240038689036e3e5c3a9881c800f191c067800680130334000801f003600241c7896f002e289415680ab0066037200bc009071e006c1ca8abb0a6a14cc7e180cd0002007c4b785250a5e000c346813703de1c2c0d940098002006c01881b70e161c040128533002e4cfc0048ae515764d4c02e8a24802f0334000801f036e1c2c38085250a5e07bc3654009819a003c0a282fb000206dc38686d50e163e943808887267e005c24f819f21c24cf497b8fbb026a040c07b80a50c26185c32d8008806704dc00180008063515c012c0cd0002007c00d8023a70225ba00dc39d101200041ce81b5026e000a003c13f1a8d0006003800100460334292852f003644243ec8435040209fa00dc0070002008c18080cd0666006c3538091028d006e0b384cd003600ca003c023060203342f490f5202a01c404d400180460c04066800122b60ef402090aa80030094000800700460c0406680b702ee04b480a901700ad006e0488116800f033401180a70222056c180812322b6026a000c02500460c040668001014e04440ad809b221210d403a8db2800300940118301019a003c00083bd018e0b2405b400181360b4c0c480cd221243d43ec843509da447c00385d1050a42ac00d82ef279605843638d330b5a504c3de87bb209219240ea8001007a00c2012c30100b204bc855802500460334038804c80b30c0402c80b70046019c00a808a80b3009401180cd0502013680a85970b1a19fa012c023019a00940268281202a405c20680578c021a8a026c023060203342928695035201340b3910921ea1f6421a84ed0d45013601180cd0faa47fc02d80b51a7d00960118301019a04bc85587d500e203448ff90150c021a7c0488d3e8047008c066800f1062008c066800f01220092011c02301220154180402380460c0405880570d3a01340a14057819a14bc0b98fc90e29008e01180cd077a031c18080b7009b03341644023819a0b240118059019a0ef402b804d019a1f5469f404d812202d4026949f0d4d015e01180590602015c221405b819a11fa02cc0cd077a018c107947b00b5008e1808057019a) (ReplayFast.packedGroup 4 0x97c356937b039605ec31887571ef100567108e1902f2326a008c00100d2039c039815701c202cc05c838700fe026424b8193000e012c21c86a309e6150409084570b1e0fdc90f801100a1004e038801300d2039c03940138002002c315807101a201fc04c84970866002408a8193000a001c05b86a301ce424420284f10a82027c00a8013008e0afc67c4013800201fc04c8009005611bc11e80d50025002e000807f01320024002800b006e0c0400d801d00764704107401d8012003480d401b81020024855801d01260922001cf950036000c00f81370036000400381b327021c2c38793790e023e9437786d700a607ec97b800b01e6064403b802d01be003c326817e803f001c011401b8002001c0028f950106007c005808127020a1c4b78a651f8e2894119801b00422b94346858303420e0c55d8bbb0e0500860408131009e1c2c64e802f0365006e00782290035007e003938112de4de456f401d810238d464e87410039006e040813b194a018c6da40179f86004200ac60d0c81004e03f87ee801b003400a4005800a2ee2004c0130091001e0008021020200040108009007e04f400980070052005a003c03f016e001c0098ba50042010c01f4017825a136408b40098012125c0694009800200d2003c0010042004c003869302aa)) (q (ReplayFast.packedGroup 3 0x6434d84c9070a043c05188351566334c022400580020044004800b022a01fc04c8497000a003c00980cf0c8e005487880bb03a50056000807f000a0264005849700120454008800f0026191c003843503be06e409f86890461003e003800f086a0052007c62b21e2003c4118681002e04ec01c40179cb239c42708db880230024008800d12ad0046004800b022a001c00880158c560b5c15f833c802300240058115000a001c008815d002609c415e80148027064c00b4011800201fc004800b0026038403480b901ce01cc03780b3022a026424b809d000a001c0ab94670022111424a85fb0c4e1f6c15a801504b2) (q (ReplayFast.packedGroup 1 0x10d40544005800600240058115002205ac8558005191a34a4004800d0f490016000800500220024005811500fe026424b809d000e01d409c84fd2472) (ReplayFast.packedGroup 0 0x1000601fc00480990016125c08a8011000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28079 : (runProg 6 (evenMask 217) (s28079,get4 s28079 0) p28079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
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
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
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
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h39 h56 h62 h64 h72 h79 h80 h84 h92 h103 h108 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s28079 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4080,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z988,Z5432,Z988,Z988⟩,⟨(R u39 Z1784 39),Z6436,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u124 Z2662 124),(R (R Z7411 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u8 Z159 8),Z4531,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1181,Z5587,Z1181,Z1181⟩,⟨Z1973,(R (R (R Z6733 u7 7) u16 16) u80 80),Z1973,Z1973⟩,⟨Z2999,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z476,Z4991,Z476,Z476⟩,⟨Z1365,(R Z5810 u127 127),Z1365,Z1365⟩,⟨Z2241,(R (R Z6934 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3452,(R Z7688 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R Z590 u16 16),(R Z5177 u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1529 93),Z6216,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7205,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4164,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,Z5458,Z1005,Z1005⟩,⟨Z1828,(R Z6496 u92 92),Z1828,Z1828⟩,⟨Z2770,(R (R (R Z7427 u16 16) u80 80) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z244,Z4652,Z244,Z244⟩,⟨(R u56 Z1210 56),Z5618,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u45 Z2090 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z7506,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z501,Z5037,Z501,Z501⟩,⟨(R Z1409 u92 92),(R Z5988 u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2299 45),(R (R Z7021 u64 64) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3500,(R (R Z7722 u64 64) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z5330 u84 84),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),Z6284,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),(R (R Z7265 u40 40) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4296 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1096,(R Z5498 u127 127),Z1096,Z1096⟩,⟨(R Z1865 u108 108),Z6556,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z295 u72 72),Z4915,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1254,(R Z5671 u127 127),Z1254,Z1254⟩,⟨Z2161,(R Z6807 u92 92),Z2161,Z2161⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),(R Z7560 u64 64),(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨Z528,Z5092,Z528,Z528⟩,⟨(R u29 Z1470 29),(R Z6060 u92 92),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),(R (R (R (R Z7075 u7 7) u16 16) u80 80) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3581,(R (R Z7753 u64 64) u108 108),Z3581,Z3581⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5354 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z6328 u16 16) u80 80),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2552 113),Z7307,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4452,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,Z5535,Z1140,Z1140⟩,⟨Z1943,(R (R Z6628 u40 40) u64 64),Z1943,Z1943⟩,⟨(R u113 Z2927 113),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4956,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1328,Z5732,Z1328,Z1328⟩,⟨Z2198,(R (R Z6838 u64 64) u92 92),Z2198,Z2198⟩,⟨Z3352,Z7602,Z3352,Z3352⟩⟩,⟨⟨(R Z563 u79 79),(R Z5126 u127 127),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1497 93),(R Z6136 u7 7),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2362 109),(R (R Z7148 u7 7) u40 40),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3633,(R Z7803 u40 40),Z3633,Z3633⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5389 u84 84) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1736,(R Z6376 u108 108),Z1736,Z1736⟩,⟨(R u49 Z2590 49),(R Z7371 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4120 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z993,Z5437,Z993,Z993⟩,⟨Z1811,(R Z6452 u92 92),Z1811,Z1811⟩,⟨(R u113 Z2708 113),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z182,(R Z4551 u127 127),Z182,Z182⟩,⟨Z1195,Z5593,Z1195,Z1195⟩,⟨(R u39 Z1989 39),Z6761,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z3023 u60 60),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z483,Z5002,Z483,Z483⟩,⟨Z1374,(R Z5856 u127 127),Z1374,Z1374⟩,⟨Z2247,(R (R (R Z6939 u16 16) u80 80) u108 108),Z2247,Z2247⟩,⟨Z3460,(R (R Z7698 u92 92) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5313 u84 84),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1553,(R Z6232 u64 64),Z1553,Z1553⟩,⟨(R u49 Z2500 49),Z7210,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4188 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1009,Z5466,Z1009,Z1009⟩,⟨Z1838,(R Z6510 u92 92),Z1838,Z1838⟩,⟨(R Z2783 u120 120),(R (R Z7431 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u8 Z258 8),(R Z4691 u127 127),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u8 Z1215 8),Z5633,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z2121 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7516 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z505,(R Z5050 u127 127),Z505,Z505⟩,⟨Z1415,(R Z6004 u108 108),Z1415,Z1415⟩,⟨(R u109 Z2315 109),(R (R (R Z7053 u7 7) u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3517,(R (R Z7731 u64 64) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R Z719 u80 80),(R Z5335 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1627 u16 16),(R (R Z6302 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2524 49),Z7284,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4336,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1111,Z5514,Z1111,Z1111⟩,⟨(R Z1870 u108 108),(R Z6576 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z7447 u16 16) u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4938 u84 84),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1287 93),Z5688,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2179,Z6813,Z2179,Z2179⟩,⟨Z3324,(R Z7578 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z536,Z5097,Z536,Z536⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z6076 u108 108),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z7079 u7 7) u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3591,(R Z7770 u40 40),Z3591,Z3591⟩⟩,⟨⟨Z883,(R Z5363 u84 84),Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6340 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7321 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4480,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1145,Z5546,Z1145,Z1145⟩,⟨(R Z1948 u40 40),(R Z6644 u108 108),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2942,(R (R (R Z7465 u16 16) u40 40) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z440 65),Z4961,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R Z5742 u127 127),Z1341,Z1341⟩,⟨(R Z2210 u47 47),(R Z6855 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3366,Z7618,Z3366,Z3366⟩⟩,⟨⟨Z568,Z5141,Z568,Z568⟩,⟨(R u29 Z1501 29),(R Z6156 u7 7),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,(R (R Z7189 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3642,(R (R Z7816 u40 40) u64 64),Z3642,Z3642⟩⟩,⟨⟨Z936,(R Z5403 u84 84),Z936,Z936⟩,⟨Z1752,Z6392,Z1752,Z1752⟩,⟨(R u113 Z2604 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4144,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z997,Z5444,Z997,Z997⟩,⟨Z1815,(R Z6468 u108 108),Z1815,Z1815⟩,⟨Z2734,(R (R Z7419 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z191 u84 84),(R Z4587 u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1199,Z5601,Z1199,Z1199⟩,⟨(R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47),(R Z6771 u40 40),(R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47),(R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47)⟩,⟨(R u124 Z3034 124),Z7491,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z491,Z5007,Z491,Z491⟩,⟨Z1400,Z5968,Z1400,Z1400⟩,⟨Z2255,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2255,Z2255⟩,⟨Z3465,(R (R (R Z7705 u40 40) u92 92) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z5318 u84 84),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1557 29),Z6248,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),(R Z7239 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4268 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1065,Z5474,Z1065,Z1065⟩,⟨Z1848,(R Z6524 u92 92),Z1848,Z1848⟩,⟨Z2787,(R (R (R Z7435 u16 16) u80 80) u92 92),Z2787,Z2787⟩⟩,⟨⟨Z267,(R Z4905 u84 84),Z267,Z267⟩,⟨(R u56 Z1219 56),Z5653,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2136,Z6793,Z2136,Z2136⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7530 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z509,(R Z5078 u84 84),Z509,Z509⟩,⟨Z1421,Z6016,Z1421,Z1421⟩,⟨(R u109 Z2319 109),(R (R Z7061 u7 7) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3530,Z7738,Z3530,Z3530⟩⟩,⟨⟨(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),(R Z5342 u84 84),(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z6310 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4352,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,Z5521,Z1121,Z1121⟩,⟨(R u109 Z1905 109),Z6592,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2853 56),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z4942 u84 84),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1304,(R Z5701 u127 127),Z1304,Z1304⟩,⟨(R Z2184 u108 108),Z6823,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3328,(R Z7583 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z547,Z5105,Z547,Z547⟩,⟨(R u93 Z1488 93),Z6092,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2336 45),(R (R Z7107 u7 7) u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3613,(R (R Z7781 u64 64) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z905,(R Z5373 u84 84),Z905,Z905⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,(R (R Z7346 u92 92) u108 108),Z2575,Z2575⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4511 u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1155,Z5554,Z1155,Z1155⟩,⟨Z1961,Z6664,Z1961,Z1961⟩,⟨(R u62 Z2965 62),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z455,Z4972,Z455,Z455⟩,⟨(R Z1354 u92 92),Z5768,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2230,(R (R Z6868 u64 64) u108 108),Z2230,Z2230⟩,⟨Z3399,(R Z7637 u92 92),Z3399,Z3399⟩⟩,⟨⟨Z575,Z5148,Z575,Z575⟩,⟨(R u29 Z1505 29),Z6184,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R Z7193 u16 16) u80 80),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3651,(R (R Z7831 u64 64) u108 108),Z3651,Z3651⟩⟩,⟨⟨Z960,Z5419,Z960,Z960⟩,⟨Z1760,(R Z6408 u92 92),Z1760,Z1760⟩,⟨(R u113 Z2614 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4152,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1001,(R Z5453 u127 127),Z1001,Z1001⟩,⟨Z1821,Z6484,Z1821,Z1821⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R (R Z7423 u16 16) u80 80) u92 92),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R (R Z218 u7 7) u13 13),Z4602,(R (R Z218 u7 7) u13 13),(R (R Z218 u7 7) u13 13)⟩,⟨(R u56 Z1205 56),Z5610,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z6780 u16 16) u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3080 124),Z7496,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z497,Z5022,Z497,Z497⟩,⟨Z1404,Z5978,Z1404,Z1404⟩,⟨(R Z2265 u60 60),(R Z7002 u108 108),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3493,(R (R Z7713 u92 92) u108 108),Z3493,Z3493⟩⟩,⟨⟨Z671,(R (R Z5326 u84 84) u127 127),Z671,Z671⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z6268 u108 108),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2513 113),(R (R Z7247 u64 64) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4285 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),Z5488,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1856,(R Z6540 u40 40),Z1856,Z1856⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z290,Z4910,Z290,Z290⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5658,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z2151,Z6800,Z2151,Z2151⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7547 u108 108),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5083 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1430,Z6036,Z1430,Z1430⟩,⟨(R u109 Z2323 109),(R (R (R (R Z7071 u7 7) u16 16) u80 80) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3542,(R (R Z7747 u40 40) u64 64),Z3542,Z3542⟩⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R Z5347 u84 84),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R (R Z6320 u16 16) u40 40) u80 80),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2532 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4428,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1133,Z5527,Z1133,Z1133⟩,⟨Z1924,(R Z6612 u40 40),Z1924,Z1924⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R Z7456 u16 16) u80 80),(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40),(R (R Z4951 u84 84) u127 127),(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40),(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40)⟩,⟨Z1321,Z5718,Z1321,Z1321⟩,⟨(R Z2188 u108 108),(R (R Z6832 u92 92) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3337,(R Z7590 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R Z559 u79 79),(R Z5114 u127 127),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1493 93),(R Z6116 u7 7),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z7127 u7 7) u64 64) u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3618,(R Z7795 u64 64),Z3618,Z3618⟩⟩,⟨⟨Z926,(R (R Z5381 u84 84) u127 127),Z926,Z926⟩,⟨Z1729,Z6362,Z1729,Z1729⟩,⟨(R u49 Z2579 49),(R Z7362 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4516,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R Z1173 u7 7),(R Z5571 u127 127),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1967,Z6680,Z1967,Z1967⟩,⟨(R u124 Z2986 124),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z469,Z4979,Z469,Z469⟩,⟨(R Z1359 u92 92),Z5797,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2237 u108 108),(R (R (R Z6886 u7 7) u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3422,(R Z7662 u40 40),Z3422,Z3422⟩⟩,⟨⟨Z585,Z5159,Z585,Z585⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6200,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7197 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3675⟩,⟨⟨(R Z983 u84 84),Z5425,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1765,(R Z6424 u108 108),Z1765,Z1765⟩,⟨Z2626,(R (R Z7406 u16 16) u80 80),Z2626,Z2626⟩,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4087,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z990,Z5433,Z990,Z990⟩,⟨Z1789,Z6440,Z1789,Z1789⟩,⟨(R u124 Z2668 124),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u8 Z160 8),Z4532,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1183,Z5588,Z1183,Z1183⟩,⟨Z1974,(R Z6736 u7 7),Z1974,Z1974⟩,⟨Z3011,(R (R Z7484 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z477,Z4992,Z477,Z477⟩,⟨Z1368,Z5838,Z1368,Z1368⟩,⟨Z2243,(R (R (R Z6935 u16 16) u80 80) u92 92),Z2243,Z2243⟩,⟨Z3455,(R (R Z7689 u40 40) u92 92),Z3455,Z3455⟩⟩,⟨⟨(R Z591 u16 16),Z5178,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1531 93),Z6220,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),Z7206,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4168,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1006,Z5459,Z1006,Z1006⟩,⟨Z1832,(R Z6500 u92 92),Z1832,Z1832⟩,⟨Z2779,(R (R Z7428 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z247,Z4656,Z247,Z247⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5620,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u109 Z2110 109),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z7512 u92 92),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z502,(R Z5041 u127 127),Z502,Z502⟩,⟨(R Z1410 u92 92),Z5992,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z7022,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3505,(R Z7724 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R Z696 u13 13),(R Z5331 u84 84),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1590 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),(R Z7266 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4310 u84 84) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1106,(R Z5502 u127 127),Z1106,Z1106⟩,⟨(R Z1866 u108 108),Z6560,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7444 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R Z296 u72 72),Z4916,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1255 29),Z5673,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,Z6808,Z2170,Z2170⟩,⟨Z3318,(R Z7563 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z530 15),Z5093,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u29 Z1473 29),Z6068,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,(R (R (R Z7076 u7 7) u16 16) u80 80),Z2329,Z2329⟩,⟨Z3582,(R Z7762 u64 64),Z3582,Z3582⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5356 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z6330 u16 16) u80 80),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2553 113),(R Z7309 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4465 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1142,Z5537,Z1142,Z1142⟩,⟨(R Z1945 u40 40),(R Z6632 u108 108),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2928 113),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z406,Z4957,Z406,Z406⟩,⟨Z1330,Z5733,Z1330,Z1330⟩,⟨Z2199,(R Z6840 u40 40),Z2199,Z2199⟩,⟨Z3355,(R Z7604 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R Z564 u79 79),Z5133,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1498 93),(R (R Z6140 u7 7) u40 40),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),(R (R Z7162 u7 7) u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3637,(R Z7804 u40 40),Z3637,Z3637⟩⟩,⟨⟨(R Z932 u84 84),(R Z5397 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1737,Z6380,Z1737,Z1737⟩,⟨(R u49 Z2591 49),(R Z7375 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4128 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z994,Z5438,Z994,Z994⟩,⟨(R Z1812 u103 103),Z6456,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2713 113),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R Z4552 u127 127),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1196,(R Z5597 u127 127),Z1196,Z1196⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),(R Z6763 u64 64),(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,⟨(R u124 Z3028 124),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z486,Z5003,Z486,Z486⟩,⟨Z1377,Z5956,Z1377,Z1377⟩,⟨Z2249,(R (R Z6940 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3462,(R Z7699 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z5314 u84 84),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1554 29),(R (R Z6236 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z7218,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4256 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1015,Z5467,Z1015,Z1015⟩,⟨(R Z1840 u40 40),(R Z6512 u92 92),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7432 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4692 u127 127),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u56 Z1216 56),(R Z5637 u127 127),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 Z2122 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7517 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z506,(R Z5073 u84 84),Z506,Z506⟩,⟨Z1416,Z6006,Z1416,Z1416⟩,⟨(R u109 Z2316 109),(R Z7056 u7 7),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3519,(R Z7733 u40 40),Z3519,Z3519⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5339 u84 84) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1628 u64 64),(R (R Z6304 u16 16) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4343,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,Z5515,Z1114,Z1114⟩,⟨Z1871,Z6580,Z1871,Z1871⟩,⟨(R u56 Z2841 56),(R (R Z7448 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4939 u84 84),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1292 93),(R Z5692 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2180,Z6815,Z2180,Z2180⟩,⟨Z3325,(R Z7579 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z541,(R Z5101 u127 127),Z541,Z541⟩,⟨(R u93 Z1484 93),Z6080,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),(R (R (R Z7080 u7 7) u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3594,(R Z7774 u40 40),Z3594,Z3594⟩⟩,⟨⟨Z894,(R Z5364 u84 84),Z894,Z894⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6342 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),Z7322,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4488,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1146,(R Z5550 u127 127),Z1146,Z1146⟩,⟨(R Z1950 u40 40),(R Z6648 u108 108),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2946,(R (R (R Z7466 u16 16) u40 40) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z441 65),(R Z4965 u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1342,(R Z5746 u127 127),Z1342,Z1342⟩,⟨(R Z2211 u47 47),(R (R Z6856 u40 40) u108 108),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3392,(R Z7622 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z569,Z5142,Z569,Z569⟩,⟨(R u29 Z1502 29),(R Z6164 u7 7),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R Z7190 u16 16) u80 80),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,⟨Z3644,(R Z7824 u108 108),Z3644,Z3644⟩⟩,⟨⟨Z941,(R (R Z5407 u84 84) u127 127),Z941,Z941⟩,⟨Z1755,Z6396,Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4147,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z998,Z5447,Z998,Z998⟩,⟨(R Z1817 u103 103),Z6472,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7420 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z4588 u127 127),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1200,Z5602,Z1200,Z1200⟩,⟨Z2067,(R Z6772 u108 108),Z2067,Z2067⟩,⟨(R u124 Z3035 124),Z7492,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z492,(R Z5011 u127 127),Z492,Z492⟩,⟨Z1401,(R (R Z5970 u16 16) u80 80),Z1401,Z1401⟩,⟨Z2257,Z6966,Z2257,Z2257⟩,⟨Z3467,(R (R Z7706 u40 40) u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5320 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1564 29),(R Z6252 u92 92),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),(R (R Z7241 u92 92) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4272 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),Z5475,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,(R Z6528 u92 92),Z1850,Z1850⟩,⟨(R u56 Z2789 56),(R (R (R (R Z7436 u16 16) u40 40) u80 80) u92 92),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z281,Z4906,Z281,Z281⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5654,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2145,(R Z6795 u92 92),Z2145,Z2145⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7532 u108 108),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z510,(R Z5079 u84 84),Z510,Z510⟩,⟨Z1424,Z6020,Z1424,Z1424⟩,⟨(R u109 Z2320 109),(R (R (R Z7068 u7 7) u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3531,(R Z7740 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),(R Z5343 u84 84),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z6312 u16 16) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3764⟩⟩,⟨⟨⟨Z88,Z4396,Z88,Z88⟩,⟨Z1122,Z5522,Z1122,Z1122⟩,⟨(R u109 Z1906 109),Z6596,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R (R Z7453 u16 16) u40 40) u80 80),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4943 u84 84),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1307,Z5710,Z1307,Z1307⟩,⟨(R Z2185 u108 108),(R Z6828 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3331,(R Z7585 u92 92),Z3331,Z3331⟩⟩,⟨⟨Z548,Z5108,Z548,Z548⟩,⟨(R u93 Z1489 93),(R Z6108 u7 7),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7112 u7 7),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3614,Z7783,Z3614,Z3614⟩⟩,⟨⟨Z906,(R Z5375 u84 84),Z906,Z906⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6352,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7347 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4512 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1169 u7 7),(R Z5558 u127 127),(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨Z1962,Z6668,Z1962,Z1962⟩,⟨(R Z2970 u60 60),(R (R (R Z7470 u16 16) u80 80) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z459,Z4973,Z459,Z459⟩,⟨(R Z1355 u92 92),(R Z5773 u127 127),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2231,Z6869,Z2231,Z2231⟩,⟨Z3401,(R (R Z7642 u64 64) u92 92),Z3401,Z3401⟩⟩,⟨⟨Z579,Z5150,Z579,Z579⟩,⟨(R u29 Z1506 29),Z6188,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2469,(R (R (R Z7194 u16 16) u40 40) u80 80),Z2469,Z2469⟩,⟨Z3656,(R Z7847 u64 64),Z3656,Z3656⟩⟩,⟨⟨Z979,Z5420,Z979,Z979⟩,⟨Z1761,Z6412,Z1761,Z1761⟩,⟨(R u113 Z2615 113),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4155,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1002,Z5454,Z1002,Z1002⟩,⟨Z1822,Z6488,Z1822,Z1822⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7424 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u65 Z221 65),Z4604,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u8 Z1207 8),Z5611,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z6781 u16 16) u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3083 124),Z7498,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z498,Z5023,Z498,Z498⟩,⟨Z1406,Z5980,Z1406,Z1406⟩,⟨(R Z2266 u60 60),Z7004,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3495,(R (R Z7716 u92 92) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z5327 u84 84),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1568 29),Z6272,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),(R Z7258 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4288 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),Z5489,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1857,(R Z6544 u108 108),Z1857,Z1857⟩,⟨(R u56 Z2796 56),(R (R (R Z7440 u16 16) u80 80) u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z291,Z4911,Z291,Z291⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5662 u127 127),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2152,Z6803,Z2152,Z2152⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7551 u64 64) u108 108),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5087 u84 84) u127 127),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1437 u60 60),(R (R Z6042 u16 16) u80 80),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2324 109),(R (R (R Z7072 u7 7) u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3564,(R Z7749 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5351 u84 84) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u92 92),(R (R (R Z6322 u16 16) u80 80) u108 108),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2549 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4432,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1134,(R Z5531 u127 127),Z1134,Z1134⟩,⟨Z1930,(R Z6616 u40 40),Z1930,Z1930⟩,⟨(R u49 Z2895 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u8 (R Z376 u7 7) 8) u40 40),Z4953,(R (R u8 (R Z376 u7 7) 8) u40 40),(R (R u8 (R Z376 u7 7) 8) u40 40)⟩,⟨Z1322,Z5719,Z1322,Z1322⟩,⟨Z2189,(R Z6833 u92 92),Z2189,Z2189⟩,⟨Z3339,(R Z7596 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z560 u79 79),Z5116,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1494 93),(R Z6120 u7 7),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),(R (R Z7130 u7 7) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3619,(R (R Z7797 u40 40) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z927,(R Z5383 u84 84),Z927,Z927⟩,⟨Z1733,Z6364,Z1733,Z1733⟩,⟨(R u49 Z2587 49),(R Z7363 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4519,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1175,Z5572,Z1175,Z1175⟩,⟨Z1969,Z6692,Z1969,Z1969⟩,⟨(R u124 Z2987 124),(R (R Z7477 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z471,Z4980,Z471,Z471⟩,⟨Z1360,(R Z5801 u127 127),Z1360,Z1360⟩,⟨(R Z2238 u108 108),Z6912,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3430,(R Z7663 u40 40),Z3430,Z3430⟩⟩,⟨⟨(R Z586 u16 16),Z5160,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z6204 u40 40),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7199 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3677⟩,⟨⟨(R Z984 u84 84),Z5426,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u39 Z1770 39),Z6426,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2628,(R (R Z7408 u16 16) u80 80),Z2628,Z2628⟩,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4096,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z991,Z5434,Z991,Z991⟩,⟨Z1799,Z6444,Z1799,Z1799⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7413 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z165,Z4536,Z165,Z165⟩,⟨Z1184,Z5591,Z1184,Z1184⟩,⟨Z1975,(R (R Z6747 u7 7) u64 64),Z1975,Z1975⟩,⟨Z3018,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z478,Z4993,Z478,Z478⟩,⟨Z1369,(R Z5842 u127 127),Z1369,Z1369⟩,⟨Z2244,(R (R Z6937 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3456,(R (R Z7696 u64 64) u92 92),Z3456,Z3456⟩⟩,⟨⟨Z593,(R Z5182 u127 127),Z593,Z593⟩,⟨(R u93 Z1532 93),Z6224,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2494 49),(R Z7208 u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4172,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1007,(R Z5463 u127 127),Z1007,Z1007⟩,⟨Z1833,(R (R Z6504 u40 40) u92 92),Z1833,Z1833⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7429 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u8 Z249 8),(R Z4671 u127 127),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u8 Z1213 8),(R Z5624 u127 127),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u109 Z2115 109),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z7513 u92 92),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z503,Z5042,Z503,Z503⟩,⟨(R Z1411 u92 92),Z5996,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2313 109),(R Z7030 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3506,(R (R Z7726 u64 64) u92 92),Z3506,Z3506⟩⟩,⟨⟨Z714,(R Z5333 u84 84),Z714,Z714⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z6298 u16 16) u80 80),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2522,(R (R Z7277 u64 64) u108 108),Z2522,Z2522⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4312 u84 84) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1107,Z5509,Z1107,Z1107⟩,⟨(R Z1868 u108 108),Z6564,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z7445 u16 16) u40 40) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4920 u127 127),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1281 93),Z5675,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,(R Z6811 u108 108),Z2171,Z2171⟩,⟨Z3319,(R Z7567 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z531 15),Z5095,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1474 29),(R Z6072 u40 40),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),(R (R (R Z7077 u7 7) u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3585,(R Z7767 u64 64),Z3585,Z3585⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5357 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1659,(R (R Z6332 u16 16) u80 80),Z1659,Z1659⟩,⟨(R u113 Z2554 113),Z7311,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4467 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1143,(R Z5541 u127 127),Z1143,Z1143⟩,⟨(R Z1946 u40 40),(R Z6636 u108 108),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2933 113),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z429 u13 13),Z4959,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1332,(R Z5737 u127 127),Z1332,Z1332⟩,⟨Z2204,(R Z6847 u64 64),Z2204,Z2204⟩,⟨Z3357,(R Z7606 u40 40),Z3357,Z3357⟩⟩,⟨⟨Z565,Z5138,Z565,Z565⟩,⟨(R u93 Z1499 93),(R (R Z6144 u7 7) u108 108),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),(R (R Z7169 u7 7) u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3639,(R Z7806 u40 40),Z3639,Z3639⟩⟩,⟨⟨(R Z933 u84 84),(R Z5398 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1749,Z6384,Z1749,Z1749⟩,⟨(R u113 Z2602 113),(R (R Z7382 u64 64) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4132,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z995,(R Z5442 u127 127),Z995,Z995⟩,⟨(R Z1813 u103 103),Z6460,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2719 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4556,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1197,Z5598,Z1197,Z1197⟩,⟨(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47),(R (R Z6764 u16 16) u80 80),(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47),(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47)⟩,⟨(R u124 Z3029 124),Z7489,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z488,Z5005,Z488,Z488⟩,⟨Z1380,(R Z5960 u7 7),Z1380,Z1380⟩,⟨Z2251,(R (R Z6941 u16 16) u80 80),Z2251,Z2251⟩,⟨Z3463,(R Z7702 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z5316 u84 84),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u29 Z1555 29),Z6240,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z7229,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4260 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),Z5468,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1845,(R Z6516 u92 92),Z1845,Z1845⟩,⟨(R Z2785 u126 126),(R (R (R Z7433 u16 16) u64 64) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4707 u127 127),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5638,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u109 Z2128 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7519 u92 92),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z507,(R Z5075 u84 84),Z507,Z507⟩,⟨Z1418,Z6008,Z1418,Z1418⟩,⟨(R u109 Z2317 109),(R (R Z7057 u7 7) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3527,(R Z7734 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R Z721 u80 80),(R Z5340 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z6306 u16 16) u80 80) u92 92),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4344,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1118,Z5516,Z1118,Z1118⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6584,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2844 56),(R (R Z7450 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4940 u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),Z5693,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2182,(R Z6817 u64 64),Z2182,Z2182⟩,⟨Z3326,(R (R Z7581 u92 92) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z542,Z5103,Z542,Z542⟩,⟨(R u93 Z1485 93),Z6084,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),(R (R (R (R Z7081 u7 7) u16 16) u64 64) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3595,(R Z7776 u108 108),Z3595,Z3595⟩⟩,⟨⟨Z900,(R Z5368 u84 84),Z900,Z900⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6344 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),Z7326,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4492,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1147,Z5552,Z1147,Z1147⟩,⟨Z1951,Z6656,Z1951,Z1951⟩,⟨(R u62 Z2952 62),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4968,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1350,Z5754,Z1350,Z1350⟩,⟨(R Z2212 u47 47),(R Z6857 u40 40),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3393,(R Z7626 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z573,Z5143,Z573,Z573⟩,⟨(R u29 Z1503 29),(R (R Z6176 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z7191 u16 16) u80 80) u92 92),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3647,(R (R Z7826 u64 64) u108 108),Z3647,Z3647⟩⟩,⟨⟨Z957,(R (R Z5411 u84 84) u127 127),Z957,Z957⟩,⟨Z1756,Z6404,Z1756,Z1756⟩,⟨(R u113 Z2612 113),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4148,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,Z5448,Z999,Z999⟩,⟨Z1818,Z6476,Z1818,Z1818⟩,⟨(R u62 Z2742 62),(R (R Z7421 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4595,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1201,Z5603,Z1201,Z1201⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6778 u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z3051 u127 127),(R Z7494 u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z495,Z5014,Z495,Z495⟩,⟨Z1402,(R (R Z5972 u16 16) u80 80),Z1402,Z1402⟩,⟨Z2260,(R Z6987 u92 92),Z2260,Z2260⟩,⟨Z3488,(R (R (R Z7711 u40 40) u64 64) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5321 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6256,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2511 113),(R Z7242 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4276 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),Z5476,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1851,(R (R Z6532 u64 64) u92 92),Z1851,Z1851⟩,⟨(R u56 Z2792 56),(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z282,Z4907,Z282,Z282⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5656,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2146,Z6796,Z2146,Z2146⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7533,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z511,(R Z5081 u84 84),Z511,Z511⟩,⟨Z1425,Z6024,Z1425,Z1425⟩,⟨(R u109 Z2321 109),(R (R (R Z7069 u7 7) u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3536,(R (R Z7741 u40 40) u108 108),Z3536,Z3536⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R Z5345 u84 84),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨Z1641,(R (R Z6314 u16 16) u80 80),Z1641,Z1641⟩,⟨(R u49 Z2530 49),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4404,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1124,Z5525,Z1124,Z1124⟩,⟨(R u109 Z1917 109),(R (R Z6604 u40 40) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R (R Z7454 u16 16) u80 80) u108 108),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4946 u84 84),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1309,Z5711,Z1309,Z1309⟩,⟨(R Z2186 u108 108),(R Z6829 u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3333,(R (R Z7587 u64 64) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z554,Z5109,Z554,Z554⟩,⟨(R u93 Z1490 93),(R (R (R Z6110 u7 7) u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),(R Z7114 u7 7),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3615,Z7784,Z3615,Z3615⟩⟩,⟨⟨Z907,(R Z5376 u84 84),Z907,Z907⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6356,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),(R (R Z7352 u64 64) u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3855⟩⟩,⟨⟨⟨Z139,Z4513,Z139,Z139⟩,⟨(R Z1171 u7 7),Z5566,(R Z1171 u7 7),(R Z1171 u7 7)⟩,⟨Z1963,(R Z6672 u64 64),Z1963,Z1963⟩,⟨(R u124 Z2975 124),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z465,Z4974,Z465,Z465⟩,⟨(R Z1356 u92 92),(R Z5778 u127 127),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2235,(R Z6877 u64 64),Z2235,Z2235⟩,⟨Z3410,(R Z7651 u64 64),Z3410,Z3410⟩⟩,⟨⟨Z580,Z5152,Z580,Z580⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6192 u92 92),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2475,(R (R (R Z7195 u16 16) u80 80) u108 108),Z2475,Z2475⟩,⟨Z3671,(R Z7850 u64 64),Z3671,Z3671⟩⟩,⟨⟨Z980,Z5421,Z980,Z980⟩,⟨Z1762,Z6416,Z1762,Z1762⟩,⟨(R u113 Z2616 113),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4156,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,Z5455,Z1003,Z1003⟩,⟨Z1826,(R Z6492 u64 64),Z1826,Z1826⟩,⟨(R u56 Z2750 56),(R (R Z7425 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4619 u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u56 Z1208 56),Z5612,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R (R Z6782 u16 16) u80 80) u92 92),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z3089 124),(R Z7500 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z499,Z5024,Z499,Z499⟩,⟨(R Z1407 u92 92),Z5984,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2267 u60 60),(R (R Z7009 u40 40) u108 108),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3496,(R (R (R Z7717 u64 64) u92 92) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z5328 u84 84),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6276,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2515 113),Z7260,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4292 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1088 93),(R Z5493 u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1860,Z6548,Z1860,Z1860⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z293,Z4912,Z293,Z293⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z5663,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z2156,(R Z6805 u64 64),Z2156,Z2156⟩,⟨(R (R Z3237 u47 47) u61 61),Z7552,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z522,Z5088,Z522,Z522⟩,⟨(R Z1439 u60 60),Z6048,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2325 109),(R (R (R Z7073 u7 7) u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3566,(R Z7750 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5352 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R (R Z6324 u16 16) u80 80) u108 108),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2550 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4436,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1135,Z5532,Z1135,Z1135⟩,⟨Z1931,(R Z6620 u40 40),Z1931,Z1931⟩,⟨(R u49 Z2902 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R u8 (R Z377 u7 7) 8) u16 16) u40 40),Z4954,(R (R (R u8 (R Z377 u7 7) 8) u16 16) u40 40),(R (R (R u8 (R Z377 u7 7) 8) u16 16) u40 40)⟩,⟨Z1323,Z5720,Z1323,Z1323⟩,⟨Z2191,(R Z6834 u92 92),Z2191,Z2191⟩,⟨Z3341,(R Z7598 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R Z561 u79 79),Z5120,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1495 93),(R Z6124 u7 7),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),(R (R Z7136 u7 7) u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3620,(R (R Z7801 u40 40) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z929,(R Z5384 u84 84),Z929,Z929⟩,⟨Z1734,Z6366,Z1734,Z1734⟩,⟨(R u49 Z2588 49),Z7364,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4527,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1179,(R Z5576 u127 127),Z1179,Z1179⟩,⟨Z1971,Z6696,Z1971,Z1971⟩,⟨(R u124 Z2988 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z472,Z4986,Z472,Z472⟩,⟨Z1362,Z5802,Z1362,Z1362⟩,⟨(R Z2239 u108 108),Z6927,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3434,(R Z7670 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R Z587 u16 16),(R Z5164 u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1527 93),(R Z6208 u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2485 u80 80),(R (R Z7200 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3680⟩,⟨⟨(R Z985 u84 84),(R Z5430 u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u39 Z1782 39),Z6428,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u56 Z2647 56),(R (R Z7409 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4119 u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z992,Z5436,Z992,Z992⟩,⟨Z1800,(R Z6448 u64 64),Z1800,Z1800⟩,⟨(R u49 Z2682 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z176,(R Z4549 u127 127),Z176,Z176⟩,⟨Z1193,Z5592,Z1193,Z1193⟩,⟨Z1976,(R (R Z6749 u16 16) u80 80),Z1976,Z1976⟩,⟨Z3019,(R (R Z7486 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z481,Z4997,Z481,Z481⟩,⟨Z1370,(R Z5846 u127 127),Z1370,Z1370⟩,⟨Z2246,(R (R (R Z6938 u16 16) u40 40) u80 80),Z2246,Z2246⟩,⟨Z3458,(R (R Z7697 u40 40) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5186 u127 127),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1534 93),Z6228,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2496 49),Z7209,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4187 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1008,Z5464,Z1008,Z1008⟩,⟨Z1834,(R (R Z6508 u92 92) u108 108),Z1834,Z1834⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7430 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u8 Z250 8),(R Z4672 u127 127),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u56 Z1214 56),Z5632,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 Z2116 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R (R Z7515 u92 92) u108 108),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z504,(R Z5046 u127 127),Z504,Z504⟩,⟨Z1414,(R Z6000 u40 40),Z1414,Z1414⟩,⟨(R u109 Z2314 109),(R (R (R Z7038 u7 7) u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3512,(R (R Z7729 u64 64) u92 92),Z3512,Z3512⟩⟩,⟨⟨(R Z718 u80 80),(R Z5334 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1606,(R (R Z6300 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u49 Z2523 49),Z7280,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4320,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,Z5510,Z1108,Z1108⟩,⟨(R Z1869 u108 108),(R Z6572 u40 40),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z7446 u16 16) u80 80) u108 108),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4937 u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1286 93),(R Z5679 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2172,Z6812,Z2172,Z2172⟩,⟨Z3320,Z7572,Z3320,Z3320⟩⟩,⟨⟨Z532,Z5096,Z532,Z532⟩,⟨(R u29 Z1477 29),(R Z6074 u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z7078 u7 7) u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3586,(R (R Z7769 u40 40) u108 108),Z3586,Z3586⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5358 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6336 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),Z7314,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4479,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1144,Z5544,Z1144,Z1144⟩,⟨(R Z1947 u40 40),(R Z6640 u108 108),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2934 113),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4960,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1333,Z5738,Z1333,Z1333⟩,⟨Z2209,(R Z6848 u40 40),Z2209,Z2209⟩,⟨Z3359,(R (R Z7617 u64 64) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z567,Z5139,Z567,Z567⟩,⟨Z1500,(R Z6148 u7 7),Z1500,Z1500⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R Z7173 u16 16) u80 80),(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,⟨Z3641,(R Z7808 u40 40),Z3641,Z3641⟩⟩,⟨⟨Z934,(R (R Z5402 u84 84) u127 127),Z934,Z934⟩,⟨Z1750,Z6388,Z1750,Z1750⟩,⟨(R u113 Z2603 113),(R Z7391 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4140,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z996,Z5443,Z996,Z996⟩,⟨(R Z1814 u103 103),(R Z6464 u40 40),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2731,(R (R Z7418 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4564,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1198,Z5599,Z1198,Z1198⟩,⟨(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47),(R Z6768 u92 92),(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47),(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47)⟩,⟨(R u124 Z3033 124),(R Z7490 u92 92),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z489,Z5006,Z489,Z489⟩,⟨Z1381,Z5964,Z1381,Z1381⟩,⟨Z2253,(R (R Z6944 u16 16) u80 80),Z2253,Z2253⟩,⟨Z3464,(R (R Z7704 u64 64) u92 92),Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z5317 u84 84),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6244,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2507 113),(R Z7238 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4263 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1050 29),(R Z5472 u127 127),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1847,(R Z6520 u92 92),Z1847,Z1847⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R (R Z7434 u16 16) u80 80) u92 92),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4708 u127 127),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u8 Z1218 8),(R Z5646 u127 127),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2133,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2133,Z2133⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7521 u64 64) u92 92),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z508,(R Z5077 u84 84),Z508,Z508⟩,⟨Z1419,Z6012,Z1419,Z1419⟩,⟨(R u109 Z2318 109),(R Z7059 u7 7),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3528,Z7735,Z3528,Z3528⟩⟩,⟨⟨Z722,(R Z5341 u84 84),Z722,Z722⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z6308 u16 16) u80 80) u92 92),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4350,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1119,(R Z5520 u127 127),Z1119,Z1119⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6588,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 Z2847 56),(R (R Z7451 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z4941 u84 84),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1299 93),(R Z5697 u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2183 u108 108),(R Z6818 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3327,(R Z7582 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z546,Z5104,Z546,Z546⟩,⟨(R u93 Z1486 93),Z6088,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7094 u7 7) u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3596,(R Z7779 u108 108),Z3596,Z3596⟩⟩,⟨⟨Z901,(R (R Z5372 u84 84) u127 127),Z901,Z901⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2574,(R (R Z7345 u40 40) u92 92),Z2574,Z2574⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4496,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,Z5553,Z1148,Z1148⟩,⟨Z1954,Z6660,Z1954,Z1954⟩,⟨(R u62 Z2953 62),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4969,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1353,Z5756,Z1353,Z1353⟩,⟨(R Z2215 u47 47),(R Z6864 u108 108),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3395,(R Z7631 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z574,(R Z5147 u127 127),Z574,Z574⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6180,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R Z7192 u16 16) u80 80),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3649,(R (R Z7829 u64 64) u108 108),Z3649,Z3649⟩⟩,⟨⟨Z959,Z5418,Z959,Z959⟩,⟨Z1759,(R Z6406 u92 92),Z1759,Z1759⟩,⟨(R u113 Z2613 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4151,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1000,Z5449,Z1000,Z1000⟩,⟨Z1820,Z6480,Z1820,Z1820⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z194,Z4596,Z194,Z194⟩,⟨(R u8 Z1204 8),(R Z5607 u127 127),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z6779 u16 16) u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3079 124),Z7495,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z496,(R Z5020 u127 127),Z496,Z496⟩,⟨Z1403,Z5976,Z1403,Z1403⟩,⟨(R Z2263 u60 60),Z6996,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3489,(R (R Z7712 u92 92) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5322 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),(R Z6264 u40 40),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),(R Z7243 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4280 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),(R Z5480 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,Z6536,Z1854,Z1854⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z283,Z4908,Z283,Z283⟩,⟨Z1229,Z5657,Z1229,Z1229⟩,⟨Z2150,(R Z6799 u108 108),Z2150,Z2150⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7538 u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z512,(R Z5082 u84 84),Z512,Z512⟩,⟨Z1427,(R Z6028 u64 64),Z1427,Z1427⟩,⟨(R u109 Z2322 109),(R (R (R Z7070 u7 7) u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3540,(R Z7742 u40 40),Z3540,Z3540⟩⟩,⟨⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),(R Z5346 u84 84),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨Z1647,(R (R Z6316 u16 16) u80 80),Z1647,Z1647⟩,⟨(R u49 Z2531 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4420 u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1132,Z5526,Z1132,Z1132⟩,⟨(R Z1920 u103 103),(R Z6608 u40 40),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R Z7455 u16 16) u80 80),(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩,⟨⟨(R (R u8 (R Z374 u7 7) 8) u16 16),(R Z4947 u84 84),(R (R u8 (R Z374 u7 7) 8) u16 16),(R (R u8 (R Z374 u7 7) 8) u16 16)⟩,⟨Z1318,(R Z5716 u127 127),Z1318,Z1318⟩,⟨Z2187,(R (R Z6831 u40 40) u92 92),Z2187,Z2187⟩,⟨Z3335,Z7588,Z3335,Z3335⟩⟩,⟨⟨Z558,Z5110,Z558,Z558⟩,⟨(R u93 Z1492 93),(R (R (R Z6112 u7 7) u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7116 u7 7),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3617,(R Z7790 u64 64),Z3617,Z3617⟩⟩,⟨⟨Z908,(R Z5377 u84 84),Z908,Z908⟩,⟨Z1723,(R Z6360 u92 92),Z1723,Z1723⟩,⟨(R u49 Z2578 49),(R Z7361 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3857⟩⟩,⟨⟨⟨Z141,Z4515,Z141,Z141⟩,⟨(R Z1172 u7 7),Z5567,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1966,Z6676,Z1966,Z1966⟩,⟨(R u124 Z2976 124),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z466,(R Z4978 u127 127),Z466,Z466⟩,⟨(R Z1357 u92 92),(R Z5782 u127 127),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2236 u108 108),(R Z6882 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3413,(R Z7661 u40 40),Z3413,Z3413⟩⟩,⟨⟨Z581,(R Z5156 u127 127),Z581,Z581⟩,⟨(R u29 Z1508 29),Z6196,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2482 u108 108),(R (R Z7196 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3672⟩,⟨⟨Z981,Z5424,Z981,Z981⟩,⟨Z1763,(R Z6420 u40 40),Z1763,Z1763⟩,⟨(R u113 Z2617 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4163,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,Z5457,Z1004,Z1004⟩,⟨Z1827,(R Z6494 u92 92),Z1827,Z1827⟩,⟨(R u62 Z2754 62),(R (R (R Z7426 u16 16) u40 40) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4620 u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u8 Z1209 8),(R Z5616 u127 127),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u45 Z2084 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7501 u92 92),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z500,(R Z5028 u127 127),Z500,Z500⟩,⟨(R Z1408 u92 92),(R Z5986 u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2268 u60 60),(R Z7017 u108 108),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3498,(R Z7718 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z5329 u84 84),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1580 93),Z6280,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),Z7261,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4293 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z5494,Z1095,Z1095⟩,⟨Z1863,Z6552,Z1863,Z1863⟩,⟨(R u39 Z2807 39),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z294 u72 72),Z4914,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5666,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z2159,Z6806,Z2159,Z2159⟩,⟨(R u124 Z3309 124),(R Z7556 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u15 Z525 15),Z5090,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u29 Z1468 29),Z6056,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),(R (R (R (R Z7074 u7 7) u16 16) u40 40) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3575,(R Z7752 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5353 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1656 u80 80),(R (R Z6326 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2551 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4444,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1137,Z5533,Z1137,Z1137⟩,⟨Z1942,(R Z6624 u40 40),Z1942,Z1942⟩,⟨(R u113 Z2921 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u8 (R Z378 u7 7) 8) u16 16) u40 40),Z4955,(R (R (R u8 (R Z378 u7 7) 8) u16 16) u40 40),(R (R (R u8 (R Z378 u7 7) 8) u16 16) u40 40)⟩,⟨Z1327,(R Z5724 u127 127),Z1327,Z1327⟩,⟨Z2197,(R Z6836 u92 92),Z2197,Z2197⟩,⟨Z3351,Z7599,Z3351,Z3351⟩⟩,⟨⟨Z562,Z5122,Z562,Z562⟩,⟨(R u93 Z1496 93),(R (R Z6128 u7 7) u92 92),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),(R (R Z7138 u7 7) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3632,(R (R (R Z7802 u40 40) u64 64) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R Z930 u84 84),(R Z5385 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1735,Z6368,Z1735,Z1735⟩,⟨(R u49 Z2589 49),(R (R Z7370 u40 40) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4528,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1180,(R Z5580 u127 127),Z1180,Z1180⟩,⟨Z1972,Z6704,Z1972,Z1972⟩,⟨(R Z2997 u126 126),(R (R Z7481 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z475,(R Z4990 u127 127),Z475,Z475⟩,⟨Z1363,(R Z5806 u127 127),Z1363,Z1363⟩,⟨(R Z2240 u108 108),(R (R Z6932 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3451,(R (R Z7672 u64 64) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z588 u16 16),Z5173,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1528 93),Z6212,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3682⟩,⟨⟨(R Z986 u84 84),Z5431,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u39 Z1783 39),Z6432,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R Z2652 u60 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z4079⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28079 ok28079)
