import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s26121 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (node (lf 303139) (lf 1008893184392675358) (lf 303139) (lf 303139)) (node (lf 140750441922744) (lf 1130512370469748792) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577847527) (lf 140753998905432) (lf 16577847527) (lf 16577847527))) (node (node (lf 9740061028098481635332) (lf 107213927071788) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101716168319113) (lf 8265006131814288850990) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906480325) (lf 140753461534830) (lf 15906480325) (lf 15906480325)) (lf 16309182643)) (node (node (lf 43433863667727) (lf 7527028265980833103888) (lf 43433863667727) (lf 43433863667727)) (node (lf 385041) (lf 1098963530357309448) (lf 385041) (lf 385041)) (node (lf 135804116066455) (lf 134149948997646) (lf 135804116066455) (lf 135804116066455)) (lf 3195139)) (node (node (lf 5838675991) (lf 7084324427007554584600) (lf 5838675991) (lf 5838675991)) (node (lf 35737953542185) (lf 747682760361295894) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510338079) (lf 17181491270) (lf 6510338079) (lf 6510338079)) (lf 3522875))) (node (node (node (lf 872488965) (lf 878297594512916496) (lf 872488965) (lf 872488965)) (node (lf 99517145063557) (lf 8264925063722461151272) (lf 99517145063557) (lf 99517145063557)) (node (lf 14295801989) (lf 1062957274601717828) (lf 14295801989) (lf 14295801989)) (lf 15906726091)) (node (node (lf 11342651529) (lf 105558351282211) (lf 11342651529) (lf 11342651529)) (node (lf 11745452171) (lf 1135006070466002996) (lf 11745452171) (lf 11745452171)) (node (lf 1843345) (lf 6789077433839769534472) (lf 1843345) (lf 1843345)) (lf 1135041812513980628)) (node (node (lf 1187857) (lf 7084333429808762830864) (lf 1187857) (lf 1187857)) (node (lf 16308920467) (lf 1130512367516958732) (lf 16308920467) (lf 16308920467)) (node (lf 123709622509781) (lf 118757188632596) (lf 123709622509781) (lf 123709622509781)) (lf 3457291)) (node (node (lf 963853893275631750) (lf 864774696573861912) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105565532782744) (lf 13288824902) (lf 105565532782744) (lf 105565532782744)) (node (lf 15101305049) (lf 16510779508) (lf 15101305049) (lf 15101305049)) (lf 3342663))) (node (node (node (lf 13221601413) (lf 878294296514854936) (lf 13221601413) (lf 13221601413)) (node (lf 783718705347707014) (lf 8265096200508301541416) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1630345) (lf 1098987171132375110) (lf 1630345) (lf 1630345)) (lf 130307900154029)) (node (node (lf 1140957195) (lf 117660831105102) (lf 1140957195) (lf 1140957195)) (node (lf 130303739076749) (lf 1008918473160114252) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610181) (lf 7305658325498614562824) (lf 64327403610181) (lf 64327403610181)) (lf 206715971502136)) (node (node (lf 12013723795) (lf 7896071233846752313360) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573461) (lf 882790748645785614) (lf 134702322573461) (lf 134702322573461)) (node (lf 1558297154291384394) (lf 1107975678353244182) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3522845)) (node (node (lf 10330573028832560971784) (lf 6641584558137745408030) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056371) (lf 747687708499165220) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 8560262118987189125158) (lf 1925283) (lf 1925283)) (lf 3359067))) (node (node (node (lf 9597689991) (lf 774711505823563816) (lf 9597689991) (lf 9597689991)) (node (lf 3825541157) (lf 7822338316140471222316) (lf 3825541157) (lf 3825541157)) (node (lf 15772262603) (lf 1062977065811017832) (lf 15772262603) (lf 15772262603)) (lf 16040935654)) (node (node (lf 112711552835717) (lf 9297843639466133225488) (lf 112711552835717) (lf 112711552835717)) (node (lf 11142328842320922066958) (lf 16845438984) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 9003002018649834406036) (lf 101164465455116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9445872513899808129212)) (node (node (lf 99516071190661) (lf 9298167898639304491024) (lf 99516071190661) (lf 99516071190661)) (node (lf 3422871575) (lf 828747553519894548) (lf 3422871575) (lf 3422871575)) (node (lf 6241820749) (lf 134151559610406) (lf 6241820749) (lf 6241820749)) (lf 3162411)) (node (node (lf 156134677839884) (lf 7822203200455068467230) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953559213) (lf 1130504672680280102) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 1153051259327840312) (lf 16443613413) (lf 16443613413)) (lf 3375473)))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 1351843) (lf 8265105202209998159902) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 1130533261190987832) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 1108019664321937512) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731907719) (lf 1008900880973979692) (lf 9731907719) (lf 9731907719)) (node (lf 1044936279962468516) (lf 1008901980485697582) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8707854107422429315212) (lf 17181884571) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852679221)) (node (node (lf 96216999387275) (lf 8264898028930557345808) (lf 96216999387275) (lf 96216999387275)) (node (lf 532525) (lf 140754333794312) (lf 532525) (lf 532525)) (node (lf 9076770979996205891734) (lf 8781478919489890746382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293443)) (node (node (lf 2080563207) (lf 9297933715856727310360) (lf 2080563207) (lf 2080563207)) (node (lf 3825639465) (lf 1044920335768289302) (lf 3825639465) (lf 3825639465)) (node (lf 778319) (lf 134154915053656) (lf 778319) (lf 778319)) (lf 3440961))) (node (node (node (lf 1409392645) (lf 918813493921341456) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 7896017203845363302440) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 47834057990151) (lf 1098986071620747332) (lf 47834057990151) (lf 47834057990151)) (lf 15772246187)) (node (node (lf 2885787659) (lf 1008911880586788928) (lf 2885787659) (lf 2885787659)) (node (lf 1417261) (lf 9298167918430513791028) (lf 1417261) (lf 1417261)) (node (lf 7718215763) (lf 91268592222216) (lf 7718215763) (lf 7718215763)) (lf 1135041811574325428)) (node (node (lf 1140957193) (lf 8264925050528321617936) (lf 1140957193) (lf 1140957193)) (node (lf 31339638464533) (lf 1062934733606715404) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509721) (lf 16509992980) (lf 123709622509721) (lf 123709622509721)) (lf 3162383)) (node (node (lf 13745439023113) (lf 8265060162915189489688) (lf 13745439023113) (lf 13745439023113)) (node (lf 172627352502314) (lf 15570526312) (lf 172627352502314) (lf 172627352502314)) (node (lf 843877) (lf 8707610890496253411364) (lf 843877) (lf 843877)) (lf 3490125))) (node (node (node (lf 7231862348606289805445) (lf 107212584894488) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035923583015338118) (lf 6641611587432091074604) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613961) (lf 140750777180230) (lf 1613961) (lf 1613961)) (lf 1135037413930598604)) (node (node (lf 3020038157) (lf 138551552344142) (lf 3020038157) (lf 3020038157)) (node (lf 1062952877763674252) (lf 9298167931624653324364) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726248130400632852) (lf 9002758780282980319240) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2072827)) (node (node (lf 1220629) (lf 7822338300747308433424) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 1062934733740933134) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810587) (lf 1108013061749145622) (lf 1810587) (lf 1810587)) (lf 3473695)) (node (node (lf 101715094446217) (lf 7822176178857304195102) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150015983770) (lf 891802896575283236) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852597349) (lf 9003056034351061729318) (lf 7852597349) (lf 7852597349)) (lf 3490139))) (node (node (node (lf 10134610055) (lf 878300894658461736) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999397) (lf 1008900880974069804) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679437) (lf 1099005862830047336) (lf 1679437) (lf 1679437)) (lf 16040902830)) (node (node (lf 918828891648401546) (lf 6641539514444890226704) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1071952929991475342) (lf 1130494775062216712) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 129751768203276) (lf 1761367) (lf 1761367)) (lf 3129438)) (node (node (lf 810731505810817156) (lf 6641539518842936737816) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 170428060712982) (lf 891797948303196180) (lf 170428060712982) (lf 170428060712982)) (node (lf 761933) (lf 118759604551736) (lf 761933) (lf 761933)) (lf 3326257)) (node (node (lf 1279072875734794252) (lf 7527082316872943042590) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 16980091053) (lf 1130522264866586662) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 140753998643256) (lf 16443547813) (lf 16443547813)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 7527046293573482151976) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 138005219573816) (lf 1630403) (lf 1630403)) (node (lf 860263) (lf 140753999085678) (lf 860263) (lf 860263))) (node (node (lf 92918464454789) (lf 954870335063883822) (lf 92918464454789) (lf 92918464454789)) (node (lf 1400875) (lf 8265105211006091182126) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339946054) (lf 6051171642093026263048) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 7852433461)) (node (node (lf 96217938911371) (lf 7084324422609508073488) (lf 96217938911371) (lf 96217938911371)) (node (lf 335889) (lf 10403020812) (lf 335889) (lf 335889)) (node (lf 48934106603545) (lf 1108013061212274702) (lf 48934106603545) (lf 48934106603545)) (lf 3514795)) (node (node (lf 87421443301511) (lf 783709903281045528) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543129) (lf 11007123492) (lf 4362543129) (lf 4362543129)) (node (lf 15101321375) (lf 134155988795496) (lf 15101321375) (lf 15101321375)) (lf 3195205))) (node (node (node (lf 4630683653) (lf 107212048023568) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 864783492666884136) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 140750642962500) (lf 15503909063) (lf 15503909063)) (lf 7315742797)) (node (node (lf 9597722763) (lf 112155421147203) (lf 9597722763) (lf 9597722763)) (node (lf 3020201997) (lf 9298077853035035983936) (lf 3020201997) (lf 3020201997)) (node (lf 14295916691) (lf 129751499767816) (lf 14295916691) (lf 14295916691)) (lf 135805928259798)) (node (node (lf 9731956873) (lf 810727102998806544) (lf 9731956873) (lf 9731956873)) (node (lf 93089501971846011145191444) (lf 138005219213324) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564368537) (lf 8560262109091584475156) (lf 14564368537) (lf 14564368537)) (lf 3522835)) (node (node (lf 48929945346057) (lf 7896161310237346398232) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548443) (lf 15973179502) (lf 1548443) (lf 1548443)) (node (lf 1990885) (lf 8707691955289546227748) (lf 1990885) (lf 1990885)) (lf 3490127))) (node (node (node (lf 2617319431) (lf 878296495940796446) (lf 2617319431) (lf 2617319431)) (node (lf 22542605918217) (lf 7527082324569524437036) (lf 22542605918217) (lf 22542605918217)) (node (lf 1777801) (lf 1130533263338471512) (lf 1777801) (lf 1777801)) (lf 9298226494919463764140)) (node (node (lf 5167489029) (lf 6198790635077291409424) (lf 5167489029) (lf 5167489029)) (node (lf 3154468903) (lf 1135030259721961550) (lf 3154468903) (lf 3154468903)) (node (lf 134704738771141) (lf 9003083039456151584776) (lf 134704738771141) (lf 134704738771141)) (lf 1711436585662906428)) (node (node (lf 5704458261) (lf 954842291477528592) (lf 5704458261) (lf 5704458261)) (node (lf 6936804533563976614036) (lf 135250333253646) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728715) (lf 127554355527716) (lf 1728715) (lf 1728715)) (lf 3227941)) (node (node (lf 972861642219094152) (lf 6420241643651337650206) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389140541) (lf 1130531060825522212) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 8781532985775163473976) (lf 7315693605) (lf 7315693605)) (lf 3408225))) (node (node (node (lf 13355901063) (lf 107213658636328) (lf 13355901063) (lf 13355901063)) (node (lf 7046766601) (lf 8265105209906579554348) (lf 7046766601) (lf 7046766601)) (node (lf 12249124504285601153092) (lf 140754334580840) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 909417)) (node (node (lf 17043571204107) (lf 7822131135164449013776) (lf 17043571204107) (lf 17043571204107)) (node (lf 3154485289) (lf 891797947497889800) (lf 3154485289) (lf 3154485289)) (node (lf 12617996333166656897046) (lf 17181016076) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 17249042656)) (node (node (lf 954862087049461892) (lf 9297870665461944008728) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825639465) (lf 1071941933398343700) (lf 3825639465) (lf 3825639465)) (node (lf 14832804045) (lf 134152767569976) (lf 14832804045) (lf 14832804045)) (lf 3506485)) (node (node (lf 157236471259150) (lf 7527136360068471586846) (lf 157236471259150) (lf 157236471259150)) (node (lf 1581121) (lf 1071947981182058534) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 1108013066178330712) (lf 7047274535) (lf 7047274535)) (lf 3449251)))) (node (node (node (node (lf 1597579) (lf 756694357259911184) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 7084333443002902364200) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 55531042086981) (lf 972885282054144068) (lf 55531042086981) (lf 55531042086981)) (lf 128108541542568)) (node (node (lf 11342520453) (lf 1008905279020367907) (lf 11342520453) (lf 11342520453)) (node (lf 90068884478223274941366282) (lf 7822338320538517733428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644899552838074382) (lf 6789068426640514777096) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139104664461525)) (node (node (lf 783705509597364358) (lf 7895981161854204739600) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 434227) (lf 828747552983023628) (lf 434227) (lf 434227)) (node (lf 53332287332377) (lf 82473304375316) (lf 53332287332377) (lf 53332287332377)) (lf 3211529)) (node (node (lf 118208171532423) (lf 7527082313574408159256) (lf 118208171532423) (lf 118208171532423)) (node (lf 101716973658265) (lf 12349300792) (lf 101716973658265) (lf 101716973658265)) (node (lf 193520556818520) (lf 17181802604) (lf 193520556818520) (lf 193520556818520)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 1008913528579162128) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 8265060171711282511912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564253893) (lf 1044943975603830854) (lf 14564253893) (lf 14564253893)) (lf 7315497005)) (node (node (lf 13624270987) (lf 1008918477656555596) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125925) (lf 8265096213702441074752) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 17180983304) (lf 1744981) (lf 1744981)) (lf 7852597305)) (node (node (lf 10109185075051545919507) (lf 9297969740255699828752) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 101716973740181) (lf 10403037198) (lf 101716973740181) (lf 101716973740181)) (node (lf 761931) (lf 118757322850326) (lf 761931) (lf 761931)) (lf 3391773)) (node (node (lf 48932092846101) (lf 9298122867041077215256) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564827) (lf 2015387) (lf 1564827) (lf 1564827)) (node (lf 1892547) (lf 9003056033251550101540) (lf 1892547) (lf 1892547)) (lf 3359063))) (node (node (node (lf 4764852231) (lf 107212987547678) (lf 4764852231) (lf 4764852231)) (node (lf 7046766631) (lf 864785691690139692) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 1130537661385048152) (lf 1663051) (lf 1663051)) (lf 909391)) (node (node (lf 112709673787531) (lf 7084234350616960499728) (lf 112709673787531) (lf 112709673787531)) (node (lf 7449468943) (lf 698134917183275016) (lf 7449468943) (lf 7449468943)) (node (lf 121510330671253) (lf 81373255860236) (lf 121510330671253) (lf 121510330671253)) (lf 141304224719037)) (node (node (lf 83418980840614172431630340) (lf 8265096187314162008080) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 10403086356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1663131) (lf 16510124068) (lf 1663131) (lf 1663131)) (lf 3211559)) (node (node (lf 972878684850651272) (lf 8264916051025648255006) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 499757) (lf 135250937339940) (lf 499757) (lf 499757)) (node (lf 15906709733) (lf 8707908139066776682552) (lf 15906709733) (lf 15906709733)) (lf 3162467))) (node (node (node (lf 22541666230281) (lf 783720904101576748) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402149) (lf 9297969756748374245422) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124504285601103884) (lf 1099009161364930670) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16577896691)) (node (node (lf 43433863553039) (lf 6346436645261274316816) (lf 43433863553039) (lf 43433863553039)) (node (lf 3154452497) (lf 1130531058946473992) (lf 3154452497) (lf 3154452497)) (node (lf 135804116164807) (lf 9003074034455920082956) (lf 135804116164807) (lf 135804116164807)) (lf 17248813248)) (node (node (lf 2080579607) (lf 7822176175558769311768) (lf 2080579607) (lf 2080579607)) (node (lf 4362543129) (lf 140754333892628) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 130855037943876) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 999886538786652302) (lf 7822338308443889827870) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115624304824) (lf 140748629696550) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040927463) (lf 1108016364713263192) (lf 16040927463) (lf 16040927463)) (lf 3391869))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 319523) (lf 1134993975838097438) (lf 319523) (lf 319523)) (node (lf 140750441906360) (lf 1130522266074546232) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040911047) (lf 8781713156148537688168) (lf 16040911047) (lf 16040911047))) (node (node (lf 9740061028098951421958) (lf 954870334929666092) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 128105521160357) (lf 8265060175009817395246) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758931085) (lf 140754334629998) (lf 13758931085) (lf 13758931085)) (lf 9224480056519836713138)) (node (node (lf 81604190059559036492267526) (lf 756683907470262288) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3020234769) (lf 135250333204488) (lf 3020234769) (lf 3020234769)) (node (lf 9076798002144061571270) (lf 16509943822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3219847)) (node (node (lf 2080563219) (lf 7527046284777389129752) (lf 2080563219) (lf 2080563219)) (node (lf 35737953542169) (lf 882790749182656534) (lf 35737953542169) (lf 35737953542169)) (node (lf 6376054863) (lf 127557845188696) (lf 6376054863) (lf 6376054863)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 864770297587589136) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 7527082322370501181480) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 1130533261996294212) (lf 117111747289221) (lf 117111747289221)) (lf 15906726059)) (node (node (lf 6198790635083801870468) (lf 105558351306816) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15772016811) (lf 8265096207105371308084) (lf 15772016811) (lf 15772016811)) (node (lf 15034056848) (lf 7305586267904576503816) (lf 15034056848) (lf 15034056848)) (lf 1135041812513980596)) (node (node (lf 9346855575561) (lf 783705505234534416) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089970077883973778) (lf 972862741059141644) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14564384981) (lf 129752305074196) (lf 14564384981) (lf 14564384981)) (lf 3178765)) (node (node (lf 963857191877664902) (lf 8265006119719660945432) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 864792845361676440) (lf 16845946950) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 17248821469) (lf 17181868148) (lf 17248821469) (lf 17248821469)) (lf 3375437))) (node (node (node (lf 11074183301) (lf 774702701744513048) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583082487970) (lf 9298113868637915480104) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 15638143175) (lf 1130537660177088582) (lf 15638143175) (lf 15638143175)) (lf 139104127590573)) (node (node (lf 3020005387) (lf 123151745400899) (lf 3020005387) (lf 3020005387)) (node (lf 846771849111306380) (lf 1135019264605536332) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972254741) (lf 7969741112153366380552) (lf 48933972254741) (lf 48933972254741)) (lf 206715971371064)) (node (node (lf 14161207443) (lf 8265006115321614434320) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 891797947900542990) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827037) (lf 7305658333195195957270) (lf 1827037) (lf 1827037)) (lf 3359007)) (node (node (lf 84122774184073) (lf 7084306415907579953182) (lf 84122774184073) (lf 84122774184073)) (node (lf 1400987) (lf 1130494776941264932) (lf 1400987) (lf 1400987)) (node (lf 1990851) (lf 8781623047872106397734) (lf 1990851) (lf 1990851)) (lf 3391835))) (node (node (node (lf 10134560903) (lf 878296496611885096) (lf 10134560903) (lf 10134560903)) (node (lf 2751766537) (lf 8265060173910305767468) (lf 2751766537) (lf 2751766537)) (node (lf 13758980235) (lf 1130533264412213352) (lf 13758980235) (lf 13758980235)) (lf 131407344877742)) (node (node (lf 774698310208405636) (lf 6198817656675055681552) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384938639) (lf 738675560167014408) (lf 131403384938639) (lf 131403384938639)) (node (lf 9002984002601856041108) (lf 107761535320076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9335178535360133824700)) (node (node (lf 117108257235077) (lf 6198817661073102192664) (lf 117108257235077) (lf 117108257235077)) (node (lf 1396146674166186006) (lf 1130504671472320532) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 8389369941) (lf 16510140454) (lf 8389369941) (lf 8389369941)) (lf 3309867)) (node (node (lf 156136825323532) (lf 8264925058224903012382) (lf 156136825323532) (lf 156136825323532)) (node (lf 16980123837) (lf 882796796832153638) (lf 16980123837) (lf 16980123837)) (node (lf 15906676933) (lf 1108016362565779512) (lf 15906676933) (lf 15906676933)) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 9298167906335885885470) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 1071957876786708536) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 140753999036520) (lf 15503777959) (lf 15503777959))) (node (node (lf 92919001325703) (lf 1008913530458210348) (lf 92919001325703) (lf 92919001325703)) (node (lf 1044928033423917192) (lf 1135002771931119662) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 43435743043599) (lf 17181925622) (lf 43435743043599) (lf 43435743043599)) (lf 8389566549)) (node (node (lf 87420906365063) (lf 9297915697060171284496) (lf 87420906365063) (lf 87420906365063)) (node (lf 368657) (lf 698136016963354636) (lf 368657) (lf 368657)) (node (lf 9076798002144061472918) (lf 1107986672932814862) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3350935)) (node (node (lf 5838725143) (lf 6641611576436974796824) (lf 5838725143) (lf 5838725143)) (node (lf 3825639449) (lf 1071941933532561430) (lf 3825639449) (lf 3825639449)) (node (lf 6375989279) (lf 16510550104) (lf 6375989279) (lf 6375989279)) (lf 3522881))) (node (node (node (lf 2483134469) (lf 918813493921603600) (lf 2483134469) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 8264952085320225423400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027664488512300269574) (lf 1130537660042870852) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9224444023324234301610)) (node (node (lf 5033271307) (lf 1008913531800387648) (lf 5033271307) (lf 5033271307)) (node (lf 3020251173) (lf 918839882334961728) (lf 3020251173) (lf 3020251173)) (node (lf 5704933395) (lf 101164197019656) (lf 5704933395) (lf 5704933395)) (lf 135805928259798)) (node (node (lf 1224988445433233416) (lf 9297942718657935556624) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864357) (lf 1071941932861472780) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564384921) (lf 17181081620) (lf 14564384921) (lf 14564384921)) (lf 3244303)) (node (node (lf 31337759301653) (lf 9298077831044803428376) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564861) (lf 16846225512) (lf 1564861) (lf 1564861)) (node (lf 106994141370981130044981282) (lf 8781397866791225835556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359055))) (node (node (node (lf 1105927) (lf 963877532842246168) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 7084333445201925619756) (lf 1384489) (lf 1384489)) (node (lf 15638143173) (lf 140754334302278) (lf 15638143173) (lf 15638143173)) (lf 1135037413930598572)) (node (node (lf 5167521805) (lf 1008922877850550356) (lf 5167521805) (lf 5167521805)) (node (lf 8707709974640019669132) (lf 1008922871206674510) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704470319301) (lf 7969822176946659196936) (lf 134704470319301) (lf 134704470319301)) (lf 2056435)) (node (node (lf 1677893651) (lf 7896125277042280857616) (lf 1677893651) (lf 1677893651)) (node (lf 134702591025301) (lf 1071941932995690510) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827027) (lf 1153052356557783062) (lf 1827027) (lf 1827027)) (lf 3490079)) (node (node (lf 119309428007061) (lf 7895963155152276619294) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548349) (lf 1130512369127571492) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 1108013062822887462) (lf 7047258181) (lf 7047258181)) (lf 3539291))) (node (node (node (lf 11208351879) (lf 878307491728326696) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 1135001672419491884) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 1130537662458789992) (lf 42336231399437) (lf 42336231399437)) (lf 131407344877742)) (node (node (lf 918828891447050372) (lf 7084261372214724771856) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1071961176664260750) (lf 828747552714588168) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587207) (lf 130851279847436) (lf 48934106587207) (lf 48934106587207)) (lf 25636487262)) (node (node (lf 954846693886673028) (lf 7084261376612771282968) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 170427658059798) (lf 972862741596012564) (lf 170427658059798) (lf 170427658059798)) (node (lf 1024093) (lf 127555697705016) (lf 1024093) (lf 1024093)) (lf 3375413)) (node (node (lf 1302559) (lf 7822230222052832739358) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 1044926383417786406) (lf 12953575599) (lf 12953575599)) (node (lf 15369543845) (lf 1153049061109858372) (lf 15369543845) (lf 15369543845)) (lf 3375481)))) (node (node (node (node (lf 1335431) (lf 112163272884259) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 8264916056523206393896) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663171) (lf 140754334187576) (lf 1663171) (lf 1663171)) (node (lf 860201) (lf 140753999134836) (lf 860201) (lf 860201))) (node (node (lf 9731907717) (lf 1008901980485435427) (lf 9731907717) (lf 9731907717)) (node (lf 3154485291) (lf 9298167915131978907694) (lf 3154485291) (lf 3154485291)) (node (lf 12322848423038629232654) (lf 6124958618387998687240) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 68727329169461)) (node (node (lf 96217938911367) (lf 7527046280379342618640) (lf 96217938911367) (lf 96217938911367)) (node (lf 532497) (lf 16845471756) (lf 532497) (lf 532497)) (node (lf 6510288983) (lf 9003083042754686468110) (lf 6510288983) (lf 6510288983)) (lf 3547567)) (node (node (lf 118208171548823) (lf 8264925054926368129048) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825541145) (lf 16845668388) (lf 3825541145) (lf 3825541145)) (node (lf 14967038111) (lf 16510681192) (lf 14967038111) (lf 14967038111)) (lf 3227973))) (node (node (node (lf 4630814725) (lf 954870333050617872) (lf 4630814725) (lf 4630814725)) (node (lf 3154452519) (lf 8265006128515753967656) (lf 3154452519) (lf 3154452519)) (node (lf 14430036103) (lf 140754334285892) (lf 14430036103) (lf 14430036103)) (lf 7315693645)) (node (node (lf 11476770955) (lf 112163272900684) (lf 11476770955) (lf 11476770955)) (node (lf 7315234853) (lf 954868679756595264) (lf 7315234853) (lf 7315234853)) (node (lf 16309215443) (lf 130851011411976) (lf 16309215443) (lf 16309215443)) (lf 16577773782)) (node (node (lf 9731940489) (lf 7822230214356251344912) (lf 9731940489) (lf 9731940489)) (node (lf 93091568025198314593337380) (lf 140747891376140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272217) (lf 9002983966861419020308) (lf 15101272217) (lf 15101272217)) (lf 3277077)) (node (node (lf 48932092846103) (lf 8265096191712208519192) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056381) (lf 16846274670) (lf 2056381) (lf 2056381)) (node (lf 1876163) (lf 7969885242734605287460) (lf 1876163) (lf 1876163)) (lf 3391829))) (node (node (node (lf 4764803079) (lf 918821190502998046) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241189) (lf 8264952087519248678956) (lf 57727112241189) (lf 57727112241189)) (node (lf 1908873) (lf 1071975468972752984) (lf 1908873) (lf 1908873)) (lf 1135037413527748780)) (node (node (lf 5167751181) (lf 6346364587667236257808) (lf 5167751181) (lf 5167751181)) (node (lf 3154468879) (lf 8265105231896812109908) (lf 3154468879) (lf 3154468879)) (node (lf 119311307415701) (lf 1108016359344553992) (lf 119311307415701) (lf 119311307415701)) (lf 1711436585126035516)) (node (node (lf 46732801155093) (lf 963849490866487312) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 140747891392526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056403) (lf 129753378816036) (lf 2056403) (lf 2056403)) (lf 3309861)) (node (node (lf 972878684850667668) (lf 7084324430306089467934) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094074925) (lf 1062939682415673380) (lf 4094074925) (lf 4094074925)) (node (lf 7852564549) (lf 8781623057767711047736) (lf 7852564549) (lf 7852564549)) (lf 3440993))) (node (node (node (lf 13356032135) (lf 954870334661230632) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999369) (lf 9298167914032467279916) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249052438445024641036) (lf 1071986464089030764) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 893033)) (node (node (lf 17043571204103) (lf 7895918111459421437968) (lf 17043571204103) (lf 17043571204103)) (node (lf 3154485265) (lf 972862740790706184) (lf 3154485265) (lf 3154485265)) (node (lf 12617996333166656798742) (lf 8707691942095406694412) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 17249042624)) (node (node (lf 954862087250813060) (lf 6641584554839210524696) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825639449) (lf 1098963531162615828) (lf 3825639449) (lf 3825639449)) (node (lf 16980353237) (lf 16510287928) (lf 16980353237) (lf 16980353237)) (lf 3359031)) (node (node (lf 1288081172555022350) (lf 864777995108745246) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 175926223011896) (lf 1098969578946330662) (lf 175926223011896) (lf 175926223011896)) (node (lf 7449927751) (lf 1153049062452035672) (lf 7449927751) (lf 7449927751)) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 878294295977984016) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 7527055300772736909352) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940561512599404548) (lf 1130522266879852612) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1925227)) (node (node (lf 92919001391241) (lf 1008913530995081268) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745468587) (lf 8265060178308352278580) (lf 11745468587) (lf 11745468587)) (node (lf 1843405) (lf 7969660047360073564168) (lf 1843405) (lf 1843405)) (lf 139104664461493)) (node (node (lf 783713206245908618) (lf 8264916043329066860560) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 942131) (lf 882790748511567884) (lf 942131) (lf 942131)) (node (lf 5973385241) (lf 6789077440436839301140) (lf 5973385241) (lf 5973385241)) (lf 3227913)) (node (node (lf 711652314142883974) (lf 8264952076524132401176) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115288604825) (lf 16845832248) (lf 106115288604825) (lf 106115288604825)) (node (lf 193520556802136) (lf 134156391448686) (lf 193520556802136) (lf 193520556802136)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 1134986279256612880) (lf 13221568645) (lf 13221568645)) (node (lf 96218610196615) (lf 9298077839840896450600) (lf 96218610196615) (lf 96218610196615)) (node (lf 13356277897) (lf 1062958374113345606) (lf 13356277897) (lf 13356277897)) (lf 68726792233005)) (node (node (lf 13624500363) (lf 1008918479804039244) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125901) (lf 9298113881832055013440) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972369477) (lf 7969732104954111623176) (lf 48933972369477) (lf 48933972369477)) (lf 7852466233)) (node (node (lf 10134659219) (lf 7527136352371890192400) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025331) (lf 738675560569667598) (lf 134702591025331) (lf 134702591025331)) (node (lf 778323) (lf 130851950936086) (lf 778323) (lf 778323)) (lf 3440925)) (node (node (lf 48932092846089) (lf 9298167903037351002136) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056383) (lf 2056438) (lf 2056383) (lf 2056383)) (node (lf 1892515) (lf 1108013062688669732) (lf 1892515) (lf 1892515)) (lf 3424599))) (node (node (node (lf 2617434119) (lf 963877533244899358) (lf 2617434119) (lf 2617434119)) (node (lf 31338833174537) (lf 7822284272944942678060) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302231115) (lf 135254427000920) (lf 5302231115) (lf 5302231115)) (lf 909359)) (node (node (lf 95117487743109) (lf 7526956208386795044880) (lf 95117487743109) (lf 95117487743109)) (node (lf 25841409253391) (lf 698136016694919176) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470204565) (lf 8707529812508821061644) (lf 134704470204565) (lf 134704470204565)) (lf 141304224653533)) (node (node (lf 99516071190675) (lf 9298113855443775946768) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 16845537300) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956932425629850) (lf 101166210285606) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227943)) (node (node (lf 1302683) (lf 9297933719155262193694) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 138005219409956) (lf 8389107757) (lf 8389107757)) (node (lf 16443580645) (lf 8781695115361749106744) (lf 16443580645) (lf 16443580645)) (lf 3309923))) (node (node (node (lf 79790579942186610048679940) (lf 878297596391964716) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335497) (lf 7527136368864564609070) (lf 101716168335497) (lf 101716168335497)) (node (lf 13758980293) (lf 1130537662861443182) (lf 13758980293) (lf 13758980293)) (lf 16443662515)) (node (node (lf 25840603750411) (lf 6420223621556246741008) (lf 25840603750411) (lf 25840603750411)) (node (lf 385065) (lf 1062934733338279944) (lf 385065) (lf 385065)) (node (lf 118211661586583) (lf 140753998282764) (lf 118211661586583) (lf 118211661586583)) (lf 141304157438144)) (node (node (lf 47830836387863) (lf 8264898033328603856920) (lf 47830836387863) (lf 47830836387863)) (node (lf 532537) (lf 10403102742) (lf 532537) (lf 532537)) (node (lf 6510338135) (lf 16510386244) (lf 6510338135) (lf 6510338135)) (lf 3391803)) (node (node (lf 999903581552459926) (lf 8265060166213724373022) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 140754334040102) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 1153052360986968152) (lf 16577798375) (lf 16577798375)) (lf 3416479))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 8265096195010743402526) (lf 352291) (lf 352291)) (node (lf 1597507) (lf 1044936279022436408) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 1108016365787005032) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740061028098951421956) (lf 1008900880973791267) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 128104447385737) (lf 954858784151945262) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906480269) (lf 138005220065396) (lf 15906480269) (lf 15906480269)) (lf 2007157)) (node (node (lf 81605370723237347941498886) (lf 7822176171160722800656) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 368681) (lf 138005219180552) (lf 368681) (lf 368681)) (node (lf 8191327264458147414166) (lf 17181032462) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227907)) (node (node (lf 47830836371475) (lf 774702704026288152) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362543157) (lf 1130511268676403222) (lf 4362543157) (lf 4362543157)) (node (lf 778327) (lf 129756868477016) (lf 778327) (lf 778327)) (lf 3375425))) (node (node (node (lf 2483101701) (lf 864770297789153296) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 810740297138339880) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 1071964473856475204) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040943819)) (node (node (lf 1138699) (lf 107215269249088) (lf 1138699) (lf 1138699)) (node (lf 15771984011) (lf 9298113875234985246772) (lf 15771984011) (lf 15771984011)) (node (lf 1728595) (lf 7969669054559328321544) (lf 1728595) (lf 1728595)) (lf 1135041812513849524)) (node (node (lf 1140973581) (lf 7822203192758487072784) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 1044920335097200652) (lf 1482805) (lf 1482805)) (node (lf 119311441764505) (lf 130851816718356) (lf 119311441764505) (lf 119311441764505)) (lf 3195149)) (node (node (lf 963857191810515078) (lf 9298023787849274884120) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499763) (lf 14496784472) (lf 499763) (lf 499763)) (node (lf 17248821465) (lf 2097398) (lf 17248821465) (lf 17248821465)) (lf 3391821))) (node (node (node (lf 13221666949) (lf 783709901133471768) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 8265105207707556298792) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1777861) (lf 135253219041350) (lf 1777861) (lf 1777861)) (lf 130307497500845)) (node (node (lf 5167489035) (lf 123158389325902) (lf 5167489035) (lf 5167489035)) (node (lf 1062952877763674276) (lf 9298113888429124780108) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327403610133) (lf 8707610875103090622472) (lf 64327403610133) (lf 64327403610133)) (lf 206715166064696)) (node (node (lf 14161436819) (lf 9298023783451228373008) (lf 14161436819) (lf 14161436819)) (node (lf 103916265447573) (lf 972862741193359374) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810643) (lf 7969822184643240591382) (lf 1810643) (lf 1810643)) (lf 3408159)) (node (node (lf 101715094462613) (lf 7527028273677414498334) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056363) (lf 828752501791981604) (lf 2056363) (lf 2056363)) (node (lf 1990819) (lf 8707908129171172032550) (lf 1990819) (lf 1990819)) (lf 3440987))) (node (node (node (lf 11208302727) (lf 783718705078321192) (lf 11208302727) (lf 11208302727)) (node (lf 7046766629) (lf 9298077842039919706156) (lf 7046766629) (lf 7046766629)) (node (lf 15772246155) (lf 1071984265065775208) (lf 15772246155) (lf 15772246155)) (lf 131407344877742)) (node (node (lf 918813498284261508) (lf 6346391609265000529936) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 855780147877691534) (lf 1130493675550572552) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002017000365523092) (lf 118756651761676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 25636487262)) (node (node (lf 117110136316053) (lf 6346391613663047041048) (lf 117110136316053) (lf 117110136316053)) (node (lf 170428060811302) (lf 882790749048438804) (lf 170428060811302) (lf 170428060811302)) (node (lf 761941) (lf 17181229094) (lf 761941) (lf 761941)) (lf 3457327)) (node (node (lf 156136825651220) (lf 9297942726354516951070) (lf 156136825651220) (lf 156136825651220)) (node (lf 12685058221) (lf 891803996086911014) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 1153052358839484472) (lf 15906676901) (lf 15906676901)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 6420241649148895789096) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 1130534360702631992) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 1153052362329145452) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10268778631) (lf 918841538044854318) (lf 10268778631) (lf 10268778631)) (node (lf 1044936279962468488) (lf 8265096203806836424750) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 52232104501263) (lf 76974940848136) (lf 52232104501263) (lf 52232104501263)) (lf 8389566517)) (node (node (lf 96216999387271) (lf 6420241635954756255760) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362412049) (lf 698139315498287116) (lf 4362412049) (lf 4362412049)) (node (lf 1777753) (lf 8781623034677966864398) (lf 1777753) (lf 1777753)) (lf 3449251)) (node (node (lf 87421443301523) (lf 7084333434206809341976) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953443865) (lf 1098963531296833558) (lf 35737953443865) (lf 35737953443865)) (node (lf 778271) (lf 17181638744) (lf 778271) (lf 778271)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 918841536031588368) (lf 4630618117) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 9297969753449839362088) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736546106338197510) (lf 135253084823620) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1941613)) (node (node (lf 2885804043) (lf 1135012667535679552) (lf 2885804043) (lf 2885804043)) (node (lf 3020251149) (lf 7822338327135587500096) (lf 3020251149) (lf 3020251149)) (node (lf 14430150867) (lf 118756383326216) (lf 14430150867) (lf 14430150867)) (lf 16577872102)) (node (node (lf 79724190736521) (lf 7084360451406527102992) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864341) (lf 1098963530625744908) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272277) (lf 7969822183543728963604) (lf 15101272277) (lf 15101272277)) (lf 3293455)) (node (node (lf 48929945346069) (lf 1008889885857792024) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548467) (lf 15838961772) (lf 1548467) (lf 1548467)) (node (lf 1892581) (lf 9002758795676143108132) (lf 1892581) (lf 1892581)) (lf 3408207))) (node (node (node (lf 1006706695) (lf 1008913529116033048) (lf 1006706695) (lf 1006706695)) (node (lf 2751782949) (lf 7822203208151649861676) (lf 2751782949) (lf 2751782949)) (node (lf 15637979273) (lf 1044953871208480856) (lf 15637979273) (lf 15637979273)) (lf 1067481769849749676)) (node (node (lf 42334217707533) (lf 1008923977362178134) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062952877763625100) (lf 1135023662652096590) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 117112149942421) (lf 8707691939896383438856) (lf 117112149942421) (lf 117112149942421)) (lf 2056427)) (node (node (lf 5704425491) (lf 8265060158517142978576) (lf 5704425491) (lf 5704425491)) (node (lf 103915996881045) (lf 1130534357884059662) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056415) (lf 91270471270436) (lf 2056415) (lf 2056415)) (lf 3178789)) (node (node (lf 119309428007049) (lf 8264898036627138740254) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575925) (lf 972867689868099620) (lf 4362575925) (lf 4362575925)) (node (lf 7047258149) (lf 9003083055948826001446) (lf 7047258149) (lf 7047258149)) (lf 3318163))) (node (node (node (lf 13355835527) (lf 918826693899681832) (lf 13355835527) (lf 13355835527)) (node (lf 3825541129) (lf 8265096202707324796972) (lf 3825541129) (lf 3825541129)) (node (lf 51132458639373) (lf 135255500742760) (lf 51132458639373) (lf 51132458639373)) (lf 7449976937)) (node (node (lf 918828891648401540) (lf 7526983229984559317008) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1071961176664227982) (lf 1130504670667014152) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106488855) (lf 134149814779916) (lf 48934106488855) (lf 48934106488855)) (lf 25636487262)) (node (node (lf 954862087250813074) (lf 7526983234382605828120) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1515577) (lf 1130522263658627092) (lf 1515577) (lf 1515577)) (node (lf 15101305045) (lf 129754720993336) (lf 15101305045) (lf 15101305045)) (lf 3391797)) (node (node (lf 157232243326990) (lf 8264952079822667284510) (lf 157232243326990) (lf 157232243326990)) (node (lf 12953575583) (lf 1130531060959739942) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 140753998741572) (lf 1892455) (lf 1892455)) (lf 3408249)))) (node (node (node (node (lf 1597575) (lf 878285499884830736) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 9297933724652820332584) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 891820488761327684) (lf 1728707) (lf 1728707)) (lf 15638257833)) (node (node (lf 92919001325701) (lf 1008913530592428078) (lf 92919001325701) (lf 92919001325701)) (node (lf 3154468875) (lf 864790089736650804) (lf 3154468875) (lf 3154468875)) (node (lf 12322920488879339945998) (lf 5534689829625983565832) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 139104664576213)) (node (node (lf 6420178585566483398790) (lf 774698305979777040) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11215908652483279650832) (lf 738675560435449868) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 5973401625) (lf 1108016359747207182) (lf 5973401625) (lf 5973401625)) (lf 3383707)) (node (node (lf 118207768879239) (lf 9297942723055982067736) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703145) (lf 11141341222) (lf 106115288703145) (lf 106115288703145)) (node (lf 123160269340830) (lf 17181769832) (lf 123160269340830) (lf 123160269340830)) (lf 3293509))) (node (node (node (lf 9463472261) (lf 963877532305375248) (lf 9463472261) (lf 9463472261)) (node (lf 3154436103) (lf 7822338313941447966760) (lf 3154436103) (lf 3154436103)) (node (lf 1035945575395639430) (lf 972886381565771846) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8389501005)) (node (node (lf 13624254603) (lf 954875284275494988) (lf 13624254603) (lf 13624254603)) (node (lf 7315234829) (lf 1008911876090347584) (lf 7315234829) (lf 7315234829)) (node (lf 14430134419) (lf 134149546344456) (lf 14430134419) (lf 14430134419)) (lf 135805928259798)) (node (node (lf 79724123619464) (lf 7896017190651223769104) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337364) (lf 698139315632504846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008925627905638552) (lf 1153055654958497812) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3424537)) (node (node (lf 31337759285257) (lf 9298113859841822457880) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564851) (lf 16375832692) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 1108004266595516452) (lf 1925351) (lf 1925351)) (lf 3424597))) (node (node (node (lf 1543626759) (lf 918841536971112478) (lf 1543626759) (lf 1543626759)) (node (lf 3825541159) (lf 9297969755648862617644) (lf 3825541159) (lf 3825541159)) (node (lf 15638143113) (lf 1130534362850115672) (lf 15638143113) (lf 15638143113)) (lf 1957999)) (node (node (lf 81000834017446539126980612) (lf 6420151563962208682000) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154436111) (lf 9298167936022699835476) (lf 3154436111) (lf 3154436111)) (node (lf 134704738771093) (lf 140753998249992) (lf 134704738771093) (lf 134704738771093)) (lf 14020088509751603462204)) (node (node (lf 3556941829) (lf 1008885487811280912) (lf 3556941829) (lf 3556941829)) (node (lf 9002857885867424759956) (lf 698140415546802196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728667) (lf 130852890460196) (lf 1728667) (lf 1728667)) (lf 3326245)) (node (node (lf 7969822186296669536392) (lf 7527046288075924013086) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 499765) (lf 1071946881670430756) (lf 499765) (lf 499765)) (node (lf 7852564517) (lf 1108004267937693752) (lf 7852564517) (lf 7852564517)) (lf 3490145))) (node (node (node (lf 7305658333200028598407) (lf 963877533915988008) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335525) (lf 7822230230848925761582) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124496039062568972) (lf 1130534364192292972) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 202317522370664)) (node (node (lf 25840603766799) (lf 8264852992934283558928) (lf 25840603766799) (lf 25840603766799)) (node (lf 385069) (lf 1130522262853320712) (lf 385069) (lf 385069)) (node (lf 135804653084887) (lf 8707836057283482812428) (lf 135804653084887) (lf 135804653084887)) (lf 141304157438144)) (node (node (lf 1237015) (lf 7084306412609045069848) (lf 1237015) (lf 1237015)) (node (lf 466997) (lf 1130537656821645332) (lf 466997) (lf 466997)) (node (lf 16980353229) (lf 17181376568) (lf 16980353229) (lf 16980353229)) (lf 3408183)) (node (node (lf 105014031999119) (lf 7822284265248361283614) (lf 105014031999119) (lf 105014031999119)) (node (lf 141300197744825) (lf 135251071557670) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449927719) (lf 8781713147352444665944) (lf 7449927719) (lf 7449927719)) (lf 3219847)))) (node (node (node (node (lf 7158066364012550996100) (lf 774708755769425936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119098552453) (lf 783718699374067752) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940565910645915652) (lf 1044942876092203076) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13355938164705535279146)) (node (node (lf 10268844169) (lf 918839882200670272) (lf 10268844169) (lf 10268844169)) (node (lf 11611234443) (lf 9298077846437966217268) (lf 11611234443) (lf 11611234443)) (node (lf 1679505) (lf 82472499068936) (lf 1679505) (lf 1679505)) (lf 139104664330421)) (node (node (lf 783713206245908614) (lf 9297933711458680799248) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12148170899) (lf 1130511268005314572) (lf 12148170899) (lf 12148170899)) (node (lf 6510288921) (lf 7969669061156398088212) (lf 6510288921) (lf 6510288921)) (lf 3293449)) (node (node (lf 7895918115861830975622) (lf 9297969744653746339864) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105565532881048) (lf 13154607172) (lf 105565532881048) (lf 105565532881048)) (node (lf 15101321433) (lf 16510730350) (lf 15101321433) (lf 15101321433)) (lf 3227975))) (node (node (node (lf 10000375941) (lf 1135014318145765392) (lf 10000375941) (lf 10000375941)) (node (lf 127005338443943) (lf 1008898681950814248) (lf 127005338443943) (lf 127005338443943)) (node (lf 1777863) (lf 1130533262130511942) (lf 1777863) (lf 1777863)) (lf 139104127639757)) (node (node (lf 7453250302387237781643) (lf 1135019264605519939) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 8265105220901695832128) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327135158341) (lf 8707601867903835865096) (lf 64327135158341) (lf 64327135158341)) (lf 7047159865)) (node (node (lf 12013707411) (lf 864770298527350800) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 747682759824424974) (lf 99517816152213) (lf 99517816152213)) (node (lf 778315) (lf 16510009366) (lf 778315) (lf 778315)) (lf 3473693)) (node (node (lf 10330573028832560988180) (lf 6346436652957855711262) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466539) (lf 2097307) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 140753998479396) (lf 1990891) (lf 1990891)) (lf 3490135))) (node (node (node (lf 4764917767) (lf 1008913529518686238) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999399) (lf 8265006130714777223212) (lf 57728185999399) (lf 57728185999399)) (node (lf 7181279307) (lf 138005219835992) (lf 7181279307) (lf 7181279307)) (lf 7449731119)) (node (node (lf 112709673787525) (lf 7822104113566684741648) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026049810471) (lf 698139315229851656) (lf 61026049810471) (lf 61026049810471)) (node (lf 9003002018649834406084) (lf 82472767504396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445872513900345131196)) (node (node (lf 117108257235091) (lf 8265105194513416765456) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825623079) (lf 738675560972320788) (lf 3825623079) (lf 3825623079)) (node (lf 1810525) (lf 127554489745446) (lf 1810525) (lf 1810525)) (lf 3309863)) (node (node (lf 1269907) (lf 7084333437505344225310) (lf 1269907) (lf 1269907)) (node (lf 1024061) (lf 140748495478820) (lf 1024061) (lf 1024061)) (node (lf 15638241477) (lf 1108013064030847032) (lf 15638241477) (lf 15638241477)) (lf 3391851))) (node (node (node (lf 9739988966106397196292) (lf 918828892922937388) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128105521160359) (lf 864786791201767470) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906480331) (lf 135255903395950) (lf 15906480331) (lf 15906480331)) (lf 16577880275)) (node (node (lf 43432789794827) (lf 6641584550441164013584) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362461201) (lf 1071941932593037320) (lf 4362461201) (lf 4362461201)) (node (lf 135804116164759) (lf 82472901722126) (lf 135804116164759) (lf 135804116164759)) (lf 3162371)) (node (node (lf 1677910023) (lf 9297915701458217795608) (lf 1677910023) (lf 1677910023)) (node (lf 466985) (lf 16845553686) (lf 466985) (lf 466985)) (node (lf 6510338127) (lf 17181474884) (lf 6510338127) (lf 6510338127)) (lf 3440955)) (node (node (lf 999903581552459918) (lf 9298077834343338311710) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151800) (lf 882806692436803640) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257863) (lf 1108019663248195672) (lf 15638257863) (lf 15638257863)) (lf 3441021))))) (node (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 9298113863140357341214) (lf 417827) (lf 417827)) (node (lf 565315) (lf 1130531062167699512) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 1153052362060709992) (lf 16577781959) (lf 16577781959))) (node (node (lf 92918464454791) (lf 1008900885470511148) (lf 92918464454791) (lf 92918464454791)) (node (lf 828755251310133384) (lf 963865983540903982) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130305886822541) (lf 140754334679156) (lf 130305886822541) (lf 130305886822541)) (lf 7852679253)) (node (node (lf 87420906365067) (lf 7895963147455695224848) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362444817) (lf 140747891343368) (lf 4362444817) (lf 4362444817)) (node (lf 9076798002144061571222) (lf 6125057700878335901710) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260675)) (node (node (lf 5838659603) (lf 8264916047727113371672) (lf 5838659603) (lf 5838659603)) (node (lf 31339638497305) (lf 891797948437413910) (lf 31339638497305) (lf 31339638497305)) (node (lf 6376054815) (lf 130856380121176) (lf 6376054815) (lf 6376054815)) (lf 3408193))) (node (node (node (lf 4630585349) (lf 878307490117713936) (lf 4630585349) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 7822230227550390878248) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 1130534361507938372) (lf 1630279) (lf 1630279)) (lf 16040943787)) (node (node (lf 1006739467) (lf 954870336271843392) (lf 1006739467) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 8265105214304626065460) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839167571) (lf 90169080578056) (lf 5839167571) (lf 5839167571)) (lf 1103514964915290292)) (node (node (lf 1140973577) (lf 7895990169053459496976) (lf 1140973577) (lf 1140973577)) (node (lf 64324987412501) (lf 1130531059214909452) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101272279) (lf 134150351650836) (lf 15101272279) (lf 15101272279)) (lf 3244301)) (node (node (lf 1253401) (lf 918817892102406168) (lf 1253401) (lf 1253401)) (node (lf 417835) (lf 16846094424) (lf 417835) (lf 417835)) (node (lf 1153045214564942040) (lf 7969741127546529169444) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3457357))) (node (node (node (lf 13221798021) (lf 918841536568459288) (lf 13221798021) (lf 13221798021)) (node (lf 1035920284480454790) (lf 9298167911833444024360) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1908933) (lf 138005219688518) (lf 1908933) (lf 1908933)) (lf 139104127393965)) (node (node (lf 1140957189) (lf 138546787237955) (lf 1140957189) (lf 1140957189)) (node (lf 1062944631225090188) (lf 8265105227498765598796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135043605) (lf 8781397851398063046664) (lf 64327135043605) (lf 64327135043605)) (lf 1693417238545760312)) (node (node (lf 7748434236364146507923) (lf 918813494055895056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 1044920335231418382) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056413) (lf 1107986673469685782) (lf 2056413) (lf 2056413)) (lf 3440927)) (node (node (lf 101715094462601) (lf 756691604051656734) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056347) (lf 882795697320525860) (lf 2056347) (lf 2056347)) (node (lf 8929278100447367282850) (lf 8781695105466144456742) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473755))) (node (node (node (lf 13355786375) (lf 878297596123529256) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 954857684640317484) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053954476615417994) (lf 1130534363923857512) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16040935598)) (node (node (lf 7527046280383705464964) (lf 6420178585559972954128) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176664260774) (lf 747682759421771784) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834291348) (lf 127552744914956) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3129454)) (node (node (lf 117110136283269) (lf 6420178589958019465240) (lf 117110136283269) (lf 117110136283269)) (node (lf 170428060811286) (lf 1130511268542185492) (lf 170428060811286) (lf 170428060811286)) (node (lf 8389369933) (lf 107764488110136) (lf 8389369933) (lf 8389369933)) (lf 3244337)) (node (node (lf 156136825651212) (lf 7084360459103108497438) (lf 156136825651212) (lf 156136825651212)) (node (lf 16980091061) (lf 972868789379727398) (lf 16980091061) (lf 16980091061)) (node (lf 16443547845) (lf 1108019661100711992) (lf 16443547845) (lf 16443547845)) (lf 3391859)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 6641602578033813061672) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 1130537659237564472) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 1108019664724590702) (lf 1908841) (lf 1908841))) (node (node (lf 11342520455) (lf 107214061289518) (lf 11342520455) (lf 11342520455)) (node (lf 1044936279962452104) (lf 9298113871936450363438) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 61028197523471) (lf 78074452492296) (lf 61028197523471) (lf 61028197523471)) (lf 7852564533)) (node (node (lf 96217938927759) (lf 6641602564839673528336) (lf 96217938927759) (lf 96217938927759)) (node (lf 532521) (lf 698140415009931276) (lf 532521) (lf 532521)) (node (lf 5973401685) (lf 1108004265119121422) (lf 5973401685) (lf 5973401685)) (lf 3482023)) (node (node (lf 118207768879251) (lf 7527055291976643887128) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543145) (lf 1130537656955863062) (lf 4362543145) (lf 4362543145)) (node (lf 15101321431) (lf 130857453863016) (lf 15101321431) (lf 15101321431)) (lf 3178821))) (node (node (node (lf 2483200005) (lf 79170072240144) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 7527136365566029725736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 138005219672132) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8389501035)) (node (node (lf 9814001136676590682123) (lf 1135014321366990912) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 4094009381) (lf 8265060184905422045248) (lf 4094009381) (lf 4094009381)) (node (lf 16309199059) (lf 127552476479496) (lf 16309199059) (lf 16309199059)) (lf 16577872086)) (node (node (lf 9731956877) (lf 7527082309176361648144) (lf 9731956877) (lf 9731956877)) (node (lf 64324987297813) (lf 135250333237260) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622493337) (lf 8781478922788425629716) (lf 123709622493337) (lf 123709622493337)) (lf 3457297)) (node (node (lf 31337759301641) (lf 1134990677303214104) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548459) (lf 16846258284) (lf 1548459) (lf 1548459)) (node (lf 1925349) (lf 1107976778804412452) (lf 1925349) (lf 1925349)) (lf 3457359))) (node (node (node (lf 1543577607) (lf 878294296917508126) (lf 1543577607) (lf 1543577607)) (node (lf 31338833174565) (lf 8264925065921484406828) (lf 31338833174565) (lf 31338833174565)) (node (lf 1908953) (lf 1130531064315183192) (lf 1908953) (lf 1908953)) (lf 1135037413930401964)) (node (node (lf 3020005381) (lf 1135030264486920288) (lf 3020005381) (lf 3020005381)) (node (lf 1433647) (lf 1008923970718318670) (lf 1433647) (lf 1433647)) (node (lf 134704470319253) (lf 9003056017858387312648) (lf 134704470319253) (lf 134704470319253)) (lf 2072701)) (node (node (lf 3556974613) (lf 9298077826646756917264) (lf 3556974613) (lf 3556974613)) (node (lf 134702322458773) (lf 1098963530759962638) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826971) (lf 101166076067876) (lf 1826971) (lf 1826971)) (lf 3195173)) (node (node (lf 828746454143238280) (lf 9297915704756752678942) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 532541) (lf 1044925283906158628) (lf 532541) (lf 532541)) (node (lf 7315693637) (lf 1108016361357819942) (lf 7315693637) (lf 7315693637)) (lf 3375457))) (node (node (node (lf 11208417415) (lf 918841537642201128) (lf 11208417415) (lf 11208417415)) (node (lf 7046897705) (lf 9298113870836938735660) (lf 7046897705) (lf 7046897705)) (node (lf 59928551661581) (lf 138005219967080) (lf 59928551661581) (lf 59928551661581)) (lf 909421)) (node (node (lf 1171471) (lf 711647911196475408) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 882790748243132424) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 47834326425623) (lf 16509927436) (lf 47834326425623) (lf 47834326425623)) (lf 141304224555201)) (node (node (lf 7822230218758660702340) (lf 8264852997332330070040) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543157) (lf 1044920335634071572) (lf 4362543157) (lf 4362543157)) (node (lf 16980386013) (lf 130854232637496) (lf 16980386013) (lf 16980386013)) (lf 3424565)) (node (node (lf 157236471259158) (lf 9297969747952281223198) (lf 157236471259158) (lf 157236471259158)) (node (lf 12819226783) (lf 1062940781927301158) (lf 12819226783) (lf 12819226783)) (node (lf 7047274567) (lf 1108013064970371142) (lf 7047274567) (lf 7047274567)) (lf 3424633)))) (node (node (node (node (lf 1204363) (lf 711647910458277904) (lf 1204363) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 6641611585233067819048) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 1130512371275055172) (lf 1613893) (lf 1613893)) (lf 15638241449)) (node (node (lf 10268778629) (lf 918841538447507508) (lf 10268778629) (lf 10268778629)) (node (lf 7181033515) (lf 8265006135112823734324) (lf 7181033515) (lf 7181033515)) (node (lf 12322920488879339913230) (lf 81372987424776) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 139104664576181)) (node (node (lf 711647915559436422) (lf 7822194185559232315408) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1466419) (lf 747682759690207244) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 140753998299150) (lf 6510288981) (lf 6510288981)) (lf 3178761)) (node (node (lf 118208171532435) (lf 7084360455804573614104) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288703129) (lf 16845684774) (lf 106115288703129) (lf 106115288703129)) (node (lf 193520556818524) (lf 16510713964) (lf 193520556818524) (lf 193520556818524)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 1008885487810928656) (lf 10000343173) (lf 10000343173)) (node (lf 6912598055) (lf 7896125290236420390952) (lf 6912598055) (lf 6912598055)) (node (lf 1630405) (lf 1130522267014070342) (lf 1630405) (lf 1630405)) (lf 8389500973)) (node (node (lf 11476787339) (lf 963882483530252364) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 1135012667535769664) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929188018558074372242) (lf 16509894664) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7852597337)) (node (node (lf 1543675923) (lf 8264952072126085890064) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 698140415144149006) (lf 101716973740197) (lf 101716973740197)) (node (lf 778333) (lf 101165136543766) (lf 778333) (lf 778333)) (lf 3375389)) (node (node (lf 48929945329673) (lf 8265105198911463276568) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564843) (lf 16846323828) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 8707908128071660404772) (lf 1990887) (lf 1990887)) (lf 3539285))) (node (node (node (lf 2617368583) (lf 86866653634590) (lf 2617368583) (lf 2617368583)) (node (lf 2751782921) (lf 7527136367765052981292) (lf 2751782921) (lf 2751782921)) (node (lf 1044953874094915720) (lf 1098997066737025112) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 909419)) (node (node (lf 95117487743115) (lf 6641512492847125954576) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449468967) (lf 9298167937122211463254) (lf 7449468967) (lf 7449468967)) (node (lf 134705007206597) (lf 78074720927756) (lf 134705007206597) (lf 134705007206597)) (lf 141304224719085)) (node (node (lf 5704687637) (lf 1134986279256702992) (lf 5704687637) (lf 5704687637)) (node (lf 9002839869819446395028) (lf 1130485979774369812) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056395) (lf 134151425392676) (lf 2056395) (lf 2056395)) (lf 3162407)) (node (node (lf 972878684850667656) (lf 7822194193255813709854) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8389107765) (lf 1098968479434702884) (lf 8389107765) (lf 8389107765)) (node (lf 6778560549) (lf 1153040264211398712) (lf 6778560549) (lf 6778560549)) (lf 3514795))) (node (node (node (lf 1122313) (lf 1008913530189774888) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 8264952088618760306734) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249124504285601153036) (lf 1130537662727225452) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1666395641519685682)) (node (node (lf 43432789811215) (lf 9297870661063897497616) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362461225) (lf 1044920334828765192) (lf 4362461225) (lf 4362461225)) (node (lf 135804250415255) (lf 8707908114877520871436) (lf 135804250415255) (lf 135804250415255)) (lf 141304157438144)) (node (node (lf 1677910035) (lf 7527028270378879615000) (lf 1677910035) (lf 1677910035)) (node (lf 4362543145) (lf 138005219278868) (lf 4362543145) (lf 4362543145)) (node (lf 1135030266232471756) (lf 129755526299716) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3424567)) (node (node (lf 855771350710796430) (lf 8265006123018195828766) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197728441) (lf 138005219426342) (lf 141300197728441) (lf 141300197728441)) (node (lf 6912794663) (lf 9003083083436616695896) (lf 6912794663) (lf 6912794663)) (lf 3375485)))) (node (node (node (node (lf 1089541) (lf 878296495001272336) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 7822203205952626606120) (lf 125905692598437) (lf 125905692598437)) (node (lf 14295867589) (lf 1130531062973005892) (lf 14295867589) (lf 14295867589)) (lf 16040960235)) (node (node (lf 11342585993) (lf 918841539252813888) (lf 11342585993) (lf 11342585993)) (node (lf 15772000427) (lf 1008905279020580916) (lf 15772000427) (lf 15772000427)) (node (lf 15101173905) (lf 6124994647185017716744) (lf 15101173905) (lf 15101173905)) (lf 134705544077493)) (node (node (lf 783713206178758790) (lf 6641611572038928285712) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308936883) (lf 891797947766325260) (lf 16308936883) (lf 16308936883)) (node (lf 12691792317210438565912) (lf 101165002326036) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3326217)) (node (node (lf 963857191877664914) (lf 7527136356769936703512) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 101716906541208) (lf 16845930564) (lf 101716906541208) (lf 101716906541208)) (node (lf 17248821471) (lf 17181818990) (lf 17248821471) (lf 17248821471)) (lf 3293511))) (node (node (node (lf 11074117765) (lf 878288798956634136) (lf 11074117765) (lf 11074117765)) (node (lf 127004935774343) (lf 1134999473396236328) (lf 127004935774343) (lf 127004935774343)) (node (lf 1908935) (lf 1071965573368102982) (lf 1908935) (lf 1908935)) (lf 139104127639725)) (node (node (lf 1155085) (lf 116561319460942) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 9298167925027583557696) (lf 130304812884133) (lf 130304812884133)) (node (lf 46734814781461) (lf 9002749773083725561864) (lf 46734814781461) (lf 46734814781461)) (lf 206715971502168)) (node (node (lf 14161191059) (lf 7822284257551779889168) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573477) (lf 828747553117241358) (lf 134702322573477) (lf 134702322573477)) (node (lf 680011) (lf 17181098006) (lf 680011) (lf 680011)) (lf 3490077)) (node (node (lf 10330573028832560988168) (lf 6420223629252828135454) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1466523) (lf 2097403) (lf 1466523) (lf 1466523)) (node (lf 1925315) (lf 8707691956389057855526) (lf 1925315) (lf 1925315)) (lf 3211609))) (node (node (node (lf 4765048839) (lf 1134993975838007326) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 918828887218683948) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302214667) (lf 140754334449752) (lf 5302214667) (lf 5302214667)) (lf 7449731119)) (node (node (lf 112711552868493) (lf 8264825971336519286800) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049777679) (lf 10402988040) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117540287063797563540) (lf 90169349013516) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9445872513900345000124)) (node (node (lf 117110136283283) (lf 9298122862643030704144) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825524759) (lf 747682760227078164) (lf 3825524759) (lf 3825524759)) (node (lf 794717) (lf 130853024677926) (lf 794717) (lf 794717)) (lf 3326247)) (node (node (lf 1269899) (lf 783713201815928862) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 828753601303609382) (lf 12953559221) (lf 12953559221)) (node (lf 15638241445) (lf 8781713129760258621496) (lf 15638241445) (lf 15638241445)) (lf 3285391))) (node (node (node (lf 9740061023700435124228) (lf 918841537910636588) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104447402121) (lf 7822284274044454305838) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758980237) (lf 138005220016238) (lf 13758980237) (lf 13758980237)) (lf 16577880243)) (node (node (lf 43433863536651) (lf 7084306408210998558736) (lf 43433863536651) (lf 43433863536651)) (node (lf 532527) (lf 1130534357481406472) (lf 532527) (lf 532527)) (node (lf 135804653068439) (lf 130851414065166) (lf 135804653068439) (lf 135804653068439)) (lf 3187075)) (node (node (lf 47830433718279) (lf 6420241640352802766872) (lf 47830433718279) (lf 47830433718279)) (node (lf 466969) (lf 738675561106538518) (lf 466969) (lf 466969)) (node (lf 794719) (lf 16510402630) (lf 794719) (lf 794719)) (lf 3473723)) (node (node (lf 8191210140077751713934) (lf 954849988058923038) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441922748) (lf 891813891691561016) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257831) (lf 1153055659521900632) (lf 15638257831) (lf 15638257831)) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p26121 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1382394c7f30e511de6403877907513d4610182571ea13db62ec80829ed717cc247842c9ed319e43564eab84163aaa688c20b1a21139e01b80a289c7138c2a284e69ecf176c7764f65885a1e76082872b0f393d8e2fd86189ec30ebc1724345868a0ce41e44f5f869605b27aec5b90b7600727adc2cf0231021610582468107187c3264001810600040424f59880e009c20e46658bf219927a2cf450c913d5e33c86d70d413d5639c87449df30a8c1e447919df21e427a9c0270a153b662ff8ed89ea30b5411c4f4b8f3e3d2c11c4f4f89d21aba7a6cead0f353d2e3e6875c9e930b5c11c4f478c963d162de86a08a17101c2e984c108391426284854b0a153d0e25685069e8319e42f385c69e7f130c20e47e981021c763e6871c8eb71d6c395c7e90e550d6e005800703350d5e1ad83ad06ad3cf671081ee9d5701cc7554f3b83263ce62c985068347068c68f81b71ad1068e0da81bb1a41067e0d18011033d1aa63548d211ad206ac69c46a98d52347c0d98d188d5306e40d68d368d4b04ec0b446538d5216c4352464f8ca616bc3274f3788a2169a79ac5eb045d3cce266855a9e63187c3314f2f8162038a796c6790d453cae33c85e70d453ca64b5836f12d10ade3d287fb0f590856100802b056e0852793c6791ce9039e05880e68d671b2437a46af8d5e16dc3594e5583b639542ad4249841618241244f2587d63ada791c119053a02c41654f21876e0b123c0c81107521e343c04f1f86ce202c3bbc7f10eed3c7616282cd053a039278dc0b101c93c660ef80e49e2f02c408b4f15841a0a7400e4ef780a63bda789ce1b073605a2788c3eb07f13c3e16786649bfb17dc216c409085937566fe86b90d6e37526fecde70d7a37f2786c6030cc13c2e204805f085d3c261d883c305853c1e022816a9e0b082c30285c69e071d5c38b4f0185020b0a77fc2cf0ccd3bf677e89390d1624ca77ec68d0d22256a77dc07f0e9f1d3c77cc7f50e311d9e3f487669def10242168ef580fe1e663cc87f30e2d3bce0088017022d3bc614d82e48f6b1fc43da4eef8b8e1b2c33e855a9ddb17e430c4eeb800a1d343f986fc8fdf1ff4361870d8e1a1fba20dc40708353ba63f987989dcf3b9c6ae824d1aa13b9e13282591a993b9610082149dc70b943324ee18476199276fc4070b96106a76ec7270ea13b6e34e86de81db04ec0b540e981d20024076470382f207ba34cc10103e118ee34c86950b8d11e61ed863b0da507ee0ed81fa88eb11d429c84788dc315d437041738d921b7c37086790bc2171a0b6c16d001605ca201c209007217a41a482810459100620183ab08011c0600287030e0110d603884348e6b1fc439a44358822140430384349db3082c13e824689af173410a44cb8996135c2ad4d118bfe091a687c5db0c31342e6888d0f0d7a342a76bc40f0412011c00e4ed5895a156a769c29b05852d365a68b4b0ab51e563e687949da31fd43a74ecf827a0f22766c13b0eab010c1a7816e8e171c2c3aa40bd83be02f2765c0b9022d3b2610e801c9d8f15ac2af8a729d8b16042c58a689c6f195417547498e1e1d223d7ce370f5d3b0e30f86609d8318241234ebf8416092275ec14103353aee09d819a9d7305740b1801c9d6f0a6c1754eb58ae2137a759c41108691f7e105860b04911c9e3f487268f57201c3d547338fbe1cca758c6790d413abe36486e09d5b1fd43c84eab8c16091a3dcc8070f711c3e38787ae8f7b1f5c3de4ea98e1a1eea753c7950f9a1d4a752c57509113a8e1f08e608f7f1e443fa87be9d431dbc3f8873a9d3f064c0eb4e9d8536395a74dc1db03be045a74cc68d07ae1b4274bce7f1d2b187c3254e9386da0fe2748c76f0fe21ff2747c70d0eee0d9a746c6011d021ab2745c6010cc1201640288070ed53a2614d82e68c8b0a6c322821f05893a1e2d686ac9d0b3a1435b86b91ad13a166b586bb1b053a0e6b88d890d7a3642740c5b70b7a198273fc5ad0b5e198273ec317066539ee38888009cf31cdc3fb8e7783ce1b4c05f862d1cc139d630086ac8fc3201440387e08fc71c3c3f14e4b87b2392a721c3751c8539ce70f87f69ce31fe472d4e6f87c20fe272dc3d51cb539b61f08e6b87360fe270cc3971c3139a61de82ee9ccf083410783c89ccb1964731ce5f07e5398614d82c89cbf1cfc3754e5d8d920fa432386e28e2b1c543b983669cb715ac34686d09cb339141f947618f0e1ce63fd87388dff1bfc3b082989caf086c1f282c283fb044c0fe4e55828607ea3b6c7fb0ed9394e20984150ab5394618c83349c9f129c278442388460072726c3371c91392e2b586370da5392614d83e50791391e2b581e49c8b1fe43c34e4386320d9a720c56b0da138fe0b281d88f171d343abc7f30ead19a60808e248ccf199c2da8668823b03dc712411b8236003c08e47138e261e2a71ec65b0dcd38ee32c8e398b121b923ecc6ff0fb216aa71bc7e510191d963f287649c6b196c719c58d0dd538c632c86ea9c5f05940e94e2d82760072715c1db03f938a625684e08ff31fec3fc4e278f0a1d0e40387429c4b162c32c86eb1c4707c4710c80f0e971f5c3a54e1f900e201270ec805101a1c5438787f70f5e1b4c29c84949c370e5470cc3df07f1385e1f282c48e7f201440387848e231c4439f4e158afa165a2cdc0a103b116662cd85370b31) (q (ReplayFast.packedGroup 6 0x1baa832c14f03c9418e40487f91d31418637587af0929417e3148466a0bb0ef4162505b9e420fe282cc68b0b121ba47398e40a0af158c34586d0a0ab1a2c72050538e1a202a3c1c783101d414640484a50e61413e3c086eca09b0fac1ff504b83020d9a820c58f2081412681c8472a08f055c0f45045821e1f32821c39b0801410629085a6a07f043c175503d84620b9a121c5ff048540ee38687fca0731e9c39e5037813604d23dec7bd101d40d63c18800a0670f5c74c814f10021c440f2503188ce156a3ffc7ff0f4e11da6a1c2c3053e1922660c5bd0c91328e0218226993f177c114405d9a86328c02f805d193d328e6a18cc100b6328a6a1c04f00a2014c6a1502f80a217dc0408799085d40b62eb8fcca057177c814c03904551c861308fcc86c30134093807a855f06d47e5874f000102be10084090e321c5c7688ee91dca10b421782af05560d840c387210e02117c0574e2d80d238b2813c5f7047140967e681291df5408e09e820ea04301ac6da475589aa1d5280fc02502523bec7fd501d8b2607ea80dc12900013e767ce8718a033009c0dd8f719ee2142a7c2c0231f0a1e4479f47f5898e1fd280bcead00a2080c01385cb0e02107420d845f0ac2405624a877d8e1e1df2399c06b0e65404e2de86a6a0231c5c3ab87c4a01f1d7438e807ea01b098c2ea832f00f61d3c10b4fe180863f82805c5931c5540262ef8eeca00f09e411650058cf6083a801c03d02e1400603780849fff010c2f4834f04593ff62d2813509453fee2e68fcc9ff317ac02384248c4f1c1c3c383f2854f189c1534ff7804e02027fac5bd0b5e1a9a7c3c021009a3e1a7f9c13b068e05ba7f8c2751d553fbe0dd80009fdb120c78d4feb8b963f9a7f4c5d708363b9423482a901cd3f9e20e841b0ac2129c7f2c4770f4e1df27f1c2791a213d262fa8f489fc30a0c2ef8fdf868e08b27eec5f50f853f661958fd89fb7175c20d4fd98baa085a7ebc4610c553ed62618fb49fab01fc78182389fa700840918fd1809a3cd43cc807c9f9f1bf439180d49eb7018409680b11eb53f3601582b11dc93f2e0188329042d3f262f4822c9f8f0f947304fc582ca38a27e1c18f028d3f060328d109f7f177c1154fbd87d6386a385c7970e16085a7ddc4c308393ee601985cd1f6e10743c7875705ea08e27dbc2651f6b175c7728ea79d4e10727d9c5eb04593ec61f083f91f5f0edc1644fad8bd608aa7d5c063038e028a7d4c039044d3e9e7688375042d3e962f8825f04713e8e028825f1f093e867ad8f9f802e06827adc5f700be1d5c7ad82389b6b0b8c3028ebe8e670b8c3994d419a8213b46da4f4b80ba3d2a3cec0591e6a0b643ce4f9d9d5a106a7c0c4db08493dae2da86489ea30fb41ff4f4d8a96137a7a0ce7f1dd93b6e2fc8e858bb21862741c34b09b92f2e1f583fc900f15b426f47c18c3e1f023fdc15f028d1fd62e9841c8fe7060421747058e0a04123adc2d50eb51fc61f681f68fcf02d407247058e561c123f2cf4d085d1f762c881f88fb72f245e5855a8faf1c243ae47d580ae0b542f882388ebf1d7c6fe46ab9d021aaa3e6c5911c551f2e2fc8ec28eb704143ad82388ebf1e843af82388e67181412240058e6600123e4c6090d590b7e2f982de8f8f3a1474147c5809a3e023e1c0511ea11f062078f4089af080426b478d8d923b6a372c5850dc908661008218842f080410b442f881210ba11cc203047107f61f781fc8857102421541398f1a04e23a0c78d0e811d8e3eb87628f631f5c3ea47a98fae1ec23c1c7d70f511da63c187688e3f1e0c38f47098f9a1c223cfc7cd0f3d1cb63e6872c815f1f9405747a78fca1e9a397c7e50e5d1dbe3f8876e8cef1fec33b461d8ff61872398c7fb0e611c1e3fd87068f4b1fec3d2477b900e1dea3b9c8070ee51c963fa87248dfb1fcc37e46778fce19da30ec7dd0c3916ae3ed85aa8a831f2c2a0477f8f8a15023bec7c70a811dee3e085408ec71f242a047318f8615021d4c77d07511c863bf83a88e0f1dec1d442998ec60a6209cc731027102be39080ae800b1c1c00247058e0a001237ec6fd00091c2638480049e8f1b5c2f08f469e6b01647b54e6f84123cd210ac5d1042937f602f8dfc8dc31b2437046998b161a6236fc3eb1cdd051e0ee81468d071b2c34142a7841a0a9a122c20b0489090e105824288cf104c233422f841208ba116c209045908a6104822884570824115424184160902212c40f084918ae366862a8dbb1b2436f43238d921b72107c20f064512de20a84b6844f082411341f983b607e20ffc1db03fd07de0ed81f68dc71b243714e4187ba39027cdc06f1d813b660378ed88fbf01cc3ef4e5d8aea39727ccc4ad0a050b360c6801c858f0b1c1d782cc9f2f00c479f4f95802e038a7c9c61f0c913e4613d8f8f80ca091e1058605048d1d7e3c1875e9f1b151428146ab8c021aaa7c5c0b902313e2600481189f07082c30482429d83082c76047b38ff61eca79fc4070b963cfa7a5c4091f053cce09f855a89b31364799441d880e107216fc2031ed60b7c7a54f87824601fa7abc5e11ead3e1601181b701013e0e276842e9e93080c7a447bb8a821eec3f887c49f0317c47a84f7f816a156a7bec12900fd3dee33c8f798c121aaa7bbc6210ab53dd602280ec9ee7187c36b86489ee31e440404f6f8ae2) (ReplayFast.packedGroup 6 0x2bec01d80370912137c0498b4908a644b25a4c2b508de29844898b49024a44bc59a4b4989862e9257dc69315bd2236349845115bd220656c867308a62c92349c693162121f602981df03b6047c1718b1704ae17dc89c46938d2621ee3398ba88e4b1d4c38e901a8d271a4c13185d11f9a1d4c38e887b10a2007c0ef81db087e40947c3805300a22d0c4468be48d2704a415a8851003e0ec41e182c90ab207742a4855503be1c9443e88811dae010c2ef8221050612243498afb08de30b433c86a7089e137a57dc24b14a22bec5af8b6516c201442e7838b1f3a01ea57dc5490aaa055c0a78a61130614c426f46938a92156424483b10aaa1b8c2728afb14a22994530869302ae2dca57dc46f17fa30a45b2832d0c6a2952440c01f17820144125812915f6111c5e385cf08361e4403f487d8e4a04a415a807710f60ec41e182c910fa44d447c8f67076215243718a150c6a1274508487da01221ea392c87b10a20ec41e182c911021c9480485f9048a0b3c136836d02520ad41d883bf10fa1c6c7b3876706a60c541c28a0e8e4b21ec13c87251653077c0ed888d85c6047a392c88102520ad4428801f1676029c44687190e4a035457dc46f088e2f1a446c04d04da007c03f4881910209e413e8bc4910321ec2fc88810bbe1862440cec117b121f6094801f0ab2153c2a4855500fe406c02981bb0fb6110c5e6487b8cde2ec2428c3b107860b240ee81df110221f41048ed7226e0074428887b056a308243dc5490ab212241e183b9165231cc43d82e717de0b5c069888c90f709e43388c6090a32eb41d883c3059215242ac81df03ba21f476b8489041200741088881077221ec173885090fb22041d883c3059207741dc81df227644ac43e8b4905d60b9c105801d15f62f4c610c66f16552f4e207846f17392bee8958b2917a6032c068881f226231840988c2104c62bea5a4d12b03ba077c0ed8879228221446398bd305ae0b640158bef1692082c08a801d024216e4898824518c2092c610485190f2077c0ed811f03ba077c89f820b003a103c428514190f2077c0ed8b2b05b2047c585512ba28244ac594513b91020ec41e182c90ab207741dc854903be1224207801d04160b9c89e913f10f2450489d8b28a2830ac415a8bd2a27f44fc16c82d517e144fe2ac854f0a92155459e82d7169944f60ef81db023d44ee58b8b0b162a0b541598878a26f07740ef9136a273077c0ed811f1d360b3c0908fd4a26f08ac10485b3003922060ee81df1102007461dc5b9187522062dd85c10cc121f60ee81df10fa21fc00e485183b6220443f885102022d042378b0aa26b44d4126826315cd44d65e0825715c544ce899826504b22f02899cbcf049a2faa897c1311d3530ee2df86609843103c61085d7056200b42088c3b10c609fc8978afaa263207c2088c3b04ca135c4318753013e1c7457d805300fd44be029902490f716cc207887b056a21fc2378bc7045609e4896c673183921ee58a822b04f219cc592487983ba077c43d8879003944ae1598b148f1b15cc1f3878ca2530d241144eb3847608f4759512781a6079a892c5e30bc21372891c6cd0c4a156a890c20d04160b920ccc1970332007288fc57f0abe1cc288ec4ad0a46137a88dc2a105d51a6e34b869b0b8d44662db85ad0d4d445e2c9819303f144562c9819303f5444e1ec80c903cd44461f686f88c431884233510f8bd208ba176c23b050d0ba617683b705d1443604d828ea217161c374510981de07ca883c5611fc944163bc8365052240f2855c31901ee42aa876c56f21d9440e32a823122030fac1734147896a051a87fc3eb1cd543f61f190fb8dde0ffa86fc58d21bd43e61ef839707f943de0358240a1eb1bc420050f38ede0cca878c6591c3a38ea877c3eb1c31404e37786dd1d5e1784809864ca1db1bbc75750eb8ace1b4a874c34b0d45439e18c87810dd10aae1558330a1cb01bc75d50238cfe408a871c3df20991fbe3f78e40a1c31b0c82986e8a1bf062c3768e379c4207ca3bac0ef1c6d0d8e383877506c53a467488332a08315b482050dd8c02198a703c6671c0d436e70f8e3a88f3159c23c50d9874e0aac19950d788b611da86ac4a70a1e13c2869c62d0dc5434638485aaa19f161437450cd90064152865c7bd09e1432610d831d06a1431e2bf86e8a18b387c37450bf81b642fa861ce1f1c63162c71850c18cb61baa85fc0d7003942f610d8286a0d30a4483450bb8d26427285cc58d0dd140ee2b186c320761b4285bc56f0db940d681a8470a16b116c23850b38c261b123f0c7e10ce942c622d8659092942be18c909ca15b08c41b2509d87ae4272855c587031607cc1b387770e8d42a603582eaa14f1ba482986c0a14b04cc16447b78e821eda851c7f71d3142862c5810103e5427e16185e50459427619a876f0ffa1b4284dc39b0116075a84cc21b212a425e36b82c4a12b086c1a9509387c24132848c4ad0a09423e1198364a11b0c64119836521171ddc40586e8a113163c29485a6a10f116c24a50858ace18d4841c3dd0da5420630986c0a0ff01ac00e4cc18b62330283ec2d106c941ee2b18e98a0f30d2c329507780e23aea83ac7a508ed413e18c904ea0e70f8c826504587de4112838c5130b31388e71186e8a0df1ebc248506d8b1241ae22d9060a0d3084416150678cbe))) (q (q (ReplayFast.packedGroup 6 0x3bd41e183b903b61b5c227843f05b244f4173831b0bea189c390811702421d9c3ad8bdc8ecf01fc0008053037630d23adcb330e323b447ab8c308e43189c58c8bff17fa2f1402985d72049189e131826d178917d613e861885b304d4227854f0126193c36b85490b4e128a062c04d201e1f0a02bcef515fa2b6404985d9078607741dc81df018a192c32785bf0b8216d400e82d90c4e2b9c17385f5227a2b6c053812500ae1c843ad824b04aa44d48948aea8e43123c21f8af08c4f3bd404985d915b20314327864b0b6a2bbc1e183b90c4e1d44175462788d200b4122913d04f209f456d8ae315d6029c09282b10bae1c84196cedd01a90b6657e83c307720cb43a88adb05d60b643134751893a3a6a313cb0107620efc122827904fa2b8c575835305620cac524432d95de2c042e98afd07860ee457382e705ae44f456d812500ae0cb45738ae3226a3f343c58f48865b2c0457785490aaa010c56e84e5098e127449240c595de2bf42ec83c3077215242aa80c506362b9c17382d7065a0a0c8948fe116022b7427284c7149a0c1450f432d8bb20c6c57382d7160e1b5c575820915de15242aa8b010c36189c021822115ba1394263832d14e9189e2ec81dd03be007443c85bf0616193424e88208c370ec41df8c9f226e010c1aa431b8bfe3a0a062cafd0bb22b8c7b38f6508d2193430d80c50c4e0c6c583462784fa3b04581431b95d61b5c580844f0d762bca062cae30bae0ac4100840715fa0f0c1dc8ae705ce44d416b85f5205a28343a68751050e032c06287d90ece0db418a86ff06360f3c3134f6795c617b42ff85fd15ce44d457882d700be40b43c582389ecb3d94787902c9ecb175c0168f5f8ea61e5420d4f5d804a008458a4f5784c640b277ac09308463bd4761860118d93c3e12586189deb1f2c0494e8384f21862644c6711849108e2118671176132063388c5297df013421e8b4490fb19c461f4423884632046448adf10fa04a4010809304e22fbc21e8ec30bda18145f28051227201fc8088b4297df32040ef81dd1dae183c5f74db5983210f460a4c8995be108c640887d025200840ef81dd1dae09c42f7805300fe1c5c7748c2109d232243558c2c99132b7c2118c8110fa04a413880210bde3bdc029807f0e2e3ba461085830e323ab42e5841d08361584253846908d632245d28ffd1779322632a80ef202921f60ef81dd1dae09c4049862d16462c6c0138671165610f46da887d163e17bc0298ef5184121f6013843d1b6a21f458f4c8195be09c421180930c5a0f0c1d882c30ce232045918b151656009421e8b1f0bde014c6da807f0e2e3ba4610887d0e4b2c6c2f1872490fb014c2f782711dee01fc2c1871910fa3ab4585848b1fd5320656f8271084632046448053203e2e42640c43d19022f326dac1211d363122644c2710ab2153c2a485550fb6407c3388051009a30fc5f28db516853206138901f0ce201440268c5317ce2ca45a24c6182522c42624c12702522c2a3cec0a7024a123c3ce4bf58c023b0a5f9c0591ec9142e1328ffa8847024c1e181dd0762077c285842315de178c76b82c30ce22bf430f86b716022c1c36b864a97df024c5ecc45716e7180c7614b498a1a069c0dd81b717fa2d940218afa941f011435247258902020a211c2710a1a024c1e181dd0762077c35e86b7141e3b5c161872508462cb45eb901f0ce201440268c7917e636d45a7472584e22cbc5ec901f0ce201440268c7d17ea2ca45a8442383be077476b840f04e2108c7ab8b3317ba407c338805116e5108e0ef81dd1dae09c426d842316662f745a487251ff5108e36b8422969307740ed81a7036206dc0cd8b548847178c20781dd03be192c32785c10845283e2a4855517fa30a46188a0f1859142e2868093082e1af435b8b4904e2142a5a4c5490aaa2bac5808b071606283e2f08f570cf21b5c87484de8a17024c35b86bd004e2fbc285878f0eae3ba43388b4918c2283c6248053184214540404c4998923102639cc730c0a18045fa4c7398fa18245f84a0f941e180c3038c7c98c3014411c830100fd2d260498bef0ce21adc20b850d0a9215542f685ef0be22d2426e8a0f189331145f286790f912d260498a0f16912fbe01386b70b961c64756841d0ce2143c62485ed0bde17c401385cb083a12e45a4841117dd312633880270b961c64756841d0972318438b8ee9184231245a44c6198fa32047ab8c789893180c30f84110ce21c5c3ab87191d5a172c5f780511e1e08e2610c053085d283e5078bf518fa2cbc6da8f8716a1283e21a8ec31656283c5c5450b84e2009c2e584171f2e107428584b9173231cc094901b00fe069c610805117e63d7c5af4c2198e604a403f8053203606c40d381dd03be082c624827518c22da40248c2098c3076c6304c73961a2cb41a5816d034e0714040804f161d31260ed8129203601fc0d381b100a63124630d0e502da0d2c5c64c499d562da2610c41100392fbe0138f530836107423484b917a72f4c7618c7897a717845b98c7d1ee632225b9c5e10cf23d5c6408bf916c3187c7824b49988a31247ab8c4095f707742a4855502d63a0c0b44a0f8362406a440c05304ce2202446c25b110306ec040485183ba077c7ae46938e4a0852194c329141d024e5d6885107620f0c16485590a9215543498881111a) (ReplayFast.packedGroup 6 0x113402487d900d609c45a3881f00ae2bac636481f9872123c632872b8c0a3b0a38dc27104c62f3a12ac25515bd015e30f815904960efc2aa87d90c0a015c800827104c630e45a38b89179e014c09385e5089a01245928015000e00840538f05045a0d1c1a48b6f0d0606a47c182cf020a1cac38d807c80af09c402b415982b209541258af3089a2b7c024806f00e201a476d881f15ba208412b8be495bb095c59e4821809201a41dc806f07860b94049848f227e04d4491415984aa2b7c0ac825715e22e020acc44f15de17fc579824b0bb211340248007045a095456f815906923f842aa85fd0b6a3efc2a484e110422bf41cb8afb1cba3fe412b8adc95fb07441d04afb8de2126c324482184aa2b7c57785ff1041056612b8158889b00fc2264af384aa44d4578c5ff15df17647874aeb87860ee47c190a91d812b6e2f18bcd008a2b6c240842495b7136c473c6b717ad223e0e180a2889b1794160822a84ab09545ca8065089a092c02488e7111d09562268255173111361258adb089a3b045dc4851890a3c6240ac12d0091113656d844d0496205404b88511d092b6e046844d84960f0c1dc85490aaa2b6c575806100ca019c03182e517022cdc5c38259049a0b545c48b7f1db63f842018b8b089a2d545c684e5091e2e0c2638a8495d72b6c0ee81db03362dea473c2c111cd2b6e56d8ae3800e00d40244adb95b604cc044804895b711240ba824b0a9e15242aa80a308a2114c22080650a0a2bec26f8add04b230745b78c3915b6313256ec5550a92137c2a781750a0a2f9c5f28be316be2b6e27684c3035a26c253ac2cf14e92b66029802700fe3bdc38c8717091a122c7568ee91fce308253ac7570471293648780d3125d29261e183b103be0394074803f058921ce0ee81df041601cc00e486d8bae00cc77d8ee490cb094403f48618b1a07c204fcc3f17162fc404f8c52908315ac841482184ae2fe240fc25717e1207671383f2903315ac3694815975209645ca47d984ae09c45f5478b8b1a42e4710870282b309b45ef4005800a056228cc6031e61027e0d884ed205d024e0248b11024a04a459c806115bd012604980491622049428c409380921124049809f01320f0c0ee83b103be1e2c00e82090586208440e478b8092112404980a1013e092c1e183b1102a2c443ec82c30f16034c40f47d985020dfc5cc478b9722287c5ce4519a25e2ce2049ca4900920f0c1d880930412082c161913310c21464158912f04162c5c1dc912116160b54432451984122c5406980c910da127440c40938092024c01b801f149a14645888b9d16b2142c3a987951e7e11445d2451980722e42049ca4d03ba077c00e809304b221440428b94812716cc02480930f1608b43ec881b0b7e16cc2a4855508a21274250809d0c9221dc4208bbd174a1b5c28c84dd10e51f6602483b90242028c18987d88f170f0c1d882c30f162c4406980c910de127440d4a4d975229262298048943f00b415885d71ebe3b9250bc6711655239e01c9136911f2e441308b989043208458848798ab2153c2a48555163e0ac43ed486b97820b5459d46658c3e1992433cbc122661f545e748639202034c47c482185622e4230dc3c30772186a3ecce1910d51e2e0ee81df10c2218c00e475b87320a1a3a8c5ff0c31108e03f8f031e91031609a88fa8093108c0248ba880af09b460240499dea024c1e183b10772176402482c300ae2b6457e80c5087e2bc430c827905ce1e7489e8ada818b17ec5814057889e015c62483c31dea0ee417581df03ba0ec402482c31dae17d42ac854f0a9215543ad85ed0bfe17f489f87670ea2095c0628a1d0cb22d323adc05718920f0c77a83b905d6077c0ee83b100920b0c76b85f5041215242aa843f0ea2091489f875b003a088c02184df0ece095c0288a1700fe287c38b81570eae2dc47ee8b348ecf2c5c5f88be50f3a2cf23add13f10ce223c12b8bf117ca123c59e47519dea015c62483c307720bac0ef81dd076201241618209043a09e400e913f026a208230dc2e7227917d601080271635015e1d883c300920b0c04985d91dea015a08fc5ff0be9015e0ef83c30772076c08f831b05cd012677a844700ae186c024472187620ee41fc461b87860ee424d849d0ea20bac624861b0c4f189c17f82f51221186e62483c307720bac1d8861b227e17fc122827d07f1186e0ed892911ce248c2af82d99c2a430c3e740498126111c02b85d91dea0f0c0ee83b90a9215540ef864d0b7e17042da801d05b2186c227861909ba09f414182e7009244f4624913f0e420e541cd816c8e4344f409a8627921a0c24490461b85b2111c02b87210496186c313472181260b640ef81dd0bb219342df85c1003a007c22380571dea0f0c1dc87210636010c173844f087e44f4624878b0ece1c6438b8ead1dd21f643ad8b4918311f666208c791e6a2d3a3b3c07f0ece014c5ff478b80021c64756878b16361d6c596478b8f161d6c6128c151fa62d023c5cc4118f23f4c5a7475b8fea3d4c5b54721812615241d882d903be07742ec864d0b7e170400e801f088e015c1df855500920d4c22784dd02da069c2278721162a2f1c5e68bd720361e447a9472198c2113c21f87210ece1c647688fd9185240b459642d983be077404985d90c9a16fc2e0801d003e16d4327844700ae)) (q (ReplayFast.packedGroup 6 0x1c648068ed1010630a20cec01302b20004208819d10e60104644419d80260564000807300ae10dc5f1864d00a22d04093807f227e0952039cbad090a015c003804b00e601b478c8121086e01fc5f19011168100060ac801300ae2eb41e183b903be00040ce8007009601b417284850a322144075812105520b0403f886d10d609520cec00102b2004c5d6819d0e370f0c1dc8519030a0b920cec0010026015c326913f033a013412a8683824e01fa12ac7170eae3e9412a464d81de0672000c159002600043268073024e0672326c41110e600fc01e80731652108c0908057175a121421e80e90552049c59d8fb51689108e0938b348003004c0ac841110e600f43058bad000219c47618b708003015c0ac841110e6004c01f8bad00021c647568ed1090a1fd47cb842300ae2eb421e8bcd18ae020e26b85e10552020a211c43d19010006039807f000201340db8bef1652067633885590a9e15242aa81851699061e5e38b650bca1134160822f068e0a320acc01302b2061c00f8027004a008c0ce42df890e2e720cecbad03be121407582c1178e2d742f18425088a136c4738bcc830f2eb40ce8187024221420c3c19d017e015c5d681df0846014c03f87191d5a3b4424280eb0c9a0aa426b82df030d193602b805300fe1c5c3ab87191da23ab45d6861f017e15242aa81df01d60aa416084d705be219c5e3820b0c0a103c2f18425088a192456d863b09c1108e02b8bad03be1214428812f01d62d0c15482c1009a2f2403f874f09ad06765d6861f033a1214211419d807e00f400380570552036c0ce8ed109ae2e420cec64d03ba076c38c879b00fe020409381a7174217bc21784e91d36067459a81a9166d19360ef81db00a601440268be516860b8c08a4423807e00f402080bf00ae076c074812108461c6403f800100a6013c0d3835b170d108e02b8bad1da2108c5b28bc70b9a085c326832f0bc230a2211cead175a0b7c5b487f51882178432642df80ae014c2f7807f1dee1c5c77482df085d0566009815902422eb42ac854f0a9215540938671169a2144100c0071d350566009820110fa02fc02b8bad03be014c2f78ef700fe1c6438b8ead1da23ba4217867108460b7c6128159090e135c216c2a901d50b7e2c185cb05be106a211c583017e010401f8c2517aa172c7ed82df88b63f9a0c3c48503be061c09780e484032eb400f8027004a19c40acc1df184a05645ea418783be2d040ac8b3a830b04bc74d4159890e01d616080ea80270124009806b00ea095402b8049002601ac03a871b02b206140108a16830b0124025809300ae01fc38b87571f4a0b5c024804b00ae17c4049807f0e2e3ba438c806b00d203bc61f8b8b013e102477b842f0b0613bc0c38445202e30920acc0490096024c5928beb18ca0084211407580262eb430f804900d61c6c025809300ae01d40ac8b1f17ca008403f87170eae3e9416790dd1889056602b80930092012c38d801300d601a45d6861f00ea05645fa8b2e82b317bc0778057004201fc77b87190e2e1d5c774815917023bfc7d241598bde10bc2c18409175a187c32a8f4b09de05647d282cf030e437462d9017088a30b20acc655175a31cc761407598722c945f580210bee01fc636871714ea4372009c71b002630e45a18057163e2eb47c387170eae1f545f2872b10f9004e009871b0092012c049805700ea17bc0c2806f02b2008403f8ef70e321c5c7568ee905be08043388b4a840301bc59b865504010b7e024806f175a123c100872b171508062f7804b085e13a41188bad1e9631cc10082df1d86314a16fc23118e62eb42228ec3184908061188c73175a17940038015077e15542e5841b083a11a425c82df040209d41168349085a1a0c5b08c7c885b1aac57542df98e62eb435c8bd284033b0c60541598bde015c5858b0f02b21c6438b8ead1dd210b42178f4b0916123459184450bea3fac58d41858092012c02b8bad07860ee4172818500422c2c58b82df1656187c86e8b2e830b0ee41e182e50092012c0498057175a15642a785490aaa01fc38b8757030a2cf47a48b4d16a2180479841858092012c049805700fe1c5c3ab83b907860b9402b87d50cce1d9a03ac0490096024c02b8b25168e008403f87170eae01d45c4806f17d6040e2fb87c280eb2d1c59280490e3601dc0ba80750f3a319430280c59d862eb2009c71b0092012c049805707860ee40ed8f091eba01fc38c87171da23ba4062840900260b3c17282eb00de08ec0818bcf164a2d1c5c48201204a0ac405387010b5226f40c2842e8207024c024804b00ae3d7403f87170e523ba478485ef085e1c9459d8b1516fe029c0c581028e4b024c024804b0b9a015c2f78bad203e2c2c56c8724818b30e443c84d71791004e02480c500ee0a2c11f80930096015c7ae807f0e2e3ba400987c1103e407c50b47c19e622eb2009c04900ee0a2c11f80930096015c7ae8bad00fe1c647688013179e2c945a3902d204a1e7460e85d518ca31b43e08c68903f2cec79a8bd48f8b123c77b40c580ee024c02b80c51e12024c03b813505ea23e238dc3b9009201b41e1807305ca2eb428c80570e362d2c3388b468e37056438b875704aa1f147ee8c6484ab2fac3388bf082b33e1c5884057975a092c0ac82550fb21c6c226804900e6092c0ac82550e36) (ReplayFast.packedGroup 6 0x9025d0cf830fbe0904037850897330de41f94b4f817e18b45a74b1f9c8e39040a48b1e972306041b44b8d863a04ec1a84b8b8cb6199c6cf42dd85ba1b9a5afcb5f03cd2e2611e82e6970f0f9c84c4b838df235d25c0cf1d0a9e05841a84b7f879e0cba5b8c5450a092dae2c4906696d338ec51e4b6580c201a40e84b5f8a6e1ba25aec1950866142256cc9d91d8a2b625aacaeb14d11dd6719877510c12d462b58b4f8da639ec2164b4d8ff21ce42b5842d0da602fc3168fc696971b3414f83c8961b16345864b498c361fda166c19105990b761d382dd06c92d1e0ee831d1c912d162b583dd167e0792597c113165d2d0e345851b20752d0607b8ab4967f39ec7204b3d9c5602c457e4b3b8d420d5256cc9d915b229a21c7c38f072225ea59cc19903f52cde4db818b12dd2cd61de83af06a52cbe088801c965b07ec72a81a084570d4c1aa80430455221e443888b0b8d2cae31b8a6296530c7400e4b258f4e2c8e86b8ab4963f1a141ac4b1b85ce0bac58cc06b01092c5e54082f914652c5610d828a961f0c7c1e44b0d81ea07c2585c31f06b12236446835895c70f945714b03865e28e2580c81d0e052bf60fd8e2b00d20462579c04108492bc6032824095df0a6c1f280011c9a0b0a575c0f70b1607c2571c2c515bb0cdc1e444af895e137256dce4102921a1427141ed82f207b256cc0f703e129d631a90ea942f059427149bd8ad6444a47dc29b1c2d239e725856b1cf6444a446c3bd059521f614d82c490f3098c812487380a22232436c3d321b121ae132901e90cf00cc7db401f8baa007a428c58d1c4520861ea9064903f0f9484a481580623eea14cc20505311bfe10286fe8e4b0f64392442d87ba10b23fac0331fb51fa602f90268fcb00c43fa47db89ee3dea3eac5df200d1f1612c87d48f870fb43e641fd83b607f2117c5e5045d09161a08244833b179c0ce47c1808e3eb23cec3e321d91d9e142902a8ebf011c737472987da4452392c569224d1c6e2c8852f0b4d1c2e1f381650d3a0d52370c5652225186e2c690c4865f15a419745f59c3e1b9a002c0a7005200120bdc58702f607ba2a0c45b0ac215022a7c3bd075a086c16244db85ce0bac058907e88970f9482e8352885b15ac0f344238c8e1b82197c0cb03cd0c6e10d828e845f00fc160822e85bf17845b042af804e172c2f782af01021c6438b8ead1dd210742878c20855f17bc01385cb0a3614543f2841c848b04f480241c380a23e920cec0451f01061e01985d708390616031813b0386068204fcc93049a3242009c1dd03be004a044c5e11e8901d636b85a50de1007e19782168003000400f8ade80af018440a401f803e2b8c5d6808900ad007e5718bad003e015e04f8048803f2b8c03a8057175a153c2aa806700ca023c046806100c6141400f83b907860b940ed88fb11a2238c483817b17020b5459b40c58bae00cc062415982f22dea03ac45100e904ce02f8186818b1fd4197870a813f04cc428407580022b7a025c0330bae3b9200fc12110a2024a000c001087e2eb4000801f00ea111c04f8057182a05640248093009601fc38b8757018a153c04f85490ab215545d68001003e111c60a8159163e01d404980570092012c03f87191da23d5c3ed87170eae17640c28c3f1e920c6c5f2415980ae2eb40ef848510a204bc075812116860b040268bc9004a01fc38c8ead03be21b40ac8fda818b01ac5f28f490f9630fa04fc01f0002077404f8021004603142fa8f5d161a112c7f08b23163209140b8834f0339091600080c5013e00840118b0d0bea112c5918f5d1fc22c6426d819d8d762cb2062c09f004a2e445d6801f013e009c0ef82c105be03aa03ac025004e077c22385f5178e121403a409f80a6007c0008057175a077c04f80c5088e1214428812f01d6048415482c100fe1c5c774881f10da2d0479a8c24818b00042fc80c4813f2eb400087cb013d06162fc861f07860ee47718edb0bf2187c7708048813f014c02b809300fe1c5c774875700922eb400085d9013e06142ff806f033a16a42f98b2b204a3a0c40f419d80a601fc38b8ee91dee10bc0ce8b8b09da113c629419d891e2cdc22784ed1689027e029809300fe1c5c7748757009201ac034819d085e027c7a48b81089e13b45f3409f809201ac0348427089e027a0cec5f30bee2fc20c2c4270ece44fc813415988d210b200fc007009200fc01e8041003e000402b83c3077205640ce85ff0c360614175824504fa0abc029871b084606d439280810c9a1c5c774881e8e4b30945a081271fa1108e0038049007a007c5b88423166a17cc3e2471b98162cfc12ac5f304a9193604181b50fd21d4a157cc1516d22f245a18bff0bae049c1574185800e0614024461b800206742ff80c4833b06740ac8bad0002015c3e5800717ca007c5f8861b0be62cf412ac1270f8906760ac80070002015c5d6823100a206743e5861b227e095438b87571e9208e42fb8c3e84ab001c024803d003e01fc0408127084606dc5a2419d889e00020c3c5f70ebd056621f80008107175c7e5407382ae054446b4013841200fc00e40019752004c03b8bad02b21044000801f004e00940118873086e061a000c15900262eb40008073033a1c6c0398bad090a1044213805710e62ca4020803d007e2d045b28bc7009a049c6da807f036e)))) (q (q (ReplayFast.packedGroup 6 0x405280fc29b1cc20b1401f90178bbe08b280ac0390459404672d89eca01f0a6c73b88090e8a1dd2806c54f14a627b44de87370e862bac54f500984220cca803cc291cb540062ed86190b6e1a8a7fec7411006396a7fdcec11cb53f4e2b58fd29c7338e45344feb8bfe2c62737ca470a9e28ac3468e6e9fcf0f542b2815703c93f762b5815721753f6e59f8a5c9cef0f742b587390ff239da7ecc3191012202c3b687770e1a0cd41b381ad0d853f4e41089bd130d3f2e01b8168979b2f3473d8a74967f1a3459f4fc78b5a1a8a73cc3dd0ad639e27ddc56b20c642e27d9c141041d011e0238fb29f6f176c3514fb586e20ddc54b4fad9d420cd27d2c00b0022028a7cec56b21393e3e16482c51f0f00fc7e44f098882141260ec03f007a0d422a7c54f183a3c227c1c61b0f0930762a78c1d072a393a7c0d0b914013dee003816a84570f9c11586e29e0b30ec7824f7385d60b9c0358f169ecf186c39b4f658b1a07ba7afc3e70d3a15cc3714f5d8c260df48534f57860e2afa7a2c571091215442724f3f8cb2231279ecab506f226b279ac9bd21b61cda5efc37b17bd389e1f98e271751307660e8f2187be3c4278ec64f1b313c3e71d89ac9e130c4c1858a5c9df70fcc39f86e8941306040bc8a089df3195407782e89deb148c2568eb5883e3ad2106c20d04160b9a775c9870f162762771ce3b14013b862f2864a9dbb1b3477c4ed7895a148c2b8841f09b93b563e482e89d87091c03782e49d83436c3fb4b0f8d962c3a737cb3f148d393e188830b1425091e175824705c939362b88ed4994f32bc6548253194d3926003811895a7146c569417d82fa05dc7754e238cf23a1c3504e21895a148c27041bd8e6a06f245cc8b91176007270acd730e521aba6dac3510bd20d52115c3530bca08aa032c289051e019475f4d83806e05aa60ec3010a9e0c2c5274c15983a278a11bcc1506a508d611b823521a13536034819a9a2f202471e42dd9c3e1dcc16e8778992717fc75f4c919c7629a2644c061014532062c981fe98fb39147204c79862629741798a8097f305445fc41bf872606fa634c6070d592c364ec8b0d149d314e253850f031613c25f5c711101d2cfe59f89bc97030fb470c4b53819229ca181c5530a8e137a139c2731956356c12f8d6a85f30c0c17982f914250c0e5108303149d2c9671d8a888f6b162455a453b8a761ecc264454f8626153c5a9862d0f6a39745f58b81155e15a40658b25163e31a437c878c964b2c9439e47b58a9e2d4c323862d0d3a1a145c08beb0626268c55c8c69155e146c2b28b1f01961cf439d87a70f6a11dc29f84c896a70f94629821b10fa2d4a639c76107e52e06629821b17d6153c1898399115622a4639881f063e2e04321863f0b8e028430a828e98e72fac18988a91156314c1cc821b0a9e2e0431f869b16a608f430a828896a72fac1898b5297032e042a783e508462fac37c4b8198a604841cc821b07ca2e02634cc69134531b637c8eae98b7159462d4bc9969e00d45e44c6982a22ae2262c6c1098a1b12632c58920c1318605f906898b705440f24c5796d62ad2629cbeb188b0c4c1888a3298830df46b986ad0bf618246b582591ab50cfe1de833f05890e3e1c78a330726268a5f5c3e50a9e2fac1ca83f9072a0f941da83b7213210021fdcf2107f52fae2a786c917d630e41f5829b187e18b43238aef017e0c4451c8a3d16d2116c404856920e930fe36483e515c60b142a483490dc530e61888301144130d670f8e3c866f0f9419b8c34986310947fc804105852fae36f83e517ba2faa60ec11d151130561da83fc97ff003c1204beb86222faa5f2c5fb17ca1ab258fc0cb03c5153e189854f163e0fac1f78b4193ee2d044284bcd87ba0cba58fc313163e2d4a5a6c3dd1c8d2c7e2a783ed21ea0e5c1ca8c3905f2278c3c589928beb196455a454f862630742a78bcd156a17d471d4b178b1a3cf47194af18cb2367a2fac80907ba2d322a7c31317fe153c57885f513ee2c7c58b4bd39a2e049c66a45f597fe153c57886f51b4a17d41244af1872e0e54578824100de2f4c60a8c30987327343c5897a963f0e643c589a28a9f0c4c60e8a8105f2153a2facc2d0b261abc6d2454f862630745198c39183a0c4c5408bcd07ba086c1f28d650a9e0b5c2fa87370fee2c7a61ccc1d0de92d461ee8b50986b0ae41e44c319442264c4f1807902f23272616c1fb00d238aa614c7f7184b387c8674c1d87ca1bc41ff4b4f806a028a2a7c56b07ba0ef42a78b4f1cad3066031819a982b0be45f54c0b877a0b0a5ffc31317fd301632f8d9c97ff0f941fc8b5386022a02599c0a1050d2c1e5a98b0702462cca5fec5fb0d592fe61ee8e470e8243325f8c587219e062c79e4bef97de099c12d8d4c97df32a41278ca684e709cc12e825b195d09ce6ae827319512fae5108b0d13992f9e6c28d870cda360a5f2c5b10c312f8e03181a097bf0dfc4d14bcd86262afc5e683950622291a5e6cbcd06262afc36f8bde978f0a6c1728e8901de19545e38860889708942254bdf948e0be45494bdd87da0fe25ebc2eb1f1e0b925eac06501092f4e12090f700de07da5e6cbcd179f282c42880f715a12f361898abf07da386a5e4c00f01c92c3632d8b0d178f38847194bc58b0a4302288c5111c9d2f060bc8366975316343814ba5800e) (q (ReplayFast.packedGroup 6 0x201629e82fd02fa0c841f486f707de153c40286f58dea0e72402c2fd05c614f40be832107d21bdc1f786418c821bd66d286b5a22a1aba322cd651aea0d7c6d28d3f0c02066435a46419aea367c32c8f3c8b830fbc2dd85c10cc20832190c17d05fa190473083210c8e3e52190c17d05fa0a6c3208e6107de2d542a7817d05fa14f414d8641058608741048b0d07de076c59783210c8a2d7c7444645843e08240908805094519060be86410a7a1be42118f948c8314f417e83ef02fa0a6c454887d16aa21f42a78b0d03b60fbc37a888905363e5432280e10c822cbc19088050b8e3a243008da4915305f417e853d0dea0fbc14d88a91d6e0b9413b8e811cea2f4a454c17d043a153c17e853d0242076c1f78889161a0a6c4548b2f1d120c845afce750a7a1bd46d24b559d6e0b9430f823d0cc12c3644d88ab119e0f5473b8e6e9153044c08883ef03b60a6c10f821d01ca0074190880491130c4c4544805853608f417185c70c823f5a190c6cb06420f223bac21d006a0a1a39dc0170016039233dc01701c914f617e817d0a7a0f8482683eb0a9e1bc45aa83d50cf62f3c39d47718e86387c3ba473b87aa27ec18c8375065e1cdc70f87730dce0d9432a82311d1119ee3238e5d1cc221f4199c685017e08441ea831906ea0ccc3b587711c3e1c445af453d85fa05f41f090ff03b60fac14d854f0242222436483c9062e19ec29e899b15360dfc2b480cb15b22a9c2c98bc50e6e1e8c58f8151154615cc256855b08b211dc3168e6110fa02d471c453d8a9e05f417e888907c2076c1f5829b0d920f2433d831721fe0f541ba853d065e2c344d480bf029e2084161853704221ba440283308a7b153c0be82fd11120f840ed83eb05361b241e4867b062e1cec3b7873d0f4e1cdc70f83e121fe0dd41ea8e3b158226b4065814f0a7a0cc4316821110f914f6560856908ee14f4374467b87c2076c1f5829b0d920f2418b90ff0c8a191c72e8e6110fa1a1433d80bf04221a9c62b899b153e38ec405870d171240141bf814109622b643618aa70a1a3ce262bc3e121fe0f5462b876b0ee2387c38881e1029e3c3a62bc3d507d63a4c1994c158b0a162456748898a9e222455483e11cf22f1670f8e3b153d22261f090ff1112305405f8e610c5a315c60a83d50b12196471d81251c3a2f147e94c5787aa26b40a78e4715a130561ea842d03c22f160a789ba91130f8487f87371c3e38ec4448ad0964b1bc48494885879a385217ec2fd0602305217ec88502fa2f142a78c57164a0bf453b4b25879a0bf41b783f3164a1e1216ec31905b9315e1f4854f15022a5c1ea831906ea0b7439b876b065e2abc3238e5d0d0a0ccc10882c505221e0462b4bc5910a153c5e28fd91f9a29da7ecc88505fa2f165e28a809fa716240f2853920c13f365498f3b879e40ba5e2c54f152e2afc1ea8e5b0ad63d5c3fb88011572387c3888bc5065e391c4108abd155e05244d184ad0a4a15c427084df1e563cea7d6c3d714e93d5e7f38e7b20f52d4e1c18c73104122160be854f07c222145158a2107aa2d4c523831906ea0b7439b8e3d160620243238e5d0e0e0a447c74b538a9e2214515831907aa288472d837516a522162a78885060229da442c17d07c2309444283751eae3e5609084a29eaf05f472e868507aa0c044c98a891fb238ea738c1571f5939ae32d8659151138e610e80e498f300d407248858de22212612c3ed1cd52d4e16e87f695b3060479a48898ad640cc4d6488582fa1a3e1f683e107fd08d62b5903282fb0c2c11a817d0d1e29742a78a5307aa2b643a187851c291a3e1f78a5d0a9e294c1ea8b5306320fcc3c28e1f0ee61de471c902b06c90c1e612878482fb0c2c18382351426153c529831907c60f54444888521fe261c0a78373192220244058fd90e721db43bb868f03c20cc41b38fcd0182031c0be47d788121f5a1d4d0f307512e2633c86ad1cea2e225eec2891fa60a321c2c38513ed2f3e1ba83190b1a42e442890e7101603bc1488777215a0b925aac9ed023a2a7a586c32f03c2053c4d44235846a0c2c58646778cee1fbe40490b88d13055c34883348bfb17f42e34235846a31e217cc6852011075605081d4852f00f47ca9002846b0c1c17c8a13149e153c52983d5111222143f7836d0736261c0a783191c7a20244058fd90e721c1c3bb86890d1e078414a829706ca0d9c063817704690be617c80c907b20c1c1f1854f05e629dc5ee839b1326053c0f08737164b387c59247ef87c62f72183c3070fde2f3a3ebc05f0fae1fa23f7c7ef060e27642a78a531ce21d145aa47ef860e26f47fe900c860f1fbc1838f5714e506f60de873a860f1fbc2a78fdb152e0c1c5294fdb87ba3f6c817ce711cdf1e1c70ac38507e52d4e1b78a5c8fdf39bc2a783ed0fde2d4c55483d506320dd470a839b1376053c0f087371c3e1dcc16e87790dce0d94549902b8522195481e4e1595520dd470a8aa906320f5453989bb029e078439b873b0ef21dbc15550278b0a413a7e9c039221d2cfe01e8f2e8fdf39bc8138b3f0a9e294c18c856b0d1a0dd47e987ef213a14340a4859a9e6b3c7c8674b3f8a9e2cfc79a502786da0e6c7e9854f204e3cd679a8a9ea04f0db41cd8b3f1fa7153c529898707aa3f4c0a783190d1a3eb2812c60f00ee0d94118828a9cdf39bc50950158bca) (ReplayFast.packedGroup 6 0xa32099c6150412177c2fe86cd0d96171c09986cb0d5a311a61dc58d1c6d04ce83a824b17ee30ec0998c7ea0f717ec58250758d961ab22fec6cd0d9610442fe50698d7a1ae462c44d18bd61b2c36484d0a0cf3a2c60941338cb204ca832c46f0835134626886a09d170ecc6dac3bb0d92322e1fc86f297fb1b2c5fe4c838a0a1aba606d06318b91aae142827705021aac5d54c098d9a1b2c104840f0bd6171a355c6ab0d9a30243388f0d1819302620886cd0aae1b2c1e3854d0a8e08246048b890b8e180c3388c7e98ef19c463a4c098bca17a433986b918ed1aae3668c830cce0b3c60486ab1d162fda355c6b90ce61aac61e8c430d7a30dc03a8c4a8d5736d43ae879f1ab613a435c86730d7a1aac6cb8c5d191601d46424c098d9a1b243398e7f18262bec60450638d7a3042641c671181a19cc35c8c7518f61af462a8075190504ce16b81328b93172c2e48c2aa0c3126c7fc502f87c640ba82ec6390c6e253a0dec151037a316a829c3e11ced413e1bd83f2a08f16441f681fa9f0f009c2e7841c8e9f0acc131874e9efb0d247c340218042095c7be4865804a2192785c05104ae01fa6adc5f71e15353e6a78d5b04a232aa10cc033043140f62b684dc999b19644d74cc58b1e424265ed03d197a33341278cc4a07b40f4133825b1b5140f66d882511b7d3dee0088f7a87f70f841fd503b81be0b1a11bc3df046d40ce31c8a1496730fb459c502f8dde1b72714c56d0a4238a2446c3e5043622327bbd1250c921b347bb502b969a3d540f7501390423d540bd501186322b62807c39721e91e0637c842284530a4c3c090c0844f089c11480070b5a0212629c58718a52c7e2b48b1e855f014c1574881804a220260ac57f18291c6e2b6871a803f00bc00f411f8bb6047a806c3c3000218b41d882c8815f017c0574fe98ade404a7dcc5f11f713e860348fa089b700cc7f4420d841a136a804c3cf2011112e2ed844a81d7003c00380eaa01331cc0f34f9d82b63e72802c5e7084911e673d847881c7003c00380e299af182c2e34c8f8fa2165a092c125191e04a466b4af3890e2bca315cf9b0a050a96152862a9ffb0f9c3714fdb876a0eac1a9413f827e05aa05bc0b707913f661de8b1a8ff712c43fd4fd7896206927e9c4150b8616e435685029f9b0f3c0f34f9d896a3e727e1c5db0bbe0d4a6d3c1750a090dae845836a99873fe41a947df87d61f7a19fc3e5067d32ee6d38cc3049a32ea6d3c26304ae369a7dac3cf07e52c0e1cc816516053e7e06e801c8ff70c743fd4f9d863a3f0a60ecc1d01c92bce2f18af295bb0c741ac49b1806e0d62092c127024a3232289c51d0a26145c4d8434386862b727cac3bd075e0d62733c1930a561412594ce6716520f227c9c5b70b5a1a823adc21b0eb536d612c87e896770d5433c8db5167531860078f9e86630f5439c876d0e0e07a463083309f030044003817083e7161c0c581f290330bd451045c187ba1ce43fc842d103202fc2e048058d22201279ed0c11ce629d279cc68d1f393bbe2b488208da739cc3694b5f8d0a2d7a74ac5d91d293a860e18f031f45315e2f486a28c83315c3208aa898af1a3462b464d804e19323a7c0810e9e3b92727c395041d2cde7278d4c9413282459b4e939f6a28ac1b78a329c9300247244e798012001c08b4e6f9f4a2f8a72ec0390145393e00b80110229391e0a08e458cfe083a71cc58901f22da270ec3d50aca411a5d4cba9214536f682986c499f730a47254c4583163cd21b8c37121192ce62c98b3898730f841f5900e979b2f340bec17d18892f365e6817d212630e266ac3d5179d1d263a4908698af1a2c5514bd38cb229a25e6ce4f02fb092c0be4bc586de29da5e0c3d10da52ea61eb82dc9713181c777474797521d1c3bb831906e62f025b4c65f210d1b561eb86d496bf052419a4b5587a62f3a5a0c6670c192cae73f8f92961b2c34564863914e52c3631a8b2a88470fa42114b038a62166a454c3e9079122262f28648900b0f547388fe68eeb005c0088118866718b419946f586e60d9a322c5af0d4519063488ad48b8318b4163453d9d422082190c3dd17990bf601e8168857b1a0425a820e82fb0bf415e83210a9e28ac1ea817d053614f458187371c3e2da229ec3e90c8e3e3c72e43339f1e0c8a190c2bd148e153c51583d5064240bc519432182fa2c9417e42bd85fa05f42a7853d057a0c841958b41066627b41c2c3cf0b810cce1e683f30f0a1e1c39c8e1f0e860cbc1998aeb1f010cce1f4829b13f6191c72e887d06660b22190c53d057a153c190832b070a2aa454b83dd0b810e162a7832b06420e141e685c19f060fca1c2cfbb157d0cae1ba837b152d0c864f689f7070a282c1ea83f31c8a404215ec17d06420fa417e83ef0a7a153c37b832b057a1bd437b83ef0536170475b82e5047a09dc74086ad1009170610e85c10dee0fbc08886411d1230ec740864486570cac0be82fd0a7a0c841f486f707de153c37a432b82fa0bf429e832107d20cac3ba82c707de222474487cb0511222617e817d0a7a0c841f4832b0c831bdc1f782e30c81201666a812919f50cae37b83ef0536153c75b82e51cfe3a043518e75065609ec5e9432b8a9e37a46de8e1306f60cac54b477582fa0c8417e85c10a7a0fa437b83ef0a9e04444028e8918763a0437a87750c89))) (q (q (ReplayFast.packedGroup 6 0x165c2bc85810af615f4208841510b2230428e8848815715ac42a8813112215ac202840f0f9e1f443e987ab0f721ce43fc8b310e6a1c345a6842d1c82210445a8149006202fc33786850c5a2b6c3c787930a1a14c429187271d32211c45b8897029615ec0bf88b3018621fc06a888d014e02ac4378495072619b4362417f969a052c21680bf0292204c20289bd018221fc37e888d025205fc0df886e917f032c82448499cce212242ac5970af22152448cb5715fe220e36786f08a2f15ac44185990b2e145c2be88be91070f743e887f920ae220c82983011121215620884150b32165c838851d0b0222dc4238e6710a92d5e57f840f0b3e168c5cf8b9d1ca513ce2c188c488530f7c1ff40c381861bf40bf842909e52d1641c854f11352b6e39c87f915b62d325a0ce7b10812cc639c87f9169a131c7204b1d881e10542b68b1d09be2c9e342814916892c7620784152079168620784150e721fe45a68e4102921a14272459d8b4a2ef42d2859d0b422efc7294b158982130c5a24aff881e35f216bc5cb05ae3d623a7c5d10e9d2bb630f862305d5223e513815112e5222602788888fe73ba43f94889804a06bc13380808d57071c5f1466f8b9e19ba2abcd7f09da34f2117c5d1045d134620083f907c61bc2226c56f205d08be15982611dc904ce099822f008e13447ff8349089a10dc223844918120ecc1dd86c90d56322c2ab46ab96c6301c5768c0120c618245f08e371f45155e35e8c70889b155c24d813309a211341178047069230242238c4f0d56314460686010cda31522abc44d0d922222268c44d026608bc2f585470d92154c26887db09c241842ab88898de2317a2abc133045e113426885eb0fb6151c2a984e120c2111c5d586c90d6e1bc464344d1889a08bc223855709a2301a2abc22f088e1134444844d0aad222635c8b0918b1155e2ab8c6a8f2306ec5d3460398d6301c2abc6bb189d1136222822e869f0f7472c8840845f08bc59842af80c6223a117c673055e08bc61e86c90d56126c3788c4a85af1e44785422f82661b343658209082208bc2ab8c1f18c611342f28b27069e171c0168bed0bda180c63382d70fae110457c47d784ae04a40288fd48aaf1b3478684110d9a155c1e3854d0a8e082463b86710bca2e2463f46ab8d9a1b24444466f805a4192157c2af0a1a1aac59882af0a1a2c54157850d0aa6151c26e8b310cde109c0998aff08ae00e43eb86b70bde1b245ba8f970f1e3ba464386f11e9612847d58b8e95ff2bfc5984b098d6e2c2257fcaff055e2c2635e8c0e8faf04cc3ed8347163a17943eb8ca295ff1adc157caff16122cc415786b918050abe5988b0915fe2d0457f82ae96831ae46094b318cde2eaa590c053004606d40404b099612187630e8bbe95ff2eec36586ad164218743048bfb16423d3c30e8b310d5e13a46ad879b1d5a2bfa598c133068e072c1cf4b2182661b2c60d8c5d1e9e31645908b6d1d0e1f6a590c6cb0f922fa43f28b410f1d2c7601c834703923e940b74b0998b21aae2f486aa95ff321c61987e516f11f6e0218fde8d6721d418888348cdf113c35985df02661aac3ed80270cde3d8c6cb8c5d190a11347a98b310ea21e5c0948bf70e3e3c2a3edcbfd185d19be2ef81331ec6177c09986190bf219bc63f46ab82661b2c3648fff0d551ace22986b28faf0f141d990a48d67177c099907b0c311aae18186a08c3b1694306c6c90de117f610187d6845f08242ef85fc826708bc099827504f208241a785e9175618345db44d5a0d2134660786b7180508be1178ba2869f1b34365841119ad08be11786ab026609d47458b08855f0ecc1dd85a507f21aca117c13304f208bc36587c918dd08be099822f1812182415786b90d7a31742688c84855f04cc1178c090c1209d4608422f826609d48338aff026609d411782af1d16321a157c0530266092c36586c90bd213541a782af1fee1c6475686a109721a1a157c2af036a06bc5b68b570fb62dda26ac6cb0d92315a117caff185608bc0d381bb036a06bc60d8b67170a1354766422f95fe30ac2f78053049608bc30e8c20845f1e8438f8081203619cc0118b1d18462d9c1a7822e8c3b13a4099861d185d2bfe09982750c1918763658f788c1b1ae483345c980863fca099c133172d0b463658c6882671aac0998c47160a1b2c3388e7515fd04ce62382d102660144339875d0e3a00843cf8d5b09d21abc36686c91b2e2cc41608ee082670b443ae871d0eb23ab462381330496183430e8f4f0b92014458a8027083a3fdc33886730a36315461b8b7318a12c5661586b718351a1e2e58f588c3b1b2c3648b15086e310c35b8c368c1b1114168875d0e3a1d647568051188e1b34364843d182e008433980271dbe2c8461e84690bca0b0432842d182661b2c3648b15188e18342e4824b00a23d240e182cf0ce61a1c6138027080e070c18082d1049601447a485f104063c2c38c871d1d5a3b7c30e8f58984f1b2c6178e75184d1a1e3338c7a8c3b1a1c2d5845d0c3a345a7a7c6cb0d922c5271bc71716833ba47a78d5a962b0d2462b460d849601447a48c090bd6311c09982830d561b3436586c90ce618343008c75088a120462a86510d6e2c5462b8c7a8c1b302430686031681183660484370c192d0660481c3059e2d02623c13305062eaa099c1330d56) (ReplayFast.packedGroup 6 0x18e452a484d86f2389a425c5ff04fe2f52424c05110c9211e099826504e22b92335c2e30cd520fe0998b92907b09341318ae89073196432d8a86906b12b429084dc906705440f14831801a0b2416280b11d9120b61de83af06a1036600680d91f3d204e69b8cab0352347a3ffc14f111d1f3e00685e516c1004e00680130091000e5f980031ded1eee3dd8caf04ae35723ddc27104b232a23dbc3a507e51ec61e7904e8dfb043c1f78eb68da70fbc81f46b18b2615ea326c2670c99165e2bf859721b61f3a337c3eb1d11048e1ec8c5a801b048c00686638afe431c40787b10abe165a2cec65f01f231922b8c3c50ae1048e2ce81228b871eec28845bf872240222dcc3e1184915ee087857a8b671b4c719457d90f600022b8c133058911be0a480bf03c510563938f910dbd104e1ec82b503cd104609983c507660b12207c1b51a390cd61e88a7486630fa475741bf8ae21392055c45b0ffd006e63981e480331a4469340159fce1edc264400d837e16fc2dc85b30826170c207833111560f3c05588cf001a20e482787870e7207940f0832f0aba02fc06488bb0912191c443400d866222ac05588cf079e06fc2df85b90b66006c00a800d0b8600648278787066a1ce444381e50afa15a445c43358f0e1ce4392849d11750cc6198836d0d622254337889b07aa06fc20a841106320cd461a876a882b225400d800d02d20e6c17d88768823103c20a86850d1a1a44467841111950cc62dc85bf0dfa11bc46783e30d622254337889b037e006c00686630cb60c0417d883910ee15f445d8569066221340b4838b1a5d0cc6337889b037e309442e8e3306320dd419888088dfb1ac437e889488df19bc44d856b0d62225474c87f71c3e11ba358c5b3001a19bc358822d10ee16e400a85c3010a1ab430c86131b9609346dd46b18cde0fac0df85b9003600342e186ad0d623c4c69446b187f20f8c409466f87be1ac443b83951e221ac443b851d0d6221dc33783df072a0fe41db83b5112a2e1c37ec2f511151ac612585b90b66186430985bf0b723cfc3308d8e8a3b0e5420041bf837e213428e814f113514760df81490a3a19bc20784150d3a10462b984e4837f06fc455837b037e2e0c2dc86fd11360e6400a808510ee10440e685c30a561ac46b18257196d1bf637e8410860f0f341838e14904f0c641ba8c44903736b412b8cbe9027233c2d985c311361a8c34683751bcd06fe0df8839082214c4465815711360e5c1808f21112906fe208850d0292204c465815711360e5c87788950a5602740df88cd039e430425381752195204e29884108dfb055c29888ca8afb104c207864701be3a92208c66f029215f4465841102ae226a208c5b90b661044207881310360e6437e481b907205242d985c3081e206a409c1490b66170c20788131072206e5a2854f02ae232c271857d0d45204e04e81d88dfb027430c84568afb103c20a857309bd15de1e88b988a3b232c0a8884c8a2f2fbc6a74285850a08b2091c4a10936204c09188310aee15bc364851c824715f422985770d92126c28b80150dfa048c74d8b06824716fc2dc86610d92145c2b780150826105400c855b0b22045c40d8cb319d6048c67f481b8cb216844594517802a003428b8f190fa5204e00a800d1e3201223e9ce9b0d67312456f40cd819a33a22bbc5bf0b72198405588c90cb215dc35947938b1e140a2bec4a10afa16fc2d9849b0f2619243e9889f115e18d45d688a50b7e16e433086591c1a31d428b47d389360c4c413882d107a20c41e887d19d8229d23c9c57d09421f4432c87928fa3229418988308f2716fc2dc86610d921ace6cf8bb10a2d16860658cf08afb15f42d084008d5703dc63245a18afa16841fc83b90776145a2d0c3b10766145a2bec4110036103c22b84a10b4215f4355858f1fa515f600a8019208e1f4408b86af0d66212c42d8835118215f407b8cfc8d6734f40c0818b107d16861b6839b072e071c0e490470b421f4435786b3109e21c443a881b215621a2359c0150b7202142d9800d045a10443c986b30a1e1f4c6a08db28fa709941268dc08fa3104420a87b98b1e14123c9c31110651dee1f6900a8e4f0fac77846fd801a0064072466f8156233a2d0c40f082a201a2ccc2e3023116061f791148afb05e40c0885a8af70fbc71545778b7e16e43308659176514762df85b90cc2128420880150826105400c85170ab636046cf8591091e045c6824517882610542cf85a30ab513ce0a88d20892b2d045a6447988f21c92202c205040e1c1a061c56b206a2102055c0ab080a030c4658f57168a22441ee856b0d9e16fc2d9801b002a003400c849d117215dc462864908b629d431a87f710022eb45d787111ca62d342bc84bf0ef510162ce84a1092a126c0618405116912562e186cf018616cc3508891162a1a2c6c44405864220ca061c0c30a5a2c720bfc3ef03f5030e05580c3003600540068019080a15c445c889102fe052a237cb6b1189101606185a10297202437440c38296030a0dfc5891189052e05585230a5a052a061c0ab163a030c0a5c4f31199030e2bc84111fa502ae2b580c3029602ac448840f0fa21ce43fc8b31169a10b47208841029202fc342862d1e8a127441988e70a2e0c4c453414b9122052c3e8817f8e721fe4216846f1081052e2b580c38b32)) (q (ReplayFast.packedGroup 6 0x98c0404187800635ec227811f1b163d4c6d040b7816e3aac6bf40b79f8232dc0298d73000635ec13680b700d61ccc7f18d9d1ab217cc2eb842f00561e6c6778ead1da204bc26d40b79a063f0465b80531ae6000c6bd844f1b1602dc215879b0f423ab438f8f53110236847ff8d58816f06ec02980031af6009c245848d024e09b47f790190e321c5c6d08ead1da23ba47ff8c211ab216a43a78187205a12ec42c4003849a000c2238d928007000c05b819d1b42111405740b78006111424184811b1633bc6cb80b71ab209ac34981a7036210e469e40b7816e0d846b140b7800617c412f8239016e1c6438b8ed11dd2121c20f8445086e120c2408d8b1afe33bc6cb8f4b042a34f42e48d58890f000c0ce8da10d6e362c2698ff908d902de05b846d80be356221cc045083e03b205bc02119de120c001819d1ff202dc6d042399ae6183c03b8003087233bc11c84371afe014c43583611ab108e66b1828d10ba35647ff823888d734f44468d02887310e46b94361800617ac17183611ae510e60018483033a08e21b0c44517450b8e13a87da85bf2dcc6cb40b789a602be35b8d8a805f017c6b1401f823207d405b4003888e364c0018d590ce236741b085eb088e364c24084450c3e362c32486b71b4a1b5c6d040038006340c22384490046365c65b805f1ac6364c00f8d7f00a621ac3388cef1b3a02c40978598803f017c6b18d93015e182c1718f30800709340018d5900be358c2238d9304ca34a4017804d0d0621ac21c871919de365c76885e3090e2bcc26b801f0552368416f80ae8873111c011c6731b25000e6948003004609321b0c6731b2d000e001824d889232da001c4471b2634a40938271049a06d40d48d731a7a000c6b187c50eba1c74785400384ea3fc40378241010a35fc16785ed0c0a000c2478d9c849b09c41b08d63049a35fc755843904ea2e746c5424d84e20d846b181270ce63f446cb872b1b3908e635c8da0815f19c46ce405f815e32dc02f84411afd02be0578d9300be070e21f8d7e815f017c6bf8673015e19c46cb82cf0a323672057c051049a070c3ab8bbc80bf02bc02f810388a632da02fc0af0bee017c012810319de00ac09487d70ba221241678d970cca3672081c025015e09342238d7b0bae040c38b874d0f1e1a0c77287f51a060aa42348bb0820717dc02f87571e9208e477f8d9c815f017c6c985cd020632dc01580ae8207364c338824d0206142c3a687530eae3ba43ca87c51bfa356c22485831af6287c0c3846d08d6421c253877c8207364c057ccef0b9a17dc02f824d176632dc0128bbd0eae040c0e18d03059e04bc058811900d234f43f980af01012ef601285cd0e2e1d3403f830b1dc92ece2e6824d17661d343c786731b2e36942248d7b0066012c0c38217055212e43488f471b412ece3ab8f5b0f8a340a424c8491e06223a5d8c12f01d12e8e35e8d8a973b1af46b94b99804e3dc25c9c00b000e06825c7c1dd10d240325c4cd2d0352332a15cc1330571233e29288ce911715cc44548338aca20ca010c05100412e161b99010911f014444742af806e0aba443c521110d20d62b688348b9307142e442198bae0862142c5df05092de60998bc295cb04cc5724b7782662f425bac13317b502be12680ae965b30b45964b6d8b1243c25b3c3e31fd12d8e12c8fb896c30ed47ec487986fe412a19bc133066d00ae015887888971764225434382660d0a5abc4b109bd22a636488a8941f283c1f9432d80560cb47724b538ad240225a2c3d5065d2d0639f8e3c96730f3c2b481e49663196c58b4b158d0a2c52597c3cf165d2c7621b9090941f1e143a18e1f16390ad65078ce9056a0acc66f4b2f98fa0fca594c5150d850afe1e782be963b218477c8e32962b05247144b079cbe3852574c65f0202437a40dcae910352bfe08782e495d3098c1268cc895b7329c6ae82511aa12a1e0ba8f6494ab0f545a94a0f856a0ac46a946f586321bd24dec095043a0a1a467c69d1f89233682e89130c6a2472465c2eb10e20b92464c00f000e0392462c3ed21f923060c58e42903b20740f748bb84ee2f5245cc5690196402245bc3ef0f9922d61f7810f03ed22ce22d872f0f4e1c3c0958473092601dc20b842708ad22be2ed8eb089931a4426448ab8722433c39f8fb4914f411c44687c28f9f0a6c1728e610f9e0b0a00dc3cf003522962708a0f09b9227e10d829b0c5a385a44dc59103f9225e04d81d8912b0f3c1c882bf98e6316a00ac56502ae005215cc2b9057e0f223ccc5f718421e647854891812e023400e488f84ae3d222ccc06b0b312236058803d0019222e34e8e208ca31804757861f02e50b7e16f861f0d2a1942341c04d0d050d863e28f0306c100165a680050859221e2c78f9881cf04bc073487f80822bcc21285e70dc500360068e2c90f7003459c4877801a2ca2166c00d059921d60068b2e841b00341064871801a2d8216fc00d05bd0666006819890df003475c469b801a1a6a434c00d217d21960068f148c77003431d4173801a05ca2e3c00d0b8d0076006801c80f7013c0d7807a90bb0144133802510ba0dfc040485d8b9a3e9c38c485b8de22f32142c0390509216620d91070839136e01e84da90ab15342a982d119051a8e36585470d92154c35186530bce137a427c84f0c6e18d4528484f953a) (ReplayFast.packedGroup 6 0xc3c184890712320a6c05689350436395c05f83e510fa18b45a9834f1296191c4af40ad8b1a0f3418c8e6307e6207432b86590f0a06243a1877910c202b4082872d0531030e061857f0abe1034205911f191d0ace1e7818b0b0e2072138c14f071639420ccc3ed0b2606643bd41ff8b26039c0ff426d816207445b280350039087e387880d16d5030e061821f118506660cc81fa8217042c083801c84cf08cc1b4425b8ade1bbc2d342558ff21ce45a68b151c8101d62c7807481871284061882f0b12099a061c49b0186087c12d88b0802b1a4400a424d8d5e000a10fce3b0f5e0932061c26d04aa231410f84a11076101c205849b018620aa12ac255043e128440b426d843e1284412424d8b12093210fc255093609c410f879d0c5a231442988570b1209b213fc52d0b4d087e204840b113a228c2c48659043e1242138c4070812102c13888ad113a09fc4514271881a10242058271056622f42c48659092215ac3be42b3880e102420582b30f8603bc2b480cb08e61e8c3d5858909250ace20384090816217c13fc5670c6a19642c48471056e1242138c4070816231c06188b084b7101c2058b7f0ad222fa12ac2550816126c25088b104b620aa137c65918c9095612a84a1105e1634204840b04dd099e204840b105e099c71d426f9c62099e32c906e84ab1634204840b04ce0954249821f8f5a15a410f426781ee095612a831311461bbc133426d881a102c2b480cb1fc9095612a858d081a102c2b587310fdd099e20384091b0210dc6be425f813a074212ac255118d096e32c86aa84ab128408e883a849b102420586590921030e31a80c2847303fc0ff422f807e007210fc40b081a1cc210ac37b06fe0dd44cb420b8ade1b8a104c03d0cf605aa101c25704c636ba0e5c3b51cd1070e0968b4e80fb01f45c7419980fa22320c3c07d112105ce03e865082df01f4453413980fa20c206cc07d01b1003603e800c823f01f443d410380fa0b3207fc07d10e9039e03e8198818b01f443740b780fa1a6a057c07d10d1029603e863a813f01f40b9408380fa171a00ec07d0039020604f825704c6341a03ec5bb0b8a01f203fc635069d01f6356800280eb12b4290850680bf0fbc454404f843e21f2026c7c10086138a025ccb904ae3592017ceab0c55009e86785151b79008e02a80a70e09008601f8f1a8007013c6b180211b2619c46ce86050046365c30f866b0042364c0268d8b087a35fc2f78da50b4a008c0018d7b009632dc013802f1a061a0c09387190e2e3bdc7568ee9091a122c3438edf184211a42b084a709463f94029c0bf0269008e0108022809b00846c986711b3a013c6b1804b196e014c6cb805f009a4084681405f8042364c35b8da10d7a35cc0278d63009632dc01780031af63e14694805f1ab217a4171405f804e0acc3a7851b10cd014e0108003009614345ec404f8042364c3388d9d009e35fc33982de809f017c6ac804b196e00846c986731b2e013c094812719de340c01f82c1090a039a027c0211b26012c65b80031af6009c21384570ce6365c6d280751b421ae46b985a505ae1e6425c84c709d234a40e58534809700846c986710ce636746cb8da50c3e11446c586b71b42178436b8afa805f00846c9827104ca09bc65b8d591ae6100c6d080211b261144057402b8dae0222010c103009635cc0158d63004200bc6ac85df0506223c7768d9c804300ac6b1846d0eba1c743ac8ead0056358c0258d73000635ec7f082831a521f946d08f7d004233ba025c02b1ac601440018d7b004e096c0178d5900961d643ae8ead0e3a1e7c43980811b16069c0da81af1a5234f409d84430eaa35fc6d08d5b1bfa174c2c1841b1eb2116c2b084bd0b85012e0158d6304b601440018d7b004e012c3c787971dd21c7c439808100fe362c0d381af0242013c69e84431afe356c2748fa08097070c0178d590056358c12d8051000635ec0138bb917760d7c3f48d3d059e012c3d0871f10e62c84040807f1b1634a40d38121008604ec3aa8da10ba63d6425c816f067a0d3400f804f824e340a00fc069003e2cda025c02b1ac6096c1ae87e9059e0d7c0178d591ab637f40258d970cca3012025c58300a2000c6bd80270406173c7c3841b094e158422d804b0efe1c64754887309e1012e22d85831a7a08240018d7b080e129c20c85610efe3aa427888151a52012c0218701014a03fc0068d02809712ac09c8540805f00bc015c07d1a52000c6bd804f04f235642eb827f196e09f46b9824b041610fc6bf8053005633bc04187191da2012a041c0031af6009c341888908d5012e0018d7b009e09e46ac85d704fe32dc21f8d7f00a600ac677802704fa35cc125822f0096365c15484851eda2ec46ce82551a0501f60018d7b009e09fc65b827d1ae609e46ac824b01061d4c38e8b210385013e03e8d591f8232dc0018d7b009e34a4131843f1afe014c32680c5023e35ca03ec07d1f8232dc0938d0300d63f8a041c267010501f605b8fc1196e000c6bd804f1a5200c421f8d7f00a601f438c8ead0fca36842ed8750823f047c6d040b79f8232dc0278d29036a06a46b98ed91a79013e02785ff000635ec2298cb7089e10fc6c58d7f0aae014c76c8d7304da40646878da0809f02dc7f08d590206000c6bd80331db234f402781870f2e1c7c2278d8b0362))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc27788cb03c6104c23989b9058a267420b84bf069220d44da442f8c2210ba205c99505ae26ba002c13700090e3e1848982820b04141c789a9133e102c18988da8817411417f898e871f0e3c3f4840b0c6a159c18987170612200c46982ff061e2d441a7871311aa234405f8e9d0a150e3e082838f134a26ec82282ff13290e3e08290850fee387c71d89a1210a200c38987f71c3e38ec3ed863516a202fc23c8fb505fe1fcc4c3838f1d3a264a3f9d04513211f6e4d0888505fe266c822898a820b04143ed47e9934a0c4c470440b86422362082c10512d625c431a847916a20d3c4b282ff061e02fc79489671d3a258a082c40b0fd2269408282ff017e034c4ca89890536395c187897c8fd31f944d08e311ce64212205c58d081626944ce8ccd079e2c1a205c7e5132e26842058fac8fcb159c5a487168fb726ac4cf896d0b1a0a623ebc14f02a22a62355d0cf0302432a288c1810a21189e355862685f30b1417c86e28fa70ef41d7835484eb043c1f683e105361b7c79287270f8a3a0473f887104ea21f23e2c10f1d8622d2324c659162d187e75b80af07d23a043e745c9a1b61e8a2e1c6df07c20a6c33d85c31d4617241cf864904ea187c33747af917604d23d6c39517951e7e06988e482130424086801c8f331d7c1454797968e30fc316864300022bbc58780af021a232a133ce5b13320f7c70d83f912ee0db4133478f8f3e10223bfc6670de2367a314c62908cd1df631a863913111d7631a863913b51d664bc815712e518a631483c88eaf19644ef4513800e144a355c3130d5509c61ea82708eab0f94864474f89d209320e1c06103851a4e09086928cf71b7c14d83eb201a0f8433d474d88222b8a3a4c37f16511cce0d387fe8e5b04843e9471f86f23ed238ec3e7016e1b7238bc635178112ae25587308e131c9452c47058cd2269a380c13700450a7e14e829f08cd1b5606989108d8f02bc72b46b98cb6248a355c3010616292a152c46505491a1e2918f428ce30004343900c8ca343dc328462b8ce21eea26fc62b09be028a328cbff0ca11236722848c8c9b1b2416182c5016a1b6c2ad44079e564472079c64d0a1103c607980f1080d144e005821d0a25008614d83e100411a6e36d863f20611a660348ebc8d27000404986878c5a2922341c691140d19f607c89c6818b03140ec467b86860b0a338ce5d1dcd19ae32c89908ccb3d540f146218172188232ec3ed0e520e7c1fc46578b623a1a328cba503fd182e291860a8c9b12cc356463b8c0e3da22abc573095a447426e813b0dae155a26fc03b006e137a315c06300ce4242305c0a50862185422b45f78436121a2f7cd01024e32d21adc35b119217ba2f9c509096639d2010cea300420b122e7c0f50b9d17c600b800b0eea07fa2f7c67b033517ae0ec819d08ad16ee2aa85ba8bcb00ec80245e385360f8484f8ea28347068c64b8cab037232b22e9c5ad1ed50af62aa82bc8ba30fac14d83e11d46170c57686488b9f03dc54545cd83ba3b3a2e4cd43058d171e10d8b351cad17164238af888730fac1f08f250e4e10e47408e7f1dba3c1221cc3eb0536091c79280110871170e16485e505850af62a982bd079116ee25982bd1696020a2d5ce910da916a62b988ce8b0f16a42c389f28b5303dc07c89dc8b33057c75a4071895a140c0388f428b2f052477a458781ea29f202fc29b00bd15fe06284e08aef0e7410a8b8280e701cc46e814f1265157e1ce82151ad1155e16482c7008621922a0c0691d7514d607a80f71509146605c84668a27083c2db80848a1715dc1b788d689e324ac334895689c7405c023845684730fbc11c42ed802e12d4818408b8732086c04582ec891f065424744db823a2aaa26bc4670b7a16d435644d38b260fbc71581fb032e03fa264c52b16b9131e1be908e8947065484d44939c7623ba247c18f0039123643283c8891701b400e4487905a425c1ab44858436395c16386d71669120e2c68370890317e417444718a262b4c4db446d8d221b1a235c0f70b162bac32c874882a7146c0a944458cfa050c25b44438c8618fc04144238846128a21ecf830f6110e6740820e88570c641ba88048837407c7428edb0bfe19ba209c3d503cd069603181a4881b232478b440b9ce638c2061c61307121b1a011c0c30045001606180048813030c2d5440781861c22201c0c30e01033607480cc879b111c26e4369836234fa1b0c6551cc5087e10f8e3886370e5418d435f86f22c021aed0f7048201bc3f842d987de22dc0fd818d01fd0b5e2c5865d02021d2434c415382a61322056c0ad0b12254a056c0ad11e60b5c4ae82d9118a25041e78953069b196416fc37b1cc50b664af82d90532250216cc95f05ae257416c895307c20b7c4938e77067b202471d42df92a60f745b588090ff229d424d894a85b3257c48c8e4b0fee387c71d895285af157c2cb8952856f1ce43fc82b6815b02b4493866912a50ade06183dd0ad62d340f38a75026e00a47e7429987a21ba439f904e815b0a6449a82b712820dbc0564299856e250414c830912310a6615b894105320c3c48342b785ae257c83986ef056e257216bcc3912320b3630d856b0e6e1fdc2098840856f157c16c895285330f9414d821b1cae21f405f862d16a2257c323894b020a3ef44a041058ad23d9c7e640ad859e) (q (ReplayFast.packedGroup 6 0xbec540433d94660c1452e42e1819a00fc1708361099627dc1f4809b0df242e4404880b0eda1ddc754833d157a171c54b832b07aa0c642e18367157205d42b985250dba2d7c0e84361819a00fc540865b06c227dc3338ab50df241b470880ef222e1aba1b0c0cd15020b5c55a42e194ba18e41b08a8105c215a42e889f70b022af455a865921ae1e0c37245d18ad20b8452e8639217220243d28b2286c30bd452e40cd807e17441b080cd09961ec43c285db9c3e3b8a1b0c5db06c2187e2c0824c8bb70484167837b0045174637c82ff0cce2bc454442db83c60c64102c2db06c9008e2c683cf1f6a398c3c38659080a008a09bc58d079e0dbc73283cf110a0dbc18c87870046081438340238b1a0f3c2b48fb52012207400d878501a204dc3a1802303e1171e7ce808a819b0f3c2c680cc86c30c244ec40cd819a0dec1b045c387aa1a22285c3d51c3a1a4473844f9a232343a19ec8c118a60cf2277c8b507de043c0c681910f8a02bc81b44cb916a0fbc087818d0322187a17cc3e905f1022e14d808a898b162c0808b68897f184c26244b7861e04d404d8a1288df056c0b0801c8117022c363440d93b2079c50043a7874e0bd40f38a88874f29a416b8a4e871f0c3c17f8a20869b0edc1da8399170d0cf655c878d152d01ee201871900f50b860698a5c85670dec1594015894e143c00a4207840a081c3bc42d386ea2ea2155c6590b650a1622d826e84f3439c18c82aa842b0dd40f1831920f907f61d382e0820b15b427040cd8b1a0dec42886e901de202c40882e90eee1c4c11887b706c9017610d8e570b8e2c9c416403f807e26a402e88df0a9e266c5a287371c3e3c3a03ec05d11be0c2c4c3405d80ba00fc4d4807d135a116c4d6865918ca03bc3bd874f136d01f601f80cd00ba26a44b78105130e07f41f5829b178e08542a4807d0afa08ec2e88750842b22a4001867f0f9107f608289870b1a15a41f189931c6a202440787390e96218417d82d312f6078c4cd851d072a04e20f3c5690c72034c392903921ad078e1ea90e6820b18e40824139890a11bc2fb41058ad2078a02ec03f13460f3c4d6804f8b120d3201fc0cd007e013c37784ee809f1bbc839403f807e013c02e898105ea263202ec04f06120bfc4bf404f809e267c4c086390ad21c94069873d0f4e435c4d0404f871e013c3d883cf0f0a1e1c3a18e1f0e7215a43928b3903ce00a419e404f86120c4c469403f807e1284082403f819a12fc250856f0b3e16940278453087e111c2e8803f0c3217ec001403f85360fa436486150ce2017445b83ef022222a401f869b0d02110a02ec3e90ade04e431f866100ba0a0c13e8ed3081a0ba202ec63f0ade0fa436481fd050e0ba41608ef31a9a01720fec671047609e42e18ed3081a1c1209cc3e90dc603fe7b48002809f16942cf84a10ade013c1d0866b0d920fa414d867107421b8c2658e611f1e176c19f88c90e762f2460e869708ae02d4755855b0c5612dc27c8214809f167c250829b07d21b24338804f116e07f41f78111115207ec0a0813901fe1a6c04c821d0d020a2c11e8442809f1694250829b07d2142c36b804f081a395c142455f97ea000a027c3e90a161b5c31f8671009e16942cf829b0ade1b243b0870516e60ba411e8eb30106157c259864d0d351d8633885c306b601bc0478e57073a0a32382c24d0a0a14242598e751da9142e43e821b0a1519ae36b87c68bb70fa43718f5f1f1d00fe14d887d1cc200fc13c85da89970fa437184cb10fe3fe416544cb8d9210847af84cb1f921f9c163433f867e3e3a2edcf1b05c917461f486430bb61b8a027c3e90c86013a2e1c19f0336163c176455f84360a161ce87c6842b25d41bd8d7280bb092c14d83e91cc20b0c72b86d7050a0a0c10a855f00ba35c46b38b991955142e1ce82151ada19cc6b544ef8cce13bc6cf44bf819a15bc25f8527049912fe2d3858f04990b8e3b08b38820b04144c6831311a9041617f830111b1033608280cd0de1078e06987250e7a1e9c86b89ac820b03344d489bb0c6a3c740668bcd020a1a3c4b789bb135230e425f40cd820a078c066898309420c2c46d40cd820a03340f1864f0a1618d4171450b8c6a421423c8b5101a21fdc40087431c3e1c445a6833d12fe2dac4c2433d90860484167904512ca3d944308e310e010b8e0748ce90196034c46941e3819a078c17188db067a0c044c7433d87c239dc19e89a685c703340f182e30a16421461a87f68a170c8446a44ef8cb619aa171c0cd0c6a2d4405f85c284cf0b8c16241e3819a078c277898f0e0a25b41f69047134e05d45b5880910161fe43bb826689df411461c896c83c703340f184ef210a1fdc70f87ab1c7a259c3e1899101de162485844ef819a078c09084bf8b1a18d41ee908516a23cf43fb880101a221143a18e1f0e223d944308e3105731c045a641e38c6a00041f083eb0536411436f836d18720f748428b510ffa02fc3b78ea30cf60b0c4b4821105721a3473e40cd9356078c32789890efa12fc06688e0897f12fc17a8994897f0fac8228971060a25f470d8b551339078e4d581e312e21f0c4d78ccd081703bc83641e39356078c2054415882a3c920f1c3eb05361dc43d1873707c23c442c689ab0ad226bc666845b1c62389458b8809101a03bc398870f1e4a17442488e7f1d02) (ReplayFast.packedGroup 6 0xa7c2ad400d893a01ec06683e9007e0034347904321260ffc20083b7072e0ccc19e400d80f6033401f800d21de0e5c70c83b5076e0fb41a6870b0cce035c70b8ff91cd61b9c081823d1399040e405870d06fa184c17d90811ba21b142608a8c81af18b4191832b13c5003603d83e9019a00fc00680db0282035c14d83eb21fe0b1411685ad1cfe2c6a06bc14100f6036c06b80bf07d208540a2911102061fc40fd80ef025a43dc2a186e31f92080a0a2c32d1cd61b9c40487390b1a08f4309837d214e1a143718573028a29dc70e8a8c828b16341b88144842b01ec1cd85b91cd61b9c405880d0eee1c3c10a89fb140227b44f18589210e0dd416d42159cd6199c10a82291add08562c68e6b0dce202c3bb8215028b2a6c16b8a9e828301ec06b83e90d9218b415d82c100020a1c15c83eb21fe22a421c810d025a02bc0a285cd02821a6c0e8859509ea000a143c0db01ae0a1c19e81030fe203bc09690f704071ca435786671cd606641018cd2867b0cac196ca01139a27b44f1858906e10cae735823d1c66184c3f042878736026c143828f0bfe3afc22782df80de075a006c07b07d2033401f900d05be01ec1f480cd007e00347d882c907360a44068832313c629dc2c681e2801b033401f86db0dae0344735807b0c5a0fa40068a8313c62a2453b858d20da078c0778291026a0b0c04d9014801b39ac03d83e90d920934006832385c20bec11ec23d03310036806839b013639b409a83b7058614ac10e859b03ae00340c780b902e212b42ad857909fe43046ea87e085c30bec4e640cd80f61e0406642df85360fac87f85e3058622a40058513041e3a0433742958b0a144213cc6251e0908f65108101147908ae1f58bce84530dd453b41999cd628e48368a3c832336f471d418d8a3611b20c4c58d21cd033e077877a80fb062c78f86e480f70b7c03d807d14ba034403d80fb00fa01ec16f8a5d14d219644c383ed0242293c333824d0ef6041c08f80cf14a6386c5098651030708cc6af40cf8ef603bc32c858907aa053c6928199008601146758d551af2175c873837120da0a54196407d819e01f403d83ed1c36093435884b681bb2a241198a3c819f01ec07d846880fb01ec03e80cf01a31ca412640cf80f601f40d382df019a2a5c068810f0af622d42bc81750322063455a80d906321964376903710163a4c747407d80f603ec067807d00f6199c126877b020e047c06e83231cd633ac15682f5151216240f141378726048e309802680fb01ec03e80fb8d62093203ec07d00f6033c1f6824d1cd6164c37381fb101605d43bb86f50645033e1ce80ce81a30b7c54086f91715033e16f89a3152e0e2c5c1407b80f60b7c52e812301a243bc06740d180f6294c16f8a5d13b203441f58cd481a301ec067c0d113b101ee03d82e102460b7c4fb90ef05ea278a03dc2e102460b7c03d90ef019e0c1451940cf8732026c0d390ef019a15d437c83770c7a1c7411e8851051a03bc240407b85c2048c234839700f616341d3857507b2033c11586850b1a3d7440c40cf862e0c7c1148c41144101ee09182e108d20e5c090824b01360f641268667067a39ac13c8b171966186c00188510312060c39b813701f601ec0a480ce85c3048c16f82e113ee0f8c17a89e321fe0c144e642e182460b8419583e307d643fc5aa830514550cae0d382df019a2a5c1958ab50b160f4c2ba86f903c638c45e7880907561db436e868510d90b8617084b7860a2062170c12308d20e6c191866706ea09e67358d6e8247048c77540d181a2293a091c279096e0b84126896f140238ec40487390246132c5024279896e27b41e9896f0716053c50085891c7620243b68278896f127425b44bf86fa12fa25bc78b00f911c63a38a7688d30b7c17a8a80881b0e9438a43a7874e11a217cc51508e10b8620689fa85bf0b841848a6309de0b7c25b898705f21c7a25bc10f116a06440c680d9096d0b7e18483cf13b216345e982de89df0c2417f8a4e89971a7476b421384262732234c2f515050dde1f38c6c81f703f407d8a88867b0bd4449432385ea29da17cc73f19210b861f88469019a0b842b480d30b7d0b861f886f908d203341c88569057e2954536878d14a5073e2b48a5482b71db4383829105f104de0e784f703b103463348a68819b0334557803f01a227ec09b82b905fe2a0a09bc30914c503460668aaf007e2fc4563830914c60f3c17f8a8301a20dbc1bb8a9b0b8e28e2068c58d1cc6196456040cf819e0782066c03f019a034455f83dd14ea1fdc70f813713ee1ed479e8a810b02433c55e4137819a034455f83dd0c6a159c2fa85b281a3033401f80d1026e056c15c8a0b0ace1c5c2ed87f685730a6c277415b82b6159c38b87f71c3e38ec1848a6882b70c245394137819a04dc2b387170fee387c71d82ff151104de17f8a9281a3033401f80d102b604dc3f2830f148d04de09b808b8732022a09bc1370c6a0cac1a74137859e048409b8bf11552171c56b40d1819a03420adc6f70c9e2c346cc408b8116056c3aa40d1879e15a42c6812105fe2a4c44986350e2e2d442d987f71002034432c87430e223d9415c81f0819b00fc06682e1067a0d8426589f70b1a0a6c1f48a330df2184c1be90b9214e202c342870d0dba0c8c36285730c862ae461884c11bd63d8c6f643619466))) (q (q (ReplayFast.packedGroup 6 0x2a4a392c66315911c8e33189428e3b198c56047198cc6253228fc6630a3d1c5e33189588e2b198c50247098cc626ca382c66315711bfe3318ad48ddb198c53846eb8cc62b3a371c66315791b763318ad68db7198c4fd46d38cc627b2363c66313ed1b1633188f48d73198c4d146ab8cc62afa34dc663155d1a5e33188988d13198c52946838cc62a6a340c663126d19fe331899a8cd7198c551465d8cc62a9a328c663152d19363318aa88c87198c4db463d8cc626ea317c663123518ae3318a728c37198c4ec45f78cc629a22fac66314c5178e3318a5c8bb7198c53645d18cc625ea2e7c663145517363318a208b8f198c50945c38cc627322ddc663146516b63318a468b33198c51c45958cc624222bfc66315a115de3318aca8acf198c51e45578cc625522a7c66311bd152e33189608a87198c541452b8cc62a22291c6631501147633189ac8a27198c50045118cc62a7a27fc663141513d612a87ee89df059434e84e08997032c55844c18a66075a25bc5a508ad0996132826315f1126677e80731a69121e2968ff886d332e41b48d8c816302c40968c788447203c3a5880d0e1e162c080865f2142088c24c44818cc6128455f44718d961b34041446d8192032c50844698bbe3a0a193c3ab1f5d0556331854e81ab198c4f189ed05a6282a054c56b07a23ed48048b2f069e1e143c3862f0c6a1ce45a68155064e1de405480d50e460bfc37f40db81b607ba22ac6631dc5113e22789eb0d1627ba227c68d0d0510e665a8d911b123a846b0440f881e3754704440f8d0a37546f886bb1bb90f4e1e98a430d1a289a1e9c68b0d2228b21d3c663125223d43348954871f109c28243778cc62f3203ec65900f90b662c882d886e330a436843638c6e18d453042dd86ea0b720bec66302f907de3318ab482271a141f781f703f60444089854b0a8615fa19fc65b067d0d8606f8ea2869b047455043499c7625421a3cef516be3b5a19fc65914f903e647b80f913c901562e78054867b0c4c184891681f303e407a8a02866f032c52b405580aa24aa199c30106160c44506432d87da40720f4c7f90e720f7442081e90c5a02fc7d8432b8c2637ca191cf8311090c1e0c981d08447109c6d3404d844601320c6c38b03190be62c286aa85db161486a405f83b6017a175c66314ed0b86291855685b7077417642d5838a3aea029c0ef00a504c60988bd68583196c3ab42bf99463ea40ec42bb82e2077479942b78e122aaa151c30712210a7e31c90d6853b196435c4295871242020b0c161012e0762145ce7320a90a1e378904283ab14ac0ea42698142075a12ec0051ec9094e06580c913a908fe755823f0109093e295824c809b0d2402642418962166211fc6090a1108f6291824c847738ec4e34039807226c211cc659156508a615182ea842b185430b8082842719cc6ca40f381e614120ccc3df0f59065e2078ca483231b3c32d877e80ab040407a8956800b015400281e4828b161c49041418b6e3f1a08fc0cb01922942085c3e5073217da07ec37d2165039e1ca835481bb0dfc3614035806a3cba062c5250189036e07e8055056d035e06b80db04d2093c6e240db9b6e09746d440d79bb236c41298dbe815f361465881b71a4501ee6908d190362325a00dc21313b1003624e807b07d21b2406b80e703b6003414d86d3021e0fbc02f8b0f0f9e0b945a380db015e181411d806f088608e419f85431ff9003607381db01ae00340d3807b07d2006c1f6868f07f20504333836d1cd6047c1ae80dd0d3a3d7c19b8359077a0c7416180db1116042c35781451b9e0b5468a40dd86ba39ac33380dd1abd047e03d83e90036039c1f683f906da035c00681a70d1e05040ed86c9068a0d1c14e81911ebe057c0b382bb0216047c09a81850fe106467358667034e3dec12080dd1b56065c13282631b8e331c01b84551b86047c0c841979cd629040cb82150331037673580dd0b121bac405870d04522a3451086130a361b12114c23305aa066210ac0ef0ef629120cbc2950f7a1b9200dc10701ae1be43c6807b043600340d38bdf032e07045578ab90ad2054400d41c196821c7a00dc01b157238f428d880910161ce439a87770e1a316c0e086c5074a40920cbca81057e2a32073c0d700f60fa436480e7032e0a6c79083eb0f2d065e06b80e7042a14740cb800c842b01ec07380d7001a069c0a081978f160b844f1414187d2086c1ca8485090e036c0cb831d0281065e1ca8b87076e386a0a0c14102d5039e06b800d034e2f7c37c878d01ce1e2c00641419ebe1a74242881f015e0c7c0438443047e42f2083c38f06c1039e4fb82bf1409035e03d80d701ce0a6c0ed86d300be22d47408fb281cf0034083800d0e8e27ec5008569028238ea06bc0d7001a039c54d8a771c7a0dfc4058777020e2a7c14280ef0ef62a9c16a8b90820f1e2c4f640e780f6035c00683e90d920dcc10a822903b60fb434785930ef619740fd8c2d020e05d40cb80e7015e087404882c70586190c34d82910b761854145823107aa0c641b1422986e608a423889e284530f5416e87470e6e3bbc4fd4215801a08545c28a90842b3054374880b101a1ddc3878b85158e2b3c41c82db210d080e5c986a48323069c17c41459522288454485150c2606420a0cbeb1041040e003816881af00340d38576819b) (ReplayFast.packedGroup 6 0x48e06780270d020f5434086c504560e9a089c027015a2fc436240fd8df2009c36280fd1106152c1f1878b0b1a2fc417d90c10cb621442a780ad0b2a20244058b1707361ce43bb81130d0216a438b856502460f6409c862e824715940ba90c110121ce417d8595073607940a481d482270f5418c8375040a062207ec0270d8a1d541f5878b19aa153c8778680804f009c067c723079e1c041c9402785ca0fb43748809101620343b687f90e1a1f8c01380ad0e52155c2a7865906fe03f42ca80cf0e2e054428d81130d8617c433386910d020e546e98de31a5e13dc7bd816b1f123202067c7290a9e033c34282711c821a0434e854a82270dfc28d8fbd0d861a4434040cf8aae3b5c38c80cf050903f61bf865901fa184c840851b0d0a1c5c76b8719210a152c33a83e30ae6434a013c2e50dd2202c386877707da13a435782a70eaa009c5c084d10d020db41cd801506323cd42ca871702ea0a542988112804f13a42a787b506fe21e45c8874903020f7c0918027062e08c434285950c1e0e541468d47030a0d52153c4e905ca1ba4405870d0eee0fb40ed82cf0cb60bec2ca84990a9e1ed41bf88790e9206041ef83951bc6304418b86851a8e0f2440f8c61054d126617d85950b720bd431744898d3a3e52214c52903a10f6e1e883db0bc50e4e3918efb05cb16242ab42a181760f2213cc53d04e102f6150911b017a0b9473f8e8104f10e2e1cd889687130e4c1c583890ba10e4e2e783930cfd10365bc825715c90ec60a7815115490e0661d8e3086d713fc11a876e86c70d8c8198a3a86c718dc31a8a1086bb043c27f40a5814a0b1a19bc0c9066d0b1e41a80451c510ae61ca835085573e342d342758ca605b424c41b58a42221c72390908353054433541838986147a0a3c6fb021f060c006810f0cc6051a087c1a904ea06d408785f71c7620243fc83350555043e13a83ef021e06a437e82b9053639fc7408aff10e21814163432d8cfe0e042e842c78ad60b1c05f80df0b7e00fa163c7af058d09d60c181a903ee38ec40487f9210a127434d41b5861206a472587f71c3e060c71d81f68353060c00686ab036a00340c186ab0d621b740d482b9061218aa0d4c00d0d5622ac31e4183801a06a42bf83ed032e193471d880b0eee060c37890430c7a1bd45c28175065a1b720c1c00d03520fb40cb864d06320f542bf8e3b10121c1c14886590b5a1f14333873506ba060a0d4c1a904e902ae2b580d3015509d61f6800d032e0d8c13a857b0d6222d42fb86ed0d1215e40ba865906320f74813836b052208c457f43638d9e1bc434783dd035217dc3a885891e7a0aae24e85f48353045c0d482f50a5506a63588cfb0dd500a61ee81a90051008e17f8022805316342b4863507ba0aac014435f8a4614ac39a874f07a2162c1af41478cce051a16fcd871ade06ec659427f9a76361c0d98d6e827b067409e87fb198509762768d488353163479e407b80f609740d481b71a71097665681ad193902ae31a80ab210909663318e06844b16ec17f85cc819b0f0c06640e38a36038a106c895007d08062c7852904b5070e12e830f060a178a0dfc6ab036b0bfc39a41978de210a20acc1590ea20bfc2f1415985ea0c2429141478dee367a097c2fb05ea171a08bcec11c95043627e84d70ab5038e1bf80e2805318d401441098c56003431740e38d1603745a1840d0fd503862b6827e81b3063c0ae814681272f5416f808480db0d8c537406b99b633cc0dc8cf480c3204c64e81b51a31015e02b8197037606e464a4057994235140db8d1a80931d744ea863713f9004e466879d0e3218e4317400181de076c0ef81dd000218b4009804904020074035806100ae024c806806d119a1e743628e250aad01b67de900d000218b42ac85490912111c3cc40578026012410081dd03be007407180010c5a0f0c1d882c50dbe0a0c2be404980da07740ed8048802701b40ee81db00260126084810d00ae012401e80d9007e35345ac8adf03522dea009c3b107d60fe4000862d00da0f0c0ee83b107d6045c338900d058a03840e18f7d00260834035812f044a3bb42be412fa01a0384000862d07860ec416281dd0aaa407c0238169025e06fc0ac87330eb10566000867316dd045e0ef81db022e076c0ee806d1a9a0004316806b00c2038c56f81590f3a024c000862d0ab215244668489088e1f6447c8637121505660ac8257172905660ed85d102b2170a097d13504b2001c009406d87620fac1fc806d021a04bc024406d87360e5c000862d03ba077c0c383c30762080400e806b00da096427182c51e5e024c89588f889c70e6c1cb81dd03be061c12784e284b344d480b87d915ee096457347b58a9e2e1434040d5801a13fc192856b01a91eb628886d302020baa380c37b0df705f43914495801a1bea12ec5bb0612171a103c809101e214439c87f90e96415412e402987ba421424a8b510fee00a43a1820703de1c040f847a789fe421436d47a38c6a150a3cbcccf04ae37221d6c3ad1815147e7cb87bf0a3d198e3318e6a820f198c083401b8cc6006a006c663001900fe331803e8f07198c42d47818cc62822320c6630c811dfe3318b0c8efb198c5e247718cc62f7a3b7c66312dd1d8633189868eaf198c41b47558cc624a23a8c663149d1d3e33189e28e7f198c4c947358cc6)) (q (ReplayFast.packedGroup 6 0x492020c0411fd9071e73c8124828f14a474f40d1828e187c09080d10c4e071c0e4824c83d732b40948ce4839316440ed8529222a064c88b8e490eea0eac1db83bb03920e640e6817103a209b478041cd8ada12b484881fd0ab507260c9852904d1071e090831306bd03f607e82ea828f0c4c0688146836714441b781f68357028400a41878236046403490468123060c048818707ca0dec1e883f30f0e39dc2e0854304360bdc2cc41879e761a0a048c3f10e4a02440be41838f621e1470f8e3b14bd02ce14590ce80bb02cc4eb805d13ea061c0c18a06830f1c5403f88f10642061a059c07f11e20bcc02e89f50e2a27841f580b321fa281a0c3c49b13f1060e03f88f10e2a1bbc849830113c102ce08b89fe80ff128438a405d80ba024418988f080bb281c18489d706260c3c47889c9016627e431a807f16a20db41b780bf00ba27aa059c49f0e29025e006835c804715b437781aa802b00541268023039a071c1cb808d047e025c22084530a12195c1168ee6802b02cc0e383550046411c0e681c906da061c18c81830dde08042b781ab139600544e44183939e3f740c189c8830f02cc1aa8023013a061c100824c830f3eec485811d147d02ce1aa8023013a0e5c0e390470166184c4e088fd023a2892059c02306aa114c0d986af0882126c0e681c710aa07ac046809d012e0e5c2c7820106ee1ee407983f507ee12d415e85d3030e1234059811f109e33da0d9c09d00460e5c0e381cd0882097428480ad062228a20c1c3830499008e04e809706aa071c24d802305b20d7c3ee80ef0365008e1268355039a07240118453013a126c224836d034e060c05f822b061a2d4c476430d861a22e44e2422b91d60c444e1418389d2126c0c1822b11d608ee06589f084570f3c1f987851c3e0c3c11d41eb83be07740c3418581d206120c1ccd919ca339c0c18ce2804709341aa836d0046126c0f58385062208aa1bbc58f1e6e11045b8402386aa027424d836d06ee240401188fe86ef02740e681c706aa126c187893b0ad216341bb43838ada0de6224911c86ef163c220893d0dd2141422d905086d7110428443659246249482c892a86bf0d7c47f82fb12410d7e1888301143105f60be802686ab016c04e8026868f030472d868884bb09746f741f18ac607c209ec13b027903361e280cc802718b400942b989960ca20dac58f036908861ef82b8840b15cc277404d84420132096c573040900d60968034865b17fc23443298902251217ec4fd08890b86250810e800b0f74002410387d20b8207cc3d70b550046008810280ab015407c41ff86f207fa172c35f0e7d0ac6158832884bb09746f842dd893a126c01342d385360f841f583c88557126c05842a78c52156a14ac4570936067207ac0f50cfa26fa07ac0f501ee2872138c58f055508ce32c8566846311fc72641858c9e06140248ce8845728bc4e1846b14610246250800c810f0244043801c8357169c2248f4c80c307640d1803e80af015c0d5806082ef07440bb42298cce0cfc6fc42078a3613ca02bc057171206b40d88c98840b1a5425741b3861e0bfc50d8285143906be0b38488835706ac0d981af1935044e006811281fb03f439a405b8242016a07dc0fb00b505ae0b5832d0d7107fe1b7867e83fb02e424541f18d160dc20f2c73b05f90786006805a83ab12b47bb40db8b16036c0f841a986fe037487087ed0a6e14ea0c4ce131c161adc700411f823e29320c2c2530f3e23b20c0c0cb019229820bbc07b007d05ae0b5838d070e19420b5c5bb0706173a0abc16b0cfe055c384416b829e06a20aac17501c504e628d893e8247119c31282288227055401340fd9cb61fdc70f8e3b0a5503561b586d28183030402d40cf87c2106a060c00d0de20302063c7a30e690306060802707c20034347904d08020e5c06382eb0e9e3eec39a40c787c210041cb904d0d1e003482180c709fe193424185ac818f410c06786d30ad6031a067cfbb01a9031e16990b90b9e14443d6880b101a08cc32f87770eca07f426340c182421a3c067405b804e05f40678027018203440aa867f07da1e0c126805b074a0ddc30681db02aa164c2888e3b10121ce462d832f0cd61a0c7268ef5083e3b5c188845908c611842e7826f0c1603bc01b81fe80b70ddc306837f02aa1a5c0ed8ad90cba164c28885890cb238ec404880b101a1ce43bb870f06ca0d9c02d817502ee3204077828504de125c341845908be356c726879b0cd6100c06388328183033c126837508560c641ea87290182147401f87090b121ba4404876d068d03061ba842b06320f541f68027029e03042bb80fd1c7a1b9c374852b0caa14dc0f287370ee6441207ec3d510121ce43b68b45068e1c72060c14f06ea0c641ea8e3b0b121964404880b101a1ce43bb870f104207841b283670a72031c06081770b3a124418885fc819f0934067802702aa1b4c215871506ea0c641ea817d01fa1cdc3b58b45068e1b6a07ec3750632387c3b982dd0ef21b9c1b2874f0522440a067c851004e03d407b852b004e05f407b815507d6335428840278eae009c3628123064a033c2b583dd21721e2c10340cf8246044c06780fd004e152c3c687170d8a16343c586e91012202c40787390e1a1d2c7b2813907b2108c317413982ea153c1cb856503ca052425f81d50b29) (ReplayFast.packedGroup 6 0x1164010855b02663c8a059c56d09d20dc40d086850962057c56e84e1090e139204ac027009e24ec462894f0ad60f7439480ad012a24bc1cb803503e20dc44a486850a5e285a04ac027009e24ec39480ad118a401c4a7404f879e013c4a3404d804624441e7804f1229008e01180ad012a247402683e321f6009a04ac023015a025448b80b311ca0a2c85c40b3804e1ca4823815511a502560138023015a0254472877b01de126c48982851229025627a8026809b009c2c783b907760fac1f6890d11ca163402686ef0dd2247440487f920aa245c2b68521095a156c22c8223122901361f688e50b1a0fac48680270b1e410448b804d0a1a096c24d891d12260f7479e404d87da23941f5890d1c6a20243fc804d20aa2472026c3ed11ca0fac4868e3510161c34013844d04021a1406e88d2804701344888023122e129c28780b3012a0fac1f6890d11ca314c754880b1c7902ce01386ef0166247204ac269121e43e417c88d2804701344888269121e04dc472910b1012203c3fc874b004605ec4694023804e0e5c297816503a607640118063123a39043428094826f0134488802707da231409b86b5093603fa09bc8d307da09a44878e1b026e23e2026c04d123a161414c404d84da243c1f386c9004e0dec15988e503b61644867880b0eee3aa413f88ab07de234c16c81fb02ea0d9c1768317122e0f24385852f009a06ba13fc3f10c4d09b6151826984d20f54136891d0ad60dc2136c027118a209c4724269804e1a14346844d1239098606580c914bd091e4a780d3123908b647e8fbb1215067e0fb884d0a2504f63c5874e81ff004c3278d96806b0f7c01380ff006a14b40cf831d027a0d420cfc53307be3c1c1a88357076a0c7c2f383fd0dde1a8201ac0ff033e08b40ce8045084a177401a422d86ae1794030419f81fe0f7c123813d033a05947ed823706a60efc1e08027099a15b42cf84370ab609840cf8503021a003c05c87cd1d75067e116819f11360682130c027198a0932123c02700c2091c12640ff84c23fe401384870ada04cc1ef82690b1e12b412d80cd0892018409e872101fe1362134c2610dbe009c2438ff90cce0a74134822d089238fa134c27f1c5e00fa130c027090e3fe43e08fbd1606199c14e803f04c208b413f4261804e004c243858f04b6111c3278667053a380c6ef86bd1be909760f982a684930f7c1ca8e1b04363f6c044905a848f12b422488068463162c38141ff83fe2b0c31c8a6a805f163c755802f0f7107fe31b863514bd07ce150855a83c70d8c6cb41e1873a0b7a0e3c6690afd003600686ab210a1fdc3d584c503ed06a6006802682f307fc0e386b882b7146c0d4407f821e05e4006815b034e1e042898e3b10121ce45a68149021e00345fc807f1dea1e9c739845482b705e427f415783c2194c0ab816d0c82349a089c16d1a6503ee2b5868d06ea165c85740f782261d84321851d0b0603dc39f829315d20bc43b785d107da386c0f1867e81ef190c867880f0e9600fc07d876f03e603dc24e802682271474321803f046218f408985750c8e19fc32c86e510120f5418c837502b508c628e8643046200fc1ee80df0d9e0f8486788090ff22104316836105920c9c39f82910cbe409c0cb867e8463009c3678782845f20f4206422d833e31841f682e10b222bf20fec3ab1ec10246048869a838f07fc1b9865082bb114478441438286306206cc56d080e38a2020cf9b047d00d632b840e802b016c01a801501a2093c001839b0e42100409086af0b1e128c124804117fa02842cd84c1166604ec27e811b0086007409285a31efd01061cd86af09460924050828c802b000c01a805b049e048419986af0cae2f94100857d00823ac400a87c7072e0fd40fe8da2802b0ccc1f080d1024238641fc81fd002a046c2f740418d5e08042c7856d095a0104208849b1eed010635784ad208215b4100858f0ab601041da83b707ea036407f823108fa0c9a07fc3e11eee3ec416280b5119208ba020c6af0b1e080432b83e11c320fe47968e29058e07140ae90910866123201ac03500b6010412780ff0f8e000c3578447106903fe02d83eb21fa38640a080fe812b38a47eb8104806b010412780350b360fac70c86df01a2048414b822d012a071a116c24f07d638640b8813b04d107467798170806b016c1f590fd1c32194c02083f9075e1b7c1278121057e07f46b88d5704c200d414b8ced093611b201acd71057e355c13081d303b23b0c01a8d27056233b2020c05b07d643f470c82cf049e0e6c00a822d07c20a6c067824d0b1e0af40208653048e074401787bb07a610e4693424787c20a6c1f582bd073607147c08507048e408c42a800105a5010611683e10536016c1f58e190736093415e8015049e048402081c504ba09b2020c29b03a2201c761804700820b0a116c05b07d643f470c824f05d608b417981411ed209342568887086e201a179ce29049908b6175839b002a016c1f590fd1c32194c116824f01a2048465a85ef02522d9478b8cec85d70e6c00a805b07d643f470c8121038a09741368653196a17bc0948b3f19d909b60e2839b002a016c1f590fd1c32093c0ae8163049a163c03a865710aa3cb45da81cd0bdd097602d83eb049e1a14116824d0b1e2c7441a422d8736016c87e8e1903fb0c441e941c98236)))) (q (q (ReplayFast.packedGroup 6 0x3407e8191021e016c0d481c709fd0036014807f001a05d4029801b034e043c02585cd1662170a006c09701160f94006805b004e086c18d8395171a021a03fc05300fd025e029801b034e043c0078017033601fe33386630036016c0d480270de201fc6a540538052016c029408b8116043c04b861a8117016c013801b00fe022c0d4858d03de1d143a587f9101e2104718857e812f043c02d81a909fe045c289408b80b606a400d810f004e022c27f857f00fe1922045c6370036043c30d805b004e01fc32485f680a70fac045401b821e016c0d4801b0c7a1dbc04b80530cfe396c3fb8e1f1c62147204bc01b00b606a431e800d004e1ae43b8849504260d3a029c05300b6022e0d4819680a7006c1f5873f05f617441ca80a88037016c0d48029201e043c014805b004e03040d4805307d6006c315861b1d8e1a241ee83470d1a0c641ba87f7215e1de47ee87430ee6052414885db11821bb476285250716022c0ba91091d85006e00d805b0352193428880ab0d06016c16e401b8052003402d802706320dd404b856b0c6e1a3407c82110036026c1cd828e80370c641ba856b0d1a18dc07c80c1021e3eec00d40978052025c006805b004e06a418285ad0166443204bc02900b6030400681a9012e16b41138fa90f75025e01480c10ebe084402d81a906ea009c04d839b012e1bfc063849d001a016c0d4877f0c9e3762063c00d00b606a40138673093a14c432781d708ae10d46cb409786ea0c641ec86910a160ab41d440538052016c0d4828700b606a407e80c1025d0036014800d00a609f4054405380b606a4378800d0bfe014c04b832d1a1e3a14063839f07be413412140c780b608dc1fd838905ba07c204bc05300b6009c04b80c702d612546ba40c7812e00342ff86190896070a04bc107012e00342ff832d1d0a23ec0e140978746014e06f805b004e00a4060800d109617fc8218feb010a04d424e80ea801b114c006404b821e0bec09e873e801b003402580c701b6025c060810f00b6009c05983dd01aa170c2e880f70fee20043a1871103da014c21640f780b6009c53a813081ab003402580c701b6025c060839502ae0a0c059810f00b606a407b80d50b8208d43a287ad03d903de06080f7007e03ec33f40b380b606a40844097812e02ca084c5ad021e016c0d484ff072a067a04bc097025e0bd41ca839b0d1208d43b040b380b606a42e6839501f9025e02d81a902120bd439a400d81b6056406d805b035206fc06380db06da012c087800d0c5a21043fb8e1f069e148c71a86c6801b02cc02d8027001a40ec1418224801b00346cc82ff012d0036087805b004e148c363800d0d35036e06380db02f20a0c0c5887d07c200a20c5c05b004e06a40c5810903660c2424041b3821e016c0d4818b09fe05e40638fbd033f0e6c32687470c79062e0bc80c70316037c1b6819f0ec2410c014419f821e186c0cf90e30e8e1a220cfc10f0c360f6c50785e28317036c31b80df1b3105e6087804b0b86016c0d485ad046638cc40487f91082016c0d485ad004e18d4098c49d0b31037e02d81a90de1036e2ec805b0352036c74a864b0c46440401440db80b606a45928028818f00a4054c05b035243d204bc05b0352031a048c5d31d09012e02d81a90de2012a045c05b04be009a014c09100520f44087805b004e06a437b808b02b2199c331810705fe1d3c2b585b30c5a19cc3d1903b04b2086c141877d1bc9022e0148309061e016c0bc8091021e009c04b85130b86186c0458ffb0da5025e0148309061e05e4048805b004e025c2b385f7011606cc0548510812f0f447188809101e10143a5805b01b500a60bc8091021e016c01381f70d8e0f742b580290dc6062c57485230cb2045c02783810b66025c34d80ef0c5a0a6c06f8135206e0c9c0984029812215ac1ee81f702f238ec7fd88090ca21fe482b86d10e0a1a1429284ad02ca3dbc014417982f21ae4087878b0d8d05e6048819f021e016c0d482ff06120b9471d8809101e20443a58713044639dc7da83e502f1088e08787610462186a0cfc1f70a3a02441e8810f033d07c602d81a90c9e1dfc6f04097821e186c5f886ec8123016c0d48091004d00a602d81a9004e00a4048c097087a1202014c10f0052024416686da8053016c08790850fee387c0148454821f016c0878026835f1e445cd417d9e4a1cac393415595661c1424d8aad08b6055449f823918ca087c07788b714fd05562508704826f12d43dc40e383be077400e40b3892a05f204acefd089e1a2c29a407d800a013c1ee8a750fee1dcc70f86e7053a01f401488ee80fb01f486780ac80fb009c82381750e52134c01f80e30dea149c4a88931095a059c2108806809f0f743e84005812a23b42c6807d1052013c4a7856b0dd2202440787390ff21d2c82a878b10a200147b2404f80fa24bc027893b004e1bbc3c68949012a23b42c690b91016203c754874b18a602b41008703007d01f604a88ed00fa0c8c49d407d812a23b403e8747007d01f604a88ed016602b418c837500fa251a059c027012a23b41008fbb129d0256059892f012a00fc1b98319009e24ec0a78027118a3ce44a740b3809e24ec01383df012a00fc462894f0ad60f743e1904700d205d4077859103b6038c4a4856d016602b425685211eee251c5b6826f0026) (q (ReplayFast.packedGroup 6 0x240b88fbd00450106020801300921cb42c6855b205607bc2ae82390cc901065d6855b00e61002017c24920063ec2006c00d002a010404e400d802a022c0228397073600bc023815901661ca40e3861300ca12b40068ada80cb194c77e8db904c6333a028c0d5015212b4075816f07ee0fd412e402f811a019402281590166115c1cd8397005e1ca4028408d8166022c0328045011a06d40ac8457072e00bc83c872903a217ba046c0450166115c1cd839700ca00bc0ac83d3008a0e6c05984571d561eea032c045073602cc1cb81590e5207140ea801500a3194c04584571d563bf40e386130f2d011604380510166011406081d9032e115c7fc8fdb00ca08da028c0b30416075a022c0510166075c0ec81590ca604ec0b88045037e115a028c08700a1019605981d903ae065423783df0036019404380fe80cb077c06a845709f61404039840f048a07ca028c0b303ae076407f84570a02103c12284fb032a022c00d815901aa02a40b280eb03e2058c062814103be07dc2ad8519016a01440f983e1011a443c05e8064811b03ac05981d7032a03140ec80ff08ae1404207801b01aa02a40ef84fb00a2022c0f881f70ab6146468580bb02b205940a08729010a3b0c13980f50119014605981d7032a031406a801b01fe115c27d80a903be156c05d80b501d6022c280840f03e207640b2815907561f7c164827317ba014207fc0b303b206743e34023849a022c01180150539008e00a8397011638641da8b810236100404b866707be030407f8e23167605240118d091a261aec68640238802025c02a86e710120d942b582f503d2008a07fce19076a0e5c0458401012e199c1ef80c11bf2378c35e86bb1c0a383c7e18f93010e02742648ebf0c321d6c07f40c181820594043817702ae0e5c71f8449045a07545c081a482af055c126417782ee06ac0e941578152055c2d486f28473091c06482470196299200dc3b3003508ce1a2816c8433175c7538218846302cc183422f88da218a0e8ce7903a107ee170892283f307e40fd83ef1c9108b6054815f16ad035e8008d0f072e035a114c07d12b5062e5f2818a844f3a142e9911901f50896112822707c2022c1f5800105363dcc114822d1db6407a116c29b07d63c8476d874c8453000404583eb044e0a6c7b985f90c2e11c41698ef30dbe3a04727422787c208940458ea3053639e4161867b0faa1f2c33742258116046a111c15112b5085e03e88f6842712b409f409f80b6027a06bce3f1f25027622980d501660274043813303560284046c667053a012c309837d1bb50106050845301aa02cc09980870356023404e86df0c9e0054009804b01fe010432b902901ad08462f981ae84171404001420187d204ba079c0d501e507de89182a483e302cc36b864f0ce2070e06a81c283db178475841d5895a06a20e6c43b0365071e11688e2838702a40ea41bf8a02103a017c0750c760422006c02f001906d6214800c8367331400641af8f7200320d4c8070019067e0e6800c830f061c0064147828e003206cc0d90019065e14a800c820b04140064191a16e00320c5c27100190296052800c82f30b1c006416f836a00320b5c8c500190566100800c81c303840064157a112003209ec4b7001904de27a800c826b0b64006413384b60032098c255001904be105800c80eb01d40064129910e003208bc16f0019043e45b800c821320d400641079c52003207ed047001903ee226800c81f31f0c00640f78e360032075d0410019037e5b3800c81b71f7400640d58b1e0032063c52100190306297800c816714a400640ab8a4e0032054c56d0019026e2c8800c812f1bbc006408b89420032043c49b001901fe2d3800c80ef169400640738b46003202dc56f0019014e3c9800c804b1abc114401b8c3a1b3436580250036085421f854d0aa62f94281824c80370034364854d0a8e169c37984a10936006c029807700b60e6c03980150c26012a039c6c916ee0994028405b8bd613543014053801a006c364854d0a8e169c37984a10936014c02d844900fe313c03f8c070d7631ac0398c6e80ff135460680738d92388c32b830302ca3cb202dc5eb15ea2c2457c40538d9206ac1cd85c500a30054025c07d1215006e006854d0a8e169c22084370096006c1688b048097075c21a8c0d18dd006e36486f3072e0e6c1688eab045e006c6178c6f16ea2fdc25c805116c5009e7db83cc804b1874012800d0a9a151c6da85a6804b00342a685530a8e18742d380250892114c013849b094204cc36483c100523e940258359060600ac7c98baf0ae20d8c5ea8ee680970d2c26e8d8280530e543794025801a009c30e849b007e012c5ad8325174e2b8441f81af03620d2c5be8bb7004a09ac1288bab1db22e5a012c83f0baa009410b87530f2a3d4c5cf84470d6e2eaa013c00d0c3a126c01f84a1004e00a40258b5b03ca2b840948b1280972e9c0db8ae08053003430e849b007e04cc1e284410052012c161800d0aa6153424d844109420eec15587cd049a0d6c282404b8d92193c5d7884f029e2d6a014c00d1f9604ec09b824c804f003430e84a10936151c2a980270d462d6c2708072804f04cc1e283c70a9a151c364855303ca05b47bb82cb119a2eba00dc6c90ca60f4c642400d8052016c006808b03522c92006c05b0352) (ReplayFast.packedGroup 6 0x1e406b805681ff022c0118087007e00140e7808b010e008c01f81c1123d03de0458087004600fc002814905c61c7a073c6c10cda1b9a05fc0e70047022c0438005017e03ac17f80ff015a1abc8678809101e0c3c18487f9009a0cd40118957120603dc0fd40238116161404380050cb20a1401a80ef021e008a07fc08b010e00142c09117053a102c49140f7826a017c10e83ac81d7022c21e837b079e03ac1f940f58612013205fc08b017e021c002837b16a503ae3c28e1f0925039e043820c8047022c14e8667004637e2007c0c7001d00d63d4803481bf069c0f040d7818e0732019c03304310356127820481a708f412040cf80b605ca049c0070125030602d83308173031c0ea4071818e06ca037c0a909b9018612785ea80a3022c19b86d50009012e00e80a9002a133c818401980960c9411a83b10ca6001c0b68018809708d4562856904f20c9402840358ad2116c04884eb0ec5007606a824c801f02a406080d5095a006c0678061006a156c043801d001e0434038401d82763aec00e80b901f100d603080cf0182076c2a090771d7601bc04581290cae03140438f19006a042422b8f690c2a3d8a01ac08b088e012c35980348097022c02540618116033c06a80eb095a03140ea810701a6077c0ee801d00e201bc7b485fb010e0184025c3950d262b7c3ec804a81a7006c1ef80a90ab611ec03083f506760972067c1670842075203ac0750366181c21b8f690211031604b878c8127022c0498a2f06220012049c24d1556031404989f101160474002409381160354364824f03b6064c2c09117012607e43ba819e818b022c00280c509b627c2062cab107ba031440487f90de6415c07b8154818b38ec55540bd87be039a04dc3ef0136076c17781cb075e0f1412e40bb9d96156a059c08b015212b426f409d811623ac04581010289025604c808f0039024e04580d500b61b240c980a1028e08c488b81f902fe0e6415d8f811f15024622d8490811b0ba40fe8f27161639d2042c213035d020604d81f880f312c40d4407782fa3a5a032c311060a013202ac08b127201541a689ee80ab000c07e8e4703b6022c49c801b00aa021c54e8aa10026087c1698a7880ab001c4ce816d0762194c693808b12720c04003899d00aa1e2c2274055800e26741bf8a7907d62a9428d80fd02da0ec46908175037a0f2c03b83fe80a31a34003816d0d22053c3a3805d03b603f41708b5b1dfa0c2c1808a6f151e0b4c7238002800300041698e4f1631011e0238007007e01e451d82351445011e02880070242015404d804719710156003803f062228ec51189c50ad63d5c8098a35026e28da028c0510622288a028c097000e00fc18882351475011e01f8fa501c23f2c3eb8d2a808b1a4c0228395034e014454e878b085609344fe8003158a031c25680fd0cae02a40234051834e08d45fc8a990f1602a44f48003049a03f432b84fd09ee011e79688a4808b28ec11a8bf9144628d4054823d0f162714001824d013603f41f684fd038603343a640418a363392009c007007e022c07480130152032c020864f008a01dc6728ce9008e32340288cd9029e06e40d6884f19c233741ca83791cdd014604580e90196193c6748149163e1cdc39e87430e5e04ac07780f900922bac0ff40478196193c04580e919d22c4403b8ce5003615a4003803f00f206ec0db81b106c6338458f8cd919ba07fc09383950e7a080c2c488b3087e0142022c08b01d216840094041811603a400980cb0081004e0458013000a013406980410c9e33a2017c08b005e0114002891708f20bd44ad8925060a025c06f819912090116017808b01d206040228a6111ce0104562404586420c2c5378041812e33c2017c02f155a296c0f38ab2805f022c19e4027813605fa011c0771c2100562de8644801b02f40914007849a00340ac80b3000e02a406084ad087e111c01380530cf20422003c08b001a114c01183970736001c043822709f20564394801507a601041128f1b06c6011a00ac00d08a6008c1cb839b005e001c80b84f902b2206c00a8efc805f17fc76c80851f0206d2003c00d00460e6c1cb84f908a6021c0ac80b30e52001c0228c9f1cf201040178ed9047d00be27c802f1e820ba2022c00700120034011839b072e13e4229808702b202cc39480cf174204547a08041002a3bf414e8dcd04ae3342020c3d30bde012a017c0811036025402a4023801a114c0438159016607640178091008217ec2ff8023007a010c6cb8fb10089008e00680410bf617fc0ac8087005e024422980231f7e0192011c00d0166114c0ec81d7031e008a020c00d08a602cc0ec81d7031e010404680238dbe008c0b8408d801a00bc30c85df0b6202cc229809302b2021c04886ad00cb145c0f14041801a00bc30c85df0166114c0498159010e024406b81d902c200f40208045197a0f4c023c22f19f1011628b8362808302447d8402f8166003422981d7031e06540ec808702b200bc32782490dbe05c464989bc805f02cc006845303ae063c0ec808702b200bc00680870166114c0ec81d70e5201042a2855105fa12cc10a80e9008a39e46cb81250025011600d80d5091e0aec1528fbd0ccd010604380e902b20034059843f00a6185422981d903ae063c0ca81750292021c00d872901aa1ab402085bd08ce))) (q (q (ReplayFast.packedGroup 6 0x1206ac08b0411033600e8132803f022c00f40cb968a0012064c08b055d031e09280048187022c59b40bf81163e9205dc08b1cb902b60458e6e814f022c63c40a586420012051c01d1859028658f8004813b0074596409b8116007459e40918dc20012044c32f000901fe473800480fb007472a407981163c6a03bc08b014501be064800480cb032c0024061811603a202fc1270009016604580e480af022c08c404f803a156a026c30b000900d61898004805b0c04002402b803a01fa014c08b003a3a6c05d401380260012011c08b000a046c333858719fd004e1808a7a800b022c011808700fa022c0438023000e00fc0098515015a146c0158097000a256c4ab8029009a23da014c08b004600ac04b89570b121964043800508b638c4406880f0e1e1d2c2488427150e01c2009c08b004600ac04b8087000e00fc0028029047a00b44ab845b0cb2013c10b803504de19246c384f1002618b407781751cfe1054393829b07c21b7c133807a809f022c011802b012e00b44ab8087000a013607c80ef050900d604580230056025c4ab8659010e001422d821704de361c6c284f101de01da016c08b0046021c03e40298116008c043807d0116008c015809712b6021c003803f00ae0094014868502b500a6011802b012e021c003803f00ae00b40148002805b022c011802b012e001c77e81128053008c0438007007e0dfc6b4808b0046021c32b802b012e001c01f805707ea00a47b1890b0c260bec6278c4d1a6224ac032829b046500ae00e808b010e008c003803f004a04cc015837f005a00d4026851b1bae37fc1ca868b17ca0cac485404d803a022c0118025026603840438228806b0074045802d010e008c0128133000e00ac01f837f1c0237a40c48515072a10fc0c580ac805b0074045808700460094099800701c200fc00280891c46365c700863500bd00ae00e808b01c20134011402581560932011c08b010e00142b4808b010e0014011893d0cb2162471d880d0e1e421c0488059084e202c386877710121ecc01a803f00560094126892d104600b43198631009e24fc03881750de9013e0a9818d095210bc308878e805b022c0438005004624f432c85891c7620343879087012201643f188090f4a009422d8823216a435c33a802d014e172c217879b1d5a100c255841c8057022c011893d010e0014015804f065100ae00e808b00b60934055807f0046021c01a803f00c204e41f38005127e158449e85890cb2116c71d8809101620343d287310e1a1c3c2528091084e140c015812f0d0a0372015c08b010e00142b086590c5a00ac5fa90b5097a37da030c08b004624f41268087000a15a402783291ebe1a743168109082e172485a40258116021c01a803f0046001427485850a2a15a449e845b1c760184404880f01de1cc43a584a702f624fc475823d021e0092030c08b010e001432c906a806b022c0118087000a026c04580790046093c04380050ad2161449e845b0cb238ec404880b101a203c3d287310e1a1c3c01a84a5094e024449f842701aa24b403080a5082e01ba030c08b0046021c34286bf01861b0c30788ff06da02840304079811600741268023127a162432c8087000a116c00d824f1c760a14404880d01de1e9438787e3222e0244475842700b20b5c03c8569009e027439883290772129402d85030ab6043405a80bf0552031c3168326818f19640118675085e184c18a87690f4102fe0458087000a008c2b4891100a20a7a04ec01d0116008c0438005127a0a1407791170b12196471d880d0e1e0244213809d10121e9422d801b049e15a402787310652129402d850300fe3a3406380a5017e105c084893e818f0074746805b010e1b647b4860905de072c1e1825c817f196412780a5097a12ec6fb40a58116008c0438005009e0ca42b4845b216a11cc316820100a101e60458023010e001449e8e3b049e15a4045801d0b121964043800508b601e204dc329009e24f203cc809101a1cc438784a5071e024202fc51b12b5015e0458222809b001c13a4023809a015c03c80a500461ab42218d9680470074126805f00ae021c01184ad014a033402d80eb0d92076c2ad85b508ce002404d80b902121a74352409b803a022c1f8824d00ae017c0758087004600fc06384ad00b61b240ed855b0b6a146405284310a0639d43e4809b053a17ec22480df1b1e1a7405f40cd803a12b4063868718d21412052c01d0116093402b805f00f203ac0438023018e12b41f481db00b603342de85b7014a1a5408386c905b605a458783ef053a3a0409684471b1e02fe6c386b71b3501e604580f480bf022c05f8087004600fc38f87851c3e0d2202bc08b010e008c01f800500ae017c04580bf12b5015e0458087004600fc002805700bf0cd440187130e3d015e045824d009a021c011803f000a15a438f878701ee1e9405c8417216a255a026c08b010e00142b4808b010e001431c804d0c6a18b4011803f0722015c1f2805f025e1a1438f87850f12387c38680e680bf007404580bf07e209344ad86f30152031c03f40578116021c011803f000a18d402b81cf1271015e0458087004600fc0028639009a02fc31683e9025e015c0e7893280af022c342802307e20e74043803f0f16093407f805704f223a202bc695018e017c1078fb3048a) (ReplayFast.packedGroup 6 0x26c06e82d3004233042e98b2b1c9e2d82005c00301f2076c0668005001201ec0d180a90056006c1fb800d001e0414005804e801f02a400183ed034e1544256809c801b006c054800307da028c0ed8005034e003c5c9809d18c2417c43b4009806200340048005034e093405580870022017406a851b0225004605580050006003c03a400d834e05b41268087003612b405480b3049a069c0b6801b095a02a400880090006001404381150052022c1f5800c8013000c0098097034e076c07e801702da1a9404380090036012c0bc824c802f000c07e81a7027603e403481a100060f7c07e80f900d2045c1f681db002600140d3800f0156021c0768f750012010c02b867b1f7a005c6888003012e193c00282b5005e2fe428d8cbb1429005e0558087027a140427d80730036041c19c8341081d004e00981a701c205b2009c24d01c2004c0d38f7b00060f7c7a88eba802702ac1b48005802e001401b80270132069c076813f021d001601880370156001401380170006004c00e80bd072a0d5c3e983b5063e086c3b38277081e01340168e7505ce2742013c013089204241264017834e00cc0d380bf000a005c1268c1901560daa00bc017006d00760188003000a017428d801301f6009a00bc03100060074002805d0a36004c07d80ab002e009e22781511a65005e01880050006004c1ef80ab00ba146c07d8be5004e00e418f86ad1cea021c00b402797ca00140d380bf183202ac03b806701e618040438031000a017428d8003002603ec00b401d8062001402e851b034e000c00980fb019203c4033824d0156142404380f304222f9400bc5d317cd004e0d380370156004c00e80271c4600dc055803c802700c400980370156009c33c80050006069c1ca8041008a1a7c023801702be0c7406980a7023e193c01d4047895a02a4047809901c60254024808308e2011a024c431033601c2022c031004e01047588005006e07b445785af1f26198402e851b01562f9a020c0310006004c1ef80370156009c00280c5012e033c02e81990a360b046fd4013834e00dc0558003004e004c00e84ad013211240d486a5021d00f60668002807703bc024806a806f1abc0134013a232004a013c24d01560dac00280ab034e050c22080528027194c7fa83e3012e027a002c087000603f40028325034e009c04c86a502d6004a013c00301fa0324002832502d6021c009c01900260932002c08700060fb400280271c36000c07e81a7047a00740564027800a069c0138033847a00741264005800a000c1f68e1b000a009e125800301f202c41f6816b00aa00541f083f9014a011200ac00302d6193c42780ff19d1001600180f90162069c07e80c901d60fb405180bb007600145c980ab002a008e001816b040e01340364015800605ac3278d851aee354c674851b00de00ca002c009000603e4002867b02190016001816b00aa029400240138172036421d81288017005428c4003849a021c03f86c900b6069c05580e50006004c011800b004e1104219807b018e084c01440278062069c0d980850121002e03f805b0d92021c07280030156004c01181a70012002c07480c7012a00dc1d086a8804702ac04984ad0366013c22080b500f600f402c401381b6009c04080790025000e03f805b010e1b2402080230006014404d866703ea0224659805f19fd014602d80e50d920194269400381ca031c00981110005008e018807f010e069c01a804d004604744f989d30cb20fa406f8ceb0abe3982020c07f00b6021c07286c9034e018c028804100ee0196004800381ea000a028c05b01ca1b2405380b5009e13f40014041815601fc02d84530892018c015808700ca1f1c00186790f920234242869d00a20104017408d851217a45ee81030d4d019604c80ab00fe016c22080870d92069c050827b0502018c00984d302860b54014808d00a5004e333808919d600d4032801280a30194037818300a102860d3839c812700c40d380d50123081c02e4089806a0cfa03fc0350de6021c070807f15760ae441987371c3e38ec55b407f97f202940438aad155616241268131029500c607b809100620224003878b135d00c6018807f014a021c52f40918122022404b80e0812302240188091012e021c030811b19e1024604480070062024c050809100de1d044019055135e146c12680870156018467240a1930a2fe4535409394ce01fc5664089806a00c40438f67056d008e19f80228063021c018878b007d00c60438035012601942b480071142042c0528ab701820fa40c8862d0c7e1a143f787390f4a022406580a108ee11d41d28a950a7e117401886770f1a02dc55985ed029a106442880e70811042e01a8007010e024c0528ab700ca15a485c824d1012202c39c870d0826028454a81490b52042c55984bf1461047e10d822081670394027404788ca013a00ec01d0165001602380048117001404581c88103022c0404045808a001208ec23b0009046e13080048233022c115411581160792089c1eb0009043e00e815c81a30344002410d8116061a083c01d04b90406045818481ff022c08f40f7823a001207ac01d0219038600e80e081e3022c27340ef84a60012075c08b19110086045802081d3022c73c40e781e20012072c6930009037e045835a81bb022c39d40d7843e)) (q (ReplayFast.packedGroup 3 0xa000c087000200fa001c031000600d4043811d13e215a44f9811903ce035c71d89d313ba202439c87a50196435c44f89e6800700040038087007d000601280030012069c000800500f6021c06f80e50036002c06380c30d320b4a005c0310006000404380cd020100060438003019a002c00c800107be0f8403080148003006c004800b000a01ec0068001001e008c057400f800603e40ed81a7059200841de801e8003000c00683ed07fe01cc00d80f903b60334002800900f6068c0d3864f1982174c595862100fa000400f83bd075a0d0c1074001800219ba006c01b00060fb407c81db019a001400481a300c2) (ReplayFast.packedGroup 0 0x101a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26121 : (runProg 6 (evenMask 217) (s26121,get4 s26121 0) p26121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h27 h56 h60 h63 h64 h78 h80 h88 h91 h100 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u63 (R u60 (R u27 Z3006 27) 60) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s26121 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5287 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6500,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),(R (R Z7832 u59 59) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z165 u36 36),(R Z4340 u103 103),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1029,Z5537,Z1029,Z1029⟩,⟨(R u104 Z1962 104),(R Z6698 u64 64),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u113 Z2939 113)⟩,⟨⟨Z320,Z4790,Z320,Z320⟩,⟨(R u56 (R u24 Z1211 24) 56),Z6018,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2235,(R (R Z7079 u16 16) u80 80),Z2235,Z2235⟩,Z3319⟩,⟨⟨(R u27 Z522 27),Z4955,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1424,Z6242,Z1424,Z1424⟩,⟨(R u45 Z2386 45),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3996,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z923,Z5335,Z923,Z923⟩,⟨(R u100 Z1753 100),Z6550,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u100 Z187 100),(R Z4521 u103 103),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u93 Z1082 93),(R Z5630 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6768,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R Z2993 u124 124)⟩,⟨⟨Z353,Z4815,Z353,Z353⟩,⟨(R u93 Z1299 93),Z6068,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2269,(R (R Z7195 u16 16) u80 80),Z2269,Z2269⟩,Z3366⟩,⟨⟨(R Z562 u91 91),(R Z5004 u103 103),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R Z6314 u16 16) u80 80),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u104 Z2472 104),(R (R (R Z7486 u16 16) u59 59) u80 80),(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4060,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z983 u91 91),Z5398,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6590,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,Z2770⟩,⟨⟨(R u14 Z249 14),(R Z4628 u103 103),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1140,(R Z5791 u103 103),Z1140,Z1140⟩,⟨Z2150,Z6809,Z2150,Z2150⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4853,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,Z6130,Z1343,Z1343⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z7318 u59 59),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3458⟩,⟨⟨(R Z591 u16 16),Z5195,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1495 93),Z6350,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),Z7612,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4254,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1000 24),Z5474,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u109 Z1905 109),Z6654,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨Z292,Z4749,Z292,Z292⟩,⟨(R Z1174 u31 31),(R (R Z5972 u16 16) u80 80),(R Z1174 u31 31),(R Z1174 u31 31)⟩,⟨Z2185,(R (R Z6935 u16 16) u80 80),Z2185,Z2185⟩,Z3208⟩,⟨⟨Z499,Z4896,Z499,Z499⟩,⟨(R u27 Z1374 27),Z6190,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u45 Z2334 45),(R (R Z7420 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3517⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5228,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),Z6408,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2553 113),(R Z7726 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5298,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6516,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2616 113),(R Z7840 u59 59),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u100 Z174 100),Z4351,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1037 u88 88),(R Z5561 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1975,(R (R Z6710 u59 59) u64 64),Z1975,Z1975⟩,(R u60 Z2950 60)⟩,⟨⟨Z329,Z4794,Z329,Z329⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z6028 u64 64),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2239,Z7124,Z2239,Z2239⟩,Z3325⟩,⟨⟨(R u27 Z529 27),Z4964,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u60 Z1428 60),Z6270,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z7471 u16 16) u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4013,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z931,Z5346,Z931,Z931⟩,⟨Z1783,Z6558,Z1783,Z1783⟩,(R u113 Z2726 113)⟩,⟨⟨(R u1 Z200 1),Z4534,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1095,Z5645,Z1095,Z1095⟩,⟨(R u45 Z2089 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u24 Z365 24),Z4821,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1321,Z6082,Z1321,Z1321⟩,⟨Z2275,(R (R (R Z7200 u16 16) u59 59) u80 80),Z2275,Z2275⟩,Z3382⟩,⟨⟨Z567,Z5024,Z567,Z567⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R Z6326 u16 16) u80 80),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u49 Z2490 49),Z7496,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3677⟩⟩,⟨⟨⟨Z87,(R Z4092 u103 103),Z87,Z87⟩,⟨(R Z988 u91 91),Z5418,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6598 u64 64),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R Z2781 u120 120)⟩,⟨⟨(R u14 Z261 14),(R Z4644 u103 103),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1145 u88 88),Z5809,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2159,Z6815,Z2159,Z2159⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z459,Z4869,Z459,Z459⟩,⟨Z1348,Z6150,Z1348,Z1348⟩,⟨(R u109 Z2317 109),(R Z7386 u59 59),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3464⟩,⟨⟨Z605,Z5201,Z605,Z605⟩,⟨(R u93 Z1499 93),Z6366,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2524 49),Z7620,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4264,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1004,(R Z5483 u103 103),Z1004,Z1004⟩,⟨Z1924,Z6662,Z1924,Z1924⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨(R Z297 u78 78),Z4771,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1197 u88 88),Z5980,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2189,(R (R Z6941 u16 16) u80 80),Z2189,Z2189⟩,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z506 u78 78),Z4924,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R (R u27 Z1385 27) u31 31) u59 59),Z6198,(R (R (R u27 Z1385 27) u31 31) u59 59),(R (R (R u27 Z1385 27) u31 31) u59 59)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7437 u16 16) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3551⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5238,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1535 93),Z6424,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2557 113),(R (R Z7732 u59 59) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z5318,Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6528 u59 59),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7851 u59 59) u64 64),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z179,Z4396,Z179,Z179⟩,⟨Z1042,Z5572,Z1042,Z1042⟩,⟨(R Z1998 u40 40),Z6734,(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u60 Z2962 60)⟩,⟨⟨Z340,Z4802,Z340,Z340⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R Z6042 u16 16) u80 80),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2246,(R Z7161 u59 59),Z2246,Z2246⟩,Z3337⟩,⟨⟨Z543,(R Z4971 u103 103),Z543,Z543⟩,⟨(R u60 Z1432 60),(R (R Z6294 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2412 109),(R (R Z7476 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4020 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,(R Z5365 u103 103),Z936,Z936⟩,⟨(R u100 Z1799 100),(R Z6566 u64 64),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u56 Z2737 56)⟩,⟨⟨(R u65 Z221 65),(R Z4591 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1107 24),Z5723,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z2116 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R Z3049 u91 91) u124 124)⟩,⟨⟨(R u104 Z386 104),(R Z4830 u103 103),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1328,(R Z6096 u59 59),Z1328,Z1328⟩,⟨(R u100 Z2283 100),Z7272,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3410⟩,⟨⟨Z574,Z5036,Z574,Z574⟩,⟨(R u93 Z1487 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2508 113),Z7517,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4196,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z992,Z5434,Z992,Z992⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6636,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,Z2785⟩,⟨⟨(R u14 Z265 14),Z4735,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u24 Z1149 24),(R Z5830 u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2176,Z6878,Z2176,Z2176⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u14 Z472 14),(R Z4876 u103 103),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1354,(R Z6162 u59 59),Z1354,Z1354⟩,⟨(R u109 Z2322 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3491⟩,⟨⟨(R Z613 u80 80),Z5208,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1504 29),Z6380,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2529 49),Z7693,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4284 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1008 24),Z5494,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1945 u40 40),(R Z6672 u64 64),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨Z302,Z4777,Z302,Z302⟩,⟨(R u24 Z1202 24),Z5994,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2212 u59 59),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2212 u59 59),(R Z2212 u59 59)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨(R Z510 u78 78),Z4935,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1415 27),Z6218,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2360 109),(R (R Z7441 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3569⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z5259,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨Z1606,Z6434,Z1606,Z1606⟩,⟨(R u49 Z2579 49),(R Z7821 u59 59),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3986,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,Z5329,Z908,Z908⟩,⟨Z1729,Z6542,Z1729,Z1729⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R u100 Z183 100),Z4449,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1065,Z5618,Z1065,Z1065⟩,⟨Z2003,Z6753,Z2003,Z2003⟩,Z2989⟩,⟨⟨(R Z349 u103 103),Z4807,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z6058,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2255,(R (R Z7173 u16 16) u80 80),Z2255,Z2255⟩,Z3352⟩,⟨⟨Z556,Z4982,Z556,Z556⟩,⟨Z1453,(R (R Z6306 u16 16) u80 80),Z1453,Z1453⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4032,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z959,Z5385,Z959,Z959⟩,⟨(R u100 Z1846 100),Z6578,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u56 Z2750 56)⟩,⟨⟨(R u65 Z233 65),Z4602,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1128,Z5733,Z1128,Z1128⟩,⟨Z2136,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2136,Z2136⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z429 u13 13),Z4836,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1336,(R (R Z6110 u16 16) u80 80),Z1336,Z1336⟩,⟨(R u45 Z2299 45),(R (R Z7300 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3452⟩,⟨⟨Z581,Z5045,Z581,Z581⟩,⟨(R u93 Z1491 93),(R (R (R Z6342 u16 16) u59 59) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2513 113),Z7554,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4224 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z996 24),(R Z5456 u103 103),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1871,Z6644,Z1871,Z1871⟩,(R u63 (R u56 Z2795 56) 63)⟩,⟨⟨Z277,Z4740,Z277,Z277⟩,⟨(R u24 Z1158 24),Z5954,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2180,(R (R Z6902 u16 16) u80 80),Z2180,Z2180⟩,Z3197⟩,⟨⟨Z483,Z4884,Z483,Z483⟩,⟨Z1358,(R (R Z6174 u16 16) u80 80),Z1358,Z1358⟩,⟨(R u109 Z2326 109),(R (R (R Z7409 u16 16) u59 59) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3500⟩,⟨⟨(R Z617 u80 80),Z5217,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z6394 u59 59),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2549 113),Z7718,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3765⟩⟩,⟨⟨⟨Z158,Z4314,Z158,Z158⟩,⟨Z1019,Z5519,Z1019,Z1019⟩,⟨(R Z1950 u40 40),Z6690,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u113 Z2921 113)⟩,⟨⟨Z310,Z4784,Z310,Z310⟩,⟨(R u24 Z1207 24),Z6008,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2229,Z7028,Z2229,Z2229⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R u27 Z518 27),Z4945,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1419 27),(R Z6232 u64 64),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨Z2382,(R (R Z7449 u16 16) u80 80),Z2382,Z2382⟩,Z3589⟩,⟨⟨(R Z772 u80 80),Z5278,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6446 u64 64),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),(R Z7828 u59 59),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5290 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6508,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),Z7833,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z166 u36 36),Z4344,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1030,Z5554,Z1030,Z1030⟩,⟨(R u104 Z1963 104),(R Z6700 u64 64),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2942⟩,⟨⟨Z321,(R Z4791 u103 103),Z321,Z321⟩,⟨(R u24 Z1213 24),(R Z6022 u59 59),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2236,(R (R (R Z7080 u16 16) u59 59) u80 80),Z2236,Z2236⟩,Z3320⟩,⟨⟨(R u27 Z524 27),Z4957,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1425,Z6254,Z1425,Z1425⟩,⟨(R u45 Z2393 45),(R (R Z7468 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4005,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,Z5343,Z926,Z926⟩,⟨Z1756,Z6552,Z1756,Z1756⟩,(R u113 Z2714 113)⟩,⟨⟨Z188,(R Z4523 u103 103),Z188,Z188⟩,⟨(R u93 Z1083 93),Z5633,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z6770,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,(R Z2994 u124 124)⟩,⟨⟨Z354,(R Z4818 u103 103),Z354,Z354⟩,⟨(R Z1304 u91 91),Z6074,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u100 Z2270 100),(R (R Z7197 u16 16) u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3372⟩,⟨⟨(R Z563 u91 91),Z5007,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R Z1465 u124 124),(R (R Z6316 u16 16) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u104 Z2475 104),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4061,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z984 u91 91),Z5401,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u100 Z1852 100),Z6592,(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2778⟩,⟨⟨(R u14 Z255 14),(R Z4631 u103 103),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1142 u88 88),(R Z5794 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2151,Z6811,Z2151,Z2151⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4854,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1344,Z6134,Z1344,Z1344⟩,⟨(R u109 Z2313 109),Z7323,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3460⟩,⟨⟨Z593,Z5197,Z593,Z593⟩,⟨(R u93 Z1496 93),Z6352,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2518 113),Z7614,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4256,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1001 24),Z5476,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 Z1906 109),Z6656,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨(R Z294 u78 78),Z4768,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1193,Z5974,Z1193,Z1193⟩,⟨Z2186,(R (R Z6936 u16 16) u80 80),Z2186,Z2186⟩,Z3209⟩,⟨⟨Z500,Z4921,Z500,Z500⟩,⟨(R (R u27 Z1381 27) u31 31),Z6192,(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨(R u45 Z2335 45),(R (R (R Z7421 u16 16) u59 59) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3524⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5230,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),Z6410,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2554 113),(R Z7728 u59 59),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5305,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6518,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z7842 u59 59) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z175,Z4352,Z175,Z175⟩,⟨(R Z1038 u88 88),(R Z5564 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1990,(R (R Z6712 u59 59) u64 64),Z1990,Z1990⟩,(R u60 Z2958 60)⟩,⟨⟨Z331,Z4797,Z331,Z331⟩,⟨(R u56 (R u24 Z1217 24) 56),Z6030,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2240,(R Z7126 u59 59),Z2240,Z2240⟩,Z3328⟩,⟨⟨(R u27 Z531 27),Z4966,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u60 Z1429 60),Z6278,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2397 45),(R (R (R Z7472 u16 16) u59 59) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4015,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,Z5347,Z932,Z932⟩,⟨(R Z1787 u36 36),Z6560,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2731⟩,⟨⟨(R u1 Z201 1),Z4536,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1096 24),(R Z5717 u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u45 Z2090 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4824,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1322,Z6086,Z1322,Z1322⟩,⟨(R u100 Z2277 100),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3385⟩,⟨⟨Z568,Z5027,Z568,Z568⟩,⟨(R u93 Z1484 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2505 49),Z7497,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3680⟩⟩,⟨⟨⟨Z88,Z4100,Z88,Z88⟩,⟨Z989,Z5420,Z989,Z989⟩,⟨(R u100 Z1858 100),(R Z6600 u64 64),(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R Z2782 u120 120)⟩,⟨⟨(R u14 Z262 14),Z4656,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1146,(R Z5818 u103 103),Z1146,Z1146⟩,⟨Z2170,Z6832,Z2170,Z2170⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u14 Z460 14),Z4870,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1349,Z6154,Z1349,Z1349⟩,⟨(R u109 Z2318 109),(R Z7394 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3465⟩,⟨⟨Z607,Z5202,Z607,Z607⟩,⟨Z1500,Z6368,Z1500,Z1500⟩,⟨(R u49 Z2525 49),(R Z7621 u59 59),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4272,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,(R Z5486 u103 103),Z1005,Z1005⟩,⟨Z1931,Z6664,Z1931,Z1931⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R Z298 u78 78),Z4773,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1198 u88 88),Z5986,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2191,(R (R Z6942 u16 16) u80 80),Z2191,Z2191⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R Z507 u78 78),Z4926,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R (R u27 Z1386 27) u31 31) u59 59),Z6206,(R (R (R u27 Z1386 27) u31 31) u59 59),(R (R (R u27 Z1386 27) u31 31) u59 59)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7438 u16 16) u80 80),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3563⟩,⟨⟨Z724,Z5240,Z724,Z724⟩,⟨(R u93 Z1581 93),Z6426,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2558 113),(R Z7758 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z5322,Z894,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6532 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7852 u59 59) u64 64),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u100 Z180 100),Z4401,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u29 Z1044 29),Z5579,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1999 u40 40),Z6735,(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z2965⟩,⟨⟨Z343,Z4804,Z343,Z343⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R Z6044 u16 16) u80 80),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u60 Z2248 60),Z7167,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3339⟩,⟨⟨Z545,Z4974,Z545,Z545⟩,⟨(R u60 Z1433 60),(R (R Z6296 u16 16) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2421 109),(R (R (R Z7477 u16 16) u59 59) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4024,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z941 27),Z5368,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u100 Z1800 100),(R Z6568 u64 64),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u56 Z2746 56)⟩,⟨⟨(R u65 Z226 65),(R Z4592 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1108 24),(R Z5725 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z2121 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,⟨⟨(R u104 Z392 104),Z4831,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1329,(R Z6098 u64 64),Z1329,Z1329⟩,⟨(R u100 Z2286 100),Z7275,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3417⟩,⟨⟨Z575,Z5037,Z575,Z575⟩,⟨(R u93 Z1488 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2509 113),Z7532,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4219,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z993,Z5438,Z993,Z993⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6638,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R Z2786 u120 120)⟩,⟨⟨(R u14 Z267 14),Z4736,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u24 Z1151 24),Z5838,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2177,(R Z6879 u59 59),Z2177,Z2177⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z475,(R Z4877 u103 103),Z475,Z475⟩,⟨Z1355,(R Z6166 u64 64),Z1355,Z1355⟩,⟨(R u109 Z2323 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3495⟩,⟨⟨(R Z614 u80 80),Z5211,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1505 29),Z6382,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2530 49),Z7714,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4288,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1009,Z5501,Z1009,Z1009⟩,⟨(R Z1946 u40 40),Z6674,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨Z305,Z4778,Z305,Z305⟩,⟨(R u24 Z1204 24),Z6002,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2214 u59 59),Z6987,(R Z2214 u59 59),(R Z2214 u59 59)⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨(R Z511 u78 78),Z4939,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1416 27),Z6222,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2361 109),(R (R (R Z7442 u16 16) u59 59) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3572⟩,⟨⟨(R (R Z750 u13 13) u31 31),(R Z5260 u103 103),(R (R Z750 u13 13) u31 31),(R (R Z750 u13 13) u31 31)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z6438,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2587 49),(R Z7822 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3988,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z920,Z5331,Z920,Z920⟩,⟨(R Z1735 u36 36),Z6544,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2681⟩,⟨⟨Z184,Z4452,Z184,Z184⟩,⟨(R u93 Z1070 93),Z5620,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6757,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,Z2990⟩,⟨⟨(R Z350 u103 103),Z4808,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 (R u27 Z1267 27) 29),Z6062,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R u60 Z2258 60),Z7177,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3353⟩,⟨⟨(R Z559 u91 91),Z4986,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1456,(R (R Z6308 u16 16) u80 80),Z1456,Z1456⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z7483 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4043,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z968,Z5388,Z968,Z968⟩,⟨(R u100 Z1848 100),Z6582,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2754⟩,⟨⟨(R u65 Z239 65),Z4604,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1131,Z5736,Z1131,Z1131⟩,⟨Z2138,Z6799,Z2138,Z2138⟩,(R u60 Z3068 60)⟩,⟨⟨(R u65 Z434 65),Z4850,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1337,Z6114,Z1337,Z1337⟩,⟨(R u45 Z2302 45),(R (R Z7303 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3454⟩,⟨⟨Z585,Z5049,Z585,Z585⟩,⟨(R u93 Z1492 93),(R (R (R Z6344 u16 16) u59 59) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2514 113),(R Z7555 u59 59),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4232,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z997,Z5457,Z997,Z997⟩,⟨(R u45 Z1873 45),(R Z6646 u59 59),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u63 (R u56 Z2796 56) 63)⟩,⟨⟨Z285,Z4742,Z285,Z285⟩,⟨Z1160,Z5958,Z1160,Z1160⟩,⟨Z2182,Z6912,Z2182,Z2182⟩,Z3198⟩,⟨⟨Z488,Z4887,Z488,Z488⟩,⟨Z1359,(R (R Z6176 u16 16) u80 80),Z1359,Z1359⟩,⟨(R u109 Z2328 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3501⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5220,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),(R Z6396 u59 59),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2550 113),Z7719,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3773⟩⟩,⟨⟨⟨Z162,Z4316,Z162,Z162⟩,⟨Z1023,Z5533,Z1023,Z1023⟩,⟨(R u104 Z1951 104),Z6692,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z314,Z4785,Z314,Z314⟩,⟨(R u56 (R u24 Z1208 24) 56),Z6010,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2230,(R (R Z7036 u59 59) u64 64),Z2230,Z2230⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z519,Z4947,Z519,Z519⟩,⟨(R u60 (R u27 Z1420 27) 60),(R (R Z6234 u16 16) u80 80),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u45 Z2383 45),(R (R (R Z7451 u16 16) u59 59) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3591⟩,⟨⟨(R Z773 u80 80),Z5280,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1654 u88 88),(R Z6448 u64 64),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2603 113),(R Z7829 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5293,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1659,Z6510,Z1659,Z1659⟩,⟨(R u113 Z2614 113),(R Z7838 u59 59),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z167 u36 36),Z4349,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1031,(R Z5559 u103 103),Z1031,Z1031⟩,⟨(R u104 Z1966 104),(R Z6704 u59 59),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z2946⟩,⟨⟨Z323,Z4792,Z323,Z323⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z6024 u59 59),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2237,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2237,Z2237⟩,Z3321⟩,⟨⟨Z525,(R Z4958 u103 103),Z525,Z525⟩,⟨(R u60 Z1426 60),Z6256,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7469 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4007,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,(R Z5344 u103 103),Z927,Z927⟩,⟨Z1763,Z6554,Z1763,Z1763⟩,(R u113 Z2719 113)⟩,⟨⟨Z194,(R Z4524 u103 103),Z194,Z194⟩,⟨(R u93 Z1088 93),Z5636,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2083,Z6772,Z2083,Z2083⟩,(R Z2995 u124 124)⟩,⟨⟨(R u24 Z356 24),Z4819,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1307,Z6078,Z1307,Z1307⟩,⟨Z2272,(R (R Z7198 u16 16) u80 80),Z2272,Z2272⟩,Z3373⟩,⟨⟨(R Z564 u91 91),Z5010,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1469 29),(R (R Z6322 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u104 Z2478 104),(R (R (R (R Z7488 u16 16) u59 59) u64 64) u80 80),(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4065,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z985,Z5403,Z985,Z985⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z6594 u59 59),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,Z2779⟩,⟨⟨(R u14 Z256 14),(R Z4632 u103 103),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1143 u88 88),Z5800,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2152,Z6813,Z2152,Z2152⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4857,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1345,Z6142,Z1345,Z1345⟩,⟨(R u109 Z2314 109),Z7346,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3462⟩,⟨⟨Z594,Z5199,Z594,Z594⟩,⟨(R u93 Z1497 93),Z6358,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2519 113),Z7618,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4258,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1002 24),Z5479,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 Z1917 109),Z6658,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R Z295 u78 78),Z4769,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1195 u88 88),Z5976,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2187,(R (R Z6939 u16 16) u80 80),Z2187,Z2187⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z501,Z4922,Z501,Z501⟩,⟨(R (R (R u27 Z1382 27) u31 31) u59 59),Z6194,(R (R (R u27 Z1382 27) u31 31) u59 59),(R (R (R u27 Z1382 27) u31 31) u59 59)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3540⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5233,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1531 93),Z6414,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2555 113),(R Z7729 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5313,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6520,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2626,(R Z7845 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u100 Z176 100),Z4388,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1040 u88 88),Z5567,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1995,(R (R Z6716 u16 16) u80 80),Z1995,Z1995⟩,(R u60 Z2959 60)⟩,⟨⟨Z332,Z4799,Z332,Z332⟩,⟨(R u24 Z1218 24),Z6034,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2242,Z7154,Z2242,Z2242⟩,Z3333⟩,⟨⟨Z539,Z4968,Z539,Z539⟩,⟨Z1430,Z6282,Z1430,Z1430⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4016,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z933,Z5350,Z933,Z933⟩,⟨(R Z1788 u36 36),(R Z6562 u59 59),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2734⟩,⟨⟨(R u1 Z206 1),Z4547,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1098 24),Z5718,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u109 Z2110 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R (R Z3047 u91 91) u124 124) u127 127)⟩,⟨⟨Z380,Z4827,Z380,Z380⟩,⟨Z1323,Z6090,Z1323,Z1323⟩,⟨(R u100 Z2279 100),Z7241,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3388⟩,⟨⟨Z569,(R Z5031 u103 103),Z569,Z569⟩,⟨(R u93 Z1485 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2506 113),Z7498,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4104,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z990 24),Z5424,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u100 Z1860 100),Z6630,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R Z2783 u120 120)⟩,⟨⟨Z263,Z4676,Z263,Z263⟩,⟨(R Z1147 u88 88),(R Z5821 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2171,Z6834,Z2171,Z2171⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u14 Z466 14),Z4871,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1350,Z6156,Z1350,Z1350⟩,⟨(R u109 Z2320 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3488⟩,⟨⟨Z611,Z5203,Z611,Z611⟩,⟨(R u29 Z1501 29),Z6374,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2526 49),Z7627,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4278,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1006 24),Z5489,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1942,(R Z6666 u59 59),Z1942,Z1942⟩,(R u56 Z2841 56)⟩,⟨⟨(R Z299 u78 78),Z4775,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1199 u88 88),Z5988,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2198,(R (R Z6943 u16 16) u80 80),Z2198,Z2198⟩,(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩,⟨⟨(R Z508 u78 78),Z4928,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1413,Z6208,Z1413,Z1413⟩,⟨(R u109 Z2356 109),(R (R Z7439 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3564⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z5242,(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1582 93),Z6428,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2575,(R (R Z7768 u59 59) u64 64),Z2575,Z2575⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3976,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z906,Z5325,Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6534,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u100 Z2664 100)⟩,⟨⟨Z181,Z4404,Z181,Z181⟩,⟨(R u29 Z1056 29),(R Z5600 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z2001 u40 40),Z6748,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2978⟩,⟨⟨Z347,(R Z4805 u103 103),Z347,Z347⟩,⟨(R u24 Z1222 24),Z6046,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u60 Z2252 60),(R Z7168 u59 59),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3341⟩,⟨⟨Z547,Z4977,Z547,Z547⟩,⟨Z1450,(R (R Z6298 u16 16) u80 80),Z1450,Z1450⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4028,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z953 27),Z5383,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R Z1817 u103 103),Z6574,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u56 Z2748 56)⟩,⟨⟨(R u65 Z227 65),Z4596,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1111 24),(R Z5727 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2122 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3051 u91 91) u127 127)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4832,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1330,Z6102,Z1330,Z1330⟩,⟨(R Z2291 u124 124),(R Z7291 u64 64),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3434⟩,⟨⟨Z579,Z5040,Z579,Z579⟩,⟨(R u93 Z1489 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),(R Z7550 u59 59),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4220,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z994 24),Z5441,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u100 Z1864 100),Z6640,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2787⟩,⟨⟨Z270,Z4737,Z270,Z270⟩,⟨(R u24 Z1154 24),Z5845,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2178,(R (R Z6883 u59 59) u64 64),Z2178,Z2178⟩,(R Z3183 u61 61)⟩,⟨⟨(R u14 Z476 14),(R Z4878 u103 103),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1356,Z6170,Z1356,Z1356⟩,⟨(R u109 Z2324 109),(R (R Z7407 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3496⟩,⟨⟨Z615,Z5213,Z615,Z615⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6386,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2531 49),(R Z7716 u59 59),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3762⟩⟩,⟨⟨⟨Z139,Z4292,Z139,Z139⟩,⟨Z1017,Z5514,Z1017,Z1017⟩,⟨(R Z1947 u40 40),Z6676,(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,⟨⟨Z308,Z4779,Z308,Z308⟩,⟨(R u56 (R u24 Z1205 24) 56),Z6004,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2221,Z7017,Z2221,Z2221⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z512,Z4941,Z512,Z512⟩,⟨(R u60 (R u27 Z1417 27) 60),Z6224,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u109 Z2363 109),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3574⟩,⟨⟨Z767,Z5261,Z767,Z767⟩,⟨Z1639,(R Z6442 u59 59),Z1639,Z1639⟩,⟨(R u49 Z2588 49),Z7823,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3990,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z921,(R Z5332 u103 103),Z921,Z921⟩,⟨(R Z1736 u36 36),Z6546,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R Z2705 u61 61)⟩,⟨⟨(R u100 Z185 100),Z4519,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u93 Z1076 93),Z5623,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R (R Z6764 u16 16) u80 80),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,Z2991⟩,⟨⟨(R Z351 u103 103),Z4811,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1286 93),Z6064,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 Z2261 60),Z7181,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3357⟩,⟨⟨Z560,Z4989,Z560,Z560⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z6310 u16 16) u80 80),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u104 Z2466 104),(R (R (R Z7484 u16 16) u59 59) u80 80),(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4044,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R Z5392 u103 103),Z969,Z969⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6584,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,Z2768⟩,⟨⟨Z244,Z4615,Z244,Z244⟩,⟨Z1138,Z5738,Z1138,Z1138⟩,⟨Z2144,Z6801,Z2144,Z2144⟩,(R u60 Z3072 60)⟩,⟨⟨(R u65 Z440 65),(R Z4851 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,Z6118,Z1341,Z1341⟩,⟨(R u45 Z2303 45),(R (R (R Z7305 u16 16) u59 59) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3455⟩,⟨⟨(R Z588 u16 16),Z5193,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1493 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),(R (R Z7566 u59 59) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4236,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z998,Z5459,Z998,Z998⟩,⟨(R u45 Z1879 45),(R Z6648 u59 59),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u56 Z2797 56)⟩,⟨⟨Z286,Z4744,Z286,Z286⟩,⟨Z1161,Z5962,Z1161,Z1161⟩,⟨Z2183,(R (R Z6917 u16 16) u80 80),Z2183,Z2183⟩,Z3206⟩,⟨⟨Z489,Z4889,Z489,Z489⟩,⟨(R u27 Z1362 27),Z6178,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2329,(R (R Z7417 u16 16) u80 80),Z2329,Z2329⟩,Z3505⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5224,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6398 u64 64),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2551 113),(R Z7721 u59 59),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3803⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4334,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1024,(R Z5534 u103 103),Z1024,Z1024⟩,⟨(R u104 Z1953 104),(R Z6694 u59 59),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u113 Z2933 113)⟩,⟨⟨Z315,Z4786,Z315,Z315⟩,⟨(R u24 Z1209 24),Z6014,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2231,(R (R Z7053 u16 16) u80 80),Z2231,Z2231⟩,Z3317⟩,⟨⟨(R u27 Z520 27),Z4950,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u60 (R u27 Z1422 27) 60),(R (R Z6236 u16 16) u80 80),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u45 Z2384 45),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3593⟩,⟨⟨(R Z774 u80 80),Z5283,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1655 u80 80),Z6494,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2604 113),(R Z7830 u59 59),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5296,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6512,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2615 113),(R Z7839 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z173,Z4350,Z173,Z173⟩,⟨(R Z1036 u88 88),(R Z5560 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1969,(R Z6708 u64 64),Z1969,Z1969⟩,(R u60 Z2949 60)⟩,⟨⟨Z328,Z4793,Z328,Z328⟩,⟨(R u24 Z1215 24),(R Z6026 u64 64),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2238,Z7082,Z2238,Z2238⟩,Z3323⟩,⟨⟨(R u27 Z528 27),Z4961,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1427,Z6258,Z1427,Z1427⟩,⟨(R u45 Z2395 45),(R (R Z7470 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4008,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z930,Z5345,Z930,Z930⟩,⟨Z1765,Z6556,Z1765,Z1765⟩,(R u113 Z2720 113)⟩,⟨⟨(R u1 Z195 1),Z4528,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1091,Z5638,Z1091,Z1091⟩,⟨(R u45 Z2084 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u24 Z359 24),Z4820,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1317,Z6080,Z1317,Z1317⟩,⟨(R u100 Z2273 100),(R (R Z7199 u16 16) u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3375⟩,⟨⟨Z565,(R Z5021 u103 103),Z565,Z565⟩,⟨(R u29 Z1477 29),(R (R Z6324 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2484 u80 80),Z7494,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4088,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z986 u91 91),Z5410,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z6596 u59 59),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,Z2780⟩,⟨⟨(R u14 Z258 14),(R Z4643 u103 103),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1144 u88 88),Z5802,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2156,Z6814,Z2156,Z2156⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z455,(R Z4868 u103 103),Z455,Z455⟩,⟨Z1347,Z6146,Z1347,Z1347⟩,⟨(R u109 Z2316 109),(R Z7351 u59 59),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3463⟩,⟨⟨Z599,(R Z5200 u103 103),Z599,Z599⟩,⟨(R u93 Z1498 93),Z6362,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2521 113),Z7619,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4260,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1003,(R Z5481 u103 103),Z1003,Z1003⟩,⟨(R Z1920 u103 103),Z6660,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨Z296,Z4770,Z296,Z296⟩,⟨(R Z1196 u88 88),Z5978,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2188,(R (R Z6940 u16 16) u80 80),Z2188,Z2188⟩,(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z505,Z4923,Z505,Z505⟩,⟨(R (R (R u27 Z1383 27) u31 31) u59 59),Z6196,(R (R (R u27 Z1383 27) u31 31) u59 59),(R (R (R u27 Z1383 27) u31 31) u59 59)⟩,⟨(R u45 Z2337 45),(R (R Z7434 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3547⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5236,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1533 93),Z6422,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2556 113),(R Z7730 u59 59),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5314,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6524,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2628,(R Z7849 u59 59),Z2628,Z2628⟩⟩,⟨⟨(R u100 Z177 100),(R Z4392 u103 103),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1041 u88 88),Z5570,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1996,(R (R Z6733 u16 16) u80 80),Z1996,Z1996⟩,(R u60 Z2961 60)⟩,⟨⟨Z334,Z4800,Z334,Z334⟩,⟨(R u56 (R u24 Z1219 24) 56),Z6038,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u60 Z2245 60),(R Z7156 u59 59),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3335⟩,⟨⟨Z542,Z4970,Z542,Z542⟩,⟨(R u60 Z1431 60),Z6284,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2409 109),(R (R Z7475 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4019 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,Z5364,Z934,Z934⟩,⟨(R Z1789 u36 36),(R Z6564 u59 59),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u56 Z2736 56)⟩,⟨⟨(R Z218 u13 13),Z4548,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u24 Z1106 24),Z5720,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u109 Z2115 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R (R Z3048 u91 91) u124 124) u127 127)⟩,⟨⟨(R u104 Z383 104),Z4829,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1327,(R Z6094 u59 59),Z1327,Z1327⟩,⟨Z2281,Z7244,Z2281,Z2281⟩,Z3395⟩,⟨⟨Z573,(R Z5034 u103 103),Z573,Z573⟩,⟨(R u93 Z1486 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2507 113),(R Z7499 u59 59),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4192,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z991,Z5426,Z991,Z991⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6632,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,(R Z2784 u120 120)⟩,⟨⟨(R u14 Z264 14),Z4704,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1148,(R Z5823 u103 103),Z1148,Z1148⟩,⟨Z2172,Z6871,Z2172,Z2172⟩,Z3158⟩,⟨⟨(R u14 Z471 14),Z4874,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1353,Z6158,Z1353,Z1353⟩,⟨(R u109 Z2321 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3489⟩,⟨⟨(R Z612 u80 80),Z5206,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6378,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2528 49),(R Z7628 u59 59),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4280,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1007 24),Z5492,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1943,(R Z6668 u59 59),Z1943,Z1943⟩,(R u56 (R u24 Z2844 24) 56)⟩,⟨⟨Z300,(R Z4776 u103 103),Z300,Z300⟩,⟨Z1200,Z5990,Z1200,Z1200⟩,⟨Z2204,(R (R (R Z6944 u16 16) u59 59) u80 80),Z2204,Z2204⟩,Z3306⟩,⟨⟨Z509,Z4932,Z509,Z509⟩,⟨(R u27 Z1414 27),Z6210,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2358 109),(R (R Z7440 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3566⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z5245,(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1593 93),Z6430,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2578 49),(R Z7785 u59 59),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3983,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z907,Z5327,Z907,Z907⟩,⟨Z1712,Z6536,Z1712,Z1712⟩,(R u100 Z2670 100)⟩,⟨⟨(R u100 Z182 100),Z4436,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u29 Z1057 29),Z5603,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z2002 u40 40),(R (R Z6749 u16 16) u80 80),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z2979⟩,⟨⟨(R Z348 u103 103),Z4806,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1254,Z6050,Z1254,Z1254⟩,⟨(R u60 Z2254 60),(R (R Z7172 u59 59) u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3351⟩,⟨⟨Z551,Z4980,Z551,Z551⟩,⟨Z1451,(R (R Z6300 u16 16) u80 80),Z1451,Z1451⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z7481 u16 16) u59 59) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4029,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u27 Z954 27),Z5384,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6576,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u56 Z2749 56)⟩,⟨⟨(R u65 Z232 65),Z4600,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1114,(R Z5730 u103 103),Z1114,Z1114⟩,⟨Z2133,(R (R (R Z6791 u16 16) u59 59) u80 80),Z2133,Z2133⟩,(R u60 Z3066 60)⟩,⟨⟨(R u1 Z408 1),Z4833,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1335,Z6106,Z1335,Z1335⟩,⟨(R u45 Z2297 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3451⟩,⟨⟨Z580,Z5042,Z580,Z580⟩,⟨(R u93 Z1490 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),Z7552,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4223 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z995 24),Z5455,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u100 Z1868 100),Z6642,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u63 (R u56 Z2789 56) 63)⟩,⟨⟨Z276,Z4738,Z276,Z276⟩,⟨(R u24 Z1155 24),Z5855,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2179,(R (R Z6886 u16 16) u80 80),Z2179,Z2179⟩,Z3195⟩,⟨⟨(R u14 Z478 14),(R Z4881 u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1357,Z6172,Z1357,Z1357⟩,⟨(R u109 Z2325 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3498⟩,⟨⟨(R Z616 u80 80),Z5215,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1507 29),Z6390,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2532 49),(R Z7717 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3763⟩⟩,⟨⟨⟨Z141,Z4296,Z141,Z141⟩,⟨Z1018,Z5516,Z1018,Z1018⟩,⟨(R Z1948 u40 40),Z6680,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R (R Z2916 u59 59) u61 61)⟩,⟨⟨Z309,Z4782,Z309,Z309⟩,⟨(R u24 Z1206 24),Z6006,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2225,Z7022,Z2225,Z2225⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R u27 Z515 27),Z4943,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1418 27),(R Z6228 u59 59),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R Z2381 u78 78),(R (R Z7448 u16 16) u80 80),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3575⟩,⟨⟨(R Z771 u80 80),Z5263,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1645,(R Z6444 u59 59),Z1645,Z1645⟩,⟨(R u49 Z2591 49),Z7827,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨Z35,Z3992,Z35,Z35⟩,⟨Z922,Z5333,Z922,Z922⟩,⟨(R u100 Z1749 100),Z6548,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u100 Z186 100),Z4520,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u93 Z1077 93),(R Z5627 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z2071 104),Z6766,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z2992⟩,⟨⟨(R Z352 u103 103),Z4813,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1287 93),Z6066,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2264 u36 36),(R (R Z7191 u16 16) u80 80),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3359⟩,⟨⟨(R Z561 u91 91),Z5003,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R Z6312 u16 16) u80 80),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u104 Z2469 104),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4056,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z972,(R Z5395 u103 103),Z972,Z972⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6586,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,Z2769⟩,⟨⟨Z247,(R Z4624 u103 103),Z247,Z247⟩,⟨Z1139,Z5745,Z1139,Z1139⟩,⟨Z2145,Z6803,Z2145,Z2145⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4852,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1342,Z6126,Z1342,Z1342⟩,⟨(R u45 Z2306 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3456⟩,⟨⟨(R Z590 u16 16),Z5194,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1494 93),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2516 113),Z7583,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4247,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z999,(R Z5473 u103 103),Z999,Z999⟩,⟨(R u45 Z1886 45),(R Z6652 u64 64),(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R u63 Z2807 63)⟩,⟨⟨Z289,Z4746,Z289,Z289⟩,⟨Z1167,(R (R Z5970 u16 16) u80 80),Z1167,Z1167⟩,⟨Z2184,(R (R Z6932 u16 16) u80 80),Z2184,Z2184⟩,Z3207⟩,⟨⟨Z495,Z4892,Z495,Z495⟩,⟨(R u27 Z1368 27),Z6182,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7419 u16 16) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3506⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5227 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),Z6406,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2552 113),Z7723,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3823⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4336,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1025,Z5535,Z1025,Z1025⟩,⟨(R u104 Z1954 104),(R Z6696 u59 59),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u113 Z2934 113)⟩,⟨⟨Z316,Z4788,Z316,Z316⟩,⟨(R u56 (R u24 Z1210 24) 56),Z6016,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2234,(R (R Z7078 u16 16) u80 80),Z2234,Z2234⟩,Z3318⟩,⟨⟨Z521,Z4952,Z521,Z521⟩,⟨(R u60 (R u27 Z1423 27) 60),Z6238,(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z7459 u16 16) u59 59) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3594⟩,⟨⟨Z776,(R Z5285 u103 103),Z776,Z776⟩,⟨(R (R Z1656 u80 80) u88 88),Z6498,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),(R Z7831 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26121 ok26121)
