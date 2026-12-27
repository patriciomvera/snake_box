import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s35143 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 2056272) (lf 57349)) (node (lf 91276186993368266130636814) (lf 1008918473160097859) (lf 972868789043773462) (lf 91276186993368266130636814)) (node (lf 112713499443340) (lf 9150449847353957941294) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203773452463) (lf 131948912214094) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1122313) (lf 136350381572163) (lf 74772159791112) (lf 1122313)) (node (lf 9002857884217955877012) (lf 1135030262339436640) (lf 7305793448880598712356) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 9298023803242437673012) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827109511223) (lf 137997836484616) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12080816274) (lf 878301994572759086) (lf 891789696731316236) (lf 12080816274)) (node (lf 4362575917) (lf 1144026463994478632) (lf 13153894448) (lf 4362575917)) (node (lf 1585320401457348688) (lf 9371864823832450269238) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902529118) (lf 675621316220600340) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412526040113556504708) (lf 100066497560630) (lf 8559964871516177481748) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 8265042159511796252716) (lf 1044942872938086468) (lf 1026932878448541828)) (node (lf 16040911015) (lf 8855446067257749012544) (lf 16040911015) (lf 16040911015)) (node (lf 3244331) (lf 138001997414448) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3539297) (lf 2056300) (lf 1335435)) (node (lf 26941189365801) (lf 117660831105102) (lf 1107986673470193686) (lf 26941189365801)) (node (lf 62127843434573) (lf 8855355985369596788782) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 1135043453861691470) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155085) (lf 13086867496) (lf 972885280778911752) (lf 1155085)) (node (lf 135802102669463) (lf 819749693805658152) (lf 1098997067341004836) (lf 135802102669463)) (node (lf 1007711) (lf 963869282075787316) (lf 1007711) (lf 1007711)) (node (lf 140204310421719) (lf 1130537656016338952) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117657878806662) (lf 1008901984982138926) (lf 118756651925516) (lf 117657878806662)) (node (lf 4362592311) (lf 1135030259721961512) (lf 1099005860212703280) (lf 4362592311)) (node (lf 1892581) (lf 9150548930943806783542) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 1130494776001740822) (lf 3326211) (lf 3326211))) (node (node (lf 57727112241189) (lf 900825483422752832) (lf 882786895388868628) (lf 57727112241189)) (node (lf 1646665) (lf 1144008871808450604) (lf 130855172161606) (lf 1646665)) (node (lf 132506789404873) (lf 963880277192065096) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506485) (lf 16845832272) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9463472261) (lf 3342701) (lf 5534689829625983565832) (lf 9463472261)) (node (lf 7717969971) (lf 131948912214083) (lf 10067214358) (lf 7717969971)) (node (lf 102158438002440724053245970) (lf 1144009971320127534) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 1144052852273938516) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154239495) (lf 810742494416699427) (lf 118756383490056) (lf 3154239495)) (node (lf 105565532897460) (lf 1008905279020367912) (lf 891813892429758502) (lf 105565532897460)) (node (lf 1663131) (lf 8855446060660679245876) (lf 1663131) (lf 1663131)) (node (lf 206716307161192) (lf 1130511268005314572) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1279072875734794252) (lf 900827139937992756) (lf 972867688995258382) (lf 1279072875734794252)) (node (lf 1581121) (lf 6715425585324827770924) (lf 14497022032) (lf 1581121)) (node (lf 7852597349) (lf 7896107289032050409536) (lf 7852597349) (lf 7852597349)) (node (lf 3162383) (lf 138001058660388) (lf 3162383) (lf 3162383))) (node (node (lf 8633859947400709554314) (lf 1080971125838446656) (lf 972885281584218132) (lf 8633859947400709554314)) (node (lf 128107668906183) (lf 9150666019036560490540) (lf 16509747280) (lf 128107668906183)) (node (lf 68727060930667) (lf 9371954905720602493000) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178821) (lf 1130531062973005892) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 972867688592605192) (lf 2617368583)) (node (lf 11363716799950764670996) (lf 1080981571400237142) (lf 891802890870849572) (lf 11363716799950764670996)) (node (lf 65426780905495) (lf 7084369478396991160372) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641320629) (lf 9372081019704308629600) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10134659219) (lf 1008900885470511148) (lf 972858892767887372) (lf 10134659219)) (node (lf 1548459) (lf 918844280247222312) (lf 1108004266729979942) (lf 1548459)) (node (lf 138553499295948) (lf 9150449851752004452406) (lf 138553499295948) (lf 138553499295948)) (node (lf 2056315) (lf 1130494775464869902) (lf 2056315) (lf 2056315))) (node (node (lf 1400995) (lf 1080971125033140276) (lf 118759604994062) (lf 1400995)) (node (lf 1630403) (lf 9150404810258172526636) (lf 15973417070) (lf 1630403)) (node (lf 7449944167) (lf 1008911876090347584) (lf 7449944167) (lf 7449944167)) (node (lf 3408159) (lf 91269867634726) (lf 3408159) (lf 3408159))) (node (node (lf 103365704237220) (lf 109964249694280) (lf 127553281785876) (lf 103365704237220)) (node (lf 13758980235) (lf 7084369475098456277038) (lf 13758980235) (lf 13758980235)) (node (lf 62129856897071) (lf 1144026463994544204) (lf 62129856897071) (lf 62129856897071)) (node (lf 3408207) (lf 1071965573368102982) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 548871) (lf 3391835) (lf 1769595) (lf 548871)) (node (lf 91277957943850287122137102) (lf 1117004870861127756) (lf 101165136478230) (lf 91277957943850287122137102)) (node (lf 61028331806791) (lf 900815588220796974) (lf 61028331806791) (lf 61028331806791)) (node (lf 1144046262788341934) (lf 1008923970718318670) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 4899020805) (lf 107214463729704) (lf 1098953083654111240) (lf 4899020805)) (node (lf 65424633159703) (lf 1144037459110920259) (lf 8781532974780047196196) (lf 65424633159703)) (node (lf 136904298930391) (lf 900818887158333492) (lf 136904298930391) (lf 136904298930391)) (node (lf 69826975162455) (lf 1130511267736879112) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1237015) (lf 900815587817930787) (lf 882806691430170636) (lf 1237015)) (node (lf 499765) (lf 138546787237928) (lf 13288128560) (lf 499765)) (node (lf 193520556818512) (lf 1080963973643878454) (lf 193520556818512) (lf 193520556818512)) (node (lf 140204310388927) (lf 101165472841748) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88859811084653856798556166) (lf 963877534855512118) (lf 7231862348601457147924) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 918828887218683948) (lf 134153572876356) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 9298239982621621616704) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 138004279394352) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3260771) (lf 16846323828) (lf 7158066364012550996100)) (node (lf 62125695688745) (lf 138549404860494) (lf 107762206408726) (lf 62125695688745)) (node (lf 53331750395977) (lf 95663149400110) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175186152) (lf 1080981565829988436) (lf 16175186152) (lf 16175186152))) (node (node (lf 5167751181) (lf 117660831105064) (lf 107761266884616) (lf 5167751181)) (node (lf 135802505322663) (lf 819750793317302312) (lf 8781695104366632828964) (lf 135802505322663)) (node (lf 1810643) (lf 1144013269854961716) (lf 1810643) (lf 1810643)) (node (lf 140204310192311) (lf 16845438984) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1543675913) (lf 1080971124630487086) (lf 9396125708) (lf 1543675913)) (node (lf 4228309039) (lf 1135043453861691432) (lf 16509747248) (lf 4228309039)) (node (lf 1876131) (lf 9150593966940080570422) (lf 1876131) (lf 1876131)) (node (lf 3482023) (lf 1130512368188047382) (lf 3482023) (lf 3482023))) (node (node (lf 26940786647049) (lf 105558351306816) (lf 1044916484390125588) (lf 26940786647049)) (node (lf 57729796874311) (lf 1116987273641623596) (lf 14496399440) (lf 57729796874311)) (node (lf 136904835899593) (lf 1135017065582280776) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424567) (lf 16845832300) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 7231790284410349322248) (lf 10000375941)) (node (lf 16308936883) (lf 136347495596099) (lf 747687701318516772) (lf 16308936883)) (node (lf 1089988771729391762) (lf 9298122879135705120814) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 9371954913417183887446) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 864785690951942188) (lf 1098953083654602760) (lf 11745222795)) (node (lf 136352328261812) (lf 918834384642424872) (lf 1071957877524906022) (lf 136352328261812)) (node (lf 6510321741) (lf 9150666023434607001652) (lf 6510321741) (lf 6510321741)) (node (lf 136905775554745) (lf 138003205947404) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 157236471513110) (lf 98966985883700) (lf 9002749776382260445198) (lf 157236471513110)) (node (lf 1441187619047702576) (lf 810742496564248620) (lf 1507408) (lf 1441187619047702576)) (node (lf 7315693637) (lf 9298059838636526469184) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 90170356236324) (lf 3375385) (lf 3375385))) (node (node (lf 59926403964941) (lf 1135012670153392192) (lf 8560181044298291658772) (lf 59926403964941)) (node (lf 119310502109321) (lf 9372080991117006307372) (lf 1769580) (lf 119310502109321)) (node (lf 62129722662989) (lf 112155823816780) (lf 62129722662989) (lf 62129722662989)) (node (lf 3342661) (lf 1130534361507938372) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 3441021) (lf 90169080578056) (lf 4765048839)) (node (lf 134702322573461) (lf 1117010368419266646) (lf 1071946878650023972) (lf 134702322573461)) (node (lf 12618104422856248573974) (lf 8264961099116549947444) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641205941) (lf 9372081032898448162936) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7748434236364146507923) (lf 1080971124496269356) (lf 828744804203675660) (lf 7748434236364146507923)) (node (lf 1564843) (lf 1008916274136809512) (lf 11140956198) (lf 1564843)) (node (lf 8523620447) (lf 900819986669961270) (lf 8523620447) (lf 8523620447)) (node (lf 2089211) (lf 1130512367651176462) (lf 2089211) (lf 2089211))) (node (node (lf 24741763391493) (lf 1135006070465912884) (lf 108861181181966) (lf 24741763391493)) (node (lf 46734412161093) (lf 7527136367765052981292) (lf 8560181070686570725444) (lf 46734412161093)) (node (lf 7986864231) (lf 1144019866924728384) (lf 7986864231) (lf 7986864231)) (node (lf 3522847) (lf 1130531060959739942) (lf 3522847) (lf 3522847))) (node (node (lf 103365704188044) (lf 1008916274136809507) (lf 738672805482364950) (lf 103365704188044)) (node (lf 59928551710733) (lf 819750795330633774) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438324303) (lf 9371909871923351961676) (lf 69826438324303) (lf 69826438324303)) (node (lf 3211601) (lf 13288562758) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 1130534363923857512) (lf 1204357)) (node (lf 131404458746023) (lf 1144026466477916236) (lf 1107967979624464406) (lf 131404458746023)) (node (lf 61028197556239) (lf 8855337970971087274030) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856946257) (lf 1144031961552699470) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13490004101) (lf 105557613084712) (lf 101164197216264) (lf 13490004101)) (node (lf 11437512784544503480342) (lf 1144046259834699888) (lf 8560181053094384680996) (lf 11437512784544503480342)) (node (lf 136354476007638) (lf 9371846808334429126708) (lf 136354476007638) (lf 136354476007638)) (node (lf 140204444672243) (lf 137997836746760) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 450583) (lf 95662746484771) (lf 8560172032700990390284) (lf 450583)) (node (lf 1024061) (lf 138546787287080) (lf 134148203872304) (lf 1024061)) (node (lf 123709958095064) (lf 963870381587464246) (lf 123709958095064) (lf 123709958095064)) (node (lf 1148555359906676926) (lf 891797948303196180) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 127005875364007) (lf 1008913531129298998) (lf 747678905225494548) (lf 127005875364007)) (node (lf 127008023060679) (lf 8855355984270085161004) (lf 108858899562566) (lf 127008023060679)) (node (lf 66527500509225) (lf 9372081002112122585152) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211569) (lf 138005084799024) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483101701) (lf 3211625) (lf 972854494452875272) (lf 2483101701)) (node (lf 62126769446957) (lf 139651063988302) (lf 1071939182068891670) (lf 62126769446957)) (node (lf 12396644407632502292552) (lf 1116988373153202222) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1974504) (lf 1080987063388209236) (lf 1974504) (lf 1974504))) (node (node (lf 112711552835723) (lf 131948911853603) (lf 891787500258377736) (lf 112711552835723)) (node (lf 9076653869361651925142) (lf 963865983540641832) (lf 130852890460196) (lf 9076653869361651925142)) (node (lf 1827027) (lf 1116991671688134708) (lf 1827027) (lf 1827027)) (node (lf 9150697582724241866934) (lf 698140415009931276) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 18790662152) (lf 1135014320159031342) (lf 6051207674188580175886) (lf 18790662152)) (node (lf 8523341871) (lf 7084333445201925619756) (lf 1044942878038360132) (lf 8523341871)) (node (lf 1892515) (lf 9298239977124063477814) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 1071941933532561430) (lf 3178761) (lf 3178761))) (node (node (lf 1400875) (lf 105558753960000) (lf 891813891221798932) (lf 1400875)) (node (lf 44535120437257) (lf 8855401020266358947884) (lf 1769552) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 1117002666804412488) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522875) (lf 2056376) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 8559955857719852957704) (lf 13221666949)) (node (lf 8929043885775664726162) (lf 138551552344148) (lf 972868789983297572) (lf 8929043885775664726162)) (node (lf 12544308438262509879364) (lf 9298167915131978907694) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727597867093) (lf 9298276023513268551766) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171597) (lf 918828892922937388) (lf 135249057988616) (lf 1171597)) (node (lf 1007677) (lf 1135007169977434152) (lf 972886382303821862) (lf 1007677)) (node (lf 8389369941) (lf 9372080995515052818484) (lf 8389369941) (lf 8389369941)) (node (lf 136905641238745) (lf 137998105411596) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1835200) (lf 107214463991860) (lf 8560036925811680657422) (lf 1835200)) (node (lf 12953559225) (lf 9297969755648862617644) (lf 135254427238518) (lf 12953559225)) (node (lf 6778560549) (lf 7896125303430559924288) (lf 6778560549) (lf 6778560549)) (node (lf 3522841) (lf 16845668388) (lf 3522841) (lf 3522841))) (node (node (lf 59926403915789) (lf 1144019866924638272) (lf 81371108868116) (lf 59926403915789)) (node (lf 972888033719779464) (lf 7527082325669036064814) (lf 135255500439656) (lf 972888033719779464)) (node (lf 68726792429645) (lf 1117004865827618892) (lf 68726792429645) (lf 68726792429645)) (node (lf 3293511) (lf 13154345028) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 3359103) (lf 747672310303211528) (lf 13355786375)) (node (lf 101716973625493) (lf 1144031964036055126) (lf 882806693040783396) (lf 101716973625493)) (node (lf 135804250415303) (lf 9371765743541136310324) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135043461982863540) (lf 1130480481410842632) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 172037) (lf 1135014320024813612) (lf 828752500785184780) (lf 172037)) (node (lf 1466523) (lf 1144024264971190312) (lf 12348686384) (lf 1466523)) (node (lf 778327) (lf 9371846809433940754486) (lf 778327) (lf 778327)) (node (lf 14020088513050675216444) (lf 85221681496078) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88255274414894044026257412) (lf 864791194952532022) (lf 14496677902) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 8265006130714777223212) (lf 1044942872669454404) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 1116998268757901376) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 1130534359494672422) (lf 3309861) (lf 3309861))) (node (node (lf 34637904994343) (lf 1135017070347386952) (lf 972867689532129302) (lf 34637904994343)) (node (lf 59928551661581) (lf 9297978763947629002798) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438094895) (lf 9371954907919625748556) (lf 69826438094895) (lf 69826438094895)) (node (lf 3227987) (lf 127553751547984) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 16846225512) (lf 1204359)) (node (lf 1071952929991475342) (lf 13086916686) (lf 101165136740374) (lf 1071952929991475342)) (node (lf 100949364644900102929465358) (lf 918829986730311726) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856716849) (lf 1144037459110920270) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5033271307) (lf 112155286634531) (lf 1071957875511640072) (lf 5033271307)) (node (lf 105015777091735) (lf 1144052854756982908) (lf 11006509092) (lf 105015777091735)) (node (lf 778333) (lf 8265060178308352278580) (lf 778333) (lf 778333)) (node (lf 140204444672183) (lf 1130531058946473992) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5838921751) (lf 107214061338670) (lf 118756651696140) (lf 5838921751)) (node (lf 12685058221) (lf 1135024762163740712) (lf 130856380121136) (lf 12685058221)) (node (lf 876647) (lf 1135007169977679926) (lf 876647) (lf 876647)) (node (lf 3195139) (lf 137998642282516) (lf 3195139) (lf 3195139))) (node (node (lf 1035927981061849222) (lf 1135014320695902262) (lf 8560036929110215540756) (lf 1035927981061849222)) (node (lf 963880284776317062) (lf 963864884029276204) (lf 14497136710) (lf 963880284776317062)) (node (lf 108807751456828358694338600) (lf 8855355999663247949896) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309875) (lf 107764488822852) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630618117) (lf 3178861) (lf 6124958618387998687240) (lf 4630618117)) (node (lf 11216124835161333678120) (lf 117660831105108) (lf 1108004265656238102) (lf 11216124835161333678120)) (node (lf 12396716473473078755400) (lf 1008901980485746734) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7986896979) (lf 1135039055815114836) (lf 7986896979) (lf 7986896979))) (node (node (lf 918828891447050372) (lf 138551552344104) (lf 74774039101448) (lf 918828891447050372)) (node (lf 106115288719541) (lf 900818886352863272) (lf 1044926379994775590) (lf 106115288719541)) (node (lf 1728715) (lf 8855401024664405458996) (lf 1728715) (lf 1728715)) (node (lf 66528440393833) (lf 85221546786828) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 156134677839884) (lf 878301994975412276) (lf 738668407435853838) (lf 156134677839884)) (node (lf 17114341567) (lf 7895990184446622285868) (lf 108863999836230) (lf 17114341567)) (node (lf 1990819) (lf 9372080996614564446262) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 16845553686) (lf 3326217) (lf 3326217))) (node (node (lf 11611234443) (lf 1008911880586788928) (lf 1098979474081218580) (lf 11611234443)) (node (lf 12101424440460528091144) (lf 8855446056262632734764) (lf 15570108496) (lf 12101424440460528091144)) (node (lf 7449976939) (lf 8855401035659521736776) (lf 7449976939) (lf 7449976939)) (node (lf 3473729) (lf 138001863278660) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1543577607) (lf 3424633) (lf 82472499068936) (lf 1543577607)) (node (lf 64324987297813) (lf 139651063988308) (lf 9002758795676143108132) (lf 64324987297813)) (node (lf 102762974726246480931749908) (lf 9372026949020989390894) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329169461) (lf 9298240000213807661152) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1204243) (lf 94568939421740) (lf 666609713886167052) (lf 1204243)) (node (lf 417835) (lf 1008911876090232872) (lf 1098969576328790054) (lf 417835)) (node (lf 1024093) (lf 864791189650931766) (lf 1024093) (lf 1024093)) (node (lf 1121531563521933528) (lf 16845471756) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 352291) (lf 1008905279020367907) (lf 118756785651726) (lf 352291)) (node (lf 581699) (lf 819749695819005996) (lf 1099005864776204392) (lf 581699)) (node (lf 16443547845) (lf 9298077853035035983936) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 138001058676774) (lf 3473693) (lf 3473693))) (node (node (lf 90673421238059478307602444) (lf 109964249645128) (lf 1098997066267262996) (lf 90673421238059478307602444)) (node (lf 1044953874296242312) (lf 8264952088618760306734) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 110016824881924623630630988) (lf 1008918473160163404) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3457353) (lf 138003206422598) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208417415) (lf 3473791) (lf 9002758780282980319240) (lf 11208417415)) (node (lf 6936804533563976614036) (lf 1080987063388209219) (lf 101166076493860) (lf 6936804533563976614036)) (node (lf 135804653068487) (lf 7896071253637961613364) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 738675560167014408) (lf 2023543) (lf 2023543))) (node (node (lf 3556941829) (lf 810743601377476654) (lf 8560027917512914272268) (lf 3556941829)) (node (lf 2056347) (lf 1008918473160097832) (lf 130854232637488) (lf 2056347)) (node (lf 15101321431) (lf 8265060179407863906358) (lf 15101321431) (lf 15101321431)) (node (lf 139105000128700) (lf 1130537656418992142) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 810742502000967812) (lf 918841538581725238) (lf 6124994653782087483412) (lf 810742502000967812)) (node (lf 1026932878649893058) (lf 9371810775139363586092) (lf 13153992772) (lf 1026932878649893058)) (node (lf 15638257863) (lf 8855401031261475225664) (lf 15638257863) (lf 15638257863)) (node (lf 3227943) (lf 16845684774) (lf 3227943) (lf 3227943))) (node (node (lf 25841409253391) (lf 112155823800387) (lf 90170020102166) (lf 25841409253391)) (node (lf 112713566560397) (lf 864786791604420654) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735783) (lf 9372062994310682837068) (lf 140203907735783) (lf 140203907735783)) (node (lf 3391829) (lf 138004682096720) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 127557845606504) (lf 90117)) (node (lf 91277957943850287122169894) (lf 1008918479804039244) (lf 747680008763654166) (lf 91277957943850287122169894)) (node (lf 120960038027404) (lf 9298023799943902789678) (lf 120960038027404) (lf 120960038027404)) (node (lf 1144046262788374758) (lf 136347495596110) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 2751537159) (lf 94568939094056) (lf 118756382998536) (lf 2751537159)) (node (lf 9002857885867424645268) (lf 1135030259721961539) (lf 972885282657959972) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 9371810779537410097204) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440148023) (lf 101165472743432) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 98966046916740) (lf 864786796906020910) (lf 76971183046668) (lf 98966046916740)) (node (lf 532541) (lf 117653516173352) (lf 108857020432432) (lf 532541)) (node (lf 1585320401457348688) (lf 100061195911222) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902398014) (lf 738675560972320788) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1368103) (lf 100061195821110) (lf 82473304375316) (lf 1368103)) (node (lf 1630279) (lf 8855337969871575646252) (lf 127556503011396) (lf 1630279)) (node (lf 16577781959) (lf 9150593972437638709312) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 10402529328) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597579) (lf 3162467) (lf 1130538762373087342) (lf 1597579)) (node (lf 35737416622125) (lf 123151745400899) (lf 12349259798) (lf 35737416622125)) (node (lf 53331750412361) (lf 9150503890549486485550) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510992464) (lf 1144050653250650190) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5167489035) (lf 5637693480) (lf 8560172030501967134728) (lf 5167489035)) (node (lf 100617327796375) (lf 918828887084204072) (lf 1108004266595762212) (lf 100617327796375)) (node (lf 680011) (lf 1008905279020580916) (lf 680011) (lf 680011)) (node (lf 140204310421687) (lf 1107970729612066824) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117659959222418) (lf 1008901980485607470) (lf 14496661516) (lf 117659959222418)) (node (lf 4362592303) (lf 1144037459110920232) (lf 15570108464) (lf 4362592303)) (node (lf 1925349) (lf 9298122883533751631926) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 137998776008726) (lf 3350935) (lf 3350935))) (node (node (lf 26940786663433) (lf 900827140743299136) (lf 891794094777827348) (lf 26940786663433)) (node (lf 44535120453701) (lf 963864884029325356) (lf 134153707094086) (lf 44535120453701)) (node (lf 136904835915977) (lf 1008916274136858696) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522869) (lf 16846094520) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 6124985639985762959368) (lf 10000343173)) (node (lf 92487031301390908245950482) (lf 131954482479188) (lf 130851950936086) (lf 92487031301390908245950482)) (node (lf 16309215443) (lf 8265105211006091182126) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 8855446079352376918102) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723143) (lf 810742501865848876) (lf 14496628744) (lf 5301723143)) (node (lf 1116998273120780468) (lf 1116991671687872552) (lf 101166210482214) (lf 1116998273120780468)) (node (lf 9224371956932425629850) (lf 9150593965840568942644) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 206716307144808) (lf 891797947766325260) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 4228046863) (lf 918833290969448500) (lf 8560027918612425900046) (lf 4228046863)) (node (lf 1441187619047702576) (lf 7379508371979579588652) (lf 127555697705040) (lf 1441187619047702576)) (node (lf 7047258181) (lf 8265042170506912530496) (lf 7047258181) (lf 7047258181)) (node (lf 3211535) (lf 882795697320525860) (lf 3211535) (lf 3211535))) (node (node (lf 1417261) (lf 1116998268757737507) (lf 882786898073387028) (lf 1417261)) (node (lf 119310502125705) (lf 9298239971626505338924) (lf 1071984269159415912) (lf 119310502125705)) (node (lf 62129722712141) (lf 9298239987019668127816) (lf 62129722712141) (lf 62129722712141)) (node (lf 3195205) (lf 107762542280772) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764852231) (lf 3375485) (lf 8560027915313891016712) (lf 4764852231)) (node (lf 101716973740197) (lf 1117010363385823267) (lf 118758262046756) (lf 101716973740197)) (node (lf 12617996332616565440534) (lf 7527091336166825705524) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664576181) (lf 9298276037806919712880) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161191059) (lf 1008900880973979692) (lf 81373255860236) (lf 14161191059)) (node (lf 1548443) (lf 109956397858856) (lf 14496874534) (lf 1548443)) (node (lf 1826911) (lf 9298023804341949300790) (lf 1826911) (lf 1826911)) (node (lf 1024123) (lf 137998239137806) (lf 1024123) (lf 1024123))) (node (node (lf 1466531) (lf 1116991674574110772) (lf 1071957875914293262) (lf 1466531)) (node (lf 1663171) (lf 9297978762848117375020) (lf 16376070260) (lf 1663171)) (node (lf 7986815079) (lf 1080969471202017344) (lf 7986815079) (lf 7986815079)) (node (lf 3440927) (lf 137999850012710) (lf 3440927) (lf 3440927))) (node (node (lf 95119165653132) (lf 963880277192015907) (lf 9932996628) (lf 95119165653132)) (node (lf 1053954476615417994) (lf 7379517380278345973806) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826572574799) (lf 8265105227498765598796) (lf 69826572574799) (lf 69826572574799)) (node (lf 3457359) (lf 1130534361642156102) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 2056408) (lf 77978150488493595035746308)) (node (lf 91277957943849737030778894) (lf 1135019267223158860) (lf 82468741185558) (lf 91277957943849737030778894)) (node (lf 44535523106831) (lf 900815588623450158) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144045712696983726) (lf 1080981565829988430) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 4899282953) (lf 100066497314856) (lf 9127198728) (lf 4899282953)) (node (lf 11437260579116744491030) (lf 1144037463741677664) (lf 9002893903664964468772) (lf 11437260579116744491030)) (node (lf 136903762043081) (lf 8265042163909842763828) (lf 136903762043081) (lf 136903762043081)) (node (lf 69826975031351) (lf 891797947497889800) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 188435) (lf 900815587818102830) (lf 101164465651724) (lf 188435)) (node (lf 8389107765) (lf 123151745450024) (lf 14496170032) (lf 8389107765)) (node (lf 193520556802128) (lf 1116992771199713334) (lf 193520556802128) (lf 193520556802128)) (node (lf 1148555360443678942) (lf 138001058529300) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88859811120682653817520134) (lf 1008906378532012067) (lf 7305649324896429572116) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 918828887621337132) (lf 135253084520516) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 9372026958916594040896) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457327) (lf 10402758704) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3309923) (lf 16510050422) (lf 1089541)) (node (lf 62126769446959) (lf 138546787237955) (lf 972886381230080022) (lf 62126769446959)) (node (lf 62127843418185) (lf 963865983540903982) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175186152) (lf 1117010363385823316) (lf 16175186152) (lf 16175186152))) (node (node (lf 9887797121270128132100) (lf 123151745089571) (lf 891787498379329544) (lf 9887797121270128132100)) (node (lf 135801968320663) (lf 864786790262095912) (lf 9076843009546522525732) (lf 135801968320663)) (node (lf 1810635) (lf 963869282075836468) (lf 1810635) (lf 1810635)) (node (lf 9372063017957968363734) (lf 698136016963354636) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 153933104447496) (lf 1116988376039227438) (lf 130851279847436) (lf 153933104447496)) (node (lf 516151) (lf 1144052852273938472) (lf 891820490707484740) (lf 516151)) (node (lf 1925351) (lf 9298167919530025418806) (lf 1925351) (lf 1925351)) (node (lf 3514795) (lf 85222218137622) (lf 3514795) (lf 3514795))) (node (node (lf 57727649128485) (lf 107215269249088) (lf 1098959680723877908) (lf 57727649128485)) (node (lf 44535120453641) (lf 1135001672419541036) (lf 130856380121168) (lf 44535120453641)) (node (lf 136905372803273) (lf 963880277192114248) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359035) (lf 130854233006190) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 3195253) (lf 7305577260705321746440) (lf 11074117765)) (node (lf 12282388627) (lf 136352529055828) (lf 828753601907441700) (lf 12282388627)) (node (lf 64327135158341) (lf 9371909855430677545006) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867123) (lf 9150666042126304673878) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745222791) (lf 878307491996762156) (lf 9127690248) (lf 11745222791)) (node (lf 516157) (lf 963870381587218472) (lf 12349390886) (lf 516157)) (node (lf 8389402717) (lf 9298239976024551850036) (lf 8389402717) (lf 8389402717)) (node (lf 136905775456473) (lf 1044920335097200652) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 157236471513102) (lf 107214463942708) (lf 9076536752677232869390) (lf 157236471513102)) (node (lf 175926223028272) (lf 7896017206044386557996) (lf 127557845844072) (lf 175926223028272)) (node (lf 7315693605) (lf 9371846814931498893376) (lf 7315693605) (lf 7315693605)) (node (lf 3408153) (lf 1071946881670430756) (lf 3408153) (lf 3408153))) (node (node (lf 26941055082509) (lf 1135012667535679552) (lf 108861583835156) (lf 26941055082509)) (node (lf 128106595131529) (lf 6715425586424339398702) (lf 16376332404) (lf 128106595131529)) (node (lf 68727060930637) (lf 963882476215320652) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162439) (lf 1130537660042870852) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597689991) (lf 3473789) (lf 747672308155727880) (lf 9597689991)) (node (lf 103916265447589) (lf 1135024764781297750) (lf 1098968476816900132) (lf 103916265447589)) (node (lf 119311441748167) (lf 8855256909476329340980) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664461493) (lf 85221278965768) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1220629) (lf 1116987276527599660) (lf 82472767504396) (lf 1220629)) (node (lf 1564827) (lf 1080973869248479272) (lf 130853024677926) (lf 1564827)) (node (lf 794719) (lf 7896107283534492270646) (lf 794719) (lf 794719)) (node (lf 2056435) (lf 85221681266702) (lf 2056435) (lf 2056435))) (node (node (lf 55528357437477) (lf 1135014320561684532) (lf 1044913185855504398) (lf 55528357437477)) (node (lf 97926681115943860034904130) (lf 864785691690139692) (lf 891820485607211076) (lf 97926681115943860034904130)) (node (lf 7449927751) (lf 963875879145603136) (lf 7449927751) (lf 7449927751)) (node (lf 3178789) (lf 91269867864102) (lf 3178789) (lf 3178789))) (node (node (lf 1433647) (lf 1008916280780783688) (lf 828752501456273430) (lf 1433647)) (node (lf 59928820162629) (lf 7896026214343152943150) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438324271) (lf 8855446073854818779212) (lf 69826438324271) (lf 69826438324271)) (node (lf 3244369) (lf 16845946950) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1130537662458789992) (lf 1335429)) (node (lf 131403384938639) (lf 1144026468625399884) (lf 10066722838) (lf 131403384938639)) (node (lf 61028197523471) (lf 9150485876150976970798) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946225) (lf 1080987063388209230) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 109960357789828) (lf 107215269134376) (lf 118759604944904) (lf 109960357789828)) (node (lf 101717107957927) (lf 1135043456478969976) (lf 891802893421166628) (lf 101717107957927)) (node (lf 136354006221000) (lf 918833285265195060) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905775538391) (lf 118757658787848) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 712727) (lf 107214061289518) (lf 107761535320076) (lf 712727)) (node (lf 12953559221) (lf 1008923970718318632) (lf 655408) (lf 12953559221)) (node (lf 843877) (lf 1008906378532257846) (lf 843877) (lf 843877)) (node (lf 9408965512754617893054) (lf 85222083919892) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 819750800901554310) (lf 1116992774085738550) (lf 828753600833699860) (lf 819750800901554310)) (node (lf 118210990497927) (lf 9150503889449974857772) (lf 1071965570347958342) (lf 118210990497927)) (node (lf 108807751488355205487820872) (lf 918844280381472840) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3244337) (lf 138005219033136) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630585349) (lf 3228009) (lf 8559919828922833928200) (lf 4630585349)) (node (lf 62126769446953) (lf 117653516222499) (lf 10066984982) (lf 62126769446953)) (node (lf 12396716465226540220488) (lf 1135002771931119662) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1990771) (lf 1117015860944044116) (lf 1990771) (lf 1990771))) (node (node (lf 11610988677) (lf 131952334995496) (lf 108860778528776) (lf 11610988677)) (node (lf 9076626847213796245654) (lf 1008901980485435432) (lf 101166210220070) (lf 9076626847213796245654)) (node (lf 1827019) (lf 1135006070466052148) (lf 1827019) (lf 1827019)) (node (lf 9372063017957162926262) (lf 738675560435449868) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 18790645768) (lf 1144009973803499566) (lf 828744804337893390) (lf 18790645768)) (node (lf 1040447) (lf 7379481350381815316524) (lf 107764488437828) (lf 1040447)) (node (lf 1990891) (lf 9372026953419035902006) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 1130534358420930582) (lf 3211529) (lf 3211529))) (node (node (lf 3154485291) (lf 107215269298240) (lf 101165002522644) (lf 3154485291)) (node (lf 57729259970569) (lf 9150548925446248644652) (lf 127550597431376) (lf 57729259970569)) (node (lf 1117020816129425608) (lf 1135017065582329928) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3350935) (lf 891820488761327684) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3277175) (lf 81372987424776) (lf 13221798021)) (node (lf 1482805) (lf 139646433132579) (lf 8560036937906308562980) (lf 1482805)) (node (lf 12544200348022960848916) (lf 9371954891426951331886) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727597867061) (lf 9372062999808240975958) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1171593) (lf 918841537910636588) (lf 6051171644292049518604) (lf 1171593)) (node (lf 516147) (lf 900825483422728232) (lf 108862791794726) (lf 516147)) (node (lf 761941) (lf 7379562420672666271798) (lf 761941) (lf 761941)) (node (lf 136905641238713) (lf 1071941932861472780) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1335331) (lf 963869287243235380) (lf 91268994875406) (lf 1335331)) (node (lf 106115624304824) (lf 9371756731943835041836) (lf 1769656) (lf 106115624304824)) (node (lf 16443580645) (lf 8265060184905422045248) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 91269867372582) (lf 3375389) (lf 3375389))) (node (node (lf 90673421238059478307651620) (lf 1144021520621748288) (lf 1098959680724140052) (lf 90673421238059478307651620)) (node (lf 1044945627757707400) (lf 810743595673223214) (lf 15972810860) (lf 1044945627757707400)) (node (lf 68726792429613) (lf 1135019264605536332) (lf 68726792429613) (lf 68726792429613)) (node (lf 3342663) (lf 16845930564) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 972868788104249352) (lf 10134610055)) (node (lf 134702591025317) (lf 1144031961552699459) (lf 891813892295540772) (lf 134702591025317)) (node (lf 119311441649815) (lf 7379562419573154644020) (lf 119311441649815) (lf 119311441649815)) (node (lf 1117027414004498612) (lf 1130481580922486792) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 434197) (lf 1144008874291871788) (lf 7231862344203410636812) (lf 434197)) (node (lf 2056371) (lf 112155421147176) (lf 14497022000) (lf 2056371)) (node (lf 8523604047) (lf 918834384776822838) (lf 8523604047) (lf 8523604047)) (node (lf 14020088513050138345532) (lf 137998239629326) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 99517413499013) (lf 864791188510081078) (lf 127552879132686) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 8855301941074556616748) (lf 107759387934788) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 1135012667535818816) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 1098969578946330662) (lf 3326245) (lf 3326245))) (node (node (lf 26941189316623) (lf 1144024269602144328) (lf 8560027923010472411158) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 9371765740242601426990) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110620845065368920025317422) (lf 9150666036628746534988) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3293523) (lf 138004279394384) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 138004682096748) (lf 1335431)) (node (lf 1071961176664260750) (lf 117653516173347) (lf 118759605059606) (lf 1071961176664260750)) (node (lf 100949364644899552838074382) (lf 918829987132964910) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722695761) (lf 1117024657037197390) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9597722763) (lf 112161125400616) (lf 12349145096) (lf 9597722763)) (node (lf 135802505339063) (lf 1144052852273938499) (lf 1044953871812460580) (lf 135802505339063)) (node (lf 761939) (lf 8855355988668131672116) (lf 761939) (lf 761939)) (node (lf 136905775440087) (lf 137997836976136) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 118209782145171) (lf 963865988708352046) (lf 76973062357004) (lf 118209782145171)) (node (lf 16980091061) (lf 1144031961552699432) (lf 135254426697776) (lf 16980091061)) (node (lf 843811) (lf 1144014369366638646) (lf 843811) (lf 843811)) (node (lf 3219847) (lf 10403086356) (lf 3219847) (lf 3219847))) (node (node (lf 8486322024707295297670) (lf 1144014371850010678) (lf 747678909252026388) (lf 8486322024707295297670)) (node (lf 1035937878814244998) (lf 1008900880974069804) (lf 1044943972449714246) (lf 1035937878814244998)) (node (lf 108807751488355205487591464) (lf 9298077857433082495048) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326259) (lf 138001864130628) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483200005) (lf 3195245) (lf 828740405888663560) (lf 2483200005)) (node (lf 1466419) (lf 123156241842260) (lf 14496743446) (lf 1466419)) (node (lf 1728595) (lf 1080959575597416494) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 1144046255204073556) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 139648916504616) (lf 1071931485487497224) (lf 1171471)) (node (lf 136901614297269) (lf 98961281417256) (lf 1098969576328527910) (lf 136901614297269)) (node (lf 2056403) (lf 9150548929844295155764) (lf 2056403) (lf 2056403)) (node (lf 1693419988264583272) (lf 137998104920076) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 156136825323532) (lf 864790095440904244) (lf 828752500919402510) (lf 156136825323532)) (node (lf 12819292335) (lf 8264925065921484406828) (lf 118760544862278) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 7527172407557188288576) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 747687708499165220) (lf 3178765) (lf 3178765))) (node (node (lf 15772000427) (lf 1008911876090257472) (lf 12349243412) (lf 15772000427)) (node (lf 119310502125765) (lf 9150593961442522431532) (lf 884816) (lf 119310502125765)) (node (lf 16040943819) (lf 8855446071655795523656) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 118760410406980) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 738665108900970504) (lf 2617319431)) (node (lf 11363464594523139899412) (lf 1008923970718318659) (lf 91270471270436) (lf 11363464594523139899412)) (node (lf 12544308438262509764628) (lf 9298276001523035996206) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 112434676557187077582389332) (lf 9372026976508780085344) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1543675923) (lf 94563637682220) (lf 828743704692031500) (lf 1543675923)) (node (lf 11585104751533025017898) (lf 1080969471201902632) (lf 11140726822) (lf 11585104751533025017898)) (node (lf 15101305037) (lf 7896071254737473241142) (lf 15101305037) (lf 15101305037)) (node (lf 1121531563521933496) (lf 1130485979371716622) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 417827) (lf 1008905283517022260) (lf 78072573722638) (lf 417827)) (node (lf 614467) (lf 7896026213243641315372) (lf 1108013064030961768) (lf 614467)) (node (lf 16443547813) (lf 9371864829330008408128) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 882796796832153638) (lf 3490077) (lf 3490077))) (node (node (lf 95119232770189) (lf 109956800512035) (lf 14496727060) (lf 95119232770189)) (node (lf 1663051) (lf 8855247898978539700270) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 1080976068271833164) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3457357) (lf 1130531063107223622) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 91268592222216) (lf 13355901063)) (node (lf 9002857885867424759972) (lf 1080987068958376032) (lf 1071957877390688292) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 8265006135112823734324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827109511283) (lf 747682759421771784) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 5704687637) (lf 878300895061114926) (lf 90169349013516) (lf 5704687637)) (node (lf 9224227824150015983770) (lf 1080976068271767592) (lf 1507376) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 8855355989767643299894) (lf 17114603743) (lf 17114603743)) (node (lf 139104999932092) (lf 1130538755930636302) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 1026919682631049378) (lf 100060793061411) (lf 675621311187435540) (lf 1026919682631049378)) (node (lf 918844288368394372) (lf 7527172396562072010796) (lf 1044953873959944260) (lf 918844288368394372)) (node (lf 15638257831) (lf 9150548936441364922432) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 12349300784) (lf 3309863) (lf 3309863))) (node (node (lf 61026049810471) (lf 112163272949836) (lf 747680004737122326) (lf 61026049810471)) (node (lf 121509793800333) (lf 7896071250339426730030) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058031) (lf 9372081008709192351820) (lf 132507192058031) (lf 132507192058031)) (node (lf 3424597) (lf 138005084799056) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 286725) (lf 3539287) (lf 138004280311912) (lf 286725)) (node (lf 91277957880799342247591950) (lf 1080976073842098252) (lf 9076545764274534137878) (lf 91277957880799342247591950)) (node (lf 990904631520952460) (lf 9371810776238875213870) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080995317913796782) (lf 138546787287118) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 4899020807) (lf 95668450738216) (lf 1044909887320358920) (lf 4899020807)) (node (lf 1499191) (lf 1135030264486920288) (lf 8560172045895129923620) (lf 1499191)) (node (lf 9076798001593970114710) (lf 7527172400960118521908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975260759) (lf 138001058430984) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 98966046916740) (lf 864786790463569966) (lf 118756651433996) (lf 98966046916740)) (node (lf 8389140541) (lf 123151745400872) (lf 118760543928368) (lf 8389140541)) (node (lf 193520556818524) (lf 963870381587415094) (lf 193520556818524) (lf 193520556818524)) (node (lf 14093884496544365527102) (lf 747682760227078164) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 30239724216359) (lf 107214598209590) (lf 738671705970737172) (lf 30239724216359)) (node (lf 47834058006599) (lf 9298059827641410191404) (lf 13154222148) (lf 47834058006599)) (node (lf 16577781927) (lf 9298167925027583557696) (lf 16577781927) (lf 16577781927)) (node (lf 3457325) (lf 16844980272) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3195235) (lf 15973179502) (lf 1335443)) (node (lf 62125695688749) (lf 131954482479182) (lf 972885281718435862) (lf 62125695688749)) (node (lf 62127843434569) (lf 9298077843139431333934) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510992432) (lf 1144052852273938510) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3020005381) (lf 13086916648) (lf 882780301003620360) (lf 3020005381)) (node (lf 135801968418983) (lf 1008900880973791272) (lf 14496858148) (lf 135801968418983)) (node (lf 12765696389844770111562) (lf 1080962874132250676) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204310323415) (lf 1130538755527983112) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963870385950048390) (lf 1008913530592428078) (lf 1044912086612508684) (lf 963870385950048390)) (node (lf 532543) (lf 1135039055815114792) (lf 884784) (lf 532543)) (node (lf 1990885) (lf 9371909859828724056118) (lf 1990885) (lf 1990885)) (node (lf 3416479) (lf 882790749182656534) (lf 3416479) (lf 3416479))) (node (node (lf 57727649128487) (lf 918839882200670272) (lf 81369229557780) (lf 57727649128487)) (node (lf 57729259987013) (lf 1008900880974118956) (lf 135253218738246) (lf 57729259987013)) (node (lf 136905372803301) (lf 1080973869248528456) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359031) (lf 127555698122856) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 666607514862911496) (lf 11074084997)) (node (lf 12282405043) (lf 136347495596067) (lf 134150485868566) (lf 12282405043)) (node (lf 14430134419) (lf 8855401021365870575662) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 9150593984532266614870) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 819749701120606252) (lf 1044909887589253128) (lf 5301985295)) (node (lf 136351858475188) (lf 1135006070465789992) (lf 1044936279760633894) (lf 136351858475188)) (node (lf 1810525) (lf 9298167918430513791028) (lf 1810525) (lf 1810525)) (node (lf 136905775554793) (lf 1130512367516958732) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 157234323701774) (lf 918841538447507508) (lf 738668411462385678) (lf 157234323701774)) (node (lf 1441187619047702576) (lf 7527082324569524437036) (lf 12348915792) (lf 1441187619047702576)) (node (lf 7047258149) (lf 8855337980866691924032) (lf 7047258149) (lf 7047258149)) (node (lf 3244303) (lf 1130511269615927332) (lf 3244303) (lf 3244303))) (node (node (lf 26941055131685) (lf 1116998268757762112) (lf 107762072190996) (lf 26941055131685)) (node (lf 128106595147913) (lf 9372026947921477763116) (lf 1108013066178445416) (lf 128106595147913)) (node (lf 68726792478797) (lf 9372026963314640552008) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227973) (lf 138001863508036) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617434119) (lf 3391869) (lf 738665112927502344) (lf 2617434119)) (node (lf 134702591025331) (lf 1117010366271782998) (lf 1044925280483147812) (lf 134702591025331)) (node (lf 12618104422856248672278) (lf 819754093865517108) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028069) (lf 9372063014101892137072) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013723795) (lf 1008913530458210348) (lf 6051207673089068548108) (lf 12013723795)) (node (lf 2056381) (lf 109956800512040) (lf 1044926380263669798) (lf 2056381)) (node (lf 6510338135) (lf 9371810780636921724982) (lf 6510338135) (lf 6510338135)) (node (lf 1040507) (lf 138001058480142) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 1135006070465789987) (lf 107761669537806) (lf 1351717)) (node (lf 1728707) (lf 9371765739143089799212) (lf 16510287990) (lf 1728707)) (node (lf 7047274567) (lf 1116998268757852224) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 138003206160422) (lf 3473695) (lf 3473695))) (node (node (lf 103365704237196) (lf 963880282359513160) (lf 134150351650836) (lf 103365704237196)) (node (lf 1679437) (lf 7527091332868290822190) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 8855401037858544992332) (lf 69826572574767) (lf 69826572574767)) (node (lf 3539279) (lf 1130538759688732742) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1106053) (lf 3473755) (lf 138004279427176) (lf 1106053)) (node (lf 96218744414351) (lf 1135019264605519939) (lf 118757322522646) (lf 96218744414351)) (node (lf 61028331806735) (lf 7896107279136445759534) (lf 61028331806735) (lf 61028331806735)) (node (lf 1974385) (lf 1117010363385823310) (lf 1974385) (lf 1974385))) (node (node (lf 9740205152082650513412) (lf 107214597963816) (lf 882806691161735176) (lf 9740205152082650513412)) (node (lf 11437512784544503578646) (lf 1117024662070427760) (lf 107763145932836) (lf 11437512784544503578646)) (node (lf 136904298930377) (lf 8855337974269622157364) (lf 136904298930377) (lf 136904298930377)) (node (lf 113038991888536552793096246) (lf 1130512367248523272) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5838659603) (lf 918829992434565166) (lf 101164465881100) (lf 5838659603)) (node (lf 499757) (lf 131948912214056) (lf 127550328799280) (lf 499757)) (node (lf 15101321433) (lf 1135007169977630774) (lf 15101321433) (lf 15101321433)) (node (lf 1148555360443678910) (lf 882790749048438804) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88859811120685952352403462) (lf 1008906383028650038) (lf 972867689397911572) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 7896125292435443646508) (lf 118760544010310) (lf 98531217821732469624815622)) (node (lf 66528037642281) (lf 9298276011418640646208) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506479) (lf 16845209648) (lf 3506479) (lf 3506479)))) (node (node (node (lf 872488965) (lf 3342691) (lf 16846340214) (lf 872488965)) (node (lf 35737416605737) (lf 138551552344142) (lf 108861718052886) (lf 35737416605737)) (node (lf 62128917192781) (lf 1008901980485697582) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974510) (lf 1135024762163740756) (lf 1974510) (lf 1974510))) (node (node (lf 11610988683) (lf 123156241842216) (lf 972886380290555912) (lf 11610988683)) (node (lf 7010591510958326464662) (lf 900815587817930792) (lf 127554355527716) (lf 7010591510958326464662)) (node (lf 2056413) (lf 1008905279020630068) (lf 2056413) (lf 2056413)) (node (lf 9372063017957968363702) (lf 698139315498287116) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 153933104447496) (lf 1116999921649516590) (lf 6051198666989325418510) (lf 153933104447496)) (node (lf 8523341879) (lf 6641611587432091074604) (lf 107764488208452) (lf 8523341879)) (node (lf 1990887) (lf 9371954895824997842998) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 137998776270870) (lf 3547567) (lf 3547567))) (node (node (lf 57727112224777) (lf 105558753935395) (lf 9932505108) (lf 57727112224777)) (node (lf 57729259986953) (lf 1144008871808499756) (lf 134154915053648) (lf 57729259986953)) (node (lf 9150666052579048063176) (lf 1008916274136907848) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391803) (lf 138004682702958) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3277173) (lf 666607517010395144) (lf 13221601413)) (node (lf 16308953267) (lf 138549404860500) (lf 7231871364596804927524) (lf 16308953267)) (node (lf 46734814781461) (lf 8855446057362144362542) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329415253) (lf 9298239994716249522262) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 95667109314694) (lf 900814488306286627) (lf 130851011411976) (lf 95667109314694)) (node (lf 499763) (lf 1008906378532012072) (lf 7305793449980110340134) (lf 499763)) (node (lf 794717) (lf 9372026952319524274228) (lf 794717) (lf 794717)) (node (lf 136905775456441) (lf 1130531059214909452) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1288081174635397134) (lf 98966985932852) (lf 90169483231246) (lf 1288081174635397134)) (node (lf 175926223011888) (lf 8264952087519248678956) (lf 14497022060) (lf 175926223011888)) (node (lf 7852564549) (lf 918839882334961728) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 1107975678689460260) (lf 3424537) (lf 3424537))) (node (node (lf 59926672416805) (lf 1135014321366990912) (lf 118757188567060) (lf 59926672416805)) (node (lf 128107668906121) (lf 7084360467899201519662) (lf 15570141288) (lf 128107668906121)) (node (lf 68727060930605) (lf 1008918473160114252) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211591) (lf 1130538759554515012) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134560903) (lf 3506557) (lf 828753600028393480) (lf 10134560903)) (node (lf 103916265447573) (lf 1135024762163740739) (lf 1107975676205858852) (lf 103916265447573)) (node (lf 119311441748119) (lf 9150404814656219037748) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135043461982863588) (lf 108862054031430) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 172051) (lf 1116999921515298860) (lf 6125057699778824273932) (lf 172051)) (node (lf 2056383) (lf 1117002666804314152) (lf 107764488110128) (lf 2056383)) (node (lf 6376054863) (lf 8265042165009354391606) (lf 6376054863) (lf 6376054863)) (node (lf 2056427) (lf 137998239399950) (lf 2056427) (lf 2056427))) (node (node (lf 88255274378863047984037892) (lf 1144013272338382900) (lf 9530114062) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 864785692092792876) (lf 108864805060676) (lf 97926090784102505085681668)) (node (lf 7449927719) (lf 1008911876090396736) (lf 7449927719) (lf 7449927719)) (node (lf 3195173) (lf 137999850242086) (lf 3195173) (lf 3195173))) (node (node (lf 26941189349415) (lf 1080973874818842696) (lf 7231862349700968775702) (lf 26941189349415)) (node (lf 44535388872717) (lf 8264961095818015064110) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291535) (lf 9150593979034708475980) (lf 69826438291535) (lf 69826438291535)) (node (lf 3293521) (lf 14496784464) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1130538761970434152) (lf 1597573)) (node (lf 855780147877691534) (lf 10939433038) (lf 882806692101259286) (lf 855780147877691534)) (node (lf 100949364644900102929465414) (lf 9298059828740921819182) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856913489) (lf 1117015860944044110) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1006739467) (lf 109962102112296) (lf 1044936277747367944) (lf 1006739467)) (node (lf 135802102669491) (lf 1135043458626453624) (lf 9002902910864219226148) (lf 135802102669491)) (node (lf 1117015867454570696) (lf 918833285667848244) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140204444672231) (lf 138003205914632) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 5838921751) (lf 95668451049518) (lf 891789699281633292) (lf 5838921751)) (node (lf 12953559213) (lf 1080981565829988392) (lf 127557845188656) (lf 12953559213)) (node (lf 876645) (lf 1080963973643927606) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 118757658886164) (lf 3162371) (lf 3162371))) (node (node (lf 1035927981531652258) (lf 1135007172595253302) (lf 747678907372978196) (lf 1035927981531652258)) (node (lf 127008023044231) (lf 9371864818334892130348) (lf 13288210502) (lf 127008023044231)) (node (lf 108807751488355205487820840) (lf 918844280784126024) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326257) (lf 1269808) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1409392645) (lf 3309929) (lf 630578721870413832) (lf 1409392645)) (node (lf 11216124826914795126824) (lf 117658683621460) (lf 1044953870872936470) (lf 11216124826914795126824)) (node (lf 12396716473473078771788) (lf 1144009971320078382) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7986913395) (lf 1135030259721961556) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758472325) (lf 136350381572136) (lf 118756383260680) (lf 13758472325)) (node (lf 9076653869361651826838) (lf 1080959575597105192) (lf 91264834207782) (lf 9076653869361651826838)) (node (lf 2056415) (lf 1144013269855010868) (lf 2056415) (lf 2056415)) (node (lf 9372058511608756486326) (lf 747682759690207244) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1269907) (lf 1144021519413788718) (lf 82472901722126) (lf 1269907)) (node (lf 12953575607) (lf 7527055302971760164908) (lf 1107993272821661764) (lf 12953575607)) (node (lf 1925315) (lf 9298276005921082507318) (lf 1925315) (lf 1925315)) (node (lf 3227913) (lf 10403102742) (lf 3227913) (lf 3227913))) (node (node (lf 90068884478223274941366282) (lf 963875879145463872) (lf 118759605043220) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 9298122878036193493036) (lf 1071984262045827152) (lf 57729796874249)) (node (lf 1117024664621465800) (lf 1144024264971288648) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3375425) (lf 1130512371275055172) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3342711) (lf 828744803935240200) (lf 1105927)) (node (lf 64324987412517) (lf 139648916504660) (lf 747687705345048612) (lf 64324987412517)) (node (lf 12544308438262509879316) (lf 9150666020136072118318) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528305913909) (lf 9372081014206750490710) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1155209) (lf 94568939372588) (lf 78074720927756) (lf 1155209)) (node (lf 516139) (lf 105558351282216) (lf 118758396526630) (lf 516139)) (node (lf 8389369933) (lf 7527136373262611120182) (lf 8389369933) (lf 8389369933)) (node (lf 136905641107641) (lf 1098963530625744908) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 303139) (lf 963869282075697204) (lf 101164599607310) (lf 303139)) (node (lf 1597507) (lf 7527091331768779194412) (lf 127555697737832) (lf 1597507)) (node (lf 15638241477) (lf 8855355995265201438784) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 137999849750566) (lf 3391773) (lf 3391773))) (node (node (lf 90673421184014633310388236) (lf 918844288233209928) (lf 9932767252) (lf 90673421184014633310388236)) (node (lf 8560262138234951729288) (lf 810743596075876398) (lf 16509747308) (lf 8560262138234951729288)) (node (lf 59930162339885) (lf 1144026463994495052) (lf 59930162339885) (lf 59930162339885)) (node (lf 3375433) (lf 108862053679174) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208351879) (lf 3408255) (lf 8560036922513145774088) (lf 11208351879)) (node (lf 134702591025301) (lf 1144031966183538774) (lf 118759605174308) (lf 134702591025301)) (node (lf 135804250415255) (lf 864790089736650804) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513980596) (lf 698140414741495816) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 696341) (lf 1144021519279570988) (lf 7305649320498383061004) (lf 696341)) (node (lf 1400987) (lf 112155823800360) (lf 127555697705008) (lf 1400987)) (node (lf 778319) (lf 918834385179476022) (lf 778319) (lf 778319)) (node (lf 114852565098911132447113276) (lf 1071941932995690510) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125906229502117) (lf 878307492667850806) (lf 130851414065166) (lf 125906229502117)) (node (lf 125907840344261) (lf 9150449846254446313516) (lf 1071964470836330564) (lf 125907840344261)) (node (lf 16040927463) (lf 1144019866924777536) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 1130537658029604902) (lf 3162407) (lf 3162407))) (node (node (lf 61026184060967) (lf 112163272900684) (lf 738672809508896790) (lf 61026184060967)) (node (lf 100344237589254090412032012) (lf 7379562416274619760686) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203907735787) (lf 9298239989218691383372) (lf 140203907735787) (lf 140203907735787)) (node (lf 3342675) (lf 10402758736) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 138005084799084) (lf 1597575)) (node (lf 1071961176664227982) (lf 117658683621454) (lf 1044936278686892054) (lf 1071961176664227982)) (node (lf 44535523156041) (lf 7896125293534955274286) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722695729) (lf 1135039055815114830) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624254603) (lf 112163272884264) (lf 7305793433487435923464) (lf 13624254603)) (node (lf 101717107859607) (lf 1144052856904466556) (lf 118758262538276) (lf 101717107859607)) (node (lf 1007709) (lf 9371864822732938641460) (lf 1007709) (lf 1007709)) (node (lf 136905775440055) (lf 1071941932593037320) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 118209782145159) (lf 963865983540813870) (lf 9395896332) (lf 118209782145159)) (node (lf 16980091053) (lf 1080987063388209192) (lf 1769520) (lf 16980091053)) (node (lf 942187) (lf 8265105215404137693238) (lf 942187) (lf 942187)) (node (lf 3227907) (lf 16845537300) (lf 3227907) (lf 3227907))) (node (node (lf 26940786663461) (lf 1144021519950659638) (lf 9002758786880050085908) (lf 26940786663461)) (node (lf 8486466154191170060422) (lf 1080958476085739564) (lf 127556637229126) (lf 8486466154191170060422)) (node (lf 108807751488355205353373736) (lf 9371864833728054919240) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3391797) (lf 108864000450630) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 8559928836122088685576) (lf 4630683653)) (node (lf 3691421747) (lf 123151745450051) (lf 1044917584170647574) (lf 3691421747)) (node (lf 5839167571) (lf 1116988373153251374) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 1135043453861691476) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154239499) (lf 139651063988264) (lf 9127460872) (lf 3154239499)) (node (lf 136902151184567) (lf 98961684070440) (lf 11140464678) (lf 136902151184567)) (node (lf 1728667) (lf 9298122882434240004148) (lf 1728667) (lf 1728667)) (node (lf 206716307161204) (lf 101165472776204) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 156136825651220) (lf 878307492533633076) (lf 7231862345302922264590) (lf 156136825651220)) (node (lf 17114325175) (lf 8855220876281263800364) (lf 1044943977549987910) (lf 17114325175)) (node (lf 1876069) (lf 900825483825446976) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 90170355744804) (lf 3244301) (lf 3244301))) (node (node (lf 11745452171) (lf 1008913531800387648) (lf 7305793440084505690132) (lf 11745452171)) (node (lf 128106595147973) (lf 9298167914032467279916) (lf 15972810832) (lf 128106595147973)) (node (lf 16040943787) (lf 9150593976835685220424) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 138003206406212) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764803079) (lf 3539321) (lf 828752500516749320) (lf 4764803079)) (node (lf 11363716799950764785700) (lf 1008923977362178134) (lf 101166076002340) (lf 11363716799950764785700)) (node (lf 1761367) (lf 9372062977818008420398) (lf 1761367) (lf 1761367)) (node (lf 112434528969722038816768052) (lf 9298276029010826690656) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3422740499) (lf 963864889196724268) (lf 7231790286609372577804) (lf 3422740499)) (node (lf 1564861) (lf 1116998268757737512) (lf 1044953871946678310) (lf 1564861)) (node (lf 16980386013) (lf 8265006136212335362102) (lf 16980386013) (lf 16980386013)) (node (lf 1121531563521802424) (lf 738675560569667598) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1351843) (lf 1008905279020490804) (lf 9529851918) (lf 1351843)) (node (lf 680003) (lf 8264961094718503436332) (lf 15570763880) (lf 680003)) (node (lf 15369543845) (lf 105558754050112) (lf 15369543845) (lf 15369543845)) (node (lf 3522845) (lf 1130511269750145062) (lf 3522845) (lf 3522845))) (node (node (lf 103915460010125) (lf 109962102210632) (lf 1044916484659019796) (lf 103915460010125)) (node (lf 5302231115) (lf 9297969756748374245422) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 1117004865827668044) (lf 1957999) (lf 1957999)) (node (lf 3490125) (lf 108862053908550) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 101164196954120) (lf 13356032135)) (node (lf 9002857885867424759956) (lf 1117015860944044099) (lf 1098979475154960420) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 8855301945472603127860) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827109511271) (lf 1130494775062216712) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 98966046916740) (lf 819750793317302307) (lf 747674507178983436) (lf 98966046916740)) (node (lf 1548349) (lf 1117004865827602472) (lf 107757508788272) (lf 1548349)) (node (lf 17114587351) (lf 9150503894947532996662) (lf 17114587351) (lf 17114587351)) (node (lf 1139548161054572732) (lf 16845488142) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1026915284114751620) (lf 100060793167926) (lf 828744804740546580) (lf 1026915284114751620)) (node (lf 8412634141899923931268) (lf 900814488709169196) (lf 118760410021956) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 9298122889031309770816) (lf 16577847527) (lf 16577847527)) (node (lf 3326247) (lf 16845832240) (lf 3326247) (lf 3326247))) (node (node (lf 61026049810447) (lf 963882483530252364) (lf 828753600967917590) (lf 61026049810447)) (node (lf 120960038027460) (lf 8265006131814288850990) (lf 120960038027460) (lf 120960038027460)) (node (lf 140203907735727) (lf 117653516222542) (lf 140203907735727) (lf 140203907735727)) (node (lf 3539285) (lf 1269840) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 90119) (lf 3359067) (lf 16846094444) (lf 90119)) (node (lf 91277957943850287122169870) (lf 1117004868713644108) (lf 91269531746326) (lf 91277957943850287122169870)) (node (lf 120960037978252) (lf 7527172397661583638574) (lf 120960037978252) (lf 120960037978252)) (node (lf 1144046262788374702) (lf 139646433132622) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 2751537157) (lf 98966985670696) (lf 1071931485487235080) (lf 2751537157)) (node (lf 65424633258007) (lf 1144037461594194016) (lf 882795694166409252) (lf 65424633258007)) (node (lf 123709622509769) (lf 900818886755680308) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975260727) (lf 882790748243132424) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12080816260) (lf 878307492130979886) (lf 9395634188) (lf 12080816260)) (node (lf 4094074925) (lf 131948912164904) (lf 108858899480624) (lf 4094074925)) (node (lf 1585320401457348688) (lf 1008906378532208694) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 115457101795695841518534718) (lf 1130494775867523092) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 56628003266567) (lf 963870386754863158) (lf 828752501322055700) (lf 56628003266567)) (node (lf 98531217821735768226848834) (lf 9371846803936382615596) (lf 130855037943876) (lf 98531217821735768226848834)) (node (lf 15503777959) (lf 9150666030031676768320) (lf 15503777959) (lf 15503777959)) (node (lf 3506477) (lf 16846094384) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597587) (lf 3228003) (lf 16846274670) (lf 1597587)) (node (lf 35737416622121) (lf 136352529055822) (lf 882787997585014806) (lf 35737416622121)) (node (lf 62128917192783) (lf 9371864819434403758126) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175186152) (lf 1008923970718318676) (lf 16175186152) (lf 16175186152))) (node (node (lf 5167489029) (lf 117658683621416) (lf 8781532959386884407304) (lf 5167489029)) (node (lf 105015642742935) (lf 1144008871808172072) (lf 1044925280752042020) (lf 105015642742935)) (node (lf 1827037) (lf 1135006070466002996) (lf 1827037) (lf 1827037)) (node (lf 140204310323383) (lf 10402988040) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 117659959222406) (lf 1080959575597105187) (lf 127552744914956) (lf 117659959222406)) (node (lf 8523358271) (lf 1144046255204073512) (lf 15972810800) (lf 8523358271)) (node (lf 1876163) (lf 8855446061760190873654) (lf 1876163) (lf 1876163)) (node (lf 3449251) (lf 1130511268676403222) (lf 3449251) (lf 3449251))) (node (node (lf 57727112241161) (lf 918841539252813888) (lf 118757188304916) (lf 57727112241161)) (node (lf 40136939708425) (lf 1080958476085788716) (lf 127557845188688) (lf 40136939708425)) (node (lf 132506789388489) (lf 1117002666804363336) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408183) (lf 138004280049768) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 828743704423596040) (lf 13221568645)) (node (lf 12148170899) (lf 136350381572180) (lf 135249997512726) (lf 12148170899)) (node (lf 16309182611) (lf 9150548926545760272430) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 9298167937122211463254) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9961593105863866925062) (lf 864785697394393132) (lf 127552476479496) (lf 9961593105863866925062)) (node (lf 136352328261814) (lf 864791188308672552) (lf 101166210711590) (lf 136352328261814)) (node (lf 6510321749) (lf 9371954894725486215220) (lf 6510321749) (lf 6510321749)) (node (lf 136905775554777) (lf 85221547048972) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 157236471185422) (lf 98961281417251) (lf 8781388847497343172622) (lf 157236471185422)) (node (lf 175926223028284) (lf 810742496161595436) (lf 130854232637520) (lf 175926223028284)) (node (lf 7852630117) (lf 9150485886046581620800) (lf 7852630117) (lf 7852630117)) (node (lf 3326223) (lf 1044925283906158628) (lf 3326223) (lf 3326223))) (node (node (lf 24741897609229) (lf 1116999922857476160) (lf 891794095449096212) (lf 24741897609229)) (node (lf 128107668906181) (lf 9372062976718496792620) (lf 15571026024) (lf 128107668906181)) (node (lf 68726792478765) (lf 9372081006510169096264) (lf 68726792478765) (lf 68726792478765)) (node (lf 3293509) (lf 1071964473856475204) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764917767) (lf 3416479) (lf 9002749773083725561864) (lf 4764917767)) (node (lf 134702322573477) (lf 1117010363385823299) (lf 90167201628196) (lf 134702322573477)) (node (lf 12618104419007622332438) (lf 7896026217641687826484) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104933028021) (lf 9372081028500401651824) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161207443) (lf 1080958479508570156) (lf 675616913140924428) (lf 14161207443)) (node (lf 1564851) (lf 963880277192015912) (lf 127554489745446) (lf 1564851)) (node (lf 6510338127) (lf 900819986267308086) (lf 6510338127) (lf 6510338127)) (node (lf 2072827) (lf 1130511268139532302) (lf 2072827) (lf 2072827))) (node (node (lf 29140078370853) (lf 1135006073083625524) (lf 891790796914212878) (lf 29140078370853)) (node (lf 1613893) (lf 7379562415175108132908) (lf 891820483728162884) (lf 1613893)) (node (lf 7047274535) (lf 1135012667535769664) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 1044926383417786406) (lf 3490079) (lf 3490079))) (node (node (lf 846771849111306380) (lf 963880284506996808) (lf 6125057705276382412822) (lf 846771849111306380)) (node (lf 42336231399437) (lf 819750794927980590) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856700463) (lf 9150548943038434689100) (lf 62129856700463) (lf 62129856700463)) (node (lf 3178833) (lf 13288824902) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1071984265065775208) (lf 1138821)) (node (lf 131403384971431) (lf 1135019269370642508) (lf 82470620233750) (lf 131403384971431)) (node (lf 43435743043599) (lf 8265042160611307880494) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856946281) (lf 1135024762163740750) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13490004103) (lf 105564055535656) (lf 891813890416492552) (lf 13490004103)) (node (lf 11437512780695877238806) (lf 1135039060579942512) (lf 972886382169604132) (lf 11437512780695877238806)) (node (lf 123159866687688) (lf 9298059832039456702516) (lf 123159866687688) (lf 123159866687688)) (node (lf 113039213249465437307715638) (lf 85221278613512) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 188423) (lf 918841538044854318) (lf 972885281047347212) (lf 188423)) (node (lf 8389107757) (lf 136347495596072) (lf 7248412720) (lf 8389107757)) (node (lf 15101305049) (lf 1144014369366589494) (lf 15101305049) (lf 15101305049)) (node (lf 1148555360443547838) (lf 1130511268542185492) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 100617059360903) (lf 1008906378532118582) (lf 9002749779680795328532) (lf 100617059360903)) (node (lf 98531217821735768159698950) (lf 8265060173910305767468) (lf 1044943972181082182) (lf 98531217821735768159698950)) (node (lf 62129453998121) (lf 9372062987713613070400) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178801) (lf 138004682096688) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 630578717843881992) (lf 1409359877)) (node (lf 62125695672361) (lf 139646433083459) (lf 118757322784790) (lf 62125695672361)) (node (lf 101553901350691461298487368) (lf 1080959575597367342) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16175186152) (lf 1144031961552699476) (lf 16175186152) (lf 16175186152))) (node (node (lf 13758472331) (lf 123158389325864) (lf 8560181037701221892104) (lf 13758472331)) (node (lf 9076653869361651925158) (lf 95663149137960) (lf 11006738468) (lf 9076653869361651925158)) (node (lf 1810587) (lf 1080962874132299828) (lf 1810587) (lf 1810587)) (node (lf 9372063017957968232630) (lf 666609718919331852) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 18790662164) (lf 1135002774548742190) (lf 828743704826249230) (lf 18790662164)) (node (lf 516143) (lf 6715398563727063498796) (lf 118760410644548) (lf 516143)) (node (lf 1892547) (lf 9150666024534118629430) (lf 1892547) (lf 1892547)) (node (lf 3383707) (lf 1130531059885998102) (lf 3383707) (lf 3383707))) (node (node (lf 57727649128457) (lf 105564055699520) (lf 882806691967041556) (lf 57727649128457)) (node (lf 57729796874309) (lf 8265105209906579554348) (lf 135254426697808) (lf 57729796874309)) (node (lf 1117024664621465828) (lf 1080973869248577608) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506491) (lf 138005085356148) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074183301) (lf 3162487) (lf 972858892499451912) (lf 11074183301)) (node (lf 16308920467) (lf 138546787287107) (lf 7305658340891777351716) (lf 16308920467)) (node (lf 64327135043605) (lf 9150593962542034059310) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415221) (lf 9372026971011221946454) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9597722761) (lf 918828887084204067) (lf 134149546344456) (lf 9597722761)) (node (lf 499755) (lf 1080963973643681832) (lf 107763280150566) (lf 499755)) (node (lf 6241820749) (lf 9298276004821570879540) (lf 6241820749) (lf 6241820749)) (node (lf 136905775325369) (lf 85221547278348) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1843393) (lf 98961684193332) (lf 972868788506902542) (lf 1843393)) (node (lf 12953575609) (lf 8855247897879028072492) (lf 134154915610740) (lf 12953575609)) (node (lf 7852564517) (lf 918839882737614912) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 11007123492) (lf 3490073) (lf 3490073))) (node (node (lf 59926672416781) (lf 1144019869408149568) (lf 1044916484390387732) (lf 59926672416781)) (node (lf 1044953874296258756) (lf 7379508373079091216430) (lf 130857453863016) (lf 1044953874296258756)) (node (lf 62129722466349) (lf 1080976068271784012) (lf 62129722466349) (lf 62129722466349)) (node (lf 3227975) (lf 13154607172) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208302727) (lf 3539325) (lf 7305658325498614562824) (lf 11208302727)) (node (lf 134702859493557) (lf 1135024766928781398) (lf 11006246948) (lf 134702859493557)) (node (lf 122610110881991) (lf 9297978767246163886132) (lf 122610110881991) (lf 122610110881991)) (node (lf 9298276040563618513076) (lf 698134917183275016) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3556941843) (lf 1135001675037114412) (lf 738667307924226060) (lf 3556941843)) (node (lf 1466539) (lf 1135017065582231592) (lf 108863999754288) (lf 1466539)) (node (lf 8523604055) (lf 8855337975369133785142) (lf 8523604055) (lf 8523604055)) (node (lf 2072701) (lf 1130531059349127182) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414891845003001860) (lf 1144021519816441908) (lf 1071975468100337678) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 7896071249239915102252) (lf 118760409792580) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 1080969471202066496) (lf 7986798663) (lf 7986798663)) (node (lf 3227941) (lf 1071947981182058534) (lf 3227941) (lf 3227941))) (node (node (lf 26941189349391) (lf 1117002671837872200) (lf 7305649325995941199894) (lf 26941189349391)) (node (lf 59928820162573) (lf 8855256906177794457646) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438291503) (lf 9298167931624653324364) (lf 69826438291503) (lf 69826438291503)) (node (lf 3342673) (lf 16846094416) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 15570526312) (lf 1138823)) (node (lf 1071961176664260774) (lf 5637783619) (lf 891813891356016662) (lf 1071961176664260774)) (node (lf 100948774286038799349235726) (lf 9371846805035894243374) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856913457) (lf 1135030259721961550) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2885787659) (lf 109964249595944) (lf 101164197445640) (lf 2885787659)) (node (lf 105015777091751) (lf 1144050655733727352) (lf 108862657576996) (lf 105015777091751)) (node (lf 136354476007624) (lf 7896125296833490157620) (lf 136354476007624) (lf 136354476007624)) (node (lf 140204444672215) (lf 1044920334828765192) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 5838659603) (lf 95663149309998) (lf 108861046964236) (lf 5838659603)) (node (lf 16980123837) (lf 1117010363385823272) (lf 14496399408) (lf 16980123837)) (node (lf 827427) (lf 1116992771199762486) (lf 827427) (lf 827427)) (node (lf 3187075) (lf 1130531059751780372) (lf 3187075) (lf 3187075))) (node (node (lf 1035923583015338118) (lf 1135007169977540662) (lf 972868788909555732) (lf 1035923583015338118)) (node (lf 1035945575462789314) (lf 94563637772332) (lf 1044953874094161990) (lf 1035945575462789314)) (node (lf 108807456308923179341512744) (lf 8265060189303468556360) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3277107) (lf 2056240) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483134469) (lf 3342697) (lf 6051171642093026263048) (lf 2483134469)) (node (lf 11216124835161333678124) (lf 117653516222531) (lf 1071975468637208598) (lf 11216124835161333678124)) (node (lf 12396716473473078771784) (lf 963865983540953134) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7852679251) (lf 1144037459110920276) (lf 7852679251) (lf 7852679251))) (node (node (lf 13758734477) (lf 138549404860456) (lf 1044909887320621064) (lf 13758734477)) (node (lf 9076653868811560468630) (lf 1135002771930857512) (lf 118758396264486) (lf 9076653868811560468630)) (node (lf 1826971) (lf 8265105214304626065460) (lf 1826971) (lf 1826971)) (node (lf 2039929) (lf 1130494775330652172) (lf 2039929) (lf 2039929))) (node (node (lf 1269899) (lf 819754099167117364) (lf 6125057700878335901710) (lf 1269899)) (node (lf 12953575599) (lf 783720898397323308) (lf 13154844740) (lf 12953575599)) (node (lf 1990851) (lf 9372062982216054931510) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 10067337238) (lf 3293449) (lf 3293449))) (node (node (lf 11745468587) (lf 963877535526600768) (lf 101165002752020) (lf 11745468587)) (node (lf 12101532530700077023300) (lf 9371909854331165917228) (lf 1099005860212703312) (lf 12101532530700077023300)) (node (lf 1117024664621449416) (lf 8265105225299742343240) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3408193) (lf 107762542051396) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006706695) (lf 3375481) (lf 675614718144200712) (lf 1006706695)) (node (lf 64324987412501) (lf 139646433132611) (lf 8781397866791225835556) (lf 64324987412501)) (node (lf 12544308434414017740820) (lf 9298239972726016966702) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 68727329300533) (lf 9150666047623862812768) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9530605704) (lf 107213927071788) (lf 6051198665889813790732) (lf 9530605704)) (node (lf 1007679) (lf 105558753935400) (lf 1044926379995037734) (lf 1007679)) (node (lf 761933) (lf 864791189248278582) (lf 761933) (lf 761933)) (node (lf 136904835801273) (lf 10403020812) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 319523) (lf 963877534721294388) (lf 78070694674446) (lf 319523)) (node (lf 565315) (lf 819749695416352812) (lf 1071984267011932264) (lf 565315)) (node (lf 15638241445) (lf 9150503900445091135552) (lf 15638241445) (lf 15638241445)) (node (lf 3440925) (lf 101166211096614) (lf 3440925) (lf 3440925))) (node (node (lf 90673421238059478307651596) (lf 109956397858883) (lf 1044953870738718740) (lf 90673421238059478307651596)) (node (lf 1044953874296258696) (lf 7896017207143898185774) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792233005) (lf 963882476215369804) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408201) (lf 138001997496390) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13355835527) (lf 3441023) (lf 747672312182259720) (lf 13355835527)) (node (lf 134702322458773) (lf 1080987066810892384) (lf 1044936279626416164) (lf 134702322458773)) (node (lf 135804116164807) (lf 864790090139303988) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982748852) (lf 1130485978969063432) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5704687637) (lf 810743593928343587) (lf 972867688861040652) (lf 5704687637)) (node (lf 2056363) (lf 963882476215304232) (lf 12348915760) (lf 2056363)) (node (lf 1040479) (lf 7896125297933001785398) (lf 1040479) (lf 1040479)) (node (lf 139105000128732) (lf 1130534357884059662) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 125905692565637) (lf 918834390481076278) (lf 6051207677487115059220) (lf 125905692565637)) (node (lf 112713432342661) (lf 9298023798844391161900) (lf 1098986069003206724) (lf 112713432342661)) (node (lf 16577798375) (lf 8265105220901695832128) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 1130538757541249062) (lf 3211559) (lf 3211559))) (node (node (lf 61026184060943) (lf 112161125466188) (lf 9076536757075279380502) (lf 61026184060943)) (node (lf 100344827939109294114947084) (lf 864786791201767470) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192090799) (lf 9372026965513663807564) (lf 132507192090799) (lf 132507192090799)) (node (lf 3375445) (lf 130852286480464) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1269868) (lf 1204363)) (node (lf 8781505959233624260750) (lf 117653516173379) (lf 101165136969750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 8265060175009817395246) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722499121) (lf 1144046255204073550) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7453250302387237781643) (lf 10939383848) (lf 882780299124572168) (lf 7453250302387237781643)) (node (lf 135802102669479) (lf 783720896249823272) (lf 1071975469576732708) (lf 135802102669479)) (node (lf 778323) (lf 98961684283444) (lf 778323) (lf 778323)) (node (lf 136905775308983) (lf 1130534357481406472) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 100065692762246) (lf 963877534318641198) (lf 1044953870201847820) (lf 100065692762246)) (node (lf 1564735) (lf 1117015860944044072) (lf 127550597431344) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 8855401025763917086774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 738675561106538518) (lf 3293443) (lf 3293443))) (node (node (lf 22542605918217) (lf 900825489529700416) (lf 101165002260500) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 1116987273641574444) (lf 13288439878) (lf 1035945575395639430)) (node (lf 136905372803303) (lf 109956800561224) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424565) (lf 12349300816) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 78074452492296) (lf 4630814725)) (node (lf 3691405331) (lf 123158389325908) (lf 127553416003606) (lf 3691405331)) (node (lf 7718215763) (lf 1135002771931168814) (lf 7718215763) (lf 7718215763)) (node (lf 16443662547) (lf 1144050653250650196) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723147) (lf 783720904101576748) (lf 1044953869933412360) (lf 5301723147)) (node (lf 136902151184565) (lf 963869282075574312) (lf 882806693175001126) (lf 136902151184565)) (node (lf 2056395) (lf 9371909858729212428340) (lf 2056395) (lf 2056395)) (node (lf 1693419988264583272) (lf 882790748511567884) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 156136825651212) (lf 900818892459933748) (lf 7305649321597894688782) (lf 156136825651212)) (node (lf 17114325167) (lf 9371729710346070769708) (lf 13289062470) (lf 17114325167)) (node (lf 7315726437) (lf 900825484228100160) (lf 7315726437) (lf 7315726437)) (node (lf 3293453) (lf 101166076878884) (lf 3293453) (lf 3293453))) (node (node (lf 15772016811) (lf 1080969474624847936) (lf 882786896194338836) (lf 15772016811)) (node (lf 110514274869385) (lf 9371954890327439704108) (lf 16375513168) (lf 110514274869385)) (node (lf 1126030764498567338) (lf 9298167929425630068808) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3547567) (lf 1044942876092203076) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543626759) (lf 3187075) (lf 7305649318299359805448) (lf 1543626759)) (node (lf 11363716799950764785684) (lf 1080981569252753494) (lf 882795691481890852) (lf 11363716799950764785684)) (node (lf 65426781003799) (lf 9372080992216517935150) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028083) (lf 9372063005305799114848) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570224147) (lf 1008900880973791267) (lf 666609716033650700) (lf 5570224147)) (node (lf 1548467) (lf 1135012667535654952) (lf 1071975469710950438) (lf 1548467)) (node (lf 16980353229) (lf 8855301946572114755638) (lf 16980353229) (lf 16980353229)) (node (lf 1121531562716496056) (lf 747682759824424974) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1368227) (lf 1008913530995081268) (lf 101164599869454) (lf 1368227)) (node (lf 1614019) (lf 8855256905078282829868) (lf 1507436) (lf 1614019)) (node (lf 1892455) (lf 963875879145553984) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 1130512369261789222) (lf 3359007) (lf 3359007))) (node (node (lf 846771849111306380) (lf 109956800512067) (lf 9003056024455457079316) (lf 846771849111306380)) (node (lf 15772262603) (lf 9371756733043346669614) (lf 15772262603) (lf 15772262603)) (node (lf 62129856929839) (lf 1135019264605585484) (lf 62129856929839) (lf 62129856929839)) (node (lf 3359055) (lf 138001997725766) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7305658333200028598407) (lf 100066497421366) (lf 882780298319101960) (lf 7305658333200028598407)) (node (lf 9002839869819446395028) (lf 1117015865977405536) (lf 12349374500) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 9150449850652492824628) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827109511255) (lf 85221278351368) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10000416900) (lf 819750800632234030) (lf 101164465389580) (lf 10000416900)) (node (lf 4362575925) (lf 1135019264605519912) (lf 1071964470836232240) (lf 4362575925)) (node (lf 1843297) (lf 9298077847537477845046) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 698140415546802196) (lf 2089087) (lf 2089087))) (node (node (lf 1026919682161262724) (lf 107214598160438) (lf 972859992816402452) (lf 1026919682161262724)) (node (lf 1026930679425286276) (lf 900814489111822380) (lf 14497120324) (lf 1026930679425286276)) (node (lf 16040911047) (lf 9371909865326282195008) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 138001863180336) (lf 3162411) (lf 3162411))) (node (node (lf 61026049777679) (lf 1008918477656555596) (lf 747680006884605974) (lf 61026049777679)) (node (lf 990904631520952460) (lf 8855301942174068244526) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203773485231) (lf 123151745450062) (lf 140203773485231) (lf 140203773485231)) (node (lf 3359063) (lf 1007696) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p35143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x55061778214a97752ec3ba553f8aa616caa9ec2e1042954ee1e59530aa7316e42ed54fb8af20d841e094faaa2f0d6414495072a4e1f46a8b87d0aa6f0fec1fc84c288ef11dc26142a98d2214ea152c2a505520bea42ac7b310a9209643088250a3d54d60af8198909f217c42755338af20ef4a98c5550b6554862aa9520aa5f0a7c0cc552d86ae00cc1b8552b88ba0a14092552186be5482a60c7550ec11f0ea6087c2aa53055c2b88289031554860289520aa4f055c2b9818aaa4b15eca3c5523902e140aa90c3c706fd547e0f580ccaa3b0124a4e5401801a0074a00551b801a006407f5519a88a1f32a8bc8130ef554463e895110b25545625983fcaa2714cc3055511902620d2a87d4a9105d120e0fa8188890312042588482a8b701f4a2d550d8c7a156429d550b8ab252caa84c35f280153d614494f4aa0f15bc230838caa0b204c39b550380da024a15ac58300e20e72159c2b305ce0ad2a80c5530da216caa7fc5530da616caa7ac15729e953f63bc874590a21d12a7dc473073953e6008800d023d53de0068120a9eb159c032818a872f0d841cb428380ee0e6a13fc28305be09faa79d3ef0291510e03e9442a9e311c41cb4127895a129c19e870e8247049c00c8122a9df1a64a3b467782ba012c0bc46718cee149433854ed90d61e164248784a9d7194c32a8d72a9d315942cc54e78ab219ba14dc29b052b0a5417d54e586760ab2a71c0e1024153860898dca906f1ecc41b416d82aa00dc0e8816c8d67038408146af8d5e14b4359486585b62194431419b8b0a066aa6fc33728a553761af84db07011ec643e82db0f7e1ec2a6dc28d29b321dc3d4c85b0f51535e150847c9097218442554d582c206e401454d3803614eaa68c57307170d641c554cf86b201a41c6484d908a2132a66c24505f5532e02880fea993057c2c0853aa98f4ff439854c58b0201bc0cb54c3811a1db63b694c190c21cca419c8330f2721443c954bf8b2e0624a5ed3fd105d1fb640987eca977217c3c754b9a9521f9a438c87110e61fdaa5bc1b7042952d622888690ff7216c3fd54b386be0f24023837ea96314ec3758641098552be0aa80370a8a05c2a56c5750b5d52ae005876b10be1c52432c8730f551c964328725102e141242cc303068d1c9e393885886df0d5c1b7438786b20e1aa54c85f0f95529e0aa816ca94b1214249549f8dd6527aa51c3570a860ebc1b754a18e7a1dbaa4fc63f0985527607080fe8f771eec282549b8dd213f4354870ea9331c3414f821ca92f0cac0888148a92b0cbc062814aa92716ac318546f864651baa48c30f0bae1bcaa47c5070f770d2440e881f0f751bee374831709ba1beaa46c6e906721c42232c46510061d8aa45c4df0df552262f193bc820304040088106a90f0574022855b04e605fa38dc05106f51c66005871b0e3152162dd83e2a9071ba4348870f0962191aa40c5070e0a51fe9f688148e9b216c3a6547d867e1c4aa3dc55506f151e60af829d033151de19e870ca8eb15ec0cc5473849a0beaa38c245055d51be1828348a8db007c090546b90be20ba389c6e90e2551a61af815d00a600a277acef71dea130aa33d43d106151962ae805306f91f1e40987c6a87b21843b647738af2518a391c7230ee5027e09b809e8ebf50f43af439986c20e62a31c3610735516e1b0945aa8c313ac27a8b9aa8ab51543af545f8bba086a20bc41727f71ca43b2472f8e5e1d7a3f1d3fb0fc55176374819b0b021614389545b8b0e0e6aa2cc58503310396072811ea8af038408f545590e62052a29c1b704350e7e1b0839ea8a350fc283544f86c2161c1cf544d82be161c0cd544b8f8a1cf6428873c8fbf21cc3ef483d90a220f23d1c4db07fd1cb639687a2a893137418d94478dce1beaa22c8610f85510e2c381988013002400085490bb60dbc41e88510f891ffe43987fea8831d5440b47298e521f8a3c1c8670f051cbe39788150a0d50fe9fc8816a87b21cc43148038e4e200a3b8c7c710261dc2a1dc4df080950e618a9420a86f1e7c42d87568e1b1ba438654358f86218441854338ca60c2c37854318f3e216c43445b7836e085a2dac5b50a4216daa17c52d0a66180aa16c5210a46180aa15c72b10d950a60509420a84f15f435648478e52211aa08c30d282150969f68862a83b0c24a0e542382c2058c17d5421836e07929f2c6e50bc64f92a0fc3e10985500e3719402a83b1b8c26c86530de1506ea048346a8331edc3aac8670ea91dfea0483448e2f1c5c3bf81b48f3b219c3ce541786c60d942615415887a1192a09c3610afe01ec1cd541189b21734379540f848a50360db831905f5502e26c813ca8134fe43db540786460c845f15405847a0a32a01c4d90de150062ac837ea7ff1dac9fec85f0ee918269f0834a8c0f181c29586088f7b1cb43de48238e2e208c28f53fb909221e23c5c8490f151e264398788a7f3219c43253f38dca4fca9fbc7b527eb21cc3af53f389ea178c199870527e3052c9f7c87b0ecf207c3b353ed90e621c29f5c0a103c94fa616f82aea7cf0c640f053e5864e13cc38293e386924f8643888730f691cae395875a869b109c273850686970d34165834aa7bf13349eec30302794f6e275832502914f661ef83fc8a174f646f9841f1c35142628584990a114f66213842d1ba14f5e2df82f50985) (ReplayFast.packedGroup 6 0xa04adac2dd056d561692592990b3a5694a2e959701aa47e494b95af2532102c1ac952124de055c02f81f321e2461c04a80db006a002e00580c68e8f1d1c063557f87ca0fb49409549808e15541be545dab4a1674acb92992afe017cada95b72b0a56e406a945d2a92565404a81f3034a102c06387450f9e0e3c23092ab0d9e124aadcd5b72532565cabf805f01aa5174aa480952b3650caadbc5670ae64a42adad24f0752494aa2ed0f9075243d2a19c1f328b9167694c859d286645022cec59d008e55160378092a8674a642ce959724ea5694a1991f10aaa017c06a926321ee0254ad9928f08164944951857303e611840639545071d56ce2bb86cd0b651d1e21a87470fdd56c623092a2a823479c03091ef23e647a40d29410ab5f49cc1d19270ab5b30ac08c8be6ab5749dc92581a524b956a62278d94ab4f47bc1d191ec80171d14005540f80721594a4c951907194f9601c94990aca503a439d0e523e647bc8f685650816018c01c940f2931214e3f587c48b3b21cc038885325060ebc94d459b84624f92289c59d0a26166aad2c0710731568e0388852ab430f8404f557fa3e60ea48f754fdaafe44dca7e94d10ae61f3c3e987eb0eea10cc114818cab3f1d0c3a294450f9e56761b785130715566e2059296ab3344fc1d1913cab2f540c008806d02415656948924f034a4982ac9d0ed07da4932ac8d4352b0d563e93883ed21e14a169429291075e4a02ac6d5870a8600f4418944506e1562e1f28432ab1315941c547ed8fda20d2ac3c5430b2d561693b83a924e5555e8a183a9227d552693083a924c9545e8a183af227954362b286210716541ea5c8436a9fb5344a5fc7d12a4d4fa69f48352a9330fb4a51528587520e8c94254118ae607cca0894d0a92300d438c5147881610248a3545d818e53f40c45433a51e0ea494d54118fa61dd40c453d78b02065a439d28f07464a0a433d5490319217e142812290b7161c1ce48538af20e72428c4cd0a09212619e9498908b159ca5f482d82be5172415c6ed27ad20a63099556904f0d7ca86481f80d2545a40ec3592a0d204e35c934a90231b8ca4846f58dc61bd20b8c15502e105be0aa816e86d70d5c1b5436d86ae0db21b9c35706e506360ab818c871b0d641c6418982ae0622383c6e50e0d1c0e37287028e031b94380480f8dc650423dfc6e328651bc637186f087130d641c4438f86b20e3a379c6e30de51c1637287048ed31efc3b4475d8f7e1d723a8c7bf0ea11ebe40f87ae8fbb207c40e47b3903e1f723a7c81f0e9d1e063d987808e431ecc39047958f661e523a3c7b30e8d1ce63d987388f33204c3cc471f90261c7a39fc8130e7d1f6e42487da8fb321243ec479f90b61e7a3d6c8670f591e5e43387968fe321cc3f847a590e61e9238ec8450e3920364228852836b21440da47eb90a21faa38ac85f0e29147e416851e901720ac28f48099052147a403c8270a3d129640884a48feb202c25247f3901a12923f8c80709491ebe40784a48f5b202425244418fea11023cdc7f108811e663f9844085b71ebc16d47978f5a0b6a121c79904851e063cd82428e3b1e5c12141b58f0206d2005c71d00151c5638a800a8e3f1c7c00547218e42002aac1c57300d2102c1c555818afe0e5aaa7c0632a9d549e034952685070d8414154c582be53120b6c54b02d9534603494d0a90b0d8ca42548b8dce522aa4ac4f529291c6e1af871aa8f70d7ca3d40e9826a03a2323c6eb0c8d07060b081c08e171ba4385470f8dd21c3a388c6e90e21065e0af8196832b057c0ca43e386c60f8a0c0c15d030105fe0ae817e82f705740bd417d82ba05f20c9c15f03250dee1af837a87030d7c1c045bf8dda16fa37cc6e70df11bde37386f6873b0d841ce425182c60942224c365089105e60ae81788dfb1b9c37e54038622500a1bec35f06f90de61af8378a8b301e4a2c552580f25492a4dc33d2935513603e944ca8cb0d7ca32557f80c601a489b557d85de0ba415741e98e821f020f1c1e305c207a2abdc58328c555e602383bf012554ae0389462a97f0694a5f54e980e251ae2bf9462856b0f0c1b084710569503ea8c838a831715940c5946b29d11f2e19d940e8eb71d6c16d881f0f5d0666037815f298a1604107821103311df6037952e8eeb1ecc3be418b82ae0d643ba87cb031654ac1c64199833255de14982faa97f055c0fa8617297d55d6a5e8596aae7011c1e49502a8b3057c1559458aa1f543c2cb5571853e1b3c163426d82be0a7c2c28194820f09b4083552f82be54baa78c58329e11fe643387f8aadf50641a1437186ae0dc2ab6c6d5092555ae0ab818aaad30c6c17d419b80f2057c155819aa887057ca21448382ae120aab3d51b28c5510e14e9442aacb01dc1cf55638a86158430b8596aa5f1614a97556180a25272aafc8350e6f204c39b808caabb01f4a2748378e7220dc2cb4479906e1ce223bc47908ed556e3be851f0f6620b2a7dc07b29f55206274948090c3550c2d8483b90c220eaaacc04701251d0642f8740908721444215557839e15241f89538aaab52ec11a55538086024a3d5c8730f560b6aaa8c3190501553e2b5841307155536299860487370d842bc83c50735552e0af9442aa9353f406348558d1a21543be547582be51d21bfc35f06fd551e06395458e8a1f3aaa1c5230c09)) (q (ReplayFast.packedGroup 6 0xdc0e594a6a5030f340229502a4fb156c0bf4833848a0cec1584513846a20cc289524f894e11fa926c52128c547c60228092a3df14840be514d863250828a2c0b7080d44e62ab817ca1f3035420150f3881654327a2c57b0aae21cea9a819702fe1f2c0be485f8aba05fa3a2c2e903c916762ae817c873701c41cd4517808a05e2203c4010956101a0f4c21327ad0666ad891f0822f56448a04107a29a07a4083806f01aa15ec0cb81eb022e0f2c1e683a1253206642058063250643dc04a83ed007244e20ccc107022e0f1494b410783d2045c1d092990b3a102c031924f0efa035408392ab21f215bc04a838b0f9e1d1406381eb298a4aa40fb9264820f4a642ce840b00c6045c1d08565071652a441787cf10861fac3a287cd249e07a406a8383229649341e4887323de10dc27f9145020e164c35b8490820f159406a840b0a2a145c2a1885f1e8a3d0c87992890332010c08351ef81aa47ba926d2990816018c1d0856507161f3c3a280d524c643dc04a924d018e4a7c0f594c4a3df18848f790ef298a02540f580c6a4db0cd41a9526980720fb492b525f8a0a1eb440b525788661fa43f3944529525672927d299022e0e842ce927507924ab4031840b0aca0e2c3e787eb249e10cc06a958ea49f188492e524d80c6553c0fb9546a3df188430a9268a3db091413c518b8b0a065a2cec1170b3a0f0c94b459d8b3a4a3a8c4c1bf0a75452e14e8122a1db54441c5485f83ee17ca2cec1e900de513a0f4d14d24b607a4031811707424a64ac187d30eea15cc2ce81f3031a04440f48063022e0e8494c95830fa61dd42b9859d03e6102c3e78745018e025442f95168b3b07a494c8117074216748f490ed0796497c06a95830f9a055c031835921de025401c810b0e3143b608b83a103d24a64ac187d30eea15cc031838324de07cc0c6885f02224a1a2ced5830f9a055c031835900da0354877809529c604848c280d9292107a608b83a125321674924924f078a01c41df81e924a6035492686212b2643b42198853228145262a480950072073c055944b06dd167694c8117252e01841e183c501aa43dc94d92630b3a02542b381a52865451e27f8150a26350b4a56485f90be0632879d44500c60d648c490f301b6025489887188b3b4a3c038859ca27f0faca51513d867a0bea898d141006a4622896d42f0d69434e26e86f695c714fc30d951093c714fc30d85928e8715fc1cf459d881a0e7c2bf929e86db136c1fe41e9881a0e7c2bf9256822f4a64acb859d022e01bc42d81e9226244fc03380930056011c0208043227a434c89683ed06da450c2bd91ed2a0244ec8a4877d0a9a113c8a583732a3220721b6c067281e11848a5952f227507a608b806f10b64a64acd92992b2e167408b806f10b6278c049802b008e01042bd819703d6451c0218ae323161d0c8f6950103d21b5c24a814f03c62df41168d3c83d3017c0f5929924e243c4ac7918724fa025422780c703d20db28f6c57b250649d43be94ff231a4a8c9508461089e36aa3a1c05f24be43bc8c29263012a0fb4a8080c70e8649aa8c5c05f250243d48c59273012a55fca7f80c7252a1d0e3a1844f0a9a51141b95147a3de47b4872840b00c602541f69139ab3e031a4f1c11700de216c2ce9597253244e402f80930056011c020804313c6102c8a2914724da4ab42b2862107161f3ca5487eb105e10dc27f84950d6e1b542c985410a864a2a936d283253615941c587cd288a450487b5147a4ee43c49f29270a28b499492f93e521dd278e02f9291250243d48c583572282025406d87c10e2a044c4f151418072526289cc06f10b6024c023804110e5045e2ce9299250a568c08b913f227251748a3857501aa434c936913b22821b5c24a953b0a1e45140f18407039e2deaa7ec35305be0ab2a2ec11722724a14ad1913f2b2e44c42ce929901aa434c93694fd050a5042936c3e507da552489e4117a50a1674acb929928ba102c08b91e724922b8c06a90ed012a018c20583590216044c4f183890f9a1f3c38c87450fd600e4063924d0452562caa44117a8ba4a6420595970b3a4a14ac187cd0fa61dd4aab80d52b0a36842b9815700c60d642308117023206340f980bd21de49b438c95b30072155492f5585a532565c2ce945d2aae560c3e987750ae6018c088818d03e64972aacc54d06e1555eac187cf0e8a018c20591e903e6031c04a951781aa4392a2ed2852b464a5aa08c113022233aa942d14d0b3a565c94c95a5250e0354a08840b2b2a4a12a08d28700be2b8caca941124a643b492485650c420e2c3e787eb08660fbc92a541180be56dcac187d302221dd40c681f324dd4a1e8f7840b28214a160898ae68e8f07cc0c4459da5321d1c2ce913700de216caac95988b3b565c3a391310b3a4a6403292852b4644fcacc85730aaa55241f292870dae56cc24a85b52a76452c27f860d0aea11848a3838f297210d2943c74722754a16aab951710cf01c4aac47478b3a565c94c886700de216c942857b0126065c023804103d6569c02f95af0dae12542da84ff0c1a4a5c1d1840b21e64a1c04a83ef0e8d4a16433806f10b64a64aac928490cf1674acb92992b4a517406a91f900be4a5c1d1840b2b0a1b5c24a814f05920b1c14295b921e6497c04a924d0ae607cc43355b9848a542c2aa95212b66) (q (ReplayFast.packedGroup 6 0x2a7a2b6c1f50ada016c11a94bb03113aae09b81f50ada016c0c48779108617cc0668eab081a3b1a76ac1f7019a3aaa767cedf1daa3b3a76fc1cb039e3d2275cceb903ee07cc7b74eb9898212dc25784bd1dbe07d477a48d1826e03321bec2e305ea079426084af06fa3e2c75c8fc308063cf40e888d107de3e0a7e1c2e305ea079409a81371f853bc60ce929886fb3bc417182f503ca04d409b837d039a073c7e18eb29fbb04dc06681eb25293f0e0be815d0a4e00a21bec2e305ea0794778837d095e13042028f6711a13dae192834691a304d409b88d111a600a27b3cf6707de0fac75f4f679d8e0fc47db437d85c60bd40f28ff5026a04dc1af946900520df44418f67079639ee7b5819d035239ea7b5cf3b034639e27b3cf670356069479d4f679e8e06747b3437d826e04d41af80290a521304257837c9de30b8c17a81e51fea04d409b8ecf1ed63bc4014815d1e92072c0ce888286fb100c1be4ef185c60bd40f28ff51ed63b3c09b835f06c23f0c7ee80390ae601a4a8f8f49039615440ce94a71de21daaa8fc52702f93bc69fe87470312547c7784ff5898204d4257813702be00a41af8527080a5a2c7678ff502fa3d227fac35f1f86072c46983ed1fe95a2e25784c106be1014b4584af09820d7c20281cd11a65a3c75f83eb1d8d5a3e1af968cad17149c1af968b039e234cb46c3f107de3edab45c17d1d653b560e68eb29d5b04dc09a94691d7e01140278e6f1d5a0eccac6844f1daa156cb428ebcad13044c0a356878b0e01f4aa3568584e605eab41c0a9027d5a062fd9462acff0d941b0847caceb107c26480a9027e56f4b3a567d8dda16ec261567b899a5762b3cc4e90dca13343d6567786be0d8c1fe5675899258b2331c6630cd614eab39c4e92b8e51fc282567189ca13a46bf566f8a5a1484339566d87b20f442bc839eab8f0cb4ae3566ba8821412b34c14b03b3515428241d583b20b3c0ea5371a6e242dc1d3938eaccf0e8c1d8908eaccb07341305663887a115292ad065254e069c92a5661867e597e34b821d89fa1c3a10cc21d05d20862408c4c928a22042b2ec43d0fe1594e2fe9652acb719e43875659aafa085ab2bc7bd0949595627d9653867e1c42b28c5850329593e26587beac9b1114074564b862e511ab24c4a908fd58d627b83330d1658d2b23c58d279d081e0d980c5040d58a6b148868ac8b1794b21c33309ee1c12b20c58d045e4c8ab1fc4fd291958f6183816704c157b607595ecac77135437956398dca1a0411e87b10e0558de0c782c48c83190422455cd8d7a573438156358232053638393ef0299517e05d945eac671e34103486b8d321c3a3d3c7970f4e0a2a3c6c7670f1908060c282008c4b06cc431886b0f121e14423820303a6068431255c789d2571ab18c1b3044a075ab17c4d51021097616c81c504b950c632c9430ac5b0f741fb562b8cce1bf2b14c7fb08a953960c794e4a79719c49e555f389de57cab13c3270e0557d627995f4ac4b21bcae75623861619643784871887a19fc22a88710e05588618e9446ac3f0c74b01561981665862b0ec4f5066657d2b0dc5e50e0958660568028ac2f1a7c23f5615848a09f2b09c4b308051dfe3bf86f08e5b097c39687fcab9313dcae455bf89a21af4adf86f0ac230d14a0486f2ac1f12e4201560d863a582e26e86fcac130f741f956078b1a1b02a18c30b28621bc2b02c7a90ec5580e26e9446ac0316040ca55ff8bfa0cfc10b8075043557f69f68704abf7067c95c55f9831e032c10a55f78eba1ff2afac5e30e0957ce33f8702abdf1634af755f189ea03140a655ef84524bd2af6c64904f957ae1ee8418abd303ac13f55e780ea00a2af2c7dd0a01578e05b81e4abc309d433855df80f6515a896c57d225953b62e6880f29da074aaeec33327e21c0aaedc5f10e095766079813ca86350c412f47e38e0a1f8c20c55d785de0782aeac2e903c1574e26886510de1574627995c8ab9f1944a0155cd8e4e21da3d7c7af10f511463fd8450ab971a2c38155c9865a571e3408702ab8b09543d555c3847a1eaa0a0c307099e02a407d8140ab8315ec0ca46bb8d7656fe3938868825756dc09555bd8fb61d62addc55b02f556e643487270d8556de3aa874aab63013c0bc55af821219e415855a78aae05eaad1cb07018a2ad2acfc07b073156762a89282ab37155caccc04502f956562b98188aad319cc33682452ad1564ea619282ab2301cc090558f80b20232ac5c4fb0e1d561603b946aab0709c40805559889e55620f4c07503d155fe129816eaa9b14b4aa655198aae52b2a68d51929a152462ae94908e6f1dec1d08736aaaf1db40b75433809e50caaa7c04b01ad551e2ae805310e554ee0cb87cb2a6951e603c947884ef013c2ad827702fd545e026837aaa230eec1bf550f8ab20e02a86c5452505531e2ae805307015216237809d813a5212a62c7930469528e2b283ad0062151441b54998a66148c339549180a60dfaa2ec02d0ac2185441bc837011911be237846b09854a162b0861508124a12a25c0512a11120e2b68482a867155ca17c27102fd503e03d8772a7cb15441b752ab87be16fa954c24505614a8e02692a18aaa0dfa94fc579077a53fa94ac08d298e0622948c5790dae0f042d9528b80f23d12944c587032d4a1e38a873b01554a16a87838aa507) (ReplayFast.packedGroup 6 0x1e0038ea680130b8c17a81e506fa00240038ea71dae13042578047080a113473c804700863c340e78f67154606ac04882371f7d113625784c1008e10140218045039e0fc42268f031e26187c5c8809115462dec0ce83a31e0a3c442c09681032d113607a8b8a846f011402182370aea540211bc2e305e20a0476f4007800e3b5a015c05d0c3a14fc0d783ad0aca20da003c007039e02041be802b07de3d9c7f880530c3a06bc94c950d0ede1e4c11a81eb11a2035a015c237098212bc2018007010200241be802b05c60bd40f2813701ae11347f88fd5035e56141d080cd04263d8402d85671fb911360e78632846f13042578403000e073c1be82e305ea079411b844d0c67187c3188b90889b01741c18081026a04dc7f8861d035e528c1d6929916f651a41e9423780ba0fbc7b38ff100a618740d794a32531001e004837d046e06a42a592830ede1cf40e7802b089a02ac00395930742020406b95851ffa0eac7f3444d8352152c01583ef2d1a11341d083bd2b2601747ea444d87ca51ea11bc2371e9e073c1be82e305ea07942608135095e04dca34804f0aae101422696850c66068c7ad8f051ee60fc42278b8a8c673d9c551444d839e3d5c7cc81a31de908de11b800886e70fc48a4423783d2026604080d680130df4009801505c60bd40f284c1096e0bac25782f1097a20ac3918217001208dc0d481af089a02647a5900f06e63eaa226c2f1097a3acc7658ebd06e7155c2bd952f1719026625784c106fa12dc25e882b05ea0bac3918217001208dc0d481af089a1014309821b0056004c00a82e303ca073c31988cf1ece15ec25b84bd01323d0c7cc8fb30aae510ca97944f252211fa04cc1cf0c261524414883f10821cfc3e3879506e60dbc04c83a128c639b2467cfbf07e218ac5c846338c663efc2a4882907e20e9c41cc83f0f8e0dba319c56b06b2073c2dc857b166a3cfc7cc85570a9220a41f8853b1072233c3198822966b15ec17884bd2a4a54bc59a8557171b14ecb428646966b12dc1c184bd090a3d0c78f8f4d07e211845c6444d80a62cd211bc00905ea0bac3918217043612bc25b84c1097a20ac1be8013002a0b8c0f282f1172a3a7473781cf046e0d9c73c81ab1d2e3a0c2bd85552a4a54bc29d8e751d46191ca7f929f078e3a2c23e8e8f08c210245cc42379d3a39bc0e78e6b05c60bd40f2837d05d61c8c10d8b950c2600ac26084af080a3a1c2a4882907e220fc420873f0f8e1e541b9809989a602ec0f580ab046e2e2404c8325060613d40a587610eaa1eb4226813c9d3b0bd4175872301a6086a5cac0d31d39002617a872303d60df417181e5001200ac5ca86131d5639bc02380451d7e3b3c7598549046a529ca1e87909d57184c0e782350f2220eca1e882902da39e67558053008e39e2755ce87008a3d0a5cac4c1095e3b4c74e81cf008e101477a8fc680130bd41758723042e07ac1be802b00123b3c5ca854b294e1dbc3c982350c264092004c2f505d61c8c10b821b06fa0b8c0f284c1026a12bc09b9469080a013c09b813528d207ac01580091d56184c7588eb5039e08d43c8883b10523c340948f251f320a74a7c4eb59d7e0e9c75c4eb18c2604dc09a9469011a1ccc39a94450f2608d40e78ebf0a923d9c1b74eab9da63f1c0e78ef4801304dc09a94691d56016402e8137026a51a475a8009023e3ac414e8f9c9d63016400494431d85002630985b91d6200247924ec38c2616e475e8f990013073c1f880089d6b016402e8fe11e62510c7d54eab80ba0e8475c8eb51d563f8275cc3a11d563b0a75ac613039e08d43c8883b10523ecc755c58705052e567678eb31e96184c11a8791107620a47a18b3580a23c0c09a81291e7e3c7c14e811e8e473aac3918b35172a0b8c17a81e506fa3ae47678eb49d8f13acb344eb5826e2a7c0fb80cd1db92e5673c8e7b035e065c2bd8f46966b1c8c7558b351cf606a40d581970af63a5a59acb3505c60bd40f2837d1d563ae42dc8ecf0c26152c0b6876f107a176c1f78793172a04dc0668eea966b1c8c17182f503ca0df47558eb91d9e3acc73781a905c60bd40f281371daa2a7a391c2e305ea07941be8eab1d723b3c3918eb3166a06ac0ce8ecb1d5a3ad259ac54b008e184c2dc802b1d8e529a391c4af09820df4023840505c60bd40f28eab1d72184c2dc8ecf0e462cd42a5816d1d8f1dbc41e8f670bb52e560fb8234966b011c77a8f428e47011c3918f4307e22cd40fa8b951e751c8e02381ab033a1c8c1f88fbf1d5a3d6a391c19d0a96010c30985b90056176c4208723172a05c40798f049d733b3c26084af1da63d2c7638e9d008e10147e383f1154606ac0ce8eb89d8f3b4c01581a902da1dbc39e8ec69deb0fc45514ec79da6130425784031fee0fbc26084b7095e12f409b8b35015602f40668ef49d570df417182f503ca130409a84af026e51a402284051d563f1c7698e9d07e2073c7634edf81e62d12763caa3034606bc75ccf6f201e3ab62bd81969d5712bc2608137026a51a4202837d008a0b8c17a81e50b72184c75c8e6f1d563ad40cb855f0af63b2c0d78eac9d57068c7554eb9826e073c76383f1166a2e540668eb8972b2cd425b82eb032e16143898b950be22e22763c1cf1d0e3b1c7ad81970b0e15ec7d98fbf00ba0eb429f81af28ba3eda763c1f50346)))) (q (q (ReplayFast.packedGroup 6 0xce41a946278aa6189ab72d419068d57ee34195b7887a11962788464a4cb56dc099508589a65b9282dd05b24ca57ec842505ba0b6069c0d692488fc713cc3f156e789a60c0cb72c0f502795b8e035806f04295b86177826703c15756aea8352adbf1b9c18c946903c212bc13986fca0d7422c95e819f24dd416e82d81a120d55b7607a9662adb714bc29a8602adb3005401380feadaf1e9414556d586325b4e33586f8ada315ec2d756cf835e068c96256cd8bba590ab65d51f0ec55b26188940a8cc3110c34986612b3953ce19984f729e6590ab63d0c7035641a2741cd290cfe347273fce7f1d055b161d290aaad270cccb4956c3a0f6422c0d290c6ad83422c8d6812924255afe9fa96a2ad130c4426c9688ad7b19b413d569d80da047ab4cd69d20f55366a6c9698ad7716bca5685770e195ae62bb86acac4b0c44a05875d2c495ade22484c2ad6b17c470956b38bce3862095c3110256502ab58c7a50ea55abe436872b1ea55ab60368124ad2706dc10a85b701761774b498e8a9e5705d479556abac025944386518b80de462ab54c06f2a695a4e9f79642a95f0cfcb4954aba95e00dca5556a782220a32b52c109056d5a8e27b9496ad4313541f786f2ad3f5944a26819300f21202b4ed0690342431ab4dc321068d55260759548ad330454345828ead1f5a3c69556978d521c4ab4ac60128f95a4e30085ff2ab15a4634c81270df95a3e590818518a1576e27995da90fb4f9443e55af9eb656bc0a4568d82c655d2a88c1b7067e17f478a95110b0a16daa2fd64328be3a2ab45c3f126595a26379942b1e3d5a162539612ad070b9c13c56758dda06ec17d56698bba18aab1dc1b103c1503609a8247281958ce26c83112c6604f2adfc6512b7d58cea159402ac471e143ac561b80f2065ab01c66d04f957b627a9496abcf192435e55dd864a2e347a155d9a7ee052aaa1c5212a85575e0508f1ea3130bbc17082f52311572e17782e104f557260898d1cab3b0924323559584f609f4027817c94f72384472853a94ef29dc53d853aab2717345c75575848e00a2aacc319281a508c124853aaaab52541979632aa931924140551f8e9a04c2a27c6a7289d544610b94ed0435543602683d8a313508c8c482faa9e3012c89c54ed80ea54d2a69d419069553160f38280a98720f43b754bb85f6508c0dd853aa8d30c64a34482d80f220b2a51cb8d292d4b669fb83429cdf4b6473793b6a94301bc0c9548182e6078aa34c1e104c7098c17d545d8cba213440454518c0214eaa27c6a30a754f963de8346a53f0c940a552958bfe4aaa944c7691e754a1608c84f102914a0e25c83fc8f67172cb1d41e785de079a326c64d10491e1e3d98786a4d306dc0f051498bee17ec29d50f3862253b2812c3a324d1403e37294809dd70ea47754e798ace39e27fbc30d2ce90976183825c822f0ebc08b4ff58662586a2ccc5410b313c0e2a78f029fe313c4b4440098aaa00227f0c4f72bb93f7618495d8898306b4260474780c21d1a3ccc35d0f311e6e1ae879a88830d74220424382b6090a3c0c15b0f011c760ad871c8e2f056438b41b582b206d27eac30d1ee53d6e27b8f5a9e9f0cb47a74f3186363cc278fc3111e3d3f1e01f93e49f8701a4aca4fbf89a2588a7ddc03d2ab13ede02895109f67155c0bf4fab86c253c240ec06710393e969a886b9269d3a761b08e9c8b3b014c2ce4f9d862e580a7ccc3cb2a91216e03e885a9f170ccc9fa93ed1f153e56b0e947f06993e2e27b8f5b029219e4084847e9ef7132421685069ee7135cb414f6f89ae55bcb414f6789ae0d1ca0c96829ec313341848505288259ea7adc3330e053d5e18884d90eaa4fe409e95ed28053d4e26880f5062204f27a7c4ef2b953d3627d833d0e1d3d2e26d85109e9313a42824f4789ca2142232c46502913d0e278811302913cfe27586e50a0e520440a85dd27ea537c05d814a9e7b1414a3f87029e770f7426784a49e63199c37c409b842e086c04d95e69e570c64aeb827a9e4b0c14ae94f1f89b204fa78ac33f0bfa1c32154c69505510a461908342851f0a44169828e9e2713d420b81469e2315dc36585b29d7f04d409b8ebe9e0b15fc30145998ac61ae42cc4f0384b205ba77ac48b0dbd3bae03492849dbf0034a314edd889e096455e4ed7a802518a0c4d57503113b5603980cc9da700fc2a894a69d97033c7654ecf803a534a765c21b032d3b0e06880069d7f057402580289d7b51443794e7f9f4a06bc7bd4e7b9cf63d4c79e819f1cfd3ae60ff84132b593ad607f82809d6703540034eb18afa1812755c04301fd3a8e9ff94a69d3b04d409b815f00fa00a274bc551007e530ca53409981420262745c4f702953a1e429836e9cf314fc0d385969ceb01d40664e6f83424a62736c4b71cd70bac3884b9589b20c443794b8da7ee0d1a5bdc07d25112cd63db8342954754bc23f48d1875243ca467c4f72b924fbca4b484180ea035a41fc02d005520de0fa955509050f9e1f387f090571a5c23d4771807e1544ace877106dd1f1ea62876e8f2b0f342d9473f9e2604a47954723a94202aa319d58501ad130602e94a2889b05cc0ef437d87960dfa004c3c70dae16ca003cf95203e0df417182f503ca002400384af008e010c26084051dae073c22683f1171603d478a444d808e3eea11bc0950155) (ReplayFast.packedGroup 6 0x60ce2a9855704f560c69fb970eb05f0c9c3bf405180a60142b70c3192dc160b626484c713f53dbe186822d1edd60ae18d86630df93cf62748f3cad9f5b3cc1581a520d960aeb679094b053137c1fe56b781fe5c9a839c24705e60924b5b5061b05241cc0ce9060b05306a40d19250b04f0cbcc09582589d61cbc0a3574dae9a02e2c11c0b50051076627581d9028d608613f827d063205f2a5dc31929755a2eb459344b03f1d5409f581d9aae3f545ba581b8eaa3f52c0cd38d274e0eb485a5817844e416ac0ac2e705ba0a02a2ad4550291604e27581d90291576619295d884c709ac131513d8dd2091489e5811b022604c0d081ad20e5604e83081a724a1604694d90bf033e4b72a62c5590cd9014618c804d00a25312c07c2ef05c20a02c06d2b320fa069c97a580ba7ea525aabad4232aea0beac04d40906954b7e0fb81f325bd4c660ff9318b00f14b4290866cad7b05740b196bc8eff0c143bf56bd8a7214a4b5e58059e4a0c14a0d5803a7f258ba882d10503a2498ab83c50728aa052ab01d7072c05420e90690830252469a358c5370a5e1ac2a2fd3ed27ea06dc19d945eb0035da4bffd4c1250907e619781f8affb3f54a0c970eaff70c9c9f195f2aff314dc2938672afef0b743874f738152173c7b957f582260cbcbf14203844206cc10157f382ce08bc8c257f18b3a19dc20357ef895e592abf6c167045e49babf5d5b1233d5f7e0809186af8308f4079975d0f4a067cbe0575f81f65d7cbb4575d847a0c2407996a32eba096a3d2c33302225f7a3a5c12f0e921d2c3d28755051a5fa61669084afcf1d5478f80a103c55f9608997e3ae1a3d0abaac6552ea95f867fa94250f655f7eb9496a283f34fd43d287ab028a07e414557dda84a1bcabedc4d92ea6203abecc23d2d4d5f5e17d82930429572608895c8ae730cacb9c57c58ab619babd6d7c52f5a3312be2c6532f895f562ad8674afa7186c98957d182c6009400d8121056d5f3e33286f8ac0b0cacb02578582225e12be6c1a725795f2e16492faa16f068485b571d865a5c72be4c6492ea90b5619d82d4af8f2c740b38bb8af8b194465657c3ab761be2be0c32d09ee0444096c12d02915efe34f8120af7b0c5cbc4c3352f115eee11e9754af7307fc95e57b79f7e37fa0f6c1ed051552c62c194b0af6b5a8c34097398ec6544e3d49512adff0cac1998d2cad4f06cc1838796aa2708f4b5347838a5a544a12ac3332dfe57ca0e9c7830f2e09540e95593ab2637bc5de85cf1cb1564eb9c85cb2b255ce6b9c8bb8af670c74a4557b1863a0beabd7c3df1d615d5618497552ed15eb632a8e34ab870ca4ae157aba86e3f72bd4c30901e65e9ebaf8fdcaf4b50a43db46458c8a111412857a3aea21be2104c337062a0822b9dc3332e755cbe193972eae93111c3234e83ae923a0abd0d0bd23aa04a4919579fa7ea4fb4a2f571d89de5c72bced76928563efabcdd6e51fb95e2615e8352af030b6411d9780ad6b5ad4bc48c52aeab03ecbaa56b5ad6a3134bccc5e318595ad62f296b4af2f0c9c1a35795822604babc9c4df2f1d5e462788e48af1f199437b5697867a5a5abc6c0fb0caa097abc5c5790a755e26b598e5aac470b7c1584f73ac62588c7b9475b847a1d6c7b953e9866a1a649f45787a92a2e6abc2c32b0f4a4fd41458145030602ec10a570bae161d5abc1c1c50f555e06157818304055db6bb6976a8e9f1d3c3d0577f810204cabbec32506855dee12582faaef306dca10977783c25dd60258fb2aee706b497a5771808a05fa16ad3f527da56bc177945e841306dca1488750ec2517a102c20905aa08129b0c60726c15dbe2ab81e2aedb1d74437941caed713647ee54ed8af653b2a05d40b24fe0964a0157698612134c07d813ca863136407d9430aecf1edcb4d54298eaa50a2a2fc33328bd4a161959284a85350a478f5765865a57d2bb1c75502795d86029885eaebf1d5c3cf825aac0b0464278828d2c0a0522baec79f0ec55d6e0b3927eaeb306c43d55757866e0d4abaad43704bd5d4e436872b1fb95d460f281e12e9f012c93e574d8096012413c574bae92397c3418e48ae931a043458e44ae8f53047ea56fdadfa1ed2ba2c3272be951462ff9450ae875274b93574184fa013c13d573f89ee0ccc0a44e8b86663a2a7e3c3a11f8d5cf629685aeae770d1c9fb96a2ae73175c6f5573787220f5aaf4c6492bd15cd62ab855304fd5cce2059308ae63177405d8218ae5f21f4382572d82c2057c10b572b89fa1c4ab94d60505154fc6b21833309ee4fc2b93c2792e0e05f2b92cb5d177e233c5dd5723a85a05f2b8ec68b0e0d5b369f696cd0dca0cac9fa93ed1d165c7405d87ab0362086ab90d71900f20852b8fc5e317355c7619684f71eb60a1c0a4571b8092012c13f571984360854b8bc5812a695c5618d962aae2706148c85711888a130ab87c30106915c363b1970b8e9a04ba4ffc9ff140600a2b84c8630de556be27b833327ea4fb4ad7486b867a21aab83c2790ab609f2b82c1b32dd91bd626a85cb0de904b60968762ae071774b80c87b0e0d5bfe43d87671e855bf69f68f5a83af588c0eb56fb864e0d22b7cc073023d5bdeafa8b9aadeb5024a0156f189a65bc2b79c3eb1f8d5bc607a845a825b1d34096562581ea5892b77c329066234b2b76c5e72aa95bae395887aadd3)) (q (ReplayFast.packedGroup 6 0x50ba1cad0190d7240a217ccf7903463e5a0ffc1f51559018603081ff07425244c61406b897e12b41fe4061872a01ac0ff806d00de00741d086ed05ee1bac17682f302ba085441b82f91f7201847eb8ee91ebe3ca47c08fdb03e6155c788853b056e3f942ba8289317e3f8a030c39503fe20dc7dc82f900da01bc035801d07421bb437584b50976057428f959b0aae070c29d80610a423c442cf94a4906f0e842ce946505ee0b94af1406185da0bdc10a86e90c0e0e8403088371e423c8c7968edb1e66102c30c81f3185d20de25a82ed05ee0854374860705e612ec41b8f891dc63d547c78577056e121475c48378dd2181c41b8f631dc23dc4205861903ee30ba41bc6e90c0e20dc7768ef70c3207d42048c2e906f1ba430384b505da0bcc25d81f3106e40447fc857708160adc24295ac906f07cc25a84bb082630bc08986191f4230ac7f995b3090901861d48f851dda3d8c0308ff88a3f3f041d18ff2872b0e848f842f99f7a3f641d18fee843f1adc35c8f9b319e3f2a0ffc1ff074252447e941ff86c21bb417b84bf0dd60be425a82ed095a1ba4179815d06ae634c2a183b30a3e5f14a58853b0abe15fc41b805500f601dc03883951cee0adc10f8e731cfa3a9474f828903fe055c5f58be717e606342f486852ab520dec6983b307420ebc8f88e9080c3185c0d28061106d147ec6983b30742156c290854306ae0bb41798283249a015403d807d00e239dc73e8e951d363a847398567319a3a7c2dc81ff0a3e3a94ac782ad1e4d147e0ab86350512147c3ba818cb1a76354c698e990742635e03891f0b1ab05742ab978ab1a70ec47f958c5a8b60ada793c6eb0dd2160cc624f0f8c36165c418944530a23c3c0948f26b0a300cc89f57c58dda1bac1b098508bb320ec32685d8904b171400288249f771bac37485850d553dde1d98f652f8a3dd4ac78f770b3220c441a94452a0a3eeaac7c6eb0dd21b3cc694fbb80663eec783804f04e2040c070958f1e41633e37586e7319d634e2c184710d5563462a183b32a595f1637586e704e61b54be257d58dd61b9c13997d488f3165c23c94ceb19f09ccbe258cd8dda0bdc17686e90afe561410a860ab197184c41b54bf8dd61ba435586ad08ba0a14a5f58c98cfe40b2a5fd4bf10715e2e37686eb06c25e2ac63c07b08e60eec1cc58c588e21ad2c61cfeb1fa60e9c75458c188e6567a7dccfb907520ebc7da4fb99fae0e947dc55638dda1ba4ab158bf881a2f9aab1c57f0c153eb637686eb02ba0d7c2ae853a9eb307ac3054f058dda1ba47ac8f9b0ace558cac38fad0c1a3c129ffc5650ace3d7a743c3eb0a923a1c21c4ed38ae606743a393ff1da562f618b86fcb1770734a5358b980c206940f98188a1ef073487b58b7857e5d5a75ec42d0b963af2c5ac3a307d615241c5800106dd62ce30885b903a2176a0c4c567031107e619282ff047a0d0c0fc87b4b16313dc19894950be21d9cb8058af81ea5c2c84253e5864e132c9f258ad8bca403aa47c32509d6523ab82c0c52e0962ae18785cd1d7952be37494aeac570c6c26e962ab15303d4b6498a7a8823d1ac52c3390e1d628e088970d292d5d3e139974eb143430c9cc83ab2761627e9cc937f07464ec2c4ec3df08050df6023837ca99f016c0d1808c907315cca67482987e200e441c8828b137073497d5899870a359a0b8c03f02e1625e3aa96c8b12b21f4b1357c7af8e3302a3fc4eb0a0e51fc7ad589382ce4972258c4b10a214b1e84b9279033e4b1ac48d09725ee06a493c588f81aa101ac46c06f032d575618a95d4b11702dc0f158898d961b349a9588789b654542885885862e1be2c41c1110656604ac40c4d90a0250fca01587f902e1d5478f987d8142101ac3dd6c930f353040a458779fba53047a1570f84625c3a9f2c3051e924f944105875862e522ac39c33f0e1961c62bc8396b0df0bfc1a347b18dca06cc3d88ff4b0db139428256ed818a5bb2b14cfbf0cb258a2c35c309027961a603a8eacb0cf19fc234585f86623cf2c21c17902f60034290953491a3018c46857cf8606610aba4c31d2f9d4a560df9294abb70cc4aed4f0380763c0ab3dc3092cf5093e127974885eb0bd417181e4ae5b00c494c418b80d2062a79fc3331e7d1896114862481375cb404d487189de21c2b1cc32d2c71495e1d192569d7b132c75e58538606617a96bc1ab033a4b5ac0fd81f0ec13cae2a98f2aabfb13a4afe8504a89711ccc295319b0ce02e296fd0a1075e42fa8b7c27b289609e28a7d2df229e45bc0fa9158a5bf4b7c98c92b6b0cf007c07f5865861a04fac31c2dd0561610e1869842b0c3005c00680b8b0bf5b9409f52b5a102067c95a585da57e068c846585b8eaa3d4ac2cd42b2c5d615e1928f42a7d73d5c78f82ef27d56156275966a90b30c9442c585380f60e72a2ad4550a0d61462c3853aa8b3516423d584f835a067c96b405180a20deac26c30d0279612e18d86fcabcb579443d55fdabfa2052c24c2e705ba09ea071c0e301fd611e0ce81a920e160f60ae983cb08b531c1e94fa79f4e3df2c21c31116ed61060458130b01b0ecc9b74f67861a3d9a7d3ce85035e3e9ab67d6cf301960fe181813eb07b05840f04c1b8992131c60d56fb860a5beac1dd491080d60e6406868ca23707340e5911ab06f06a48485835a8ca0de438d855904fd) (q (ReplayFast.packedGroup 6 0xcc6a80c70c366144a2288311cf23d540d78f771e09031e7e08f891ed200cc2a483eb018e0dba002c00331aa000480080611f8a40340198543000a3db47c68057834e159c3108478800b057437586ed00060d8408b901b0afe14ec2ad901d00023f1401998d5201a40040308b7b03d207ac0028f8d1de6188402b808d0e6a54143c9883504721664803834127aa55c47d441179f8a000cc6a900d0a860d5c80080610dce1ba40ae85dd0c2a158408b8f6d2f8a156c80e80050c56561c5938b251062193458341179f8a000cc6a900d0a860004030805b108a3e32002cf8d0006635400081af2019000e0018fdf00063ed408b8fdb2002000404083d300d601841f58ae1035e3e02000c003000a000208bc003000b63547f5400180060004746800300c240047da8fdb1fbe3e0400280d51d89001630d854310520dcc0028fe303d23ba2002cf5f27fe045a000c001000a3a6a08bc1a5022d00168038071008a0daa000c06104ee00140008fc101a63bbc06a8f8906e63b32000c071008a00041b58fbc8003011428a800100e2161c1cf8fa3096a12eca218aa2800340041f5861b008a0d8403580610dda1bac0ae851d0afe14ec2ad80011eca3dd403883c32aa656a4783400180e200040d2836b1f0d00062b3857f0c3614fc37686e90b2e20c4a22913f00023d640c4451d9ee23e3c31581a515f51456038836b8786024a002c27706c2400403580610dda1bac0ae8e991d3e3a2429f861b0afe0d5c1f5853b0ab63a8428a851f13c620c44179445109e44fc1b5800500023a542ec851d0be639f474081a5031207acab145f38afe552c03e8285073e1174238868d1d49147e74c85670ac639f4752807d2a5e3e9c3188afa8a2b1ae47528e952b1e3a1213bc5151d02400428a8e8907d60d5c74c85610a7e18442ee836100d6018417b82ed0dce0bcc25d8277105218ac6108e7115f637d42f9821700963e9c03b94432a5e026cbea80e91d4a3a84138865b0cb2326a28ad0010c22177403580610a2a14fc28f862b0e820fac4148d99078617cc0678ec88be72bec2ee82f705da086c5bd8c2103ee17ca3a0c53f0c22177417b82ed0e82033c10d8ee716f662e47ae474185ee0b940f28ec107de073c5c8451f80c2400403586110bba3dfc31583eb1b320f0c7c34515a00218447e083eb0bba01ac030862b1b320f0c8024433834e016c0c442f984e256c213bc1eb03ea2dec73e40c78f86533a001d0011fa609dc03086ed0dd61ba40ae8515018e155c2ba853b002a44e430182f705ca18340f2902107d63e5c0018efd03d20be40678ea8818f3f4c21983eb201a14547e9843307da212c2b283eb018e183413b80611f1a20dc43881a508163ea47b6851f0efa521c9ea86b92039031e806884b018d10ce80c806b0c62145413b838300c20bdc17286e9018e212c05081e508660114b914433906e0f4c30d8d98818f1bb417b82ed0dd2180c30385810429000e2a48063081610cc92b87e90fce000c41d944529521d04c5a80c70a3208842ed48718aca018477985f31dc616040d78e731dca1df4a4394791df63be476d86b915c62072425c27703d2212c4388f55035e033c73e487184ee069c0d280cf1d01212e75d81a51d6d210e2c0860a8f9f018c20590248be73bbc77181a51dc114568138fd300d6102428a85f31162403430a8dcf00d63f4c1c18515081217cc03088b1201a18546d283d307da3b443e7852105ee0bb444c806f1d951f3e7e983ed1da23ea4027974f109640742278e008be701ac7e9862b0a2b10242b580610dda0bdc37582ed0dd205742ab88710a763b3c4ec8a3113ea0fac556860d0b56289c57b819703d6086c28a838708ba19fc7dd93d48a2b289c1f586eb0dce1f343e79445108617cc28a8afd0cda407257ec3eb07da3b443738a2d00c21944a9680cf1d352bde7c682f705da3db410b81f512252ab651286191f1921c6204857b10e222c444cc2f705da085c44c48b187d618446e748999eda3e3430c81f5185d21c62bd855700c21bb417b86eb05da057430685a110e20fac7b68f8d042e07d460448719b9e364c4fa85a10a751a1e031840b2b1109de7e9806b06b2018437686eb0dce1ba40ae8277007a40842a486870aae40041f58ae115fe227444c8b0106de14ec3e0855f0b4615d42bb85a115fa2bec30885c1204619ec4114687a04209dc01e806b00c21b9c343855b116215944388ffb089e2c4457a85cb2b1921c689f943510e122c67f9901307d6113c57a4687a042152413b803d00d60d6403086ed0dd61b9c374815d0c6222c47f983eb15fe227444c8b0106de2bec2e0853b0f8218442af93fd2022208ca64857d1ed240543439526916318c4810806b20020fac30d8afa90e3159430d958684ef09dc78e95831f4109de78e827707d6560c7d442779e3a01ac57a95831e3a21c403586e715fe018457082770ca22bf4245848d15ee62a457c42779e3a09dc7d7487180d61b9c57f84d10dd22c0444e806115c20e0c37686eb096a0bb417984bb02ba0f3c2ab94330a7615ec2d18577055e2bf423d8ac90ca22bdc196887090970fac78c48379d3606bc7c6464d8bd2178c458864d1619209637586e90b0a0a7c356465b8a8618d435c85931062511442598d106e20dac32d88251d35147e7798fc500c6150c876404f809e) (ReplayFast.packedGroup 6 0x13e40a789412cda020406a87a3025a284c53a89d314b225bc267832530ed04b6199812d12ae27f451c89b70612133cbcd412d866604b44fd895109ae61da096c11301ea04b24a0c9f313c225044f383331d413aee25b85109d733a7c29785270b5d3ade26e88e989f61442326ceb909f62c9c28888e9029e3ae427d851109b63adc74f852f0a4e0d84013835f07a216bc435864d2d5a3aec5168a0f139a22e44cc8a6f084208cc08c920a9d772c9c44c4eb99d6e212c59385350a5e180c44c8a0f145a2a7421094889d6f2c9c44c8a8e9d3f0d841af83cf17232c9c1b08027003a3a7c474851109f2279c0908113245a2e449194ea589f211ea750c4d330ed3a7e59384fb0a2223a626e8b0113e1175e74f8a050bae23a274fc5cb0b9a234a74ec1ab033a4b7228ec51d26093a661b083651d2b13e423e4e91a60e49840e891009d1b2c044e64e89866e52da740cb01150939f62a598ba9cf3137473bc4f90a2139ce0e68ed29ce3072c8904dbb86265ba26ccc44f04b22542326c4fd0c9930ae275832b28a910061b1835f027602842004b9193e62764205840927e12c062b0884f16020d841b18365164e22c4286850f07463f9c7f584c2964f0d841af989e96030d841af989f15fb0d7c286850f1fa63f3ca0b4afb874e42f2570c3b32d89213e2b083a1003a00540498561109e42f41b08ae115ef0e8c8594ae186be42a2427c56106c20d7c570884f102e1424571c3b107564db2427c56106be1d544278f1f0142101c045889c95c3158404588ae909f0d7c3f4884f26f1196e32d96c8955b61647ea4aa3902e142253dc15902b61e5a534c7510a11297618998b693ff08aca3749eb8ea63d4a4f1d3f5292915862f98899147e03d42b08027002a03fc8ea48998ac22264458c50d0a1e3ff48009416913315849d84871ad5e2e5242ec761106f0c4c415c24505723d5a326c36106ca20aa2f9c5610a1217cc326835f30fd17ce2f98837102e213e3aa93f91e3e0fc45ca48378ac21422326c5610a1217cc40b864d13f520be05d8ff08ea3616c40b45f38ac20d7c9bc45618ac20c4426c875110e217cc427882f10ba20dc44c485d89b20c443a885f3109e217451f484f8916123452e884f147d20be3f485f30ea220bc42e8a3f147222c40a789b291631d84c2b485d8ea217cc417831109b25894534884f887a421407a88458eae1fec229482f890e21122f9c75109b220bc1f2841f0fd2205c427848b0be6589450c482f8ea2136441788171162213c245885c905f0d7c3aa882e90e31a344388899147e1364458881706be1d5478f80a1080e27ea458c50509ce286244cc84b13f521c634685610ea20c4426c85350a5e149c1b0853706be193440b883710ba122c4278a03210a1d744378b95080e451453d85cd14ee16ac06a83d290bb20dc26c962514fe14142738a26909f20a428248378ea21234425962514111d461b0835f079e20dc2d587511096213c3468a092c4a27ea427c35f26fd1d461af8361079e20dc2d58751108b29fcb128a3e906f1d441af836107a220dc422884b89b659da422c027002a03fc1af8845140a290c34680f5238603541f790dc908b009c00a80ff062221143ae886f172a1ecc30f89fb01ea469a422cf5313f6108450c48378a6a14bc2938027003a005429b835f004629dc41b89ff0d1a172c9c248378a6a14bc293853706be28fc7a9875d10de203c8a28a7a8ea30d7c3a88747102e1d543f4882f9e3e02842038f5313f51d461af8361079e16241e8836509c620a4b3f847b021219e441785ab01020c4409898af0ea221743608a4a905f138c1b28361105211ec1af83cf0a5e149cc4485ae9053139c2728a208fd30c443e1c75527f21dc6b508f1e8e8f136428247418e8227d42168a248e83107c2138a048be7282420f8a268ac317cc4f585610be627ac26c8741102e276427385048e830c441af875527f23c7c05096a1080e2752346c3ed07d65a2232dd42b172919363aa93f92d92113ca0145f393c20c440a789a3064a5b947a945db8c9203acb1945d98a1e165e37484fb282d159e26c835f2cee136c4f5987f0a0915861888509102e1d5484289e08a7f6174976451f8082543228ed31b08c2483228cc2972aed14563a385190bb5144e07a8abc88f301bcaa944338a8a165a1b9c30f0b9a132c379436b87da1dc217cc1cf319509de21684271b2508e60d592f0843f02dc2ce418987465344b794117822e2c7c72b858f1b79045e08b8b1d0b162ba208bc58d0b2236ea063c03f06e101ae26e98bc80c3014c0008e9d2d0d0016188941b1729000e2ce80b728c90006000859d05ee0b940f280010b3a02dca6340018006031caa5807d0b0e6354000808105da0bcc002945b073e0f6423984711e5e0ac409495831e2d00160ae8003018e5f142ad853d16f607acaa5800531aa0004040900100d6018437386e90c36045c1f59851288a20c40c48f91043e3e9c14f8f930ac61ae42c9421f95c216641ec8f932b1e3df20c4d8510f8a1e4c1f580330c3606bc11c8b0115fe4f9474341179f3640040008f7f035e001430d815d0006031cbe2853d16f607acaa5806128860a7c7e6821f0ac6144c78781c305f1031e002800331aa00048008061018e186c29f81171efe3d7402d8433108a07acab18fc8822f400400280610002))))) (q (q (q (ReplayFast.packedGroup 6 0x159c4f84a27803a0d7cb3d80f30eae1d34bbf966c928b251414a464d865e61da2b0c295147e22745458a3f04a6149c1b0853706be19345168aa30cde1584513865327460e8c9c44aa392fe0ce4b2f8829114303ccc51464d8846158651f85610c9a266244ec2950c9a28fc450897f113a2662450c295147e2284545c9ab113a2732450c90f114125ae15f8352928b26ac2118a3f0ac2273246bc115315d22864a5896b113b108c2b0464d899a13fc542429589fe1934450889d099a0a54469894511ad25e60b3823d2f512516266949b13fa243c4a2967b02ce1d4cbd493f505a63d0a487c2b91b750a5619c89f509ce1ba418a835315162514b3d875327ea525ca4a8979121e594c0db8f15096e0a52545c339062a0d4c27f84cd0572235e54289789143193419c84ff0992107c450831506a6235cb3d894b05722a144bf48d786720d4c27587530eae4fd43a6949712fe526c15c8a211296044c079812e914313ac4508527004e007400a80230172235c0be8fd501521d4c3ab93f50e9a525c4bf949b0242288408990e721ca06a4098464d8c9a269a542d8830f4129fe26684eb0222525c3b193f50e9a2054097850301ea226420f8a1894ef5a0c1a94a6f86c20d7c1e785ab058928fe26f967693235da4afb845492bf022c0994951b0ae044cb864925844623960d988b9818a5552457c4212c591e860a888b90a6a14bc2938027003a005429b895111ca249454587a114ee257c15e80fd115e065c4c882292e25257e3d088e5124a25445378a7f0a6e149c297853514ee22e445785af045216348d447a192a2009c00a80fd151623944a8895f147e264411e87a0947f257c45c852f0a4e007400a82bd115e05fc0cb8a7f147e5fe48d5919d033a463a3d0ca8b11ca24944a8895f061222e4297801d002a1e8412f825b147e29fc15e88af032e26440c29191035206ac82191990b56024a3d0c7a10e5625444af88b92d923f745428a95898a592a51fc655147d2a2e54a8a85062e25444af830911721be4b2584c5027a5fe43a993f52dd25e2454596a313212a563778e8094eb2e54a129642940717f410d48e59d0222bc18b895112be22e42938027002a008c0bf9875140649a447280b902ce02a407e90d694df009c00a80fc92a3254445749e783660894879495192a20afc1898027002a03fc74089e705ce0d4a4a8c027002a03fc4a882b90a5e0074a9a89911172009c08f811122f245ec8bf81a50346125c8c083cd2081254645c8027003a25444c8811f022245f24a8c8b91e120d7c8d78f0b0626149c00a8537048a0cd44a895692c0609e4b9381db138e436c8db83f11405294627a843d2512615a525c2ff2bb928e615c926c93f70c14aee49f3862625424f3c667063609f23bfc6510efd278693592590346419a4e3c36306be02dca1d49bda83204f24abd37907e244724a8c245057209f24a0d2e9264a068c865492d848a0ae445ec335055921f65808a0f002a0d7c01180b911e202a47ea911322521d541f58aa288035104284436586ca100426f84dd004e005407f84c510fa22f447ac31d0df122f68ea835f238a005401180b921c60fb450188d3061a04f43aa88170a0a139c4fa487d86ca137445c84df11320d7c43e850926f2205c22787552cf6254418d86f8917303d451f487d883e21f244cc0f513f521f607a8a188803009c00a80ff06ca0d7c20091c5160203d45284401898a2c04528844f0a1e13842008a848f832a3c2138a2c88032c042008755102e14142738a2c8a9b0cc4afe4365804e00541af8365282e0b8c7e786fd01fe3c6c2278b0114a10d961af8fd3004e00541b2844f01fe3c721b2d00b06be3f4c2a6800105ca0bcc44c887d12a209ec45e88b908ba0d7c7e980011ea20d847f5852f06ca031c3e094a910723de44129479090922f652586e914b214bc29b8a390d56632245cc3611fd60d7c452cfd30746400244cc0011ea20b94179852f003a21f44a8827b05761b5c80c88a52a6a06847bc487d80023d44013801504a609640818f1c8c9b107c4d545f3825a26f459385f3139a137c4d389b3164e268c1b0835f07a25b6407a91cd238203541f690e0825b149c29b8e9f025a2e442d5864d029e271c43e84dd139a5b644d9866d0ca203d48ec487d8c9a053c1b1835f17220d841e880d50f46269c593887d0ec21d547ea88cb2c3e22644e6487d8c9a053c00e8b9106c20d7c1e880d5000e165c4e98333135613cc0a48f4302123a644db464d825a193427d8eb7164e226418196531172294443e8931210a089cab7487d863e0c8c38885fd126119361a08b91025a3a7c2d5864d07fa0c9c43e84ad095e137426d8b01141e4d4c7b382c711e21f2c164487d825a2e441938e9f0b560d841b28b01060621f45168a9509e60d1c3da93ed2c4e57cc33c8ea514dd21f60968b911d3e16ac2938537288e1bdc18d867287fb0d8c1af88bd16022a7426e961f11ea08b419297fd07fa284a326cb91025a3a7c2d585350a5e193426e85110c16138c27c830310fa577453a487d803a008c066887d144e24b42f8891f818a45d243ec32710fa57cc382891f0be22882326c12d1d3e2e442d5836516020c0c54e8a95117224c41938227068e5fec3da8a6f09f23e2a096cb27003a0d8c1af83650c9a1b9c26e8eb92c563aec2cb84c309c6) (ReplayFast.packedGroup 6 0x52438389ab083a0f744d184a5090e117c4db43fd824a1e8409688b10bb20ff200ec1250f4204b4286850f003a005401186e72c3e505c05c800687fb04943d0812d0bba2bf41fe964310ea1d5429783ed11324f7244ec6cb0c61176644e81250f42587c1b289d913aa04b41f5901f0bb127665808a0e93ab04b41af8fcf0bb12666925925d03464172476d2b303424bd244ec1250f42005401180b90a6b2a14096452f864e614a1b2c1250f4222c40964125824a0d942ee8333305a57f20bfd2d930ad04961b1812506ca284c4768363024a0d94509835f02fe255c9dd417f9ffa40041b18125113a274c1b285350a5e005401180b902fe182a4b0d37915f64e52480c0f514b122761b1812506ca284c44e88ed883e28c244ec363024a0d9450984eb0992141c40b875506be4de49dd83f1307d225e1898a3890fb073487d4873a4de213e95681a524b51006200967a883302ec9f84405afba590a1b2c4cd06c628fc09285dd06ca2a7419995fc86cb13fc427436386c60d7c20c9829080a1e841b287c196021f0220cc4050f421d041b2440590965b6c1b28999004e00742028419090e5b64090850f029e165c4398421113227f40898efe90e7288450c89ab0b5b044c49c441993325b6c1b284050832109421589f488332664b6d8365080a275421089d8880b281420289ed06be290cb6c80f506d23c342ec4405804e007424396d91486048453080f502263bfc2ec436588325b6c4cc801506c60d7c01183650b5a10141b680b88b5b13744b082e3288d0d961b284190f42142441087bd0b5a216446545ad8a1220843de8817160221cc3aa836306be21f4c1485ac90fb0d8c1af8537061a1334593813e90e73a344bf88f1064a5c3a2ebd36326ba1ae49b245ad8a12205c3aa8fd51202281229bc8cb1faa269a1b2c365029e10643d096770b590d96b6d814f0f421cbc4cc85270a6e129c2eb866d06c9175eb6d814f0f421cbc20c8339094e1c3c33c84cd09be621432484eb0a06205c40c87550e4e1af44768fd51411101637484fb0a1e0d8c1af9417080a407c2eb8a8f11e2173c5074605829e1e822d6d64b10f9106655181510c0a5b6c19f8aa30f421cbc20c86e90a5e149c1b0835f0b5a21cc2d783d290e7034c18a81b710e516b618a81b7067e1e8439786e90a5e149c2d68897113a034c439c0d510e6085244bc72f13de4ee42c688968c0b14d42978604964f0284a1d436586ca4efa4b0c4dd0b2d1066b6d8aa30f42177429a852f0c0a289427381b7067e13343748b010a062a3c40a8817138e0c743ef8755140a0f7420c80bb042a21cc050813f06060c244e089612dbe289a439c52f0a4e007400a800710e6077a551c8b113312a1627d86e9003a001c5424a8b80020782542c50f282d05fe0db8527002a0cdc18a835303c251a40bf49018462240253fc30d039e04fa537c30d1ee528b607a91da94072c0454e4999825a1e84297852706c20d7cb6d872f1332280a513c31706a5280e09687a1164e27b44ec8427276126662d783ce9313173c7fb4985860a1eca4bfcb01151d252e181969a928b13342b0493d8eaa59ea49cc303315d222626598828e5f451c19c891906720494013801d2cbe04844f8801501fa14bca9a88890e5e26244c28939022624c618498ae8e5f044427584cd126225844a59497084e1cba498c0f3047a5ea48bd819d22f12466189896a92031334181948e91f72c04498489d86c20d7c44e9371074a22a61d6909e913b0d841af936715c24e3a446c34102a120a684280f524c91406089981286ab044c5104295867e280a128d81b102d08e620f8506824b04940e0c341228d0606a209084824b0a542808829024a0c5cbde96e9057e08e436a86cf111a1bf2092c501067220a4b2f82950dd213fc29a852f0a4e0d84013801d002a0d8c29b835f0046060415e82bf024a094433a953502fe4a6411c86cf0dae123cc528f1507a6129c25b8889019a39bc1a880d505f60ffc0e081c325ae0554b6c836106aa455c9059303234a440c986806301b6226412c80a3295508e600a852702fe14bc00e9535164e29bc049889720c24c2a0c0c501067220a4b2f829509fe149c013801d002a5ba418a83130302048494c89f1111208e42d5848f268120a628096d9052a20a447d889d0ace17f4454489d921e5fe444e48a9852a13ac2668503102a4fd44548a19292a2462454c50130ea133414a84eb0a0620549fa88fb2db247341af936f089e4eb4bfc890f115123ee28084eb30ea133414a84ff0922140c27e949b102a594c9fa88a994fe2404a4a897e905313fc4548491293620a2454c5270a6e19b428096d9052a20a444ec527002a0d7c487817f25324dbc8e68d992759224e18982bf2dd1223625398a4847308e49a14889899a2234454832b30ee2222414c4ff099a2c0454289988be759ec47d45019d1a224c28084ff063617cc41484a709fa5c5424845f38be6511a449c4cb0992273451f89a68a030a54280893d0a4e005441484a7112605fc94c81672c42232a414c9ab09ce0a54b2989070e5e5252280c9ab052a273449e84e70a02205c9fc8fbf13651ac617096e88acf0ce4a46870d09fa1ac22b0c503288259ea14ac89d052a009c00e8561128a526c41481210ace27c619e82bd0d32588cbc44567947e13fc2488a27164e)) (q (ReplayFast.packedGroup 6 0x3fac7d880011ea21bb437586e70dd222545778af129fe14ec814853d0aaa3f4c06387772a4e0a1434586b5205907fe2ee818305ee0bb47cb821703fd062e01d901900ae3fac7d88ae70316409c2b582370fa61dd40708f7900d2120c7cb40e1896a12ec070423790720e347bc80672a4a3ce20c5c01515ce00ec80c80571fd63ec40008f510dda1bac25a86e7097615d444a8aef29fe14ec814853d0aaa3f4c06387cd10723de4070d525090a622441240c7807e5114a1e80c70cb205ba01dd00b00ae3fac1798fb100761b3c4128f79046e00047a8854500ae3faca5f857d204e3bac800403b80763aa411b80571fd63e5c1d6856500023d4407084330c3a4082070c3ad00023d4402e80312abd00ee81682371f62096401d829d29f2540a01dc0571fd63de47d882371f2e12fc01d8fd306d6400201dc06d00023d442a285892a1640a41ca8599031620c4070943d00763c7225fc05705e63faa12cd02d00ae3fac25a84bb1e72121423082591ef2207c179c3a92001096602b8feb00de2b9c04983a5008e3f4a11bc0011ea206ac7cb405780023d4402b823720320684458423780ae1e8478e88cb205a3ec40008f5105ca0bb437482f30af253fc814828104b208dc7e9844f196a402ca7d86d719621a04c628c64846f002480540579f62402c02b8237203215e4004423780ae402c465902d1f6200047a885890a8a158c25f82371e3a00eca1e883120020ed4754950b072a16543108f96846f00047a8805720163edc290871b20420f943e08ed9006e07440b682830ede3bf439e82368f8312fc80083b501aa3aa225fc0011ea2151402b900b119640b47d884bf095a1f0479c883500763c7438d840301aa3aa408080312afd20d63b5943d27fa20c4a7a85991ef240a40af85592f8900ee0008f5100761bac373816f1e06094c81486d529cd1f068058057119640b47d880011ea2512c23985212ada3edc8148f1d0b32519c78140578f823aa447d80011ea23f4c8058f9700ae4064a7d8f3900b23a5c0e6902080af1f0475490011f2e23ec0008f511fa6154401f900b119640b42b180570c42561c7bc883510b65414239808d00b23ce23e0c8fb1fa640047cb836b80023d441b587c091f73f4c47d9019075e400247dcfd311f63aa41d8900091f715e47e9900b00023d4417282f300e2554ca808f1d05023b7481448cb9f62563c80548b1a8b63de242fc6eb0dd25ae23e0c0d51db11e867cb80011ea206a40ce8ea908f23de23a0c0f502751cbe19c972a8c0b014c2ce914d10bd07560b381d48b2f005405798228a2703cc2894567802a3afc0034361802253da13bc3e50852107c13b8da4830306041b0911907d6443a1b0c3ef07e24dba0c0d3a922420fb49be412dabb64fbca4a4027848a56ba011c7b51ed500762f895fc802b181400e8015004604b4287850d1cd6165a011c02302a1005600e8361004e00540c0812d0a1e143407f8567120203d45218a190bc622c49f9840b2741159e78e8f1b282d060601187a1030226cc4e989c1098e13a42828815102e4fb43aa8ff5120e159c46586bd81ea61322b3c4e90a0a2054011988328be25d20c0c7a1099a159c5488a43060606022b3c7a1099a1af427483270a0a205440b93ed0eaa57d42b346bd899a2404c2a93de8be713ec385418183023d222b3d6e714310ff6181979686ab0cf438840238e8224a40a787a106aa13ac283881527da1af401183fd14063fd479f88fa87fb1b9c3a08929029e1e841aa84eb0a0e20549f693f50d7a159c1fe8ff5292a28c22b3c7411252053c3d0835509d6141c40b8755102a4fd40118315003a0cdca6f81b713563cfc05d98250296525cb3d8109059626744b7813d12260a9409480d31d1d0ff69f6893507fa590a1aac929003a0d54271948c86ab1d040a787a10a0e205c3aa881527ea0ce43978023062a0074a46835f0ace0d4c27e8897053e26ac2f9832f292a0d540a446bd9252053c3d0860509d61d040118315003a141c3e0881915221c9c3978a8d12fe523425386fd06be192433c86bc9253053c26687a08f831814199814f0f4213ac3a08023003a141c40a93f527da052c05d94df13de24a23a0c6050046053c3d08741138e1f024f7cff52bb628924f6c3351225276615c947093ab0cc4c5649cd8672289a4dbd15d2f724c9a4d5c3370b6d269e0888c2a93475794ae3491385724aa2478c3331e8523b6b4c819f035a4b9a469d5ab11da06ac0ce92c48f6316ac36f470d86621ec22b3c01d0acd0d7e19c870c8047008c1af9875160223c2392c4cd1f290d7e011835f0e4a101a44cc4cd1d8d212e2d5862e8e4b053c3d080a109d61334186966b027d149e18690848047149c00a8725004605f494c40238e4a008a29bc1d103964c3a011c01506be008c9dd80b912ae14dc88e420d841a1462392c14f0f421d04302c01d0c59176639286f28a6f0744469453585ee2a2a297c3a9076a42721fec5e50bc6244a1b2d299308e4ad2092c4d1087a03dcb14401d803a049442587a086c706a40ce81ab20e9007600e81250c0900761b1836509b20074507436589ae0d8e1fe81250f420d8c1b285fd120e26aca4a87610eaa14dcb0f89cd2bae14d21b2c3fd13a604943d089a706ca14bc29b961f1d1914be19984f70dca04943d0812d0bba1d4c3ae93f527da) (q (ReplayFast.packedGroup 6 0x1b9c374815d110e22dc45d88ad11160c2c265823d065a3d447cb81c5039a1eacb84499f90fa0b941a948bd90fa0b944b5887d05ca1b9cb5e887d117a21f446ac15f02ba3e5c7bc819d1ea122f615c88bc8bb709ec2ed8278917b22d444585390dd214c435688bb0d0240b243ec01302c2006c0b1802110fa0c5c17d8007291602e243ec87d117a058400d816306a2278243ec8bd14a221f451388e711de136418988c302ba2a2c475839d11c2267c40b834d11a92a2e18985290a721adc545866f26c5289e51383130a5214e4580866f151a4d8a580c5ab1601289e0af815d144d2c06009801b012529460b0801b02c6278675982fa90fb22f452880d502ba278443e910713c305740e881cf24dd22f65288dbb16020c4c1a888bd13c2057c0b08e7b1cde03445c8821511f2088497d49e18a5214e4337815f02ba220c54689e0917b0d4418988bd11062e4446148bd8626057c0b0801b004a2c0473d8e6f01a22e4410a88bd126e23e408f8111030a47f273dc15f02ba07444cc4e6f82be057473781cd133139be0af815d21fa40bc0cf90ee9cd741a40d1925a9b77057c0b0801b02c6057417d80071cf6053c05088b7115a1364c2a8f1e950b291c54989670caa2932523ca47129a19444b14a51a03e2a14a1149e193c2294495d819f2111366607997f2996346748d581a523bd319692881a5253521ce0af815d10e52e3693c92f703964432542c31302be004c00d815d16020d444698b8d18ca034c04983cd07960f14012801301fa057c6588167150a46bc897919f23263b4c8d84cb182ba49d2632c31316020d445c68b9186a20c4c0af815d1722266483e819f25652e460af815d1332009400980fd02be059c0ce81a9150a410a5c6c15d02be230c5c6906b02ba057c46980130036024c1e692f2971b05740af8161044223e410a80d3258d291e3298659148d2c9e26c975317292c0645b84d90626221c1a8814f115a3f7427587530eba4fd44379497283a222c45e88b495db0c54c1e4a91863a60f2528c1a9033a41e24f2c01b004a048245ec15f003600940b1833514a222f24cfd3f90eaa0c2ca0548bd82be058c45e496f847a50c24a4ca911f7d0e761ce80f5073a24fe079894c873b053c49f839d129a26bc526832505fd24fe012801301fa24fc49d96e70ea61d549fa87b712de24dca4b84f5129125be42f83fd12d924fe1ce83092ed21d543db893f0cb23dac4e4493f8a5214e41ce867523c90e765768489091a25bc49f801b0a620e74294801306fe0094081899f010203d457e499f927e006c298839d0a52004c1bf8539004a112408184dd0dce14340a7812101ea2bf406a800709860f6c269899f12a624ec21e96e709e2044c3a98f010fe1267e1848828927f24fc4f280f7029e25444cf4afd95fa2c048e383b123792c061d383ab237d2bf68259049074641324b7caed091228d44a684f10226053c4d780f312dd2bb65768013004a03f457e814f135e0c2426e851109f2577451a4afd89ba39dc07d815f232e05748c6830900360094090917f022620a40cf88a695f71374b098f4a833306649474aed9cf2254c089802500360484009894d020603d48bf4ae78226486a551c0250036047c0889222953b0c24bcd4a9190de1ef4c374a8f802600940b1815d01fe09e2546c8eb1517230c32988ee950b03cc4614a7789f6594a530c4eb09ee13d470c4a59abb20d2a528d7bf055d290e5218711094e12cca2382e10b7d290e16e82e9288e12ac2df4a3f8bb251da51cc6a5133928c621095ea944f234c4414a25866e0c4c1a94a2197922eb4b128bc694335c2cb644a13971a0522251c4d701ea1d041b487590eae1f6c3fd83f50946114a507c2232ff928263b087552dcd28164f18752837f06fc9554a038bba403a34ac6950c0261ca4fecf8b0f6927d69fb949493df1774a7949d38d4a1a8421949c7864e2706af993e107f926f6182961091f7598c47d8f4293670c0c4de83fc935703acc4b499d89fa1c2a4c8c32705ff0bfc26c979a92ff0b5c7a149758dca29424b7c325126b5c340a4492985fe3daa489c3032dca4212483c4d301f62642480c1132b6d23ee3fd876291970a74a50405b8062067c02d8ea32ad5190e2bb8643086522c627d8606914b073c05548958b3a101a42fc6991e99216e03b8398908712342d586d890730c14119977c906b131c2824831887a1394231482589d6515200ac0152975207e00a982a8fa70054b4647c1802a55d23d0c01528a11dd600a94ae8edf0054aac4663802a46222ecc015289d026e00a809a855300541544599802a452229dc0150cc512fe00a961889070054a6a4433802a14ea014c01500510e561898a7686d713f434b870a85e70ea4a83868684b3132c27485d8846f1bb4374884283ff1344b14418b808e0dea070d4251eb5031e742800103523d0202bc57b2d5100eec0187b68013402c01d90191f621b5c004805700023d447cb819d1ef203842494009807640647d881ff018e00ec80c80571fd63ec425a84bb046e15dc42f818b054211f400488a4846f031c02b8feb096a12ec11b847b090a2294ab98ea90756400211bc4932015062e37586e90aee1aaa063c03b20323ec4374818b08ba07fc0638f791f762bc4c648aec83ff1b5c80540c7802a00ec80c81ff204e15d40c5845d00ae) (ReplayFast.packedGroup 6 0xc0c1a388d50f6e19243aa96c901d624fc49e8f5306060d1c3db87550f6a4fb446c892b142a21fc279962692370c944898a4c91035924288470582a61c141ce82bb0d2e1b2422789950642054c27c8013004a3d2c44080ff1279113e26c84f9060614a400980251e960e0407f893d11860c9c4d988d511b2113c9bf48d993ee2ab446c48c394222ab44794705918624dc48d826f12921c14499494995320ff43da93ed2c4e13cc514491b926e004c01280ff127a246c3da87b727da1d547ad887e926f24fc0e28a4d1532134c4d9491b87fa0d2c510822d1175230e0a983410d520b1a179c3190bb50ab620582f282a7054c49b82ad14ee0c0caee8f6b12361ed49fa88c2855b0ab426c8303064a5774bcd8952855b05840ae93e7064a0ab24a1c2313012203a156c303068e1edc9fc95dd055924fe52381c52c6524f60b1815d2aa11b1e27d86c72fee24f2363c013004a057407f86c6927b2a3c009802502c6057436a8eb48d8f1b3c363827e926f29ac497c3032bb91ad626c982f2df61a1632487b7135609fa2edc16302ba176a156c8dd101e297a0a9c153073a14c40af801b004a14e40b186850d6a0aec54782dd02420ab2344c327060613643444705864e1c12342c3032bba1a12440c8ef116e3dbc50547058606058c0ae84d911aa55244d9468582a60e743428303130e5cec538468991aa57a44d9468582be0aec49f41538606054c4978937064e24f44408a9314ca13bc489899107fa001446a87b50a8e4fb438296270b721a24342945c927f2794159493d926e0c9c49e89c114d524f649b83270a7214c4355830302be058c0ae84d9138e23544d986490ca603ac4a9828105ba5f4249bca9912672a5c18189330f6e3daa499d3f92b9e2952497c92f14e2266c4a587b527ea4a12497c32707fa1ed49f6892f2be6261cae88a1c925f29947a78992925713ec7a549218f6a4fd49f6887c922b0c147b5490d8cf2240247fc94905a650c247cc4eb292d2386190891291ab5bd41a348c3a92a2872443c1112bf521feb738a5490fb3a2cb98964290cb231446788f28eb7430c91d812923b51d1e26f86f68e0717f410b46bd89d61d1a356c4c7310509ee08898ae84bb3dac3da87b727ea1d54b738981292e13d450a41c581ea24fa0a6d6cb2e7d0416b7e83fc8043071419a8021029a0afc5518104829b04140e28337066a0ce400d8025029a23cc499825d023e057c35e88ba84bb088445d414d8a72071419c83350a621ab40828337063e057c00d8025023e097427b827b110a22d43408111240a07cc0fa814c84f7057c0ae827b0d0204448fb819d240909ee4758221125509760af827b04ba1a0449586bd830a04448fd427b916a1a0412ec1112421041601081c5066a23144458335066e23fc1108105057e4bea082c335066e23fc11082dd02c6057412e8105069e09ea12ec15d24dd041619a89930a720ce429886ad066e23fc110899b02be006c012815d020a068483592fb26524c8c33f94ff023e261c1e283cd090104160af92bc804300840e28339066a1c0c4cd40218042071419b8105117e0cd419b88ff11f21b9400d8025023e044412e87612e7d097619a833711fe08f4183831f0f3a1e5c12e834f2411041627b81c5066a041435e875b126e053c7b0898c8eb7009419a801b023e14e419c85310d5a0c7c3ad89630d0204441a792208eb71b9411e96a72f6a23aa35ec1050eaa071419a875b073a1d5435e895b2ed228ea35ec7550dca071418f887d0d7a5f644a646bd898e1af23adc9372ed22602082c15f038a13dc43a831f0ec2052c05d831f117a1c12035c5f1018a58d2010c1c5066e0cd419c831f004201ac4778a9912ce2654443892e80d704140e28337066a0ce418f86e309d601ac4b688f3133624cc18581b3047a1e5c3b0949680d707140358335066e23fc381c01b004a047c088834f244501ae08284eb099601ac35b81c5066a0c7c0a9801b004a1d6c38196430c6a15a42f588650cae047c461887f10121404c1c48c382be230c95e82892425230e0af81f50222481a45ec5dd136e07dc0fa915290cb041426581c5066a620c49b475b820a071419a887b0ece1d6cb5189368eb724f443a414183662192082c06b073a071419b833506720c7c4708a87131a2484443895a804319240098021038a0b7437e84df017213140128105066e0cd419c831f10fa1d6c4b6899b1266284452a8307047a06cc0a080a901f61d4c75787aa8eb7009400981050eb624dc4a180a90cde61923adc3070dca22f448a898113ee06cc3ad48bd860e1b940ae88bd11fe25dc0d98141015203ec3a995c521ad22f618386e502ba08f4443890d2ed203ec054875321ae5e0c86c4887847a1b94b5387612d4521f60e28335067223cc46188c511b21b86bb4866fad7e1d4a035c649038a0cd419c831f150a01ac33788f3118623ac46288e10d02571ca8988768cdf2a140e28339066a0cdc18f866f12c62a5c4c9892b060e1b9411e81b30f561d4c7ea9875140d19be324806b066e0cd419c831f05ba1b8437e84c510fa13a433789370d023cf2337c3070caa2454337898090fb25b432a8a548dc32a1c4c6892112b60c1c27b866f836658e20e2c87d117a071429485390dce19bc5429028838b21f40e288d51105071643e88bd073a267c15e88d50dc2)))) (q (q (ReplayFast.packedGroup 6 0x3972342d08f25de068c96045db816e5a1226ac5cb09a9176607980f5191116660d5816e8027004c4a94597802625da29dc013118914e600988d88a63004c51f45298026274a25fc0130b2d10ce009978a873b004c40f42a980261e820afc0130bb1057600982a882a7004c2cc4065802614ea014c013097d009600988268043004c219401b802600a200ac0652a51004e00a85310026009429488730b5e176c38181508027004c00a8a910042222c46380250036088444187bb02a5006e98e801302ba009443985310a521e52009c15d004a004c00d80930b5621ca0aec02502be0574835802502be0e740ce8419835241ea1cec02502be057473541c5834641a20b1c0d1042900563818685002a054e012815f02ba49fc0ce92ca802b1a1401288851116272400a89b90996054c11789bf038a273cc41841912e10056445888510ca1a1401285310a5214e40b1839d111e1ba40e2833f137e1b1c117893f002a231a447c88b10ca0e7415d89c912e2273c196811109ee61ec07a89ae91171a144458024910b1a140128885111708b40a948858d0a0094481822102a52196342886511070094298852902a621cc11682210b5e071448148658d0a00940a9822d04421eee4e78903058e106619d84188d0b009443992fb0d0a1b5c98e4685804a057c0ae906b10e614c429485b3079a4c72012c0250e06223a012c15f0606009445d868502a6088c43288848d0b009445d8303064a057c1a487b527ea4fb443e8885025a227a012c02506060c940af888306921ed49fa87bb0bb61a1445692bd11164f6c144928526521a5c45347bb8f76220e0a98223143a22140e288b28f77220c45684cd09d60c0c19287ba910722d42988529110622cc2d789dd143b08c40a949dd864a0094991858b0606577448989dd1d6d220e01283411522071444188850602088caee92fb114e526c1634685867a1a12012c703111e00940a84a15a4aa2854972819f218928560d681a120ed27d64fa946e923f179c48f4685a9361a643424a11812a1c8a505c5cb0009281e965927f033e426a26ac4d5137923b6476969924b6069c95649f789f212247a549e5863244f24eeca35090e27724f0d01f05f52766aa594589383137c37e47d3ac02594438542a782e61f4a151c2a705460bea4d5c15d005206f424191ef032d267e06d805f0e29002e02f80950015266e125964c932b157402747c79cfa07343e3499389a603ec22a499189aa0f74252498d8aa61bda4c3c27324f92606022954482db0fbc2a5816d298662ca4bbc135097e0bd24b6d8a72cf5259e3da83fc92c75d84203495b8b965a224a9c33b036e08540c786e7063a253425f81352ef5253618e9420929746d409490928a6f14dc881494989de619a363c6c70739221e19588868e83134c3a0493f895e3aea49ec3af15c124ee1129704926f0004945493380023d12321c1630c85248618a975692370cd44ec4479879a11e2343c3a90d0d05c62a8817085ef0ba417b45358aae5dc2172c2e50a6923ce0008f5083a70c1c0e948ef86765f5a475c2d32f010a46166829085e30bc483948e786565ed246ecfad2a8d098e00082628cc70af49f442f785ee198a46cc4fd28fa06fc4e948c589fa274c387424d849a191a45ec3392cbd1a160af97d084bb278c40a41538d0a2bb40a94161917a45d40f992ea82a71a140b0815d307a4f9c18e815302ba60f418e89c902c24f9c12e979d135d230e37397b0916f22dc74448bf867e0bea45bc0d103bd1a1601088c7110608cc11388e70d0a22fa432c9211ed510660af816108311a1601088c7038a0c94479815f02c21a1447588650676106610b82150bba1062342c92f11ba13dc0af816306065cec50988c502121a7c342489b9d1607dcb214723806e1c8ca53487f89ae614a439c15f10e61c1495e81a126451c160ce81ab25cd1c0e57680208c1308ac3049644838b057c0b081c48d6b0c749344689aade04fa342c33b056d176eb15839c889f0c0c26b813c85e71794a79425d82a624ea0e2c33f0e05054e0a9825d129a07149ef8755102e13ac41a425d899a0c9454e4153804a2a044ad979d14750096009802502a6097407f82f3038a122454285290a7219b48f242f39236054c12e84890a5214e43368025002603fc49e848706fe09bc26c88d9064a61f4c29426f864a244a12ec15304ba09bc48d82f3089e057c0b1815d0d12176c34282dd055e1aa4499468582ba1a2434288c513362ab449589768d0b0c0c190969b0d0a2352227c91b04de24fa179c91b04de24fc48d825d05e509be12e8153073a2a3c18c826f11de0c9422797fd141613ce27c8f4a889f23bc11688b684df0e7412e8a8f06320b740a9815d2cbe09bc34488f284df054c12e839d151e0b7418c8aad073a13e40ae965f04de1ad41168f4b113509be7a588c284bb0974137867902a60e7415d844e84bb097449f891a84bb09bc33c825d02a613e42948013004a14e40b1815d01fe19b4bfb828084bb0c0c19283470f6e1d5443f826f0cf20c0c1a387b527ea14a40af8013004a14e40b1815d01fe19b4140973f05ba5a9412e426f8e0a054c48d826f09e5113e27c801b004a047c440426f873a0c0c009802501fe113c324826f11aa40ac816831f2845113e1ce816302ba0a0416e965f089e0e72279c91b064a) (ReplayFast.packedGroup 6 0x22460288a3d0e5a13f4387833913760cfc491949b131e26740118a830c925eec4ae80650bf2288c53c878789ea03141158a588e5b0144354898f0d2e29f43528023150628f444887870e5a2574441c31b00ca1be2396c4d3061208f432a80fb0e5a220a3c3c051147a134c4c78a7d0f0e2574451c23d2ea91e1e02885f50bfe248c5118a790b7a1c240118a830dd20d5c1ad831b288e1be4a4584af14020bec21096e111c60c3405485cf07ea1e1cb18489180a213f4a4689bb147a1aa4470898e894b17d4521402380a2288c02884a513760c4426c86e306ba0d6c27a8022894b1364371805106ba0d6c2528a7d117a296c27887f10f5a1d4c3b08a231e3e4a14a4a80a1131e248c4358699057a049c49084b311c63f542018a00840f179c197820691070d5c1ae80fb08b1129602884a514792006afb96f08ffb0d741ad86e512fd1fce1ab835d098e114a3f0c5f914711f661ae835b09d6497a3ebc5f906d51ee61ab835d06b63f4492f47718396096a1dcc185051d0ede07b83b680a3053c3b883b900a226d41ab835d09a603d422987f70ffa4fd43ae813d05963d0a3b8c14f00a226c2228c7691e850ee60a78051077212244e289b108a2272c252c4d10949114602889b106ae0d7426980f508a61ff43ae85272c3e23221dcc05106b20d6c0a783b913a211444d484f50b222414a4d965512e617744bb4591865e22ea228c14f00a20ee44e8845112562692228c14f00a211444d0841d13510ee6028814f06ba0d6c37284f3134a0ee426b84f70fe21d4c4318fd51192587c4e583110ee10ee60a7805109e62694372845113420d5c1ae835906b6135c27b87ad0fae224404583b88b17590c2068e8a876f195422b40518fc201444478a1680a3223c2c88303064a01441a387b90fb222cc1ab83590b1610941db4591860613d4192859114ae29dc44187f32936528c4c147f389ea0d641ad891d292a03143b2872908361f562ee862c8b2313d4192805106ae0d644b393f527da052cb21840d07fa1ee43ec83b70b22228a028c8c500a21f5444789f88fab136c41387f28df7197c0a943f3809a5422028c3f311661f5427d9653064a200402884511d6e144425488a71206242c37d88c506d61a5c2fc847f08f601eca31490b922e253c50b48a788a2277c4eb890b140a5b9a400c0510faa3adc40088a6929f107445d493f89ae2a7246dc37b06f2003492647d5927e223c27b845113be1b941ab835d06b20d6c26b83030fe21eb43a987d510c61d84c1f8fd51d16028446d80bb2c3e293c06b80812d420ee2028c0510fe5229e4418a6c80a30fcc4598489114e223c27c845114ae2924a4d96531306245c1908051149e587c50788da80a30c0c26b83e52eda001446a8aad30a6253c32488db01420fbc028895692ff13dc3f8497d86f2156437b48b3911e2902453c4f70dca0d741ad88a68fe7220c4478a3687e70fcc3f0c451111e277a1f9c42b111e0fcc27a8a1687e70c0c26b832508a20d5c1ae835906b63ffc3d687f30f6e1f5c3f087db06920fcc459861d082a0edc4eb4977882a4feca4b49718462534c7ea4953860655bc7ee48bb818a22ea49fc26f14ad240e4478a4e91b31edc1fe48c78c92241a462c88f1491227e32a8906911f0d5c1ae884589a603d442296e6911710843f144a586ae0d74ae786512969114644584a5113e114475b888e9117227c2288eb7111522ee1ac835b09ea105c0a5488b864a12944898a56894b12942698451029e227c26e851109f228dc44189b0894b11440a7889f09ba144427c84f706661b941ae835b094a1da44458f43146d222e372835d06b613dc25287690fe21d4c19984dd0a2213e47a1888a91670d5c1ad86130c320fca453c3fd09ae595a44fc8b3113e2006371835d06b6200451b84d11ea61d4c3f884f5143d200637184d91001227e22884f90a22136c262845d116622ec27a889f142e229c07a8111143122ee371835d06b61fc43a98863117627e41888f1f2d424ec245dc6e306ba0d6c3f889ea916b1da40a448b388a20d744598a6d09f2144426d8a4f141a03d40a789cb089e1d4c3ae93f5145613d479d94970dca265ca4d8a9a9167053c4e598571412293a441c4f130ae1d8c4018882915b1ed448a480186ba0d6c27887ad1002220a453ca1f293625f2421c6790c92210a011c7f10045227e27a84f7145d223e0a789d08feb172c5ca46fb86ae0d7432884d1296a3c92232c68306560464232445186ae0d7422887f90df6134c3fa4885900a1da447846fb911e121c22887f9110a13c444188050ed2615c08989b10df65cfc52b488f890e11443fc8885111e134c26c8a4e911f13c444188050ed225fc3814885946e134c4424451890e200422884991106134c51b4451890e123422884f509e2287a228c80106ba0d6c4418a3714ce114453688850fee1ff43f8875d0dca29cc37d888badce26d2442c35706ba1fd607a845288a30d5c1ae835b0dc6194422887f491070d741ac811308c5116e18994cc88af115c24d845a8ccf0c6c333969080b70a2402d48739d3a3192436c1db04c5219671b8e612f3a331a413c4891ced207e9fa93ed11351f760db97508f7706dc14a87a181a207923cacfdd2d625012381c35b06ba1eb20ffcfbf03fe21b424f87dd106914de88d85368d8f5eb46618e330cb2)) (q (ReplayFast.packedGroup 6 0x306c09689d0910712944414eb3b1063422758c3032e5d3abe4898dc89d47244c7024ea18fd21eda0fdc32f2d46044411e87610ec653cc3cb87a903f53a7e8428d4e9d3b03ccc3d4e99865e3a5e0628ec68f871af418887c3102d3a3e2f884cd2bf93a3607a98a293c713ac4128503022220544f18d0a9d0b3f545bc4e81a80618d473dcf1f172a029c05185c50ba2263a737c369076d39ae7ea8b6a9c43526c679480d81b6002a347c319058e21322e4c4eb0992141c40b8755102a4fd43a09085014e0b2c50e81490216002a2e1c6350b92170c406868e9bf35b542944a3b865e28ea6f3cbc7155a37e26ddd16d25b607cc9894c89863221325cfcb9f155a3882405cfdd17a91e663cc880a98cb35945c8cd672c4a3572581cd591aae58946a74b0186365b4a576c0f518ed07ee0fd828a934713a44d14ae18bca358a551c32106462fc254ec6610cd2008254dc02f00552a6698e92e3033a4a9254bc3111d792a4e97d92cb0346426a548c4fd151f526c3e9426d96f609b414e8480951b06b49374a8b84e61be2544c5e50a99016e2b8805a950f06bc0d192e6950b06bc0d492ac950706dc172c2e50a3129ae2fa8a6a950317d40104a7d832a58042bd8628937718749dd49b79376488a0b0c161136d28fe51f931294f3139caf54a738ae60e3a538c2e5062a51a41a94a6d862a181c374833906a6087416281bb28d129ae19c853a843b181c758821c94cf59bc37c48899c4a2224687426384c6077a532c6a91235297e47c8aa894b70e442bb848094b3129ca8a4a5789fa5a5a52ac3d707a21554a564a51b10634020cdc19b08f901fe1c9807e9337046c4cd487390e6498c95b81a12629293e523847e949b5ddc0f24a49a57a4c8c0d0926e8d931b2437c4645897a1912523d40f08f507fe284881527ea13aca4b8bcb17d207fc5f84a43a39a42d4094922e948312a450095df08f528fe96d81a32179191622186452cea008251ec23d01e6097a51dc0c514391d463a8883484bb09741a64a39879e011c1eb4a3789fa594a51ac4a925052676294899c94630c841918be6945f137c1ce4a2b89fa21aa514c99d282611ea513d49103c5288e69f976918e522b69fa88ac8c1f4ee430793ba93bb04d4b8840b193ba02c400d4a2187ae0f442aa8380917f1ba40db88be943f424496181a325e128762759706942f047408d801a941b283463f8d8d0cb235c2506d4eb1902194463b4a09844e0d2a500c4a9249d27e612282b693bb277400d43d59f665d841ea49eb878e101a4efc6d904ea1b7a454d371127a22a49b341ff81ee07fa4eec4832b41275e221864693a73884ae38d0c93a3131c2648de0939f061414549cbac02594439744198832496a4e4d67b197527160af8f14820700640068102937f05742fc835e937704a48dd49b982a618b24dad4d32dcd26c64898ba292a7134c4a947dd863a1f7447a49af8bfa290cb2984a72f1e26924d4d74902b926960ae987293431a44154499f89224c72403c547100d265e1b483f488b3192422c4807900e54e24a7c94f1731263e38f880a909b1d549f5465d8cba213440449838dd651ca41ec5dd109520364068808900f20f440340238046267a005c02300151c8601187208e2b008c38a48078046201a405c0231015202601188089047008c411471f80461c7a38cc0230e3125fe27a896892ef0c54bc44973a92e34124b5c0f301ea32aa4b4c32b0222259e07a987a92bb136c24688e88e0317b4380856f0829255e5d98aad1bcd2556b3d8cb8929f2c0c0b38ca092473f74633491d89ea382248bc1090cf227b45eb490b85720b5440a49058ca256e4ae74903901e5024b8748e381763a220f6c7610ec61e5c3d481ec919313d4463c5e7018a52549fd8a30918b5ce4a4b48bb864e08ac9f18ff491670b2415948a7899659a4afe4891aba650fc41a488f884e62aa428c05f017a1fce3aa93f90fe51ff61928223306252523f9c02306221364b64813f0f66036c01a92868fb30b943e547b98cf227b2128c2511ef51c0e3b088751eb65cfc349c679021227b21adc3350572009a1acc0a130a501463a9881510c63c7cb5085068047008c26684eb06b20d6c3ec85050dc60b5c40a881730264fd43aa810900a2272c0898fdd292e29b44b4899706bb1aa44f6435b86b2008c275835b099a2a6c3718703102e2142028c34100a205421acc35d004613ac1ad84cd00a20d643ec85050f7240241688fe9102e0eec3aa8151092e22f48428a5686bb008c26687d905ae0d7428086931e62299a1aec023099a1adc3ec8051092240221adc02309d213341ae835b0dca497a34dc5a70c61093636d85a5049a0082349ca3712aa008cbb480fb0eae1fec3f945918d361a4c010435785722892011c051147a03d4269835706ba008c3fb84528047014401187fd1511008e02880231506223c4dd8339062e224453e896b00a2229c4c78a3d0b22296cc00895c914f01444488a7d00462a0c44789bb062e28f41ae86672d22231c4ae489180a2223c4dd8a3d09a6164452d835706ba229c4ae80f508a61fdc3ff8891112e263a453c35d113d223e028888f14792246341835d06b20454233472d888656722c8c72d09fa01440118a830e1e267416e833f1246229c44885f5291629e451185911401229e02880230df22a0a2c8c4210b21) (q (ReplayFast.packedGroup 6 0x620c5ab4277a93607fe0ff84eb0992141c40a93f5292a22241428a0283ff13ac2648507102a4fd419781490212525440b93f927da1bfc4ea8f5b0cf23b1470e88cf0f7e339c4f68ca483eb07fc10e914711fa07d427588a71022526c13b48118992141c40b93f918be317440883950f7e2cfc5ef831505722cb2453c1f5099239ec26484eb0a0e20549f68f5b0cf24fd4b9f81091d1602ec19981f5102e27b43aa8b2f1e3e19ccbf388a7014214d406b41f583ea23f624593b083eb13241978a1d017607d427e8a8f1b7507d60fa84c913a613ac283881527ea525440b889727f233c20fac4c903e909963fa8c5e83ff451c10e826511fa07fa5f9c4c909d6141c40b93f91c3e1fd459741ff917a13242758507102a205c9fa93f903fe317cb179497167e25dc5f941ff899213ac2838815050e205c70d81ff06260afc4f1c91905ce3d5a143c335057a5e2416f95ae83fb07f415f83130a12205c26489e3062613244ea8509102e1324c418edd109a34c20fec4c903fa620c76441fd89920cbc50e982700be142440b93f90eaa2754c2f95fd03fa17bc0ad828701ba3a0469848fd8992142440a93f5292a451c13288bd1d96142440a881f26251e668a3869f0f3107f628488150dca2754afe81fd0f560c442008cca8f330af419a84c906a60b7c1588109304d09de13b8509102e1d542648e1b11fa3b3427e948d14d61e640ba97e684ef09dc759867284ef132413b83949d670c5416296e893a713244e98509102a4fd4a4a8ece9cf7386c47ec509102a4fd4b9f8e8b00be132419995fd1e7a15a440b93f90eaa620c08588fd1d01386ec418bf084ef142440a93f52e7e3a2c02f84c9066657f479e8569102e4fe43aa827702163a0459749e393c6369ec418d3893c713243aa884d31063b624e9c4c9065e28740608509102a4fd4a4a9827102e4fe43aa93ed30be57f42b489d33106278c085897b0cf639ea678ce231952593c7124c138a12205c3aa881506225b24c4087ab01b618d412b878097c758bc5cf964f168d2cbe2008bdc8ce7142440b87550ce52cb69fc8c5f18ba58bcb278b3f109a2f7a3ccd8830f31280e2648a031d95291e19c82b914ca4aa4488c5812c3523de09b974d000d1e667ea8b2e8e0310045ee87f517b519ce2008fd5165909a6b2586290952129c5238a00843b451c38082690ce60874264891108520c5cbc48799310633c23ccc3331da51c068a38673043a132438084290f32132447b988309d633c47b08897192123de26484ff09d2141440a84971c351e6660b8c1309d259cc5f188971ec22f3a380c67304c9172628488150fbe4fb427487010dca0cccb218f5b104a497c2f4863902161e6213bc40111ed09a68a38673043a13241348429085a3afc6d78c1109d220d4c2f8331102e19e4c41981301ea1d54677810930d627b464642698a1220549fa914704ee087418b84c90c0e4ef42e48da72f1209a476645c98992172475982851405172626485c91c3d3b7628488170eaa1324c418edb9faa2d7a0bbc02903ca078c0dd848302ee008276ccfd516c93b262008c709d7f10a42168dc48337066c23d42778ce609da70fc509102a4fb49fa826708025cfc7ad869317b5280e284881527da576c4ea8d091d920cd415c8ebe84ef09dc13241f58662280c0fa4673843a2444339848b292610b420f8e1f185e38042748835102a386e40f931c8ce7451c264821d1222107c70d8ecf0ce613a428288170eaa2cdc1988ed38faa57f2339c3172c9623d4257862d0c6217743c185a10b4e57f43058673063e5b84b3a4ecf89d6620c2828d0f102e225c3aa8fdd1951386e216841f0992451c70d8e1f185e233c274833130263424c2f8505021219e440b89ed0eaa3f746524eb389d2141c40a93ed2bb6275475941f5a77a07d49894c35986a3162488c21d228e24448a3821d0a1220549f68ecf1da31f54b214ecf8a1220549fa84c91d96525476641f583ea07dc31792db30d245b2766c395112e10045ef4ecbb1061004687889719513b262008ca499cf099caed8d089223142440a93f509923b24673833512220ae49898da7103e10045ed4da79b4e3162764c607277a4c4c30993ba9223142440a93f51222339a59bcfd5166d30d661a8989167d3b1626484eb0a0e20549fa93ed1d923b14765964318b93b2e26489d51192388a75fc509102a4fb49fa8ebe9d93386ca4a8c549d8b3b146188f9518b93b164ea85e71c453b0627382389223142440a93ed27ea244475fcda72bb61004ad782451949369ea4a8e1e9223205c3aa881518b230ecbb495af048a2f6a2e4c5e3185224442e44c4185964214620426993aa09a2673ceb3292a099a1cad88317e509a62f398831a1d099ec418bee843b08748a384fd06721c3ca46857d293622f41338429083e09dc6d38d9f19ce220c4518c8684cf451c45e821d04cb13fc24b93b0843b451c27e948d1d7613f419c870f0d42592c257948d117a0c5c373821d0a4616f4c42867305f6099c134826507293aee34d8a6a9d73579cc4246c9863a1b224c9c6551325264637189908473132411c426d84da5a7a53cc41f14f128f61848a3c937f14ac4df488f89ce223a2ccc5450b31116e19a845a8b370c042cd47dd9e621f7246ac30311a9284e1928a129d6b0c8c1908be49837205441a8dda93a3) (ReplayFast.packedGroup 6 0x37c00e83370992229c0bb811b08b6620c282881710321d543938fd51db23b6c27e870f154219e4b03445b8992188c7ea988316c10a8e5b182511a61046e27584c905461b9c18b949b0b86141440b88190eaa1c9c7ea8781178a091415c811b08b604dcba68007023a539208dd49b062e0ae41228337154e163436086c30cf21924a3889ed2b965d040c7811b1355170e5e382511cc90a8e27584c903fa141440b87551faa2f245a886e914ae0d745328313048a0ae403c820f11ee0a8a0bbc4eb003a0cdc26481b702ee170c396850510321c9c3ef85c92dbe28923efc33709fa1c3c33c8eb88e5b13243118fdd0e5a04442858c2a8e5b34dc2738c6c8c4713ac3a9875527ea205ca4b8f7b1a5d170e00e8177062a13240fe85c3003a06dc27584c90c46620c6d385051a622b4427e88190b1a1c9c36086c30cf21924a3e872d055205d40f046238a16269c69a45c3b10631ba0fec4eb1ec105de0db8315066e13241ab85c32936004c05d80cb0b2e230c4c1823b049605dc014819103be085c0b285dd2f5232a466681fd0699170e14284eb099211742828815102e206c40c87df0eaa211c3938fdd199e329c668896519960f7420f8a57158a17742c684150d821b0c311856f0b85229e2758337099221f440a881727ea4fb4bcf8755292e5cfc7ad81b71fba3f540848679114e27b45af8f9516ad229e2648b4f1f2a2d1a43ec4eb07d1213600e8a3701be1324275884d10fa0fa440a881727ea1d54a4b8ed91113225c3c0487d803a037c51b884d09d6229c9fa93ed1112525c745887d2c86132428288170eaa3f545ab841f0826552c9ca48a789d61324450c8150a09222600e8a37109a13ac16a82b90992141426488170eaa3f747ea8b47083e04045a480f523a921362758337099206dc1f488152f3e1f0e40b87551fba20549fa94970f8634e42e486b58d6a253447a974f14491f0e3e1835719a11f0e00980d112991e6e15e95ae80a30c4426480508f033f747ea8b528c6f04441958e9c8b93205440b93f50eaa525c7ee8c7081bf037c2e4801c8ba327bc42545c9917a06d45568a5d117a132427585050b8b205440b93f50eaa525c7ee8b53050e2d020dac31512ee50a43b0881703690fa62648504836b13ac10494970472343a06fc01d01be06d41f4976d06222ab426484eb0d7a620c75e8817169e20dc5af43e9862a213435e41b587d213ac0da43e989920c54275850b109a141a0dacaad06223af45e040df803a28dc00e845d01be17440f580a3955a0c44b12976d0b925db4b128311155a1b8c26484eb0d7a620c40a88170eaa4fe478f813d28062e5405183e901d603b4324864b0b8a497c3cd844113e606d43c08b6506661eaa2e8c315109a18da06fc6ef003a0cdc22e88891bce037c5cf45c989922d4c5a388c104b20f7420f85d10b9118de3e1850881bf107c53484e90dc60f7420f8239102a205c9fa93ed27f259e418896cd06665e7cb9f8f5b280618dc06f84410362304a444c4eb062a213411c82091c452136a14881684070ca40c282029023277400d47bf89fa523453598850dab154c31846c9822224d2273c4fd06721c3cb2584af1bf206ec538448b89d6122c2168ccd114234ca245c4eb104a25140888c7083af3f5405481d683eb122c0fa4269883e3892133c31711ea3cc4a49826705d25d42133c8f50cbe592c25384a92e923cc418b83532f461b2436a81bb08f609a42bf8020843b059c8c241ff9fba2d120fac69f03fd007610e81f5003a099c60c8c21184e139c2138509102a4fd4a4d949717c91ec66ea949b0d59007610e81f5003a30643928c20803b1334198801d0662373c3ccc5e52bf909de26684eb14a2225c7b08c9c843b07d48a3821d04ce306461284e704ee309c27e948d0bf2220c3cc427789ce1bfc3d88c2313a209da3d8c8cf17ca225c3cccf6117a1099e266914703ea08743cc8e991ba62a541334799843a451c0fa881103ea451c1988e8f0e0313a46e888cf0f7e33ca10ec1f5228e132c10e8c1909ce1ec4265870104ef1e6414388970ea63f745e8421d84ee451c0fa821d0662132c00e826584ca0a1c44b87532cf6324a408c8112f7a04b4356cdc90d5a33ca408c12d1ba51efe44b8f6119251ec6613949b0f33620c5f247018996308c2829673102a205c5f293f527da4fe4b9f8f5b2c9e042433c89ed17a109de0fa84cb065e3a5c133cdd531063882132d88319e5087619884cb025a374446786bd30be604c67988170cf204249fc89ed2c9e324a0ffc2bd0f6107d60ff81f5043a107c3e18c3283ff451c10e81f5083e13243e181ff1c4a526c44441ff89d23d84444982730be1a4c65341fd902a1f7c53c41f584ce07f426484eb0a0e205c9fc881527ea07d410e81ff292e2fbc3fa8bf083ff451c45e93f90eaa087419a82bd0e0209dc0ff84c90f323e541324799acf62f6a380c33505be0c54ad78c3484ef0914ad78c5f109a30d2133c1fd099213ac283881727f207d410e82770992386c3fa826684ef451c10e81f503fa09dc26484eb0a0e205c9fc86a914ae451c523870084ef13ac408889717e507fe61787f5186507f60ff9147117a07d410e879903f907fe26484eb0a0e20549fa949503ea08748a381ff04ee13242758507102e4fe4444962f0f7e3ff427e8a6d29192226c418d0c8f7f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x141440b87551fba3f549fc850703d615843fa845b0b86140416590851759170e2648505102a4fd441780128ac30d5c6664507899213ac13b8505102e1d542148c410a0110a626481fe84ef13ac2648e4f1ef6205440b93f50eaa4fe4a4b8fdd0fea349465f8e55066a0d5c15c82452f7a312c13b832f3026042449682b10b0a1aac2928b1b0b5e57ba143c051003a13fc1438150869b31f45b98319002650a46c4428789921c9427484290a0e13a42648505102a205c16a945f0eaa0a1c1a6450789d21324283842d1ef6275440a881727ea1d54a3f973f1fba245a283c4c9188a13a4282982730be205c08486790eaa27b44aa445b99a20d5c62f44298992141440a93ed0666620c76396431a3e02ec2ee842d13aa09445f594df16b50a8e4a28bd684d3107c6af41b5811e035a051d62f1766593c5a54051803a1ab405181b500a209a47a38815102e4fd43aa88f11d0909a6b388b6f1faa1d5440b870080a313243ee80511e8e205440b872d28be188a028d6711afe35f402893f528be5a8c66d41b594ba132427581b504d217147a34269899209a42b097bd0d7909a627582692f7a1742134c4eb14ba1324134848b0a0e10a43d8884a84d313ac52e84c92f121e6c170823904d22ab45cc41b589d6297426481b712ee1f740da826905463d1a134c5c31ca9028e35684ff02a213ac26480a31e8e205c3aa88c304d205dc444845a84d3205c3aa8fd5099209a43c08bc9106e116a134c315285209a2461c4c90e49028e00e84eb0992028c7b086bd06ae32fa051c01d09d61324051831702ee5d5cb35834d89923f747ea8bb3169659cc15c8b5a814713ac0f584c911860d3428288170eaa3f540518bb491870cdc27584c9036e23dc282472586661402356c725003a1ab2380c8351ad51ab626484eb0d5a230c48597bd0e01242e60281ff1afd230e28588c30ba3132448588350a0e344421481110ba236aa485c815102e4fd43aa96a31fba3cc463348c389fe5ef40a846ad89d61324461890b0d5a0e560ff83948d5b13ac69286ad1ca9242e264890b1e8e205c3aa8fdd0a0207fc18f8c0512322f7a485cd7f12ee1582461c50b1186242a425c8750ec2590ca4b85dd109633aa485c4c90a0a20549fa949717d61324282881527da576c47ed3f512e5230e264879b0a091f7e36f82b1055e167cb0d47b18eaa1fa408d479b902a205c3aa8fdd1faa0a1c6be8b6f18f20aec6444725803a1324275879b0f62141440a87012ce6095427f872517d51ec613b850b310634823cdc4eb099213fc7b0879b0f621f7c0ff8c048fbf132444b81ff17bd1ec63d88d7e8f3713ac3cd8f6104aa13fc0a887b1912e1244655810114591e6e13b850b09fe311c6bd889713921d4c392c81f133d1c061ca81ff0d7b620c69246ada92e4fd402845619caa2ab45db450b9e8e20549fa88f0869b255c728427798ba394c0ffc32f0a0107d62f194f281bf0c94a51401da28e07d406f81ff003a22f42668df704ee0d346ea427789d6205440b93f50eaa525cb3d8d01193a5ef415e8313048a3d5c6fd401d83fe133400e80df04ee3e5435697bd057a374c16a820910c6203c5c4427783fe13a400e81f501be306c19b93f52f3e525c177879b19f5099635e943f06e507fe0ff826503ea037c266988304ee33cc2138cfa84ef07d406f84eb04ee109c3d842779ec2225c64d426583fe037c00e84eb099a141c40a881710324fd43aa8727292e09946808cfd0802318c1898277129a2d5213bc7df285233fa132c8970802526c64e41ff803a07d406f81ff0a16233c2b08cf309d213347b085051216324a0ffc1f501be0ccc0ff8509102a4fd49f6973f1eb6042413288cf0cf227b467d95f519e50996132961d0802326a132c401192507fe6f987251ba107d600e8a3701be099413b84cd14ba32747ee875327ea07fc27594971a0207d46ce84231ba9099613b81ff099a037c2b0826484ef037c380801d146e09da380c1ff01be1c042b0c4cd066657f42068ec683ff07fc00e80df099a297451b88c3193a13ac2b048c389d2141c40a881727ea1d5414394972cf6318a0ffc4cd003a037c51b827711fa13a42838815102e4fd43aa81ff1186525c4a6c52719e907fe06f801d146e09dc2748507102e1d5447e889703fe3f742938c9491fb0cdc0db850911ef5e7c40a48c39726268c5aa48c184625ff2453c7f51901213621d87f0908f0c1c11e978c9067205c76048218e2a1cc240dc0c90196006a06fc0df228d1f0e15d88328e5b13ac40a881710424fd43de949710b206dc6728ce32f3e0b74a1446c3a8be1d4a311c7551b223f74a1483191905122e40a881727ea1d54a4b8fdd1faa2d02151c815102e4fd43aa94971fba31ba08dcfdd1faa2d4206fc11b01be007442688bd054613ac19b84c90c465ef448c848b0b920cac7bd8d328c4713247338f7b102e29743aa8fdd19a10a8e27588bd066e132415197bd1232188c9fa979f292e06dc2e28f7b04723422311c4eb09921d4c40a8fdd1ef620d465742a389d60cdc31193f52f3e525c17781b70f360a8a311c4eb09921d4c40a8fdd1ef6297466545c5902e606c2e245c389d60cdc264979f0ea620547ee8239194d116e40a881727ea1d54a4b8ed884d313ac26487c304d2140a0bbc3172eae0cdc0db88f52dbe5d4208dc4eb109a) (ReplayFast.packedGroup 6 0xcfcbc988a729160b7c32f82a9037e008232fc65f2905229e29586011349222e5f6893b1a0d22265ec893b194512863da84a13015220e7a18d1d2bda382243ed541056d21ae5028d0688370e0c20d485b910e2e923f0c16715991c063a993f52f0d17163808ca289931f844414127894a13242e28126909b24ec6e6484b8b9608cc4de48498daa358206dc4f706060c9c37283fd2e5e1edc2f18a7b09ee0c0c26b832707fa614c50989b30f6a029c06d93f50016052a2ffcc4d025a384a1cec5e504564c9a04dc31d036e0784a10833f0dd250340ba809b0c0217fc3ba84af073920ce2109608905f0cf4a3892a912221c4a405cb9b1c12202c6834821904229bc36a8c2c90432e6c4648b3a90332d745378bec90175ffc7ea415b887a227a0acc15902b61eaa202c5e308091ebe372867f087a1ebc38347f987ba178c44547e389da59723eec5e50809133e26783dd083a265a16cc5e507ba108416c47bb8246484a16cc0c50fc5082e16c820a8e2313dc372884d1f151a9ebd28914868b0c8c11383448d4713ec19e8f4d0e221a8c35385f50c625dbc01047b19d424c4a3cdc3270ea61d5440f8b348f03057c7a646b18d620e5a396d47b0c611c2e26e839c8e0328147ea46d589ae173c0548fd52b7a22ba35ec4d7307d1ac642d86ad8afe516c10c46ab87b215e41e84673801a0332314d301220e0fb49894627a5da4bc41f690fe8c47155c14045f98ca623522e4c6970be514c608983e88a030c5cb2984a7288d0fa61f48fdc80a313342988051003a620c2668cf719ea61b407a8501102e0b2cbb144c9894a0e7429084c88b8b2c040af456181e603d464a453189fe114c283c89702a113262fc853088a71334028801d08a661b440b87551fba140416590851929114e2758453192d0a1e2fe828688a7114cb3d448ba982149a22dc2d5183910a6214875288a71d5440b88351bad092e252962111ea5d244d484a7049510b6024931888531ffca0a441f8ec61ea41dc440190d6129cb2543e981e65c2a1f3c3152dd10d5e0c2920085a327344d782c4853712942fe9653138a129c4c68628852b1294b2588f5024e1b540af4287852a2124358424b8cbe1c2c2fc802080a30704028411b8bfa53bca8840a3857247b2028c24b003a014405184c909ca141440b87551faa13242728505102e1fe43aa881505a22db2051cb6f05363f52028c0510146092c00e811b09fe044c19c82392476246424842398626048c1b0824505725d0a08dc0a30496014400e84c9121e13ac1f488170eaa620c7ea8b5a814713fc0a8824b00a200740518239023509460d492a4847313242728505102e1fe43aa88151faa0b447ee8b48823713ac08d8239102e1d544aa89891ec22d2a08dcb9904a2382a051c4c901461394282811b0916273426484e50a0a20549fa83e7083e3fc41ab84c9050d0f9e26484e50a0a205c3aa881527ea07fc7f88b3706af02ec2fe88488237132427285050916046c13bc6630d3253bc4f885811e2a586a08dc4c909ca141440b93f90eaa20543ff93f504ee17f478a86790236044c7f884690176104c10c82ab2485046e2648be3023509de2648277083e0a1e0ff867284ef13242728505102e4fe45f181ff1865028e27580a307ce132424540a389d6132405184a507d2205c13b8755050e17f44e286273109028e27584c901461a6478a850704ee1412051c4c907d2205c3aa93f90146046a13bc815102e4fd43aa85c884d30ca44e7424b849609a413b914680531ba419f940d036e0c6414a95ff0192165c014844d0f8109de13b840104ee014419c96ab003a048c26484e50a0a20643a6881527ea10a452f81132426481c0d1813084ef0144264801d09fe09dc1a68561085a116a13bc4c9003a620c13b406591ea592c2528065094e17e4a46427789922fac682841f147509a6125801d04ee132413484e50a0a205c3aa98832cf6318213bc24b04ee0d5c200c4c909ca141440b87550a020b2ca1c80a1027d0d5e028801d069a13ac2648453102a205c9fa8755292e248a1a6c3150f7509de125801d04ee1324272850510321d340ff98832f2a03cc5e54277899213ac1f38815102e4fd43aa85c904ed0a8e1ab81508497451c44b82a300a200741258269099213942828817102a4fd441793f90eaa06dc0e18013052a59ec453834c85371d544198d5e84970a8c028801d0536014426484e50a0a20549fa81b7062a0cf47f880bb042a50e40c780290b2e092c45f429b89d606dc18a829b0dd213241f488170eaa17144aa841f152e100455f8cbd00262734bf780d30a3228fa14dc6e90bfa5ba4c398e6d05350a8e00e82a285a310f4842874101ea0b422e8c821011909a663c826908010a8e15184c909ca141440c874d2f2a07fc2e884c903fe1394282850105ae205c3aa83dd24be10f440545d181e62f4a151c87d102a205c9fa875509920a8c20f85c4854713ac26482a30b9352542e2cfdd194101460e080508b871c74404450796722ab4624445bb106347a229cf7b0472382a1f3c239106a37f2168c45305a20f9a143cfd51671075611781d484ef525c5f5405180a213fc143827702a10e5607a8d7484ef007426484eb04ee141440a93f509fe116c1ca8507085a17242b0ca5d09224ec2283d2851a650e56264839504ed116e26484eb04ee)) (q (ReplayFast.packedGroup 6 0xfdc11c875327ea5a8c10e815104721d4c9f693f50eba0c3444b83f70dca094c4c58cf906663a2cb9f80bb00be042c183867b087e2fb419b8829159a341c0408087017e1c7c12180d70f5661840d89718887f4fd42e24307843a225c19984f713160c3437287071a0e20a456683071e7617b42f480bf010e175421f898e88031bfc74181232b921244357923887ef08740a881bf112e0fdc264848a87ef08740a888970246572424883f71a5a1abcba5923887ef06fc10e8151112e572428083f704721004194830d0ea662bc9fa8f431c4d1746199867f1201133e43a876111350fde6278c5317da1324621888718710c1e1ee84f70152135c7ea87530eb24fd49f687db1d161c1c20683f685b7030405e898e85a334b44518e36804b59bc16e80248537277425f4025ad0a101c012870e843b0a6c10e8b5d02222d344988ba485370544c3a821d060e0a6c16882db0cce331a1dbd4c12e7d0b6e10e8151060e0a6c16898750cce38dc088893085a3040418b88bd2f86044409182d1061a1742168c0f322ee059c585980116250a6e18381bf02a20874c3a82d10cce0a6c66342d1820261d416887bf0222048c18682390ba21cac11e83b701e606cc1948f0105b50c1e0df815130ea087467c83071a263f5405487590fb6341c267949319d91716a4a8d06860f61d467c8fd50eae1fec3cf875327ea34a463483071316344cc579755038e264c087810b05a6127c2e2814b017e341a2e8ccad11ae32da1dbcc4f114630e214dce371cbe34b407b8111108e1d3c097421d837e0544bde831730ea0cd41a9821d0536174446f8b4d154a2eec5c78bbf09ae0c240798fdd0ea61d5c9fa874d0f3e1fec3938e8b2e7e2e6c084810f021602fc0808ba50caa257c1db826110522e0401f8081035a06a438c91a90d7e420c3e685a7252220748d145d185360c5c19a835330ea0a1437385d112b22b0464c8cc72fde0c347ea84d70dca0ccc27b875327ea3a2cb9f80bb021e042c4778ca303620f7405f87ab0fe218ec65682430e3e021c41445d18ba2059c183987501e608e43ab879f04c21924c4245d1860e0a6cc3a97bd11562c7c57c865f16461d4c3ab833309ee4fd43cf87fb0292052c087810b160a02fc58585c581e61954b788e6f04c220a401f85d0843b054418b98752f8608745a68b3b171e135c3808fdc843b61d410e8bd90b8a326210ed7bd0cd6040410e8221189e071c61c466bb0ea2acc32f875327ea5254582421d81e608720dfc1bf0ee2396c5dc866b037e1e543b88e5b111a36045dc8e310572091419a85272b5e1d4a335cd272d4619ac3b04795837e22346c087951cae38c45dc8cc1060e0c5c07b97c72f861e74693823d2ebd1e7615e97de8f2b06fc58e8cc11772071c7184785822662ba3b8c1bf17720c3471898af0222044c693949b1c851bf6560823d15991a4e15c8245306616bcb688577123514e619981190d16536cb8e41d383a65acc629449d985a061458244019a260c34c5741d798a634b40c28b22838f195407d9769286e58f20dfc1bf038e075c79881d7177e13dc199888d16e22eecb928335048a0ae4ad78857154a16345d280f5126a1a4c36041d7969a2efcb8f96430a7221d20e3c1510802071c19b8919037e075cb7f849d0dfa34a4b51876710f657d470a46fd919e341cb0e88750eaa149c689449d837e075c245cd2d02220c34c578e36838f10040df81d7038e5c5426f848b093a199eb5187610eaa08e2245cc5314de37c20e3c1d7038e222cb51876710f6233cb228c4e8803075c0a88317037e1dc4be181010802137c37e86490cce31a4656848b2d45199e6cc8acd2f762c2a200c6671b3210023b8c3171a5a331c11e877109be38dcbe486fc8ee337c46638d2d0222135c1f4474b97da2f644738c4e893b206467c41d782a2225c0eb42398a4e3f546ec41c7837e071a0ebc151066a0c5c0df8239093a1d2c560822f03ae522c64c41d7861a173c7ea81d70ea606c4bcf474b862e5f0ca4597ed0ccf2be436a8b048cbf3f5457c449d998e5ef472f8e3701e6149c32a87570f3e58f45914239837e05440e38317093a137c37e95bb1112181c0e9865f02ce4ac20e9c5e52f31071e629893b1c3106fe44681c7037e2dc419c8ba501ea074c5ae832b022208e45d784fd0e1e19e43a5423982220cacbf141d38cce0ae4a4d8491175e08e457341bf837e1dc4c3a830d03a61b54683827b1bfd1276410849c83a733e413d8dd8837f1dc40e3888d19ba1e145fe879d1aa606fc0e98d830f2a35da3cec88d10911e564438d6c8f0b223449d8d608ee3141c0e341d580320034b5b41c7838e61d40a841c7838e2e3c5a6946109ae3f743a993f5292e2d74a4d8531175d071e446840103aa213419c80f3061a1e146e68cf909ea0cac11e94970ec21d543ce81c70ee204e23c2c4d70daa202c68384fd06560444b2d879483ab0754200cc990daa328a0eac88d109a526c20081d51bc637b40ad8dd883ab173c7ea80a90daa1d64582878503a921364248d528def0c841808343038e1eda335c7550a4e38c229cc7552ed22e920e3c0f3047a071a24ec84d183d116627b979084bf137c9ec86f706ce11620e9c4df30964a54517866b0c0214e20e3c79d0eaa04f409c825b04be12740e881c703a5229e278891c8cbf2acc49d8b04837f) (q (ReplayFast.packedGroup 6 0x17c610c82150aea0bda2a6c9b72135137ec199594899f35742f18d74893b4c4cb99915c84a30944861448b8d3626e2226c0452a9d0d6e917846127190c76358938c86373bc496d41ef836e0c6422640dda2e24e6420593b0803b007401384cd03fd00760139147003a07bc19783f7099a0c4c18d805101ba0afc48c82e7063a3d5c3b094951c22133c97d40dd8c1a0f9406e431db026042472a98831e7a1ee4691431b899a243c19784eb0a0a3b1c40a80c511f907be013801d03de0c6c275831d1c9a1d44714431d8636133412e8e0f143602f20f7c027003a014426681ef06b613341978ec7063a133412e84cd09d6141440b93f906e6383a0f7c4cd03de0d6e5d8825d173107be266832f03de3b1c18ec0c51c1507be0f7822509fe267a12cc4df1c810076013914704b20c7400e40dd865e13ac1ad84cb1d8e1414c4180c5102e4fe441b8d0b1a1e25ec06e94030a9a617c31a85eb0bde12721adc4cd065e13ac7638505310603141ad8814803b0074c3a84cd065e3b1c06284eb0a0a205c40a988309160d6c41b8d02891713ac28288170eaa2054c418f5306b734341ad8e24863b22f427e948d152229ac34d832f09fe133424b831c84b30964013435d89d6620c3a88b9516b2173468a433189d6133428288170eaa620c68c852716c509661ae825909960cbc2758ec70a0a031440b88370bfd096619885ed018a0964bd9801c866317b4062833084b3387412c8e24866313ac2668505102a205c9f68755099a17c4b2283310a4e122a2f8ce070a4e2e822f6c32f11310d762f685f1018a132c197981302120d742ffd8831a1225ec05e45f18bda0cbc2658ec68bdb0074c3a832f099a3b1c0629813310604241ae8d0c8afb088447240dd861e037218ec57d063a3b1a12cc4cd1511066ea26819a81bb06cc371832f09d61414c0996731e7a57f412c88150cfa19ec2f585d30f56202406e871c840306cc11082008bd31e3410145d59c0a04b47204507825a363a1b5c6610d2e1f5c1b585f5153a00842d286d88a0717d401085a50c61122e700812d1c75114e2e6830f0fb902f6266832f09d6604c763850500be02f440b93f9101e1fca16bc43d0226131c27584270a06209440a881705ae4fd43ff87ad0a0e3fc21fbd87500a1009e01384eb0916009c2299875004e07045e6402787ee451c2ea805103de009c26584eb057e0c4c28289e3102d009e27582bf18be009c40a8835187d17561fb8893228d009e9fa88f917e20cd401343f7a28e0144c3a85d518b613ac1fb45d580a261d444b84cd31062fc4b128be8840b0c4ca454187830e08122e2c8d30a2e5b3a214c429210915f627f84972639141e20788308a0317c457044e78bce35a226fc52717910cc619887991739127627484cd0a0a205c9fc95fd0dca0c4412c86f114f6201a245cbdd0ea22f5221fc7511969106e05b983b3115100607a8c3e87ef1d4461e431d83e64b8a18dd7b300a10c1e07a8e0085b3182c2ba863083df137cb8a41ed822207b40a281f303de1e9a168c0b712c6622a0bfc32502fd0a5619795f084cf0b4cbd441a7834e44da125c1490296087605f805f0fe507ee16f95b480e701cca368ed483e34b7c85a417780f60482097c00f0ce5006e048808f0035021e363936280cb021cbd9806480d702cca40406580d6021c0a886b500d63cc4035817702a20194b2584a9094e07c45308111292e1d843b187550f5204bc6278b1f1c665fa4134412f94c2525c3b3887b0ec61ea408896ff025e1a04147828d0e0e127416685f1315e30e20f8cbed19f2344c6968d072dde298407a84010be262c4062949507ba24d433c876502121ca420d8484825f38dc0eb80f5315e04bc16696d70e91019604396d5063a273419c84e700ca5aacb5d8a8b092207c44398b1f1616221c58941f1892221cc56641d386065b9ca0c8344837f15f401041778a0e01ae035815102ee021a035c08702a206fcbde810103a6092c13381232b92460c079896b17b231a4651806b198d074e08082d92f7a074c0f8830703f61b8461c41fb86121b940fd41f181e65ef445e833902465724b558f0122f645e418481d3047a07c460f8c4309ae0cacc3b41f1ab9207c40f6888283a70c6c5f641bf810e05440df8eb303a62f646348cc7195a5bbc07a811109ee24d20e9c0871d66074c3a596ef010e074c372964b098a0c7410e823d07ed0876262886b1fb9074e1688e5e837f021c18e821d037e23d453394990c1618b20dfc21d03a62f646608cc7065e06fa0e9c21d03a637c460f812d1b99074e10e84d703a6087418341d39fba1d4c9f6964303a617fa10ec08702a2526c14a821d05b332645ec82d919810876079821d183e5fd46f1421d89ae14c410e43f781e60c24bd4813d02ca1d4cbac81e08637349c67c88c91a0d0c1e6298e5b1c3223246f842d99192328a10ece09114e310c72188c71bc5082e062820a837f326416c8ca2810f021c10e81278636522a043c21d037e021c0938ba5112e2d7407a83071e622eea183c1110656221c49a8baf09ee13245df4127843a3cc40438ba5010e06fc10e8b71024e2efc121c3271225049e5dd812709922d7442d8bae810f0874798808684732984a4b4087843a054444b83f7010e199c694408787ee08740a88897061a021c6ec8d1309ae02a4c0f96a2810f) (ReplayFast.packedGroup 6 0x172c4de8d5d06220cbc07a90850ea61d549fa87b71e8627fc6af8cd70d2e1cac0c2919a85230cbc1488eaf1a990a46a4a87610eaa0a4411496ed098e0b3c8428dde852352549fa87b50ec61ea467d8d55022209a41138290898f52549fa87b50ec21d5411496ed10720b3c74f443f860655bcb734427860a0d14a0c8f52884725742d5885f082e053c20884f508462b2457f896915e910462d58ad516121044583442389ea23245678b2512d22c3220bc48d1d6d10462d4825710be25742088eb512262bd2208c5a904ae217c2e587f510de1ef44ff8aa90642001212bc25707ef0cfcac54257934259520c3c5570b5d03e616e874481df13b421e838508c503065c681cd039e43c2055c7210fdd025e26c83050dc62164c2988d5000a1ed43db864f0cae17042e5878902b21d54b6480ef01f2095c3d5809701561cec38a87171046030411585e1030d087610e814886e70074b7b8bbe85af1044b21426589e252541ee8385083a031420b42058e8e29641f9968483ff007470b97b7194507f60fe8fa526b107f632488131f4a4d6a0f8c1f103fa4e9c1d8937a83fb0ed4c064087803a19c404341d983b22c443298abc83b3194432a8ac4827b36245bb85cf1ab102f600e87e116b9014600e8e18804f1404013401d840a007405e84e900a21d4418884cd03fa07ac64f858b027a3c7c07880ed0016228205ec05103fa02f4275843e80a30074028914704ba61d40fe81d880174fb49fa86e506663a2cb9f96431eb6056400541c1854653ca013cbff0bc62fda00ec01d03fa009a00ec4eb038209943a8812d003a040464f967b01e61d4c40f91ac83830994096801d017a07041fb85d5098e329a0e0c1c109d635740ff883484cb007413280c50bd9099605e8e07098e32a20d9c22b13e902f68a380bd00a206cc12ec0b7287106ce1fb820504ba22f40fe826503660b5c1028b4b111e328216bc4eb03fa08141328751099a06ccc36881727f20dcc5a441b389d606cc3a88cae84cb06cc0fe820504ba22f46658ca7197a0b5c659425d840a07f40d9825d0b8e108c187826509d633244488cae8847332c2138ca684bb07f412e842314d20814284881727f2203c5a44423840a06cc5348cae84bb07f410281d9899a2d44186850501ea32ca05ec3f7003a07f401384cd036607640d9842304ba251c05e4423865e141c76341d9899a332c12e8ca683670fdc21188bd0e9e081419c84eb00a2076413b83e105a2133427297f10d225aac1af85dd0366009c5a58ca10afa2afa0d9c50b03662ce44bc8bea884708141fb8423146e0d3431c81d916960c343874639aca6138c7b0442383fa133402881d9004e18e4a4d963f14d6272c162869b084618c45498555311d18e61978e971941174e37286e31cd115a606981068367142c0d98bb50c6e2d6a285cb190c6e2b2a0d9c1b302ce08849248185117234120a1c3110dc6044c21e80f5210a61ec3a993f50ffe1f8c0a18ff083ff205c0ff87550ad231d2281c2df30c506968f491e7034a47ca272c5030c59132e0798aec804b00943a341ff902a205c9fa8755292a174a0ecc96d03b2132c27281ff07c2009a0ecc4e50c7225b40898205099a0704c4181ff03b23204637802701760a1a272c96d09ca142c102843f09961c92285c96d040a1e9c1fb850b19a11e9e4b682050382142c641463980a261d48a34507818a3292273c23315e5117e28084e68883141c6b240c384662bba005c00b017f104406180bf0fe21c8422f863908811e76c4582630efd026e0f7809a8f330cecb2c469386261a4a100c32904011e5626996dc8eff0b44bf84701864a1c020f7c0b303dd116627584588ee313ac453474f8a4226fa3a5c02717b10076129801c8e57129c52044d189a21dfa394c5372531108e55c802708462aea263c309098e03ec28246738ce644140e790f68ce74a7473893168a0b13ac33985048e1f13ac387471d85aa218a387ccbd1956224465d4705845a2ad2380c333065e30122e9c0272ed22fe22e3cb4f084e2d1a2c5c7530eaa162ca91421b8436064417b458ba7ea4fb42c545c3844627d22dfc1091425108e19780c5084628721aec35d14a515a6bb48d5c89ff39ac6a644cf8b065592207c2f70b7d04666be811919c50f862fe862c86bb1b9453d41438286103c2314331aa9654d42bd83d68547133c6b74263863206dcaf1420580a213fc129801d040a054418c81b7066e289405b82f504c50816102805084b30cec0c789f8840b451c12c820504a6007427584cb0a0a205c1898a5d04a620ac27584cb0a0a205c9fc8755102a620c371833706221d4478f8b952806345c5ac80a10ba6171c32582a31a365a14b2942a3a7da4fd4199979f2e7e590c7ad81b1021615a453d85c30f550966c3a8259121e0cc212cd87504a6007415182b909d613342828815102e0b543aa8258854761d4198420580a2094c00e84ff054613fc0a8820506b906f69899299035242f2064c0cb1d85027e0de80c907c202bc04f46f18b9a5a221aec4cd09d6141440b93f906ba0cc2370c4bf000d1afe2908523145d1ad69ec86028d6327ac2da467b949219ec42746af8b9622ba33dc705149119cebb188168cd70eac9cb46678952583a32fc6d104fd0946128931c8c7718ec54296c68c774c8c546908a8bff5b0c54397cd2645)))) (q (q (ReplayFast.packedGroup 6 0x74b5a46fd803a1bf20ebc01d03ad019600e80648d8f00743634865803a2192156c01d0559045e00e8116913700747434899803a5f1a448c01d2b91223e00e96fe91170074ac94889803a5a3a443c01d11a1221600e8d1c9107007459d4877803a3142218c01d086121ae00e8e5890b7007472e4857803a37ba427c01d1b99213600e8dec8873007421c4437803a10da425c01d1c4d212600e8bec908f00746344843803a33e241ec01d19d920de00e8cdc906b00746944831803a34aa415c01d1a59209e00e8dac904b00746ec4823803a344a410c01d1ad9207e00e8c38903b00747194819803a38d240bc01d1c6d205600e8bae90270074704480b803a36da404c01d1aed201e00e8e44900b007472147ff803a391a3fbc01d1c911fce00e8d848fe300746a147e3803a36023f0c01d12b11f7600e8b4c8faf007464c47cd803a32b23e5c01d196d1efe00e8c7a8f73007466047ad803a330a3d3c01d19891da600e8cc68ea300745ae474f803a2ef23a4c01d17351d1600e8b8e8e7700745b84725803a2ee2390c01d17491c5e00e8bba8e2b0074589470f803a2b02376c01d15651bae00e8aa48d93007456646a5803a2b6234dc01d16411a4600e8b228caf0074585464f803a2be231cc01d163917b600e8ae88b8f007458f4435803a10d2217c01d085d170600e8e168b530074709458b803a37fa285c01d1a0d142600e8d608a0f00745824505803a307a280c01d189913ce00e8c2c89d700745fe44e9803a313a272c01d1bd5133600e8e30898f007469344bb803a395a257c01d194512b600e8e14894700746df4463803a396a22ac01d1be1114600e8e608877007472f4423803a314a20bc01d177d104600e8dc0872300746d1431d803a27a216bc01d1b2d0ade00e8dbc84cb00746454181803a303a09ec01d1701046627a8ca481df13dc19281112e76525c1669728813335cc07a80991a9203bc3a482b681df007409e8d911b0a03bc08c8d7d091236340c08d89119e338c27b826527da517c7fa8c0284cb02646a48d7316ee03d416b8526830335cc04c84d3063a3f742938c8116ee106c0c08265001e00340f780cc863b35cc04c8d4901ea0b5e3ab874d056f257c56f42659ace35cc04c8d4901ea35641b4841d094602840c0800d0e5a035caa991be827b04646be8d732936359c67184f51d19046609e8ce30656117408c84f1013235247a1876310066264132413d81323524c4c801d1b0a13c409e885f1b22044c4428264827b359c00e8113027a36242788d85056e364453b8265180620143b48294856f36344428422827b04f46b3426588c610f46b9413d8226117404c8d49070a1094132959f072e15fc09e923084cb02646a48425272903be00e8d8504ca35644958d910666010c6be8d67013235247a181130ec6200c0778d7284cb010c6be80991a92359c1c2841d04ca0c74601413d8bce04f46014181813235246b98d5906d20dec6b3841d26f1010e00e8d8509f202646a481811ae603d415b8d5906d24704a8d8043293a038c23e957b08fd010e04c8d491ae635641b480432142022c56f42b7803a13cc6c241819ae6007404c8d491b0a13e407a84110012060406a9517009a0fe41bf89dd0aaa532c8eb91cd076a413a0c0c099292219cc0f18b76827b00746c285dd0bc659546c841338d4a5a5204cc099003a361415b848709e5026600e8d7301ea361415b8487013236246ac81331ace10848e64133820204f400e8d85056e121c04c811119c6359c6ac8d89084223240998fef1fda1f2c601413d803a35646c282b7090e02646c4813d003a35646c282b7090e5474ab08180856f35cc6be8259822603d4bf282cb315d04f691784211acd04ce6ac8d89084204f49d440999ae600742288d9106661b946b384f5082e361426980f5095a35f427c8487104e363404c89352b9a042433c847f0876115416b87f6813336344678ce3025a300c07a8a0d04b219e47ad8fe110ea21dc05d87550e9a1d0404c813284b3007427a80f5066624d408482450676361424384f909a61b9423f8481056e096421d84bb097a0e44a9d8b770a4e1d4c16bd3f527da1fc416b8e8a895b007407a84d30666361408985d12b6e23ec4218d8c88a3007420b8d8509f629dc2888c03090e35cc1978d7d01ea5f9220bc01d1ace361426d8d591ae611446be84171b2229dc60180f52fe9114600e8d6709ea36146b980f508a2364453b949b1806338c19786c888a300746c284871ae612bc25684a70952359c0968f8b18061d4cbb4908519025f3c3e58ce30222233ca79883d1b19109e3b384f72e01108e0898948882300746c284db298e0d9c6ac83a106f6545ca3d804703c62ddc054911f20620ed42084417887a13bc372833308a23cea208d36f2a2e4462200c4dd0a210b3e37586ed0041065620b885f0b52095c4ae85ab091a053c47484c5032a0b3c55b8aaf082225fc55442cf859e300c5f88c33184a1004551811109ea61e422742cf83a60c9416784f5185e212c60c42cf864a0a444898be885230c1406f41d397c22fdc4bf8bf8832b25742d485ab10be168c12b8195082e1234474814f08460a440e984f5292a23249fa87b5059e109c66f89691add109e1828344859f28246c441d3859e359c0e98e04859f0b3c6b184271c010b3e19784c50452) (ReplayFast.packedGroup 6 0x1e9c15e82e510b501160a7806505fa225c02282bd02c605ec3a781b7132e165c18a869b066e0ac4228969308da0324a6f417b90b61a6c17287a682c7053c02282bd00ca0bf444b87a71e2a03cc22883332fca1ffc0bd816300ca1e9c032885b0d361d3c172c1c71031058e1a88337036e0b940b1942082f704740bd449789ba01920a6c08b02990b960db83150b2e0b9220cc5ff2b4e071620c906b033a0712064c3510192034c28c8f971d5206a4479446d867644c4a16846d03220b3c28c446d842a034c2ff431781e65db446f871684cf099cc3b42fd8dde011415e8897020219c40a786c705fa1f3407991e485fb0af444b86ef0d8e19c408080f523c90b5637781d9161e196456142b1836e0c544cb8597008a1ba43d088ee82f7011415e88972c6e032c43e4045808a225c0a7806502f60ac416a82fd0fb90b563d389a105aa0d7c3b442b182f6053c0328045112e0bf415842d58e3a2e52158c33b05aa21ac44c84d92ed65ea43a9823b05a64fd41588f4302122014b9f872f08c50b5607983172ed61d4c3ae886f101e0b541af8416862f1a6c3a7822f2fd6624a17ed4df049f0344a1c424d88a2083ebb6843a82f718b4022c897067624840a78353062e0b7c1588109041e265c1578213049e09340bd85fd050e0114bad87d6850f1d3c3ee841728c20ccc74e404582f219dc02280d682f7053c143817902f60d84a4d942c850f222c4cf98911f320e6c06a89a512f6242c3a2424f8212248434d86eb0e1e5dac079875327ea5cfc3488287293618e4a7185cd236d093619d835305be0abc44b820f132e2484109898305620c5c0a7824f2926053c19d835305be0ac41578191112e083c4cb89210426260c2fb83170efe093c126810905fa5a0423686df0b4a1b6c24b92f125de4554205848e8db70df4a8480b501ad125e20380d5091e125c36d840b306e4a6236dd2730352423a24bd13b035240ea247d8af0b1511b63688630849b1b6c36e824d0b5611b4247424f8d8e19c4127848b092d093e4eb824f0241260e1a982df05620abc18b814f2fe204244c1949b2aba2694bad874f102a136429849a58fba046425789a1045e6244933915b260e03542058536930717744d1975b1305268ea79841693431e9c2e68118933f4bdc9aa81ab24f1265e19d95f893274bdc9aa81ab035e49e4022909693171a6c3758aad0c9d083e107957c93131a6c375870f2fb618e23ebc7a70fba2ab43eb4983a9e61da24bdc0c1312521f619d887c92e70fb48a08853087125b669d89131b2925862a8816e91ef03cc08c48bf917e258457b90a88c1f23dc30786110c2a4f324b2ccef1a8a36bc190843e92c70b1c469495fa65a4ce41d39090892f125c9a74959856e1044340883c92af1b1c9e5494d882204f4196894c92ab03d43e6494d8f560c54b1d441988324af201dc30100760d1a491cad7030a2fe2428c7551ea61c821cec60d003a181c1ce47b39ea61d7443783112c4a1ecc6ab46ab8622248c355460989f2122420040db8c12036a3c2c5e52c8a53cc9f8885110e9002e27b800a8d5713dc37284d70b960c442028784888316bc35585b4834f110460041a1a47e431c09491e0833f068481e9151033e450a0d0c1a72072068481b41a7835a069a4a4c5bb0805251e1d490be928b4a64c2790b720e119ae1da866a90e3172c43842a787560a9a49ec32506060d0c3da87b727ea1d54b738c3b126b525470045e78bce13920d9c1b309c922ce1e195a488bf117c0138d8a82bf0cf40af89f911650a061408245058d23e696892e108c24802454c3c70b6914be47c88a9127a14ba498cd5704de3772491c4f72fc1247656b8add122f589404c490ba6664d141f6910c91fb113c6ef48fb925e38a22f3c8fb184e179c6ea48fb8bca178c60c41b3980e364c0d98d9a91f322a447c83b1074642ba47cd0a307564da247bd3d3279e186c9de445f804e117c60240ad837202b40f244e589ca23dc0a78d5491ef376c47b82431bed23de6ed88f72936238467d48f7925e379247ac0eb0cb51e56ae9865110d21fec3ca48e780ca21aa33fc67f11cb0c9cc4a46a58d4a08cc117873a91ab235439d822b1105049640487bf024a208246fc5cd0cb50e7699388d51106105c1ce873a91ab089411884ea91a34c94be993228feb08a411286ea8f0b172c3fa44a180ca1d3a1a5cbb106962dccc2b87610eaa5b9c5d3434b8e4a0d2c08c8313057e128418f835289431c941a581192c562f0c5d887b9174d0d2e184834b09122ec43c28ba686972e9cbb4875327ea0d2c5d8980111e22d7c42f8bc4869739e4bce8bc283f304441a584a103f1231e38b81670f59230eb75961c8b9f18e437585cf0b9a193c4e0869a814b136427b880f2d12196c43180a501da03d400548bf81022b8c4b0425b847a03cc12d48b9895e03143a547c1818a2122352c6a50dd608c431c42a7881610c20f3c5550c6102ce18c82fb0f820a9c05981e6915f172c32d480d90d60464bb684ba8feb0c443fa865b2d12218c01a93f502b20524406814a915712ec11484e8914f494c0d1906283cf0b7c0f345018a0252542d448a180a25254211489b8762226a3dcc4f10226259a08cc7b918fa32bcb7387550f6e22843dc8c7d195e5b9c3a993f530ae32e4a4d8c6b0232525a450c3fd19991ee60a787b8803b)) (q (ReplayFast.packedGroup 6 0x199437d428fa266485c90e888724310a2e145822b051b089c575428b9d6e24ac42f8323087e0d044b28db309aa3652134cda91b4a250c5be41c98c920724bdd84d71b29099e6a28b671a7a1b5469d4263990e24ec5a1425789de19fa125c9151286233419287b50f6e4fd45be84f50495066e0cd8cd3064a244c674419b829e20f2099ccd3119e351a08fcd471a7e58946a440e5853a01e4072953481cf18849e6403b864e00ea072c0e50266452ca92829d00f2060cb9b85870b0a058c07340ef9226209a073c109023e039c23d84e309f2104441e888f292e1d8c3d4828f0516256411e8265057e03bc3f840e5a296549414e80790efa232ca3c819b13b212d425b84f92d3a0394a2b825702a20194290833706260afca0682fb2b32601cc074257858a0194290852d0cea1b620cdc29d00f2095a099d14b053a01e427e819b026654d20cdc4fd00f2066c12bc0e7023d093e27e829d067220b40999478841f4bec9a4862126b907bea4a850a81470c4c05140ad8c1a25dc0a6409b89b2114c3c2407d80ee1d0a014c20f029e026c131807d0052374c0618d4c805301f4107814f01360c6401494210142135c056809916120c9470e830304661a22056c07d041e053c18c8029284202844ad86a71ac501f6107814f03de1ba419f940d103606dc18c8029015a02cc4cb96e328a65084050860109ea01f426c824f1e3e1d4c3ac93f50fb61abc0f0817504ae16bc3ba82c7292e39fc567424f84c6083c0a781b70dd20cfc18c80ad0166265ca1080a100fa030c66a84f51e3e602c3a940c386321a9a03ec4f5041e053c374833f036e026c1318319005202b4059899701320c94181807d15fe37d467f82330686602c3da407d8136083c0a7809909ea0cfc0db86e9063200a405680b3132e508405084d70d7a1d4c3ac93f50fb601f4a4b8d3080fb0f7404d820f029e026419f81b703de1ba4a06881b042a0c6401480ad016601f4b71945328420284300842107ea0d9c0f0817504ae16bc3ba852f07a6030c7c1420f83de1ba419f940d103606dc10a809b04c60c6401480ad0166265ca1080a1030604c4107884f12b61702107c4f5027e210c4ad8830827f0cac08894970ec21d8c3aa87a91e3e0a2c42b82cd09ae04fa059c5970165082e27b8a12817b02f442341c9af5628f20a6c13102a20194418814d00ca1e9c2e080f309ea628a0a6c06510620444195869b0392053422885c109ea525c3b287630f161ea431785dd0bfa21dc444820b04d105360328111065613dcb51876710f6083c33c86810d16216c3ff82bf1dea0532107d6690e0d0726032820f057e216c418869b0222072422885c109ea525c3b1874d3082128c2d3824f0cf21a0c1af8a6b0ffd093e03281110b8213d4a4b87630f520cac12741c980ca0722127c28d059a08ee13d8818841f0194418869b06260444bab96e910ee1144b5187630f520ee4340885b0b5605360a684a283b31da446787ac839320c4467885a82f70cac3d581b12f0904c60bd84c702220cac09885a911ce13d474e413182320764107831311ce05ec2638131057e0cac18881c90ec25a8c7a18463117a2012107c17b0222131a098c131100a12ec0bd84c7119e118c27e83390476596c107423b8622239a107c8e72b7e13320e4c8e709b24fe437987551e3e05ec263832b0dc63d5c11d87970392322439241318976239c0bd84c708ba1a0c091832b1e8613c4b0297e508ca484c3b08763059a126c9fc874d10061c9c379813108d22a6c36041d982f6131c3f1832103b105ee107815100ca05ea107c8e70232083c060976b0ea64fd4280420f91ce04643f188ff0999076648984cc82f7030415c8245062621ac7ab87610a0105e6356952a82c760643358947215903860ec82d516510326089894e818f04440898cf68183053c022c0450cf2225c06480e102c61a7c06087690f96116419988f10ece5c0c31640c182c6011434f869d2f120b844cb839f057a25dc06480c1112e136434f8459018e1a4420b87f702ce099a063c69f0cf20ccc26c80f32ed661dc3a98715102a204c9fa93ed018e059c7458707082649ca0b1c89702c61eb40608897008a19e406487691eb621d49fc95cf0f99058e06480c1041e011433c8f5b10ea1d54bb580c081c3032407080c102c60824231416381920384060889702c61da4079865b0b96097422a416382c621d402286791eb5058e070831528520302070c0c90182011433c81630dd618e4348831109b2173407086f282c7225c0b182bd008a622497d935d035e06ac84d851724fd058e06084d90622032444b8065101a0c5c3ee8769095e268420240c9818201940228679112e1a64354816312420f844c484d902f2032497d4179823214c4402416387c2011414f81630d32225c14f80651312106428b867b0b6a0f3454c40c9845e1f7438b941d0ca6163435d40c180ca1a6c03288970f4e011407980c10192058c3a795bb2b4e56c40638cb1057a1b1a0b1c24f1d110326000818f053e159c063874f062a06dc15240c78386569cad8867702f2264c86d81cf233d030644b80650f4e03cc02280c1053e031c3a781672fbd031e022829f031e0c540db81df0b2e0a9406a80c71ef9030603280c10e9e0c540db88b68183225c03287a702ce03244cc925d01aa0302064c89700ca) (q (ReplayFast.packedGroup 6 0x5e4c12f82dd02ba562a087c025008a51243f840ef9146066a009c025008a004c0cd832d01de350434589011a7d03be08780ef056d043e02280251a7e13dc009819b021e25a46a4410f808a009430487f081df009402280130d6e04ca009c025008a03bc08f8025008a34fc00997b316ce149c3a993ed021e3514b0e8d3c821f011401293f51d16043c69f4013808a00943f88d3f09ba004cb108b670a4e1d4c9fa8e8b021f043c5fa80c51a79043e022802527ea3a2c05d87f109ba58845b380ef056e2b4c17281c70bf617dc3858c72802700940228d3b1a8a34f40228025066623243fc86d517ea02ec0098b6681df011401287f101de3524b158a230ea64fd4b9f810911e2350434f8489054903be0228025066613dc3f880ef1a821a7c24482a50212259c69f40ef804a01143dc8d3e818703ccbf24097949e1b7a022c14f012e1d8402288970186066a022c04504ca03cc17d86e32ed65db432d87530eae0adc3cf80ef021e066c15e826501e6626c0e191bb2b6249fa087c04504ca0bec371976b0ea65db415b87570f3e03bc26c89790bd903be184813d12ee0c540cd823d04b605944a681e1023606c4ae18180812f1d54077826501e65dacc3584a309ae025a077c755008a183444b814d1ea6209a061c33f292d0116022819b0656044403284a302620c7406184110136233c27b8181056e3a7419b80ee818701140cd832b00ca128c26c83390186597c405987701df246413240c38672019425182b72eda09941898353008a066c08880ef29f2030c12795030bda16d42ff40ef822e16d491f40c38246125491d404580ca128c26c8131063a01140c0832f01361044a4d880b30ee3d0c42e8264812f61d416b4025821e009404b81390186301c3c38d928187030c07794490365072618f89128367030cbd98025012e0c940d98b33179e302c11889528367030cbd9802504c600941158325049607e421f8951062e066a09cc10f01ea365406197b3012e2dfc60587fd1b3d043e1818025012e043c4b88b33064a08ac1a487b70eaa113c07a8b7e821f030cb0f80ee8187009408780c3130a21bc3de89148187030c012860d012e06ca087c025012e04e460a40c3804a183408783230392240c20d80c28393009409cc7871b51043e0128097182a2424604891501bf0c9448187b50f6e4fd410e40258392009406f809701de217ca038303021e10fc0bf8daa821f13ec24482d50515037e0e48097021e037a012c1c9012e043c01280df982e36d4191843e804b09a40e480ef064a3adc249949b0606066c1a187b70eaa0a3425284c901be17647ea813905c20284012948a851b0d044b2426984d20adc0e48325051a10fc6d9428d8392025c2688b7f1816170c6cf426983920c0c04b841b136a36545728db318161ec41a241c9812e072413482fd051a304217ec2fd012e305415b8325300a302a17ec2fd0646088c1138aef056e0c04c028b7e86030adc07785f909b20c0c1a08ab90602066cb4d868f0f6d0c061ac86a285fb025c08782fc84d3025c087826905fb305c1138af084d303bc13481c9012e217c181819b05fa3054605896f11ae2f3c606848906d50bf611380ef10be066c181830109120bf2180c0ef10be066c27d82d505160bf657288d72dce1d4c9fa94951b410a2e34b8a2908fd09a60e48dc3060a36bc077810f1b8a217c0cd80971822235c6dc84890515072604b810f01de09a4064962b1822371408c822310be2e0cbd9819b03925832134c097021e03bcb0f826903360bf45c38223182d0bf675b949b092509a604b80df0602088c13d8c0a81bf03bcb0f830304f62dfa04bc09705fa08c412580ef14ee0c9404b83010386244caee831703361bdc06f84f504d251246434317a93636aa17ec0ef049629dc19282fc85ff1d5418b424b821e0c944898db48187092c5c14097821e03bc04b8b870186587c6e340c3864a043c06182ff1921025e07780972c3e51245a189290f6e1d54bb48b7e812f025c18bc7b710b1025e3aa8097170a00a464797691b65025e3aa80ef14ee025c5c180292ed6323204bc317064a025a18bd3f9049600a44c2841b1909087627a8325043a4a7a087c4f7021e03bcb0f832706820c0c1218b7f07fa3d9cb9787b512da4fd4093929f020217646cf840d23a9043e18b830509ee03bc08784f92e76066c19082b709121a7c16a85bf08fd0c86193891313b600d218bc327122636ca17ec9131b5d03be03284a3060a0c5c41380ef05fa104403284a314560c94c0282b681df066c19080ee867f13d41c84317abba202a17ec32701dd0bee03284a2856f0adc17d814f1a8d0bee1378db085cb08643178191131a16ca133d61f029e032413342e1990a5da46ca410f86660c0c48995dd1b5500d61828327068e1ed49f6964309ee4fd494f8a130f6e4fe43aa96c9172a500c78f85470c9600d4082810f0216025433e85b9131d0b5625484b0854b13e444042058226044456540c98c5a0324032419981e62552064c63121a60a9436982d509ba511c16e82df0d8a1f7cb0085ab0a220814a3d8f9d0c125604b15961f2b4e1774080812325e60b84064851312d606640ce88f881932bf42b4917d022604440648cdb16b624945f542e1ac5604042ec941122f90b5631886d121a50b361f883ef237d0ac68698064854b) (ReplayFast.packedGroup 6 0x30e19780c285db42ec9da83a327250b6e36884de84fb486c99d846126a1052e2ce836c81f32a4c064c5c70d22233c36440ad85b609f2001ca5d0192246415f814f015a0c5417495e307ce25dcaea8a7d01f2524c00180a101aa052c17686910cde3c7a176c13d2125052e3648843143e04f429f83eb2181032618a891905d2578c0a780ad057e0b9c18f82ed05d603244bb8a5d09c203e403586310c5a1b4413e809d01d6038cb6484c30ea6138c9fa814b292e1f0428542db81c65672120c13d105108fe2438e788403080411f824105b50f5e20b8aad08a90f4ea6e88e8837f18f40df43d19b0e04645258e4a8773389453b8c3287430c640f2408d874202321dac3a10b250ece1d0843087630e8421c43af874210da1b8c3a106e10dbe1d0836e871b0e841c6438b87420e2a1c3c3a1070d0e261d0838881130e8421740138112004a1d6c3b300250eae21280128753107400943a78762004a1d2c3af00250216042801287470eb400943918756004a1c2c3a900250df61d3801286d70e9400943698746004a1afc3b500250cb618497a685fb0cb49cb424f849e0bf21acc3af12e50d46a8b8a26869300cc44d4207844a081a0c3c57b030d0d162aa837c8653512403241ed865207b21a1c4ef0f5d0cae167876e859b474416690de86035694c3881f085232e8c7178e291ad6166c6fe427391865daa0cad6c91c9905161b086b28117010c68f81451af1010e045848909fa144404585c9091213f434b84a9140211ec03d946b01161a5c0ca8ef510be010c45e82c084631e3414a41ebabda13ca0e9d4950a0e080c3a4414186221b8c0a0880e82ff04bc06680fe82574bc497b861b25e9010e021808b917a0542021c4fd0d2e217c24480430e561442021c69709120dacb2f82e705ba172404580430dbd022e0ca85750b6219a431140438d2e0dac19586d904e65984b1582bb09fa010c28882a509b60424a7c950f03e2020406a81e30116234449e408b81160a441808d3101ea04aa045c233046208ac54f4043857622f4021848902fe019418887f2808722f40a882bb117a58acb30808b03a6010a045d62b057622f402181eb0d2e22f419586d904e658ac02183112cc20aec27e87d301162574152810929f2543c0f8808101aa04ac0f180f516da35bc6ae86d51a9d022e009808b105233646b789230452163c95c432bacc217240ca857510c107ae45e8ac715ae25a427a8ad482ff122441b827b10410516098814503d60fdc33c832b023200a40bf432b82220d0a0a2c303028a5b9c5868303028a5b9c61d822712790516088832b0ea61d549fa87b7292e051427a95a3068a30ba180c30116190d0e1f48499118905fe195817f167a30ec55a822d087d05fe181813102220cacb3083f7069619e41a1822d02fe10fc7144343960e2c5458684f508510a461a18c57052213d4617434382220d0c1118939174d0d0e181832b2efa10fc3da93f512690cfe079811107d21264c5141d983b210ecbb6876883b313dc0ec88352eda211a0ecc63703b10cb691a846127890c860e6854b03e608d43c8878f10764ff428a431d8a0e178c3484317a53242440d492f08603089c1198c3a8023004400c809285fb4d5c9a1861925e90beeb37946285cb252c90d42e1888207c216bc4971cee019208fc3d1023d06060c0801285a722fc00940cd803e006406642b7829e0192146c4972c4107c60f883d900250a2e906922f0c3248da134c8f7099608cc28942678856004a127c267049e4bc2133c6210c2e4d1a132c1131af1097e47d8d6e84bb2c544978ada84b70fbcb45424f8c2a4be210ec0df1071051e10e84a0827f0e1400940fd8e1e18dc36440bd849e096c45e80bd0ee203f4331813e81fb02f445e8771095e03f43ee893b0e96030409fc84712d21f3207ec183117a1dc419c806512ee5aac423825d027e0284a1c40bd917a097c06086951122048c0a3954b2a6a5aa400c800d01fa02f418a81b72ef20784bb0810e817b610c3b882650c6e02f2132c0f322ed051e45e825f018222443b884d92ed618dc74e875305a64fd4bd4814711c602f212fc8bd0672097c44881232d56099442487710c6d099611491fb030a142c27a8263865e3a7212fd4ef0cc624444f8425b849e1eb426c825b0182526c274864d100d096e12784ad09ea1eb431b8834849f0ce448c8897049720d425684f512d2207210ec5c1127621da0fcc76901e60cac0888a6130f5079e0d486ea839f5db443b41c781e603d45a441b38ce2144c07091b883633a440d890f5039a44520d8c1cb039e4a4a0cdd76d095d06064af9667211a0eac99541638b3a45ba0aec751155a210a092c125013104f6045801282730f5c0b180128267079c1bf411fb142004a08dc07b0e85045e485910907d6442a087c3d30a5e004a07dc369002503be234849f08cd011620f8294804b13dc2f296450e1a089443c878b11d5004e01280450fe2004c6a580fb10be066c69f80ef1a9225a427a8d3c81f70094022811f01df03bc01280450fe234fc0878c7301f6099c15b40fb804a01140098d4b1146056c0cd949b1a8103be01280450fe2004c6a58eb7008a009469f87f10026352c0878c7314461d5c3fd80fb087a3504244949b01de0ada07dc025008a043c63980fb09a61fc40098d4b120e227c32482b72c16))))) (q (q (q (ReplayFast.packedGroup 6 0x25c02280ef062a293417782e90b7a19141a9859100421b4c32340efab4e03ba022c15d0c62524c0f58003057e0c4c48c82e703b2011416d867903aa1dcc24094f92e85025e0ae86310b3e1694a4981bb0cc2000c15f83131232008417384df05b6058c362809727b106ee3bf82d101df18340a681eb040603bc20b87512f821f72077c0ef0e96211c2f481ba81df0c2c0b380ee83d705740f58a5d02a107ae0a8815d29260f84060860d029a080c188824103d5080e3648691091e1c3a0f5c823102e5f043e641d3860a082a0ddc7692d46211a092c0650249011602281eb040606ec7ea87530f12074a022c8830e921bac088804483d707acba3850484071d843b287550f163f54101864e83b31d44424850b0afa1b220ddc84f02220a520aec0c3049a0574415843b03761d8411c41bb82a218340a6875527f23c7ca0e80a10ed20c4c0ec81e5229a06ea0ecc4170bd60f5a0aec24d0c1a05340ec824d0c1a05340ae827705b217ac43a8ed08bd713643aa93f91e3e2e54050840714fe07442ce926e85b31c5c467875084ef0934306814d02ba054418982092bc606ee0dd82d90c5905760a8815d0412109413b812d119e12b20aec15d119e213455687168bb317bc2f5865c849b01940618151018217dc0a8824d05720c4c1228f570e060544126824506260ae40618f570ec20304450424d8bb20194061824d00ca17b40a845d980ca054406081cf018617643b445f788a221dc09685c08beb525402845ed8182073c2ecc12d033517263a495ed0ea10ed63f683b48b8722443dd45bfa1964eec1c8939e8b7306dc3ec89970b2d0fd67d9863087170fd41c5443d887a21122d8c4451d2916a65618b292f3a2c3a297c6070a5d13f6315887d0c1513362668e9289230ccc355448f89ee18da21bc4db07960f3428880d509661e8a0bdc17b0ea50886110870e884b212427488cf08450d5e37688490e965f04211434da8b617fa13bc50b025a20aa077c4232eba2122061c2770186243c0a840c381861094448812301de124490d40ef84ee224c0a840c384ee030c15f81508187054413b834d0186109448784911122048c18898af241a48bc2cd848f10962074390882304424a14341881f0ec617f44019237081203ba13bc151084a030c377843704ee0d5a21bc6c7092210da1abc425020206644488123230506961b181a4869b05441a684fd084a224406183391232066450c434d89fa10940918891018612440a8834d06720c44c57881f1046166cb55835689fb13f406186ef084a12440a8890f12ad13f64bb81508187109444680650ffe18340a687f3121e03043d382770186073a212c60d084a526c0a6442582a213f4b29949b0622166c2d48425103e162c09e94950ec6208c088951e8b5313f475d948c8b371b2413d86568a4f0ec4429836e89c7138c29343fb882e1a440b3876885370fec14d4593806206a4046458f8d4a04c20f3c1cb03cd0df6309837c8b0b0fc41b6c1d106d912a625490ba86fb0df497e40c5818a358a2b8cbc30ca22f022b3c25302050ff62b883fc8a6301a453945278a4e4dca254c4a926e914be00e932686fb42041be93028a4f4e441be90b88a3300141f8887e8a2f17cc1fb95428a2b0e9c865436d86da2da2280c4e30c3e184497f83a7210d138e271836907224292271d36b074e42c224ac495123913866b580990cb231e226ec11119b5135627a8b950ebe525a268cdd31712250c6a6428185020b22266cfed06be400a263d81513f112ee9bc90bd075a4ee225bd38507de4de225ad051070a412a258c4b509620e9c1d29094896b4cb484883ad268512c6846835f266112be84d9337074e4d22254c37d074e4e4a253c6d70cbd12962528369072242a2252d0b3074e4db2251c4f92a96276474a449b89364d1224fc3a726f9126e84b83a726651266b379500892b24bc58a447f9b1211ee6c38d6f0f2a35e212dc4e5022f242c12d811688db2db45b7879516e911a62b0818b06f21484234846d0e5a23da236c267217a04a41d192332762512c9ca4469a8f6158439688f704ce4ee2233c4a709521224b0b4465a7624dfc1d383a506d2430c9e3839b2731115625384a908a9118e2e0812d08a1025e25384a9012d1156a6b847a8883576442c4439ac4a207a20fc111083e03d4411441f822201941968891083e211cbb6850b106a09cc021882a883f196c2e687510b96210c05b96c90ea64fd48a681ef83de2122196c111106107fe032819903fe1b1c080867123c907fe0328199065a07fc3d388471ea61d4c9fa841f2d461f2c021886483ff0664032832d02625e74418830911ae42143ff87530eba010c9f6886f08a25d940ff432d8262206441187cd09b2196c11e832d0b9617340b2882531161c820cdc4ad0336170221bc671033204048ec4431a6024c241be908a81cf187c073430b84420c2a217c2dd2a7910ae204840b22c50c2e0b3926e83db08f418581ec8853187c1a443af8ad6102430c83ae836704040d9435b86b64eba212c3110481107e9428846883b1e042fa8354883310646ae41cf89d2073c3a5441981f63532208c5792acd0ebe1d7838a8713018c20583f50711101616a8e94875f52e41d743fd802a0a2442a43f5a9720eca1f3c00d06fd0f6606f8dc886db21643db87552dce2e2a118c231040d) (ReplayFast.packedGroup 6 0x7400196410261014601280bd003a000c098806500e60144b20885a80a302f40018131101e218c3c4807313ce05a40b581550b9a0c3400e832f0282189432d85df0bc203ac100964102ca014401288c7014620d2039c0bd023a000c098880f10c61e24103850680a302f444680030262019404c88d50b9a4c92012c0bd111a000c098802509d603bc0218809022608c42844025817a000c0988065004a21dc2e6805108460c3c00181310b9a0292028c06510ee0ce448c8b270e95009605e8003026208940128339008624642e189f100e605148ae91ad01e622e2012c0bd061a000c098893b004a13642298050804b000c0988065028e114407c8335057a044c012869f0ffd02f6441874900ca1d3ca4a88510ec1025e30a932680af1d2c13984f2808b59142fa401d803a15ec0a8804500ae030415e988d032e586c44b81030a99015e0228151003a570419b8919003a15eca9a809700f2015c02286b702a2000c098806502062624b60822f083e1d3c05e8286812f0074ae0804502a20c5452e9778808b00742bd80030b5e061c0a8813100ca011418a976f03c206dc06895c10d26073caa1891f03350116001801d0af616bc2aa853d0b6a061c0988065008a49bc9929301111600fc1f2836f26261f1430887eb264e0ecc0f4849d285a552ca4d955c808b00742bd81510006061c04b94790b5e155409880650fea030c3498057008a222c20f9240808b019420380a1008a5a241969240808b000c09880450c3e06f2061c065058a03040e74097800604c497d935f0c3e4d2200ec151012e007406180d501fa0afc29a81e281fb0074061831501aa03f40ef82e906a503f606180970a6a03f4174891881fb030c00e831501aa079204bc01d01860354bb780d3000652b42d78577012e0864032815102c2246c0e740978006007406180d52ede16bc29580d3295a08642da83cd01fa267404b40fd800604c444881230515025e0b08424803b030c04b959b000616d41e283cb003a03f4937401d803a030c04b814d0246117400185b5078a566c09887f5000604c40ae861f063601120aed2e9273e4abc0ce857300d23f0c3e8838c829b030c04b80030b6a0f2c00e959b029a623c00180651116057490191f5033a262a0aec003083e04c20a6c0c3012e000c2da83cd07960f1400e813100ca0534445841f241d053652c8a3508fa224490640fd8006019498092bd264a4c4c984888b0312101c067849c803b030c04b959b000600742da83c5079a0544001813100ca030449681cf0fea053407e84810d5214ba0a6c113241903f600181310e2a2054bf687ca803b025c0848151000604c403280c1112e073c00e949b03361dc408e832f04623a743ee401d800604c4297801d044a268a04bc0970006054497d82bd057e07fa04bc1510d6e030cacd8003026201943fa80970c260114117874f110602f4060841f1345025e0a880970cc6010c44881232481025e00181310fea025c117841711060cdc060841f02b9025e032869b0d22025c53a40ef80060e7409840c382a2000c0988065018603bc0a680c1083e057407e84510086170c091920720b2068c34d40fd818603bc0a680c1000604c420f815d01fa058c415416786221b8c11e817b2ed5058e48c81f881fb030435b80030262010c05e89190ee203f20aec6ff000604c403283332d265cfc0fa87610ece4fe443d85c1101e0dca0a6c0c302ba053207cc0030262019407c415d8cc60af4001801d26c1053606180ef00ca053402185c31122048c79b8919240e41640d1870f0dda1b240f6869a829b030c07781470006246400e86070a5e4bac86681a3040503be1a7833706720cd40774147800604c4032832d01f31144179887681df2a4c3768003026200743038161019a5be420f92428187030c0778339066a03e208ec003026201940a340ef818603bc00180650d36171cbb6870f06261a4c064811d1e56154cb9a85cf11e9047600196ba81df2a4c061c003026201941a780c3038a155ca5696bb023a03bc44b81cf045214ba08ec0030aae16bc29694ad00ca17c42db80d10b3a101c445894081df1094001813104524af499385e503ad030e1a78003018603bc15c80c92d76155c022968921964abc99280a12ede079a077c065033603bc37680c1058903be06194950ec21d54b6480f30e1d030e032869a812f000c18e8130808b019434d80030262172c2e6864f31161baa001c151018618b40ae81eb0c1a17740228097029a224400182bf01de0d5c1978163023a1f2cbe08884823b13bc08e8e9d108d04760c2811c82c71da422c8e9c823b5364b8e40ef8d921a4437e85390e29000e0ae8045012e048c44880ef00060c4c48c82e70c6216ac16d8163060248ac9178369244903be077831506a60ba4526863081df183404b814d040607acb0085dd01de171204bc15d008a07ac19a89772f120af444b8097023a53f40848361028a0fd40dd81d50d96059a0eac1eb00ca171434d87150dda1c3c26c864c837707ac032874f11061f7422c826282cf4bcc03281bb01e6461c1fd816706661164c3d869a837707ac110874a823b0cd4bc482bd012e1a7444b93d7311a0aac081889d05c9025e16f850312220aba022c1eb02ba011419a9789057a1a7c16f8503055e04749eb40458bba057431885a50b3e)) (q (ReplayFast.packedGroup 6 0x415c23893d508d603f408e845d1d36162480f9537206a516c01b9077142a00543bb943d02de094c11290c928020bea112c6b9044908e61af93ba84130e641cb852107cd080625a904c83ef0f241a294b30a4254ac0ebc63103ae004a0b3c1670c0505a61d183852099004e0b480d503ee043c2ae801283ef1554169401382d2034406a942d0402004c1c88385218d004e307929905da42f409e8013074645ac98681f727650806307816d21564a6417693032722459c09e801303ef07dc3e3416da73a0d7c8594169a85a05a420383670aaa15642ae841b0c1e08241188201273e4e7498493a1252e445c0d5816c8403183c1c28201279a4c8c95681cd173908c615892990a6e4efc2b88ba684030e1410042098c1e019403b80fd041606c43948385027e382c100c409279d04fe09f8e01087a358a0b4c07701960194a16823101fa05a40f182010aaa263436b825b041215a40088eab094e08e426883ab269108e613382cd0a6e071a100c1e300ee183c2728201041505a6032942d28ca155c087860f01a62604272821902c205a2118c065285a16d4307823128ca156c08782b101a6260410c8161124e2ffc62a8c59006a315a118d42d0b6a183c0f184e500ca135c1008ba716e62f1407a89b2840306c439480a906d20e141c890330316444203bc465040201dc06a821dad0a05120fec8f11b1d079e16489f9058d062603281891c96398c4fd8d86831301940c482fd06b6188428e41899c1a298c6bd8e51043a2c5a042cc4517f608cc558407788ca01dc06b8231009a019410083f929220fcc1bf92a10a4204e4266946328b60e5ca8d807b001211dc172808500860b2426382c6810b01dc23280d7009a4a8409c837f0a42518ca8d807b040252441f9852328b60e5c1fc84cd0462002423b8085210602dc032942d0c1e08648a78220810b019416b818902ba13f416381fd2d9e079a03bd0c3010a0d7c09e80d1047601dcac284652922516c3b993152786447c96e929b039608e2042c13d010a034411d9585261644649d5945b25aa0be49d4423ba7320e449d842398c3215b2118c0c92a2d089631a83fc840f15440e58206831b042c0ab871f0ef604440c6419f87d60c82062d817018a067a110cbff0e0a2cf20b4cbff18b230bc62289751875059e0b381692a99085691483692465068604097a106be0682105c0fd0695082628084a909c614041be420787da2842101c09916ea2ab46ab4201a8f60de40c5837b0a423b7c09c41ff81920ffc25980e683f300840a9840e83df1c643bb818c83db047425580e683d7214c7e34137819204dca0f41e784fe16a20f2ca5b2e6d0786c03953e800710dc00141d98946000a0ebc517000507562338002839f1014001414b8296000a0ddc41d000506d611f800283370f4c00141998772000a0c4c9f70005061616a800283070a94001417b8c12000a0b5c401000505a61fb800282cf17cc001416591d2000a0b1d58b00050576495800282a3217c001414f9162000a0a6cafb0005052675b8002828f621c00141459e96000a0a0cf4d000504c6a6e8002824b1e8c001411d89f2000a07ec489000503e6243800281e7123400140ef89f6000a073c5110005032e28780028193136c00140c391a2039c4dd93b881830b1c10740bd8a1a000a051c0d5010f000c2c084db1292008203ec003142e16c2039c219016e514c0da833b2a6901960a7800280af10242b5838a80a3000c26d85750d6901167528002804b01c43a1401d842e01f410a400382a2000c0608337003a01440128065008a1e9c22888312d2608f40c187a4808b054400180c1066e0074028802504121da40b3882a80070074028800302620194022842300ae21da022c04500ca00742314045803a014401281c3000604c4039801d000604c4bb5875327ea4fb402240738fc21e143b4401d810e0074021802500e625dc028806501321e9c52587fe810f021c00e80430146292c47f884a81470094039801d12ee010c0288124810f0074021802500e625dc02887bf13f61f2a00ec051003a000c0988065020219c4363819923be46ac31091d280e701440398065010e01cc02882c480e7007400181310086224409180c3247e1884919405182a2225c0398051000604c403280bd0196032411480a31155032e001813100ca1634125885a8193007499140bd80ca1a6c188859a80e701cc15f80bd0246010c0288025028e32243b0823903dd02f601283192f1101ce44b80030262107c0399233014b18849094073803a48fa028c0250052000c0a88a5d0262030420f8337036e007402880cb2dc65c8482c9213247e06bc0644051804a054419b81b70b2e29c2012c02502a203040328051094220c4186823a80a30294b12858b02a2029401280c100a22e5443193f50b9201cc05e40a5804a054406080a500a2019442d84ad09aa20d2052c0a5004a054406080c3000604c420f805100ca298444781490ec21d9c9fc887b172a1704b0e84508187010c2e140a580a2009400181310b1e03040528b9510c64fd42e4822f0a0e02f6af686c8814b000c0988065094208bc34d405180ca00944468051013212842e080c1061a13d441894970ec21d54842881880a3000c09885cd28c20094446873b01821d444b48720804b009402884e900ca028e21c887680e7) (q (ReplayFast.packedGroup 6 0x30c12f80f523aa438c8f091ad20a6478c1a4802d00564714c6391ca803f03cc2498361003e031cc22401f81e60004091824506c201ec0bb94e3003e031c05c828d03b602cc14c9821300e0e7a063c0b702f90136079849308e6043c02681d706fd02d6204841322bd02b607c955c809302740328048813b03bc0b5832900b1012609780ef0c62169c0dd9493058e18b42d0820907c257040568091089a53e406b8a07016a012404e82e5036603e406582f12e3609e4171949e815b03bc31885a70376524c16385a1041214cc30680ad024603e412d85290886011409883c5265e4d348498349268102b609780ef0c62169c0dd9493058e168410485330c1a02b429d80c700060f141e58116818f18c42d385a1041214cc05681630c8614ec09780ef0376524c16383e12b821ba406b81830702031c90f9209243248542149054818f0e0416380c7040a281c29f8a1f02fa076c0ee83eb13c1060e30681be815b04bc07786310b4e06eca4982c70c5a168410483e12b821ba430682e705ba0bac384818301f201641e680ad01ae18fc06584c3013a06fe1f280b702fa281c102921f23fa48248f583212265060e09780ef0c62169c0dd9493058e18b42d0860d02ba060c1c081bf1442045e06a8269022e031a0dfc39f004a546c172412f81de18c42d381bb29260b1c2d083e1037e058c17382dd05d205fc09780cd2df20a1c13b81832ac90a1e02c87a12e4d06fe1f0812f0c62168410486a1099e18b42d385330c8606fc1f0827700b205fcc10427782ba034c5104269a42a43a490c92170f9e44ca133c333084e23c2126c57b2ede16ca0f0c0f30932049c0f042098c6218b42d38a8082d34e949e0839121a104fe9ca939d074a4db207ec5630b2a52f400a40f3827e1b5c07980fd02d2093413393b9217a0eb4104937884cf0984104820a84c30e9c1d290c6841742a41af938282d304fc07986d702da1b3c0fb822c827f05a409f840701aa03f4079820b30e204fc169420b81e604fc25880fd1166082a0b4c16901e604fc13084b084cb044c0888d1e82d303cc07e987102d109860b4824d81fa22ca0d8d233074a48fa0b4c13f01e605a410a820b0d9605a409f80f301fa0934132826105a602040d882b306064cd495f8829051234420d8c0f3027e03f4169898108f2129c4b581b084c31b2c09f826084cb03f4089824d04161b2c368816901e609940a885030df20c0c13380fb1bd25b9c3a9879b08b5099e6eb8e2d0d1a4d22132c0c701f604446884261a66a1184995424d8226082c36586d102d2019407980fd09ba35446b582b30a0603ec07a86f91afa3d4c3ab87fb08ae1384b0a87c32a363ab2105c0f3027e08b20d8d1b3235e0da48d84169827e03cc16980fd01e6565a09fc0f304c204fc0c5947b306a1c6c2348168827f04fc126826101e604cc023816c827f093413080f329220d9c03282652966004cc4580d501860544079820b011604fc0d84265849a0984079816c849b54841a2824d0a99098e224953684c303f40798208842b0854916424d81fa0d8407992a1049902b6ba080ac84b7047407c80e68403096c100933906be4cf2100c3a307224d0a0b4c20102d247241c891ce82d308040b4835f238d075e23a81d6849b0984c60957302d908b6126822c84c36304130824d849a0da41d2939c84c36304116d379045a4ee20b6c26302da09841c890c684c74ee49ca83a3217909861c2816c84b742448478385212909369bc824ba6da0e149c1424187de0db2116c36b2729071e146809882570164252810100ca53ec164854c81c3124c02cc0f3048200f41e6805901c20adc164812b0c3a187c9a140e18ce203840e3861b0c3a4c420e3d3210c3e4eda070c06501c20b2450682330255016601e83c9079a03cc06a8065080e0b24318825a807b090407c80f3007a01940e3811911ee097c269830907d23f74414805904ca1d5c3aa879f0f6e0f44bbe865504c206a401841c7820201940e3861f04d247520e3c06501e65f2a018c0311cfa1db42c9403d807a092c12080f300ca040431882c9078e0f040e391b3265a4ce4017854900ba08b41b787c90e72023418b877f0ac108b608091b3022e5dd418b8512838f18c4080860d069246bc99584cb00ba071c08b97750a2606a493841c7805e18341d887ef0e720234116856105a2071a01ec60d048203cc03281010c620b241e39047212200f4846424b82021834120824b208a46941a491a1078e18c2125c60d048203cc31883c7049609341a4806505924bc2126d2ed00ca0b22125d08120fe00f61f58549007a149a120d35f00ca03cc164423d8c420d6211dd4f11129005e00b85be806f005c01b90b121720e148624037806e0d7c1c8939a806f4ecc1d19390802f005c28a93ba802f005c01b824b0476516c11e824125ca09340d1931e849b516c972901f00ee63047d5923d27aa00543bb943d0412047423581292a6e52448ee9125254e3edc016853d0a4205bc2b39462848308e411ec03704764e04a079227047a04a48e1423d806e10449c04017806e092c11d88db270261c43b9801726e6127c11e83e30b760902125d00d1f8a15542194241a6e6127c24d86d7047f18b42da423da03e032c237423b806e429486282398aaa0f9c3b940378472429403b88db04125244832854508e6) (ReplayFast.packedGroup 6 0x16d2037c5a10b4e0662009c0970036008403780f301f20194318807d296652440fb80132a86462c52b896280fb03e4116406f823a051200dc097311e019400d83c90311006e037988f0036019403b83752926054c16380d3034901bec47801b0f3a1674023809711a601bc24580928037027c032988f0042025c069818907920dd400d807d043206940bb81bf088a07620dfc123049e0994147920882ef034c0108097311e01940c4807d04320dd40d283c901aa1df40728481058e05dc16e82e90c0a077c0df4177813e006c1e4817728a606fe30786730695069610c833b04350626069804700ee024c07994012a3601bca48842f0502234a051cd7904de38a203ec07d311e027c00d833b02ee0f241ba8097014621ca03ec0c90042623c023809f07920dd400d808f026a0aa403e8065012e44b4b8b8123034a0b1c469859d051a19b42eb8188834b03240d284b921f106960648021311e011c04f83c906ea006c0478135055201f40919717225a019404b81bf034a5d820dfc12311a60b040d2c24713be03a203ec11d088a01f4b3e80450b22509a0bbc0012ec250342ce411b82261372060c0f3058e048c06a80d30182099413440c5813203146b58d7104aa35d2062c7412c4a1d4c6bd93f503f902be18883030131025e1a2988e8043025c0628375015e046c0bb81a500420f7c0c183bb01920dd41bb81bf2aba2dec04f81d6837f060cc0841a5812e02bc08d80c50306161c2ff417d8192096a08dc3bd078207fa062c407015f02bc0ed8630815f025c0ed80d5037e025c0bb80b703b6019406a80c903e2147c1ba83f9015e075caae905b02fa03440628221043215fc08d874305ee06944cb8264833303240cc41db812e0f041de814683af0474b9b8393059e20420d9c0c9313a00820bbc177012e06cc0c180610bfd05de04b81b3080e05dc1e181bf81f255742ff41b3819215e41de855703334f6401040978332635c04b834c8333025ca2d867a812f516cc38839b0af2047404b85570389025e04b85b2830701c4abc417d928a416c1b18621114d04d609a86e082ef03540f8416382c6417493781af24ed058e0b19095035641f20b1c1a92ee5056e09c80f9040103ee7b587b527da139427b973b2e5e5d142f384d128be33ca054d61d1a99025e079814480774c4c04b9322802f1494b9e400580ca00140548d6900760c0c0d9832502b6381c0b185ad2dce03d4414843f1c4a38443ab8081051a049c3a380f90f3e005c5d08ca90c925992054c03b0152049c0ad804903661adc249949b08360f84be780fb1462060c0bb827b172e088c16392fa82ef340cc028d0c8153056c02481b30d6e124ca4d803b08360f8408082c302ee335c6818b5717ce03d40544177867e31d44708c9e8153088c8cf403b836602a4b12803b155a372201dc177007602a402481b32c4a5db4181815b0d6e2e5c2498c9f29361a3cbb38d0282ef06cc0549625000a381a054c03b000a02a46ea8e25051a07745d040a980760014054819906463a8a01dc0051ad200ec0548d66807700146b4804903661bbc01d8d5c81f7526c6ae827b19ad02a61f08049051a125c0d986b701f635345fb84ff0ea60cbc9fa8f431abe526c264897d1aba040416180a881f701240ad81b30d6e124c146830303660f8402484970d6e526c264897d1462040416180fb1b9209ec67940fb81522e5c5078c28815303ec07a91ae800b05dc002815b03661adc07c80650152049c3a3966f2a0218c2054c6e517220c9c18183470f6a244c0ac80351c09001600280a900ca3572054c005015206ccb1280651acd00ee07a86b70ca2573c48288690ff6115c1d29349277e57848ea4005864e244c19381b30152056c7028dc9138e001428c803b10fe37f45cb83ef01f20d449bc40a9892e0a340bb825b056e1cb4054832702fa37247b38b9682fb0a3424b817704b60adc3968243015310646ae8b6b1a9a03d405491c5085a444a0bbc1b300ca05dc181825704de37f20bbcd5d0ba2357a0adc1b300ee01240df836703ae056c16b817702fa38146e4806527622e443f488d882fb06cc03b8049037e0d9c0ad82d702ee01941218b9082ef381c712865110023d4a0adc077009206cc0ed817702b638420bbc17d00ca05dc14681d71abe372c5cc81dd864a3d9a0edc32902ef01dc02481b300ca05da0ebc06503ad056e703815b1951075e03b80c904b601240d986b702ee049c1649352837f051c0328077009206140d981bf023a0b5c5c883250606244c1a389fd1c0d06fe0df806500ee01240d98d5f1b960c940bb8f67051a2e620dfc06500ee01240be8d690b5a381a0bec1b3138e019403b804902fa06ce0d981bb81e6524c03b41b3836601946b241b38366388c1f08c310646380c0dd88e11a1506eea4d8141121a38320d9c3411c06090c6b2418398666014614417782ee286c7088d5f006a383a0bbc17702fb09546b4417784aa27ec7124163864a6014703412f9ca6090c6bd4117892601da077c24122260da488b40c7a7764e7c1b49384817335a45bc8d8b0daa356a059d3f527da3d0cb218d7e80f738ec4898d8a809b0f7427a8415116a1f92018c25100624a92015c02b01f24a8c026402b81e600ac1e38492809b03e4026402b80ca03cc19486310c76030c24a401f80ca0d8400f949d0c62)))) (q (q (ReplayFast.packedGroup 6 0x960be81f1004a0f3a02bc057247e43ac11e921280df102c1c5405781aa015a030c0572426018403b80d521d601bc1e2823d247d01be02b80d521d60fb4069913500ca484c91687cf081601a62738d4c80c3015c1b3806103620e6c10a4061a4260f0c1e6922d247e221c310913506b2033c8754057a0b2484c02ac4292481003e02a83bb07920f1c82c80bd245a48fc79a8f39001e54dc8759241107e484a007c3c7247e0eec916805507ca48cc1e4905900ba01848c1802f00ae111c007808d0e6a1fac05283b080af12e41e3923f077648b42b2805507ca48cc1e4905900ba015c92180bd019603e479a86410892491c2968533293e059c922860d0a821ae41da83b080ab0f2482c83bb245a0f1c91f8055246501861dd922d078e48fc91992410c3613048fc899524450156a6391f9014a130200cc113003101466708d7112fe0262027d3bb273e0e149e6403fa3fe04a48ca403baa4e1f4429840218376045a00cd81d076e363a00bc013002e14b42928019004200ec03083770b3a5d8401f8197043e210201fc1390026092418c85330a5a149401f8e7f00d20cac03a821100e500fe16389872ae22a0c25e86468077043c05682e08043004c00b863a8033004c00b85fe802700ec009800f004204e400c803f009e54943ad81012a360aec198404f801e4d4a01fc013001e008401d811f0272155400c85a300aa02dc0d94019807e003c01d80130042047c1bb81390aaa019406496d100320144037859d009e02dc8a680d7019a096cac8875a80df004c00780210272047c2aa803f2da2071202ac59d038900fe007803f00ed01461648fb3140d00fe00794930026008409c85a1023e15540d983f903f200fc09394c5016e052c028951b1d5a0712028c13904fe0714a92875a807f004c0109493001e04e408f855506ee0f5403282c90b4206cc1fc81f9140e0404b0d82e4807701dc007c0130042003c087800f0c62003c009863b017a006c079806500320b2407c800f002600042ce80b7229a035c0668449026e39d42ff401b801e004c010816c801f019401f803b01e6004c010800f0aea54c4169400f807e00ec07980512a6215dc2bd92a1001e548495181e10036004c50382c705920a04c07981503f6085c76a80d680a300fc01d8145023a001400d80f3002600840288a3503020b1c14f952509090146218836500a20e441d381a325990146028905f033a41ba028c40906d2429a01fc01b0026071407985b500ca006416482c701f222a400d8013053e5b4414b86bf007e296405780a100aa0504028405581e61c4c0de80c500aa5774051405584664c9c30893248037006c009802100765244169403f81e61ac201dc3c700dd006e07988a9030e0084009810f228a08ec0e24019807e006c009802107ca006401d80550322063c09a80692da2061c1ba98910112020c05a403b802600841f2803b0b02063c09a8069007607a452a8187078e6244042808983524a642149270810b49bc8aa92f125de4bb40f582a680d3043c46e816280ab0cecb678a070f32085c2ab857705ed0066009801900aa00fc01083e500d21a1402e80b480d31a1403480848033004c01080892da2061c7568019001a02c42aa83170256047a05ad2ef25e2015c97c40b181fe5cd2044c01b0026008408781632ec21674122821f010f0c6406b828d02fe580a02ac0130042295401d9543029e03e49eb8237295a021c00c810f1cfe098a01fc01300420f94848908f007e42642b5840920fa18640448d630fce52a44978386807f423c8488a5520fa00ec0f4903b0816018c4439095078e061c84b908d20ba187c01f925680775b3ca8c8a068037004c010805500764be483e92ef00364bc201dc03b211e1a140d781a9267a061c93940558026008452a8055295a01642a985572a866124b9a95cb140e546c109971880ab004c010810f02c65b3c1ba859d016e021a01dc03b010a01a402a815b049e382c4978d6280d3287c1d7808300d241b202ac18728ea0c5c02a83ae810b42640d781a903464d5c93d8187259100ee01d9099268e06bc0d1842b26ae53b4964403b881202d48488a1f035e53b49a1401b80ba0f9402b40138036020400981530076012404280650e02044cb658f42810b004c01d81532926035404280650092027e04f826f122e04ba04fcd6b1c5a38bc51980351c55021609380e1029900ee00d80130162019401d8233045e08a45fc8bf7010a2cc426984ed051a050c04c403b813e02c401d801b018203240a780e68163008400980c102a6027c058930b07ca0ec43f394a9262a4c14069868722b102c6069801b0026054c0608021013e0f3c074808101620494465916126964cec156934081d338a47058c4501ea525411387611af21d5415b81948163023c1e78375147202040bb918b03260bf40d5810704fa16740278293016e02c433380e882ef0f3c092c36710e61674146806504be10f441483111b1103060c486790036004c0a983c9013e020401080d5024a0f6c25997af00ca03041aa8177007608cc114845f17f6099c60241898036004c0a983c901e6027c040802101aa04941ed8065018205043038177007608cc114845f2c8e30020bbc0f304be134c41482cb0606117c6c38d8b068635e20a9c077028b03cc249409f8006025e03b807d81e6) (q (ReplayFast.packedGroup 6 0x12ec130820a801301dc00a84730011006e00180d6802b000c1698013802a004c001816c802b01dcc6380088027025c03b80f30c5a15d4a984011807e41c2001c01100ee023c06a80d3002a006c1e283cb0026000c88e939526f24d2404a80630072549401092db1b76048409181570ae6036414281ee8007004403b801b078a0f2c06a912300064dfa010c18500ee019412d8455008a1b3416340138022004c00893b0803700449d88011278e004403b809101a60154a4e8109002a0354032802100460efc00d80490c5e1774a7983950606284c27a80048037006c3108025060e10349c3823d2255009603b8025006d006e883801b2601008e027930901860ab2010d1ad00ce221c1df91ca80070fb400140158022034c8b840118042005400883cd00424ee41e4937901aa008a010c0d500c2008400883c901f20f3404780d3024200ec06c8063081601049c1912700720fb404a8057008e0eca030c0d300c1016e02d956a806f18c406184e500d20fb401b938280d3444c1f5912880cf47148f0823d21c50186010800f00220f241e680d500c24ee49bc916d0047447401180950072150c989836f0f8a1cf445293ba80c3019c01d840b00824e0c893803907da02541c4805707660434023c51b015501062b288870c52015a01dd17322ba435411e9164804300441e183c9079a4e54984936d273a08f4023401180420024c60801106ce01a41b4813f0082445c03080028043540c004401180d20024c60801100de092a008c34500126304034801101a603cc9b6916500c6102c01d84350fce52a42da802108ba11d41c7856f271500ee30685b48023002403498c107ca3e6400880f3001263041f28f9926da124c22e9281251a4c0403483a900da024ca9292cf033a00ec14294f880d301a4038937880d30024c60806901aa44741b383f1018d01c6004806f82a611d40fb4069a72a4c4c004806d06d64ee494092990aa24d24049952500824b6c88e819d0396284400ac0d322d9000e050836700060f34004801106d24a04a92930925a64a5c0ce80d30029000e03b80650006034c9cc931d01ba45c403487ce80c34e5488b83ed26d900c609c811f0aaa430c9cc805d279200c4029813101ce017e08f805300ee16742ed8a2080634c74861803100ed004e004805f07964dfc00981cf001e03540698003224603741f694e080bf034c02a405b822a0e3202ad3c722e2004c98e804f910e4e62023c0d5222d004e00483c5077e03540094037880e139425b835900470fc49dd401b81860d62009d3b126fe4f1c98e823d2245004699f8369266d002600480d300120044a748013073618ba009c009002201c48f8807701e616d4009801b26924d741d29336803701dc004801101e616d4a748065056a05e45bd867b02c2079c55781c9155500569b69395261245a410391168023004c004800f002a04fc9b680d501a6019488b9169267e017c04a8039261201dc07982c90022094c75591cb00364a5c2ab89810b664b4c2af81f30319006e04a803902aa072c011876b02e1005603b80f30026002411680d501a6019400a8407018e00dc4c0824d003644749bc8585253100de03b80f30c5a15d401b85570b6500de063840703c6006c8b692db25324c4c739937880370da4077928c802b004c03b807d0459004e004804700ee03cca858867002a062ca598345292204cc20d83e50a7a149406180d301aa030411883850025005603b950b008e4c249d18345273a15040c594b3292204cc1f28525252e013c06980d5018207348b48a11222d004e89393cd22e64ab404a81d10e45002603b800f001216240b68013002a42f41d290a90b1205b407984932922117423890d128b6518c476907b280208948674015801e0eb41af93791f564f0400a8ed7277d00561af83ad26f2524494c81ad01e6124c22e945b044a4b6a009c0090b1205b403b800f0a42004c1d6835f26f23edc0d040138b1205b42c185870afe14b485e90cd20f643441d286152152004c86785410d7203f400d946511d9004e290852d01e659bc194866c8013003c01b90bd218e00242bc801300a9002601b90c7217a005402d90b330e200dc8638015217a01dc02d90b31d4e0024030806f01965212037c077006e431c079823e80c342f407985b500b642cc319862c80b70e0c02ad47b0949005601b90c700ee03cc85e80152a62129200ac07701e600dc863805b0b6a183485e800f047242a4a2d87731f560a0c83d800d21a240fc00a87790f26145484581f3033e08d483481c32271004e85e852d0af615d42bc8577002641ec86690b302d20a242048461007500de03b803727720154a9097a080b7004c29285b280ab01dc1698fab2782516c96d877326f200cc007813d2f42005425781030eee50cc129943d12c24a6201bc00f006e015416983a70ee604a4a8d91c480ab0e4400780772a4203cc0949533239500de1d3820b006e1c6c0d04037874e082c03b80f3001e124c80b816d00120474238846b2a6e52449e89127255a516c01b92e70a96074402d400fa4660154914800f00c201bc9168391068a4162037c061001e015411c922880c3003c02a9229247e0d7c1c29059030648b202bc06300dd003e02a9229001e48ea02ac0732426015c030800300aa4162039c05706ce0e9c10a839b20b1) (ReplayFast.packedGroup 6 0x10c0a48b02802f004400680650012005c36a801b16de03e4021814916ea0264b128b6c80372324032828d0132000c00787b3115e2fe401484ca802f004400680650012357c07c804302923192008c00d00ca00240088d631af2362c27a825b0666125c6b7809901ea58944b4987b1b0e337c08481d48023000c0328009002e096c262849701320c4400890850ea64fb400d80a91ab5006e18890850eba21bc3ac87db00ca12442e586f51ad220cc27a844b1321005e00180651aa2357c6bf86d50922071c5b7400f80ca010c0a8800e8023000c0328d750922353a006c00d064a0c0c00180110dc6282c48a89130f6a05641ec40118012004407c801f02920c9400189131bbe0c944898011003e006c00688c110fe24fc050800901f205240018065175632cc01482f500d6078c61f8175298e08ac00b82c70c4d007e00683250606244c010801f004500861818f6b0f6a4fb419280031226003401080252e8a3722012c0031bc1008614683251226036c4608bac80370044006817b00860084119801a80430044021817b001a0c94181800300ca10fc0108a0b01f63782010c011008605ec00683030042008e001806501f637ea010c325087e010c0bd801f81b6390200dc00300362cac06d8afe80370c94001891314162bd2008c011001a0c9418195dd1226007c146802101b6006a010c0031bad007e1818f6b0f6a4fb400195dd003e5d1406d8dca803f0c940018de91416395200dc8c1176d0046006801500220c9418180032bba244c5058dd6802b0274004400d802a019442c87b527ea615c006801b1c9e0544045401b864a0194021807a801b000c19284e5127e046417f96e71faa21643db8ba7051a019400d868f0019006e00a8003064a139449f811905fe5b9c7ea8ba70d7a02840f1817505ea01ac8a6801b00ca01ec00bc00901f20474122831900ca1aa419e89e5105e59d40dc826d142e057a00ac32506065b94004801b01f2047400184e509ae5b9c42c87b50e220f7470040139afe09646ba400f8246046c0074011864a24bc4898e2c801b244c71c40038012004400980f301f20164194800d002a00840018e2d003e2452001c00d30ae22b4010800900ca004400980f30006005c02c832916210086137800c802b0c0c032825f210a1d4c3ae93f510de615c7268f251c950036009800900b20ca407c80f30022019404c831108f6004c004800d0026002402c832901f203cc0089145080e028400a4013843a00ac00881470026008c07a802109a6028409d875327da4fd406880d500120dd40328d8b11e25a8cb9f8d7919be04240f282cf2c860094013402b828e03540048031077a030a010c0210011008e00481470042019400989ad002235bc6ba802316da0a3405b80991aba09cc04d8c77229a2fe2011c013028e01946ba80111ade03240118d6b05463574a7993f12c8604b40848111017621d45fc8cd927f2203c04c86e7004a07b42014025823a002406a83f90536063c03f4023802601946ba811300220702010c37706ea066a00fca331c5a037c6fe401382ba004c004892f02fa0c0c008806504de38bc27b88bb05221e7461b4013925e0044064806502ca028c08e83030012051c1bb801100ca0c947b5807b12261ed427b973b11ca3e2c5098d150cf2199c07181090026120200dc06504de097a00ac065015e026423686f108fd004e0048393133612fa008c00900262964008812700b205aa008c015002601940578009080e0284a4980490022031200ac17d0011004e3188009078e0ef41e580308023577404f400d878e030a003c3252bba26c2000c001000642f2000c00d000202049ca80110272047c0c2855500260a1491780e5054201141b0813101ce017cb968365000e4b52009c081002200049178009024653e40be8a2080230044006800100264e52003c05d000e0022009c009078e03e402e8081001e4de4a92812300664b6c51f8285000d004600480f9001a00049ca805d0102043c00793132772048c00881af050a0a7488e92db005a001a008c009007a03e4015855d003d00360008081272a0044087811f001e002407c836102465274142801300ba00247cf91b3265a00bc04687330e6251149fe9527258601e44999299001a154407b83708027020450f80791f3e24cc18b4011800202040088a1f24323e7c9788317035e014c49b9342802300240099341078e00449a1401380ca00240099341078e083a009c00904ba03e49a040118012020409c80f3272a183402484c125325d842ce9845063218ac05b95e30f3a0bbc3c18086800300049a4400d80664bc4040800925320c5c2c985512aad00060009312800f1cdca9340018102004c0d49299000200540798011001a014c226804b000e043c03282c7059209ac51f820d30d1004600a80f3002606a494c81a3035e04240948065058e560c040873f0022473c4998fb3227201d400d829710d9005600981a92532042404080208027004cb96802f0029008609c943314850056ac191d4802700249ca805d011a1cc4a5480210102005400993af02724b54366829f00ca0b1a010c4610ade0e3200ad4a927fa15cc02d401382524e548ea800900ba0234399943d02020024129827504e24a642cc816f0aa2153c9db83c726ed00260018009002661c400a40138026))) (q (ReplayFast.packedGroup 4 0x34024800300ca0ccc12a8d51002a02641468b6f1faa1d4c3ea80b2802b003c0328003002209546a888cf19b62ab4bb68b6f18f200542dc8bfa802b003409680048023003c004800d2926012400180651aae270c6c78d7b09ae0ccc089987711e20064a798c7f0ec21d9c14683190eaa4fe443d809928523d4ca018b951eb630042a386350bb1003e004800d29260124001806501f20b5c04c800f1b1e080c6b88005034e3d4c3618050801f0194006800901f20b5c04c80492c4a35d40018065001203e416b80992eda58944678b911a9e31dc66c812d155a2fe42dc8b6c801b000c032800d0022003c00a84e51b160ccc47887610eaa3f545b9828d01321ee46b74015801e000c0088113001a019400a801703ea356a00bc00d0022003c00a80030226117403288c907ba108400083832aba3c4c05d8017017230140db8219003a177418f804c802f108400083830666178c0264015800601946a68d6909ae0ccc248825530ee02646b28f3118e9003e006800300ca005c00a8099001e35344388d5c801f00340328011002e005404c84d909e2003c36a801b02862db2007c0650132000c6a7800f0f65005e00680651ade0964008c00d00ca0024008801f002e35e407c80430292361c04c96251add007e008800d000601940048d5101f2) (q (ReplayFast.packedGroup 3 0xc0328001000e174c498891310b2135c43f8e3d1c7e29143da89b3014e13dc758810503a603b422080bf0009001e000800f051a0bfc0084001801e0c0c19280030012244caee8001051a06d40038f671bad0006001800f10b21ed49fa80012e7e042c19289130606002400680490f6e0d7401a875511fa377c07884d710fe17540054001801e000c42c87b727f21d5418195dd064a244c004800d292601240328e2f1bc203e416b8f6710fe24fc2278e41175a0284b508cb501d61a3cbf38001133605cc1c98483074100460078009001a524c00196e717523f546ee400f801200340248065001e004c008800f0012) (ReplayFast.packedGroup 0 0xf064a002400694930092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35143 : (runProg 6 (evenMask 217) (s35143,get4 s35143 0) p35143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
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
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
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
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h44 h64 h72 h76 h79 h80 h84 h88 h103 h104 h106 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35143 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R (R (R Z6628 u64 64) u104 104) u128 128),(R u1 Z3 1)⟩,⟨Z1169,Z4603,(R Z7325 u44 44),Z1169⟩,⟨(R (R Z1973 u104 104) u118 118),Z5539,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2831,(R (R Z5819 u103 103) u106 106),Z2831,Z2831⟩⟩,⟨⟨Z141,Z3963,(R (R Z6821 u88 88) u104 104),Z141⟩,⟨Z1358,Z4702,Z7522,Z1358⟩,⟨Z2239,Z5606,Z2239,Z2239⟩,⟨Z3006,(R Z5984 u88 88),Z3006,Z3006⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4376,(R Z6973 u88 88),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1502 29),(R Z5389 u84 84),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u29 Z1502 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5679,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3232 u64 64),Z6171,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z934,(R Z4486 u106 106),Z7182,Z934⟩,⟨(R Z1763 u106 106),Z5468,(R Z7754 u118 118),(R Z1763 u106 106)⟩,⟨(R u113 Z2614 113),Z5743,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3521,(R Z6460 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,(R (R (R Z6688 u64 64) u118 118) u128 128),(R u65 Z29 65)⟩,⟨Z1202,(R Z4628 u103 103),(R Z7351 u28 28),Z1202⟩,⟨Z2033,Z5555,Z2033,Z2033⟩,⟨Z2859,(R Z5835 u103 103),Z2859,Z2859⟩⟩,⟨⟨Z247,(R (R Z4284 u84 84) u103 103),(R Z6841 u44 44),Z247⟩,⟨Z1396,(R Z5315 u84 84),(R Z7549 u44 44),Z1396⟩,⟨(R u45 Z2304 45),(R Z5626 u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3037,Z6020,Z3037,Z3037⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4402,(R (R Z7017 u44 44) u118 118),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1554 29),(R Z5410 u84 84),(R Z7675 u88 88),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z5695,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3327,Z6244,Z3327,Z3327⟩⟩,⟨⟨Z993,Z4515,(R Z7228 u88 88),Z993⟩,⟨Z1818,(R Z5487 u103 103),(R (R Z7793 u64 64) u128 128),Z1818⟩,⟨Z2660,(R Z5762 u103 103),Z2660,Z2660⟩,⟨Z3569,(R (R Z6504 u28 28) u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3817,Z6748,(R u65 Z62 65)⟩,⟨(R u29 Z1267 29),(R Z4659 u106 106),(R (R (R Z7391 u64 64) u118 118) u128 128),(R u29 Z1267 29)⟩,⟨Z2107,(R Z5571 u106 106),Z2107,Z2107⟩,⟨(R u113 Z2933 113),(R Z5852 u106 106),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u15 Z317 15),Z4317,(R (R Z6864 u44 44) u118 118),(R u15 Z317 15)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5347 u84 84),(R Z7579 u28 28),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2326 109),Z5643,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z6064,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4432,(R Z7088 u44 44),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1606,Z5431,(R (R (R Z7705 u28 28) u44 44) u104 104),Z1606⟩,⟨(R u49 Z2524 49),Z5711,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3382,(R Z6360 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z1091,Z4540,(R Z7250 u44 44),Z1091⟩,⟨Z1852,Z5503,(R (R (R Z7817 u64 64) u104 104) u128 128),Z1852⟩,⟨Z2736,Z5782,Z2736,Z2736⟩,⟨Z3632,Z6548,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R Z6799 u44 44),(R u1 Z100 1)⟩,⟨(R Z1333 u28 28),Z4680,(R Z7503 u88 88),(R Z1333 u28 28)⟩,⟨Z2209,Z5587,Z2209,Z2209⟩,⟨Z2976,Z5868,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z434 65),Z4350,(R Z6910 u44 44),(R u65 Z434 65)⟩,⟨(R u93 Z1486 93),(R Z5373 u84 84),(R Z7616 u44 44),(R u93 Z1486 93)⟩,⟨(R (R Z2381 u78 78) u106 106),Z5660,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3105,Z6120,Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4456,(R (R Z7121 u28 28) u44 44),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5451,(R (R (R Z7729 u28 28) u64 64) u128 128),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),(R Z5727 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3462,(R Z6418 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R (R Z1143 u88 88) u118 118),(R Z4564 u106 106),(R (R Z7282 u64 64) u128 128),(R (R Z1143 u88 88) u118 118)⟩,⟨(R u109 Z1906 109),Z5521,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2794,(R Z5801 u106 106),Z2794,Z2794⟩,⟨Z3682,Z6586,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R (R (R Z6651 u44 44) u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1173,Z4612,(R (R Z7332 u28 28) u88 88),Z1173⟩,⟨Z1983,(R Z5543 u103 103),Z1983,Z1983⟩,⟨(R Z2838 u103 103),(R Z5823 u103 103),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u12 Z156 12),(R Z4264 u84 84),(R Z6826 u88 88),(R u12 Z156 12)⟩,⟨Z1380,Z4707,Z7527,Z1380⟩,⟨Z2274,(R Z5610 u106 106),Z2274,Z2274⟩,⟨Z3016,Z5992,Z3016,Z3016⟩⟩,⟨⟨Z512,Z4381,(R Z6982 u28 28),Z512⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5395 u84 84) u103 103),(R (R (R Z7659 u64 64) u88 88) u128 128),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5683 u103 103),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3255,(R Z6190 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z959,Z4492,Z7205,Z959⟩,⟨Z1787,(R Z5473 u103 103),(R (R Z7767 u64 64) u128 128),Z1787⟩,⟨Z2628,Z5748,Z2628,Z2628⟩,⟨Z3536,(R Z6472 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3771,(R (R Z6708 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1208,(R Z4642 u103 103),(R (R Z7361 u64 64) u128 128),Z1208⟩,⟨Z2041,(R (R Z5559 u103 103) u106 106),Z2041,Z2041⟩,⟨(R (R (R Z2888 u88 88) u118 118) u128 128),(R Z5839 u106 106),(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4292 u84 84),(R (R Z6847 u64 64) u128 128),(R u14 Z267 14)⟩,⟨Z1404,(R Z5328 u84 84),Z7553,Z1404⟩,⟨(R u109 Z2314 109),(R Z5631 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3044,(R (R Z6028 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨(R u12 Z567 12),Z4408,(R (R (R Z7030 u64 64) u118 118) u128 128),(R u12 Z567 12)⟩,⟨(R u29 Z1564 29),(R Z5415 u84 84),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),Z5699,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3335,Z6260,Z3335,Z3335⟩⟩,⟨⟨Z1001,(R Z4523 u103 103),(R Z7232 u88 88),Z1001⟩,⟨Z1824,(R Z5491 u106 106),(R (R (R Z7798 u44 44) u104 104) u118 118),Z1824⟩,⟨Z2668,(R Z5766 u103 103),Z2668,Z2668⟩,⟨Z3575,(R (R Z6516 u28 28) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,Z6754,(R u65 Z66 65)⟩,⟨(R u93 Z1287 93),(R Z4663 u106 106),(R Z7489 u88 88),(R u93 Z1287 93)⟩,⟨(R Z2133 u106 106),Z5575,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2946,Z5856,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z329 72),Z4327,(R Z6875 u118 118),(R u72 Z329 72)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5354 u84 84),(R Z7584 u28 28),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 Z2331 45),Z5647,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3082,(R Z6076 u44 44),Z3082,Z3082⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R Z4438 u103 103),Z7092,(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5436 u106 106),(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),Z5715,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3432,(R Z6382 u118 118),Z3432,Z3432⟩⟩,⟨⟨Z1105,Z4546,Z7259,Z1105⟩,⟨Z1859,Z5508,(R (R (R (R Z7826 u44 44) u64 64) u118 118) u128 128),Z1859⟩,⟨Z2746,(R (R Z5789 u103 103) u106 106),Z2746,Z2746⟩,⟨Z3641,Z6556,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R (R Z6805 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1343,Z4684,(R Z7508 u88 88),Z1343⟩,⟨(R Z2214 u44 44),Z5593,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2987,Z5872,Z2987,Z2987⟩⟩,⟨⟨Z455,Z4356,(R Z6921 u28 28),Z455⟩,⟨(R u93 Z1490 93),(R Z5377 u84 84),(R (R (R Z7626 u64 64) u118 118) u128 128),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),(R Z5665 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6136,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z895,Z4463,(R (R Z7144 u64 64) u128 128),Z895⟩,⟨Z1723,Z5455,Z7735,Z1723⟩,⟨(R u49 Z2586 49),(R Z5731 u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3467,Z6428,Z3467,Z3467⟩⟩,⟨⟨(R (R Z1147 u88 88) u118 118),Z4569,(R Z7308 u88 88),(R (R Z1147 u88 88) u118 118)⟩,⟨Z1934,(R Z5525 u106 106),Z1934,Z1934⟩,⟨Z2801,Z5806,Z2801,Z2801⟩,⟨Z3690,(R (R Z6599 u64 64) u128 128),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,Z6660,(R u65 Z21 65)⟩,⟨Z1192,Z4618,(R Z7341 u88 88),Z1192⟩,⟨Z1993,Z5547,Z1993,Z1993⟩,⟨Z2843,(R Z5827 u103 103),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z180 72),(R Z4271 u84 84),(R (R Z6831 u28 28) u104 104),(R u72 Z180 72)⟩,⟨(R Z1385 u28 28),Z4720,Z7533,(R Z1385 u28 28)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5616,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3026,(R Z6000 u104 104),Z3026,Z3026⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4389 u103 103),Z6995,(R u15 (R u12 Z518 12) 15)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5401 u84 84) u106 106),(R (R Z7664 u88 88) u104 104),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z5687 u106 106),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R Z3261 u128 128),Z6198,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z980,Z4496,(R Z7215 u88 88),Z980⟩,⟨Z1799,Z5477,(R (R Z7771 u104 104) u118 118),Z1799⟩,⟨Z2648,Z5752,Z2648,Z2648⟩,⟨Z3546,(R Z6484 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R Z6724 u44 44),(R u1 Z38 1)⟩,⟨Z1216,(R Z4648 u103 103),(R Z7373 u104 104),Z1216⟩,⟨(R Z2052 u8 8),(R Z5563 u103 103),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R (R (R (R Z2892 u88 88) u104 104) u118 118) u128 128),(R Z5843 u106 106),(R (R (R (R Z2892 u88 88) u104 104) u118 118) u128 128),(R (R (R (R Z2892 u88 88) u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z283,(R Z4297 u84 84),(R Z6851 u118 118),Z283⟩,⟨Z1409,(R Z5334 u84 84),(R (R Z7563 u64 64) u128 128),Z1409⟩,⟨(R u109 Z2318 109),(R Z5635 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3049,Z6038,Z3049,Z3049⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4416,Z7054,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1568 29),Z5420,(R Z7691 u28 28),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),Z5703,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3351,Z6278,Z3351,Z3351⟩⟩,⟨⟨Z1042,(R Z4527 u106 106),(R Z7239 u28 28),Z1042⟩,⟨Z1831,Z5495,(R (R (R (R Z7802 u44 44) u64 64) u104 104) u128 128),Z1831⟩,⟨(R Z2677 u84 84),(R Z5771 u106 106),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3596,(R (R (R Z6532 u28 28) u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,Z6758,(R u65 Z70 65)⟩,⟨Z1304,(R Z4668 u106 106),(R Z7494 u44 44),Z1304⟩,⟨(R Z2157 u44 44),Z5579,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2958,Z5860,Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4334,(R (R Z6883 u64 64) u128 128),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1472 29),(R Z5361 u84 84),(R Z7598 u44 44),(R u29 Z1472 29)⟩,⟨(R u45 Z2335 45),Z5652,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3092,(R Z6084 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),(R Z4444 u106 106),Z7101,(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨(R u80 Z1644 80),Z5441,(R (R Z7716 u28 28) u44 44),(R u80 Z1644 80)⟩,⟨(R u49 Z2532 49),Z5719,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3439,(R (R Z6400 u64 64) u128 128),Z3439,Z3439⟩⟩,⟨⟨Z1114,Z4551,(R (R Z7267 u104 104) u118 118),Z1114⟩,⟨(R Z1866 u104 104),Z5512,(R (R Z7842 u64 64) u128 128),(R Z1866 u104 104)⟩,⟨Z2751,(R Z5793 u103 103),Z2751,Z2751⟩,⟨Z3649,(R (R Z6567 u64 64) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R Z6810 u104 104),(R u65 Z118 65)⟩,⟨Z1347,Z4690,(R Z7512 u28 28),Z1347⟩,⟨Z2223,Z5597,Z2223,Z2223⟩,⟨(R Z2995 u106 106),Z5956,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4364,(R Z6948 u28 28),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1494 93),(R Z5381 u84 84),(R (R (R Z7635 u28 28) u88 88) u104 104),(R u93 Z1494 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z5671,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R Z3181 u64 64),(R Z6150 u118 118),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z908,Z4470,(R (R (R Z7157 u44 44) u64 64) u128 128),Z908⟩,⟨Z1736,Z5459,(R Z7742 u104 104),Z1736⟩,⟨(R u49 Z2590 49),(R Z5735 u106 106),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3495,Z6436,Z3495,Z3495⟩⟩,⟨⟨Z1153,Z4584,(R Z7313 u44 44),Z1153⟩,⟨Z1943,Z5530,Z1943,Z1943⟩,⟨Z2807,Z5810,Z2807,Z2807⟩,⟨Z3701,(R Z6606 u104 104),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R (R Z6672 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z1197 u88 88),(R (R Z4624 u103 103) u106 106),(R (R Z7345 u28 28) u104 104),(R Z1197 u88 88)⟩,⟨Z2001,(R Z5551 u103 103),Z2001,Z2001⟩,⟨Z2850,(R Z5831 u103 103),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z201 1),(R Z4277 u84 84),(R Z6835 u28 28),(R u1 Z201 1)⟩,⟨Z1392,Z4730,(R (R (R Z7545 u64 64) u104 104) u128 128),Z1392⟩,⟨(R u45 Z2297 45),Z5620,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3032,Z6008,Z3032,Z3032⟩⟩,⟨⟨(R u15 Z531 15),(R Z4396 u106 106),(R (R Z7009 u44 44) u104 104),(R u15 Z531 15)⟩,⟨(R u93 Z1531 93),(R Z5406 u84 84),(R (R Z7669 u44 44) u88 88),(R u93 Z1531 93)⟩,⟨(R u49 Z2495 49),(R Z5691 u106 106),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3319,(R Z6216 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R Z986 u84 84),Z4508,Z7221,(R Z986 u84 84)⟩,⟨(R Z1813 u103 103),(R Z5482 u103 103),(R (R (R Z7781 u44 44) u64 64) u128 128),(R Z1813 u103 103)⟩,⟨Z2652,Z5757,Z2652,Z2652⟩,⟨Z3560,(R Z6494 u28 28),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,Z6735,(R u1 Z42 1)⟩,⟨(R Z1226 u8 8),(R Z4652 u106 106),(R Z7381 u44 44),(R Z1226 u8 8)⟩,⟨(R Z2056 u8 8),(R Z5567 u106 106),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u49 Z2907 49),(R Z5848 u106 106),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4308 u84 84),(R (R Z6858 u104 104) u118 118),(R Z298 u78 78)⟩,⟨Z1440,(R Z5342 u84 84),(R Z7572 u88 88),Z1440⟩,⟨(R u109 Z2322 109),Z5639,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3054,(R Z6054 u88 88),Z3054,Z3054⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4424,(R Z7083 u88 88),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1583 93),Z5425,(R (R Z7697 u28 28) u104 104),(R u93 Z1583 93)⟩,⟨(R u113 Z2519 113),Z5707,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3359,(R (R Z6292 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u93 Z1076 93),Z4534,(R Z7245 u28 28),(R u93 Z1076 93)⟩,⟨(R Z1840 u44 44),Z5499,(R (R (R Z7807 u64 64) u104 104) u128 128),(R Z1840 u44 44)⟩,⟨(R u49 Z2682 49),Z5775,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3617,(R Z6540 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3860,(R (R Z6778 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1327,(R Z4672 u106 106),Z7498,Z1327⟩,⟨Z2161,Z5583,Z2161,Z2161⟩,⟨Z2965,Z5864,Z2965,Z2965⟩⟩,⟨⟨Z406,(R Z4342 u106 106),(R Z6905 u88 88),Z406⟩,⟨(R u29 Z1477 29),(R Z5368 u84 84),(R Z7609 u104 104),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5656 u106 106),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3099 u128 128),(R (R Z6100 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4449,(R (R Z7111 u44 44) u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5447 u106 106),(R Z7720 u28 28),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),Z5723,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3455,(R Z6408 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z1121,(R Z4560 u103 103),(R Z7275 u44 44),Z1121⟩,⟨(R Z1870 u104 104),Z5516,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2755,(R Z5797 u106 106),Z2755,Z2755⟩,⟨Z3656,(R Z6576 u44 44),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,Z6815,(R u65 Z128 65)⟩,⟨Z1354,Z4695,(R (R Z7517 u28 28) u118 118),Z1354⟩,⟨Z2232,Z5602,Z2232,Z2232⟩,⟨Z2999,Z5974,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z476 14),Z4370,Z6953,(R u14 Z476 14)⟩,⟨(R u93 Z1498 93),(R Z5385 u84 84),(R (R Z7639 u28 28) u88 88),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),Z5675,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3206 u118 118) u128 128),Z6160,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R Z930 u84 84),Z4480,Z7175,(R Z930 u84 84)⟩,⟨(R Z1759 u106 106),Z5463,(R (R (R Z7747 u64 64) u104 104) u128 128),(R Z1759 u106 106)⟩,⟨(R u113 Z2604 113),Z5739,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3501,(R (R Z6448 u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨Z1160,(R Z4595 u106 106),(R (R Z7319 u64 64) u128 128),Z1160⟩,⟨Z1957,(R Z5535 u106 106),Z1957,Z1957⟩,⟨Z2818,Z5815,Z2818,Z2818⟩,⟨Z3708,(R Z6616 u104 104),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R Z6630 u44 44),(R u1 Z4 1)⟩,⟨Z1170,Z4604,(R Z7327 u118 118),Z1170⟩,⟨(R (R Z1974 u104 104) u118 118),Z5540,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z2834 u103 103),(R (R Z5820 u103 103) u106 106),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z149 12),(R Z4254 u84 84),(R (R Z6822 u44 44) u88 88),(R u12 Z149 12)⟩,⟨Z1359,Z4703,(R Z7524 u44 44),Z1359⟩,⟨Z2240,Z5607,Z2240,Z2240⟩,⟨Z3009,(R Z5986 u28 28),Z3009,Z3009⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4378,(R (R Z6974 u88 88) u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5391 u84 84) u103 103),(R (R Z7652 u88 88) u104 104),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z5680 u103 103) u106 106),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R Z3234 u64 64),Z6178,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z936,(R Z4487 u106 106),(R (R Z7187 u64 64) u128 128),Z936⟩,⟨Z1765,Z5469,(R (R Z7758 u64 64) u128 128),Z1765⟩,⟨(R u113 Z2615 113),Z5744,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3528,(R (R Z6462 u88 88) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3765,Z6696,(R u65 Z30 65)⟩,⟨Z1203,(R Z4631 u103 103),(R (R (R Z7352 u28 28) u64 64) u128 128),Z1203⟩,⟨Z2035,Z5556,Z2035,Z2035⟩,⟨(R Z2861 u64 64),(R Z5836 u103 103),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z4287 u84 84) u106 106),Z6842,(R u14 Z256 14)⟩,⟨Z1400,(R Z5318 u84 84),(R Z7550 u44 44),Z1400⟩,⟨(R u45 Z2306 45),(R Z5627 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3038,Z6022,Z3038,Z3038⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4403,(R (R (R Z7021 u44 44) u64 64) u128 128),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1555 29),(R Z5411 u84 84),(R (R (R Z7677 u64 64) u88 88) u128 128),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z5696,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3328,(R Z6248 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z995,Z4516,(R Z7229 u88 88),Z995⟩,⟨Z1819,(R Z5488 u106 106),(R (R Z7795 u64 64) u128 128),Z1819⟩,⟨Z2662,(R Z5763 u103 103),Z2662,Z2662⟩,⟨Z3570,(R (R Z6508 u28 28) u44 44),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,Z6751,(R u65 Z63 65)⟩,⟨Z1278,(R Z4660 u106 106),(R (R Z7394 u64 64) u128 128),Z1278⟩,⟨(R u109 Z2121 109),Z5572,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),Z5853,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4318,(R (R (R Z6868 u44 44) u64 64) u128 128),(R u15 Z318 15)⟩,⟨(R Z1462 u76 76),(R Z5349 u84 84),(R (R Z7580 u28 28) u104 104),(R Z1462 u76 76)⟩,⟨(R u109 Z2328 109),Z5644,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z6066,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u15 Z741 15),Z4434,Z7089,(R u15 Z741 15)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5433,(R (R Z7706 u28 28) u104 104),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2525 49),Z5712,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3384,Z6362,Z3384,Z3384⟩⟩,⟨⟨Z1095,Z4541,(R Z7252 u118 118),Z1095⟩,⟨Z1853,Z5504,(R Z7819 u44 44),Z1853⟩,⟨Z2737,Z5784,Z2737,Z2737⟩,⟨Z3633,(R Z6550 u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,Z6800,(R u1 Z101 1)⟩,⟨Z1335,Z4681,(R (R Z7505 u44 44) u88 88),Z1335⟩,⟨(R Z2211 u44 44),Z5589,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2979,Z5869,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z441 65),Z4351,(R (R Z6916 u64 64) u128 128),(R u65 Z441 65)⟩,⟨(R u93 Z1487 93),(R (R Z5374 u84 84) u103 103),(R (R (R Z7617 u44 44) u64 64) u128 128),(R u93 Z1487 93)⟩,⟨Z2382,Z5661,Z2382,Z2382⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6124 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4458,(R Z7124 u28 28),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5452,(R (R (R Z7731 u28 28) u64 64) u128 128),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),(R Z5728 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3463,(R Z6420 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R (R Z1144 u88 88) u118 118),Z4565,(R (R (R Z7286 u64 64) u118 118) u128 128),(R (R Z1144 u88 88) u118 118)⟩,⟨(R Z1920 u103 103),Z5522,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2795,Z5802,Z2795,Z2795⟩,⟨Z3684,Z6588,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R (R (R Z6652 u44 44) u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1174,Z4614,(R (R Z7335 u88 88) u104 104),Z1174⟩,⟨Z1984,(R Z5544 u106 106),Z1984,Z1984⟩,⟨(R Z2839 u103 103),(R Z5824 u103 103),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z161 12),(R Z4266 u84 84),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u12 Z161 12)⟩,⟨(R Z1381 u28 28),Z4708,Z7528,(R Z1381 u28 28)⟩,⟨Z2276,Z5612,Z2276,Z2276⟩,⟨Z3018,Z5994,Z3018,Z3018⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4383,(R (R Z6984 u28 28) u104 104),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u29 Z1507 29),(R (R Z5398 u84 84) u106 106),(R (R (R Z7660 u44 44) u88 88) u104 104),(R u29 Z1507 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5684 u103 103),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R Z3258 u128 128),(R Z6192 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z960,Z4493,Z7206,Z960⟩,⟨Z1788,(R Z5474 u106 106),(R (R Z7768 u64 64) u128 128),Z1788⟩,⟨Z2645,Z5749,Z2645,Z2645⟩,⟨Z3540,(R (R Z6474 u88 88) u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3773,(R (R Z6710 u64 64) u128 128),Z35⟩,⟨Z1210,(R Z4643 u103 103),(R Z7363 u44 44),Z1210⟩,⟨Z2042,(R Z5560 u103 103),Z2042,Z2042⟩,⟨(R (R (R Z2889 u88 88) u104 104) u118 118),(R Z5840 u106 106),(R (R (R Z2889 u88 88) u104 104) u118 118),(R (R (R Z2889 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4293 u84 84),(R Z6848 u104 104),(R Z270 u8 8)⟩,⟨Z1406,(R Z5329 u84 84),Z7555,Z1406⟩,⟨(R u109 Z2315 109),(R Z5632 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3046,Z6030,Z3046,Z3046⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4410,(R (R Z7033 u64 64) u128 128),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5417 u84 84),(R Z7688 u28 28),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2511 113),Z5700,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3337,(R Z6262 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z1002,(R Z4524 u103 103),(R Z7235 u88 88),Z1002⟩,⟨Z1825,(R Z5492 u106 106),(R (R Z7799 u44 44) u104 104),Z1825⟩,⟨Z2671,(R Z5768 u106 106),Z2671,Z2671⟩,⟨Z3589,(R Z6518 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3843,Z6755,(R u65 Z67 65)⟩,⟨(R u93 Z1292 93),(R Z4664 u106 106),(R Z7490 u28 28),(R u93 Z1292 93)⟩,⟨Z2144,Z5576,Z2144,Z2144⟩,⟨Z2947,Z5857,Z2947,Z2947⟩⟩,⟨⟨(R u72 Z332 72),Z4328,(R (R (R Z6877 u64 64) u118 118) u128 128),(R u72 Z332 72)⟩,⟨(R u29 Z1468 29),(R Z5357 u84 84),(R (R (R Z7587 u28 28) u64 64) u128 128),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),Z5648,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3086,Z6078,Z3086,Z3086⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R Z4440 u103 103),Z7093,(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5437,(R (R Z7712 u28 28) u44 44),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2529 49),Z5716,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3433,Z6386,Z3433,Z3433⟩⟩,⟨⟨Z1107,Z4547,(R (R Z7264 u64 64) u128 128),Z1107⟩,⟨Z1860,Z5509,(R (R (R Z7831 u44 44) u64 64) u128 128),Z1860⟩,⟨Z2748,(R Z5790 u103 103),Z2748,Z2748⟩,⟨Z3642,Z6560,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,(R Z6806 u88 88),(R u65 Z115 65)⟩,⟨Z1344,Z4686,(R Z7509 u88 88),Z1344⟩,⟨Z2217,Z5594,Z2217,Z2217⟩,⟨Z2990,Z5875,Z2990,Z2990⟩⟩,⟨⟨Z459,Z4358,(R (R Z6931 u64 64) u128 128),Z459⟩,⟨(R u93 Z1491 93),(R Z5378 u84 84),(R (R Z7629 u64 64) u128 128),(R u93 Z1491 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5666,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6138 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z896,Z4464,(R Z7146 u104 104),Z896⟩,⟨Z1733,(R Z5456 u103 103),(R Z7736 u118 118),Z1733⟩,⟨(R u49 Z2587 49),(R Z5732 u106 106),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3488,(R Z6430 u118 118),Z3488,Z3488⟩⟩,⟨⟨Z1148,Z4572,(R Z7309 u28 28),Z1148⟩,⟨Z1936,Z5526,Z1936,Z1936⟩,⟨Z2802,Z5807,Z2802,Z2802⟩,⟨Z3691,(R (R Z6600 u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,Z6664,(R u65 Z22 65)⟩,⟨Z1193,Z4620,(R (R (R Z7342 u64 64) u88 88) u128 128),Z1193⟩,⟨Z1996,Z5548,Z1996,Z1996⟩,⟨Z2844,(R Z5828 u103 103),Z2844,Z2844⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4272 u84 84),(R (R Z6832 u28 28) u44 44),(R (R Z191 u76 76) u84 84)⟩,⟨Z1388,Z4722,(R Z7534 u118 118),Z1388⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5617 u103 103),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3028,(R Z6002 u44 44),Z3028,Z3028⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4392 u103 103),(R (R Z7000 u64 64) u128 128),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1527 93),(R Z5403 u84 84),(R (R (R (R Z7666 u64 64) u88 88) u104 104) u128 128),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),(R Z5688 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3263,(R Z6202 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R Z983 u84 84),Z4502,(R Z7216 u28 28),(R Z983 u84 84)⟩,⟨Z1800,Z5478,(R Z7772 u104 104),Z1800⟩,⟨Z2649,(R Z5753 u103 103),Z2649,Z2649⟩,⟨Z3547,(R Z6488 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3795,Z6725,(R u1 Z39 1)⟩,⟨Z1219,(R Z4649 u106 106),(R (R (R Z7376 u64 64) u104 104) u128 128),Z1219⟩,⟨(R Z2053 u8 8),(R Z5564 u103 103),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2893,(R Z5844 u106 106),Z2893,Z2893⟩⟩,⟨⟨(R u72 Z285 72),(R Z4298 u84 84),(R (R Z6855 u64 64) u128 128),(R u72 Z285 72)⟩,⟨Z1410,(R Z5335 u84 84),(R (R Z7567 u28 28) u88 88),Z1410⟩,⟨(R u109 Z2319 109),(R Z5636 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3050,Z6046,Z3050,Z3050⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4418,(R Z7057 u28 28),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5421,(R (R Z7692 u28 28) u118 118),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2515 113),Z5704,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3352,Z6280,Z3352,Z3352⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4528 u106 106),(R (R Z7240 u28 28) u104 104),(R u29 Z1044 29)⟩,⟨Z1834,Z5496,(R (R Z7803 u104 104) u118 118),Z1834⟩,⟨(R Z2678 u84 84),(R Z5772 u106 106),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3613,Z6534,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3855,(R (R Z6763 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1307,(R Z4669 u106 106),Z7495,Z1307⟩,⟨(R Z2158 u44 44),Z5580,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2959,Z5861,Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4336,Z6887,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1473 29),(R Z5363 u84 84),(R (R Z7604 u64 64) u128 128),(R u29 Z1473 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5653,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3093,Z6086,Z3093,Z3093⟩⟩,⟨⟨Z830,Z4446,(R (R Z7106 u64 64) u128 128),Z830⟩,⟨(R (R Z1654 u88 88) u128 128),Z5442,(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2550 113),Z5720,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3451,(R Z6402 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z1117,Z4552,(R Z7269 u104 104),Z1117⟩,⟨(R Z1867 u104 104),(R Z5513 u103 103),(R (R (R Z7845 u64 64) u118 118) u128 128),(R Z1867 u104 104)⟩,⟨Z2752,(R Z5794 u103 103),Z2752,Z2752⟩,⟨Z3651,(R (R Z6568 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R Z6811 u44 44),(R u65 Z125 65)⟩,⟨Z1348,Z4691,(R Z7513 u28 28),Z1348⟩,⟨Z2224,Z5598,Z2224,Z2224⟩,⟨(R Z2996 u106 106),Z5960,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4366,Z6949,(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1495 93),(R (R Z5382 u84 84) u103 103),(R (R (R Z7636 u28 28) u44 44) u88 88),(R u93 Z1495 93)⟩,⟨(R u45 Z2396 45),(R Z5672 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3182 u64 64),(R Z6152 u118 118),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z926,Z4471,(R (R Z7162 u64 64) u128 128),Z926⟩,⟨Z1737,Z5460,(R (R Z7743 u104 104) u118 118),Z1737⟩,⟨(R u49 Z2591 49),(R Z5736 u106 106),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3496,Z6438,Z3496,Z3496⟩⟩,⟨⟨Z1154,Z4588,Z7314,Z1154⟩,⟨Z1945,Z5531,Z1945,Z1945⟩,⟨Z2810,Z5811,Z2810,Z2810⟩,⟨Z3704,(R Z6608 u104 104),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R Z6676 u118 118),(R u65 Z26 65)⟩,⟨(R Z1198 u88 88),(R Z4625 u103 103),(R (R Z7346 u28 28) u44 44),(R Z1198 u88 88)⟩,⟨Z2003,(R Z5552 u106 106),Z2003,Z2003⟩,⟨Z2852,(R Z5832 u103 103),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z221 65),(R Z4278 u84 84),(R (R (R Z6838 u28 28) u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1393,Z4731,(R Z7546 u44 44),Z1393⟩,⟨(R u45 Z2298 45),Z5621,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3033,(R Z6012 u118 118),Z3033,Z3033⟩⟩,⟨⟨Z554,Z4398,(R (R Z7011 u104 104) u118 118),Z554⟩,⟨(R u93 Z1533 93),(R Z5407 u84 84),(R (R Z7671 u44 44) u88 88),(R u93 Z1533 93)⟩,⟨(R u49 Z2498 49),(R Z5692 u106 106),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3320,(R (R Z6230 u64 64) u128 128),Z3320,Z3320⟩⟩,⟨⟨Z988,Z4510,(R Z7222 u118 118),Z988⟩,⟨(R Z1814 u103 103),(R Z5483 u103 103),(R Z7782 u118 118),(R Z1814 u103 103)⟩,⟨Z2653,Z5759,Z2653,Z2653⟩,⟨Z3561,(R Z6496 u28 28),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3811,(R Z6737 u28 28),(R u1 Z43 1)⟩,⟨Z1254,(R Z4654 u106 106),(R (R (R Z7382 u44 44) u64 64) u128 128),Z1254⟩,⟨Z2083,(R Z5568 u106 106),Z2083,Z2083⟩,⟨(R u49 Z2913 49),(R Z5849 u106 106),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z300,(R Z4310 u84 84),(R Z6859 u104 104),Z300⟩,⟨Z1443,(R (R Z5344 u84 84) u103 103),(R Z7575 u88 88),Z1443⟩,⟨(R u109 Z2323 109),Z5640,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6056 u88 88),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4426,(R Z7084 u28 28),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1590 93),Z5426,(R (R Z7698 u28 28) u44 44),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),Z5708,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3372,Z6350,Z3372,Z3372⟩⟩,⟨⟨(R u93 Z1077 93),Z4535,(R (R (R Z7247 u28 28) u64 64) u128 128),(R u93 Z1077 93)⟩,⟨Z1846,Z5500,(R (R (R (R Z7811 u64 64) u104 104) u118 118) u128 128),Z1846⟩,⟨(R u113 Z2719 113),Z5779,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3618,(R Z6542 u44 44),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R Z6794 u88 88),(R u1 Z91 1)⟩,⟨(R Z1328 u28 28),Z4675,(R (R Z7500 u64 64) u128 128),(R Z1328 u28 28)⟩,⟨(R Z2162 u44 44),Z5584,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2967,Z5865,Z2967,Z2967⟩⟩,⟨⟨(R u1 Z408 1),(R Z4343 u106 106),(R Z6906 u28 28),(R u1 Z408 1)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5369 u84 84),(R (R (R Z7611 u64 64) u104 104) u128 128),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2357 109),Z5657,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3100 u128 128),Z6108,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4450,(R (R Z7113 u88 88) u118 118),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5448,(R Z7721 u28 28),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),Z5724,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3456,Z6410,Z3456,Z3456⟩⟩,⟨⟨Z1127,(R Z4561 u106 106),(R (R (R Z7277 u44 44) u64 64) u128 128),Z1127⟩,⟨Z1871,Z5517,Z1871,Z1871⟩,⟨Z2757,(R Z5798 u106 106),Z2757,Z2757⟩,⟨Z3675,Z6580,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R (R Z6817 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1355,Z4696,(R Z7518 u28 28),Z1355⟩,⟨Z2236,Z5603,Z2236,Z2236⟩,⟨Z3000,Z5978,Z3000,Z3000⟩⟩,⟨⟨(R u14 Z478 14),Z4372,(R (R Z6958 u64 64) u128 128),(R u14 Z478 14)⟩,⟨(R u93 Z1499 93),(R Z5386 u84 84),(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),Z5676,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R Z3208 u118 118) u128 128),Z6164,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4481 u103 103),(R Z7176 u88 88),(R Z931 u84 84)⟩,⟨(R Z1760 u106 106),Z5464,(R Z7748 u44 44),(R Z1760 u106 106)⟩,⟨(R u113 Z2605 113),Z5740,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3505,(R (R Z6450 u28 28) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z1161,(R Z4596 u106 106),(R Z7320 u88 88),Z1161⟩,⟨Z1968,Z5536,Z1968,Z1968⟩,⟨Z2820,Z5816,Z2820,Z2820⟩,⟨Z3710,(R Z6620 u104 104),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3724,(R Z6632 u44 44),(R u1 Z6 1)⟩,⟨Z1171,Z4608,Z7330,Z1171⟩,⟨(R Z1975 u118 118),Z5541,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2836 u103 103),(R (R Z5821 u103 103) u106 106),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z150 12),(R Z4258 u84 84),(R Z6823 u88 88),(R u12 Z150 12)⟩,⟨Z1360,Z4704,Z7525,Z1360⟩,⟨Z2241,Z5608,Z2241,Z2241⟩,⟨Z3011,(R Z5988 u28 28),Z3011,Z3011⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4379,(R (R Z6975 u44 44) u88 88),(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 Z1504 29),(R (R Z5392 u84 84) u103 103),(R (R Z7653 u44 44) u88 88),(R u29 Z1504 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5681 u103 103),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R Z3235 u64 64),Z6182,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z941,(R Z4488 u106 106),(R Z7203 u88 88),Z941⟩,⟨Z1770,Z5471,(R (R (R Z7762 u64 64) u118 118) u128 128),Z1770⟩,⟨(R u113 Z2616 113),Z5745,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3531,(R (R Z6464 u88 88) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3767,(R (R Z6698 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1205,(R Z4636 u103 103),(R Z7355 u44 44),Z1205⟩,⟨Z2036,Z5557,Z2036,Z2036⟩,⟨(R Z2862 u64 64),(R Z5837 u103 103),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u14 Z264 14),(R (R Z4288 u84 84) u106 106),(R Z6843 u118 118),(R u14 Z264 14)⟩,⟨Z1401,(R Z5322 u84 84),(R (R (R Z7551 u44 44) u64 64) u128 128),Z1401⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5628 u103 103),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3042,Z6024,Z3042,Z3042⟩⟩,⟨⟨(R Z562 u76 76),Z4404,(R Z7022 u118 118),(R Z562 u76 76)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5413 u84 84),(R (R (R (R Z7681 u64 64) u88 88) u118 118) u128 128),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2508 113),Z5697,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3331,Z6254,Z3331,Z3331⟩⟩,⟨⟨Z996,Z4519,(R (R Z7230 u88 88) u104 104),Z996⟩,⟨Z1821,(R Z5489 u106 106),(R (R Z7796 u64 64) u128 128),Z1821⟩,⟨Z2665,(R Z5764 u103 103),Z2665,Z2665⟩,⟨Z3572,(R Z6510 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R Z6752 u88 88),(R u65 Z64 65)⟩,⟨(R u93 Z1281 93),(R Z4661 u106 106),(R (R Z7396 u64 64) u128 128),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z5573,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2939 113),Z5854,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4322,(R Z6869 u118 118),(R u15 Z320 15)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5350 u84 84),(R Z7582 u28 28),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2329,Z5645,Z2329,Z2329⟩,⟨Z3080,Z6068,Z3080,Z3080⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4436,(R Z7090 u118 118),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5434,(R (R (R Z7707 u28 28) u104 104) u118 118),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2526 49),Z5713,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3385,Z6364,Z3385,Z3385⟩⟩,⟨⟨Z1096,Z4543,(R (R Z7256 u64 64) u128 128),Z1096⟩,⟨Z1854,Z5505,(R Z7821 u44 44),Z1854⟩,⟨Z2742,Z5785,Z2742,Z2742⟩,⟨Z3635,(R Z6552 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R Z6801 u118 118),(R u1 Z102 1)⟩,⟨Z1337,Z4682,(R Z7506 u88 88),Z1337⟩,⟨(R Z2212 u44 44),(R Z5591 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2983,Z5870,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z446 65),Z4352,Z6918,(R u65 Z446 65)⟩,⟨(R u93 Z1488 93),(R (R Z5375 u84 84) u106 106),(R Z7618 u118 118),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),Z5662,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6128 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z883,Z4461,(R (R Z7136 u64 64) u128 128),Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5453,(R (R (R Z7732 u28 28) u64 64) u128 128),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),(R Z5729 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3464,(R Z6424 u44 44),Z3464,Z3464⟩⟩,⟨⟨(R (R Z1145 u88 88) u118 118),Z4566,(R (R Z7291 u64 64) u128 128),(R (R Z1145 u88 88) u118 118)⟩,⟨Z1924,Z5523,Z1924,Z1924⟩,⟨Z2796,Z5803,Z2796,Z2796⟩,⟨Z3688,Z6596,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3738,(R Z6656 u118 118),(R u65 Z19 65)⟩,⟨Z1186,Z4615,(R (R Z7336 u44 44) u88 88),Z1186⟩,⟨Z1987,Z5545,Z1987,Z1987⟩,⟨Z2840,(R Z5825 u103 103),Z2840,Z2840⟩⟩,⟨⟨(R Z164 u8 8),(R Z4268 u84 84),(R Z6829 u28 28),(R Z164 u8 8)⟩,⟨(R Z1383 u28 28),Z4712,(R (R Z7530 u64 64) u128 128),(R Z1383 u28 28)⟩,⟨Z2285,Z5613,Z2285,Z2285⟩,⟨Z3023,Z5996,Z3023,Z3023⟩⟩,⟨⟨(R u12 Z516 12),Z4386,(R (R Z6987 u28 28) u118 118),(R u12 Z516 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5399 u84 84) u106 106),(R (R Z7661 u88 88) u104 104),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u80 Z2468 80),(R Z5685 u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3259 u128 128),Z6194,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z962,Z4494,(R Z7208 u44 44),Z962⟩,⟨Z1789,Z5475,(R (R Z7769 u44 44) u104 104),Z1789⟩,⟨Z2646,Z5750,Z2646,Z2646⟩,⟨Z3542,(R (R Z6476 u88 88) u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,(R (R Z6712 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1212,(R Z4644 u103 103),(R (R Z7369 u64 64) u128 128),Z1212⟩,⟨Z2044,(R Z5561 u103 103),Z2044,Z2044⟩,⟨(R (R (R (R Z2890 u88 88) u104 104) u118 118) u128 128),(R Z5841 u106 106),(R (R (R (R Z2890 u88 88) u104 104) u118 118) u128 128),(R (R (R (R Z2890 u88 88) u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4294 u84 84),(R Z6849 u44 44),(R u72 Z276 72)⟩,⟨Z1407,(R Z5330 u84 84),(R (R Z7556 u64 64) u128 128),Z1407⟩,⟨(R u109 Z2316 109),(R Z5633 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3047,Z6034,Z3047,Z3047⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4412,Z7039,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1566 29),Z5418,(R (R Z7689 u28 28) u104 104),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),Z5701,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3339,(R Z6264 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z1005,(R Z4525 u106 106),(R (R (R Z7237 u64 64) u88 88) u128 128),Z1005⟩,⟨Z1828,(R Z5493 u106 106),(R (R Z7800 u44 44) u104 104),Z1828⟩,⟨Z2675,(R Z5769 u106 106),Z2675,Z2675⟩,⟨Z3591,(R Z6520 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R Z6756 u104 104),(R u65 Z68 65)⟩,⟨(R u93 Z1293 93),(R Z4666 u106 106),Z7491,(R u93 Z1293 93)⟩,⟨Z2145,Z5577,Z2145,Z2145⟩,⟨Z2952,Z5858,Z2952,Z2952⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4329,(R (R Z6880 u64 64) u128 128),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1469 29),(R Z5358 u84 84),Z7588,(R u29 Z1469 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5649,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3087,Z6080,Z3087,Z3087⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z4442 u106 106),(R (R Z7094 u64 64) u128 128),(R u15 (R Z750 u13 13) 15)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5438,(R (R (R Z7713 u28 28) u44 44) u118 118),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2530 49),(R Z5717 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3434,Z6394,Z3434,Z3434⟩⟩,⟨⟨Z1108,Z4548,(R (R Z7265 u44 44) u104 104),Z1108⟩,⟨Z1864,Z5510,(R (R (R Z7836 u64 64) u118 118) u128 128),Z1864⟩,⟨Z2749,(R Z5791 u103 103),Z2749,Z2749⟩,⟨Z3644,Z6564,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R Z6807 u28 28),(R u65 Z116 65)⟩,⟨Z1345,Z4687,(R Z7510 u88 88),Z1345⟩,⟨Z2219,Z5595,Z2219,Z2219⟩,⟨(R Z2993 u106 106),Z5919,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4360,Z6946,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1492 93),(R Z5379 u84 84),(R (R Z7633 u28 28) u88 88),(R u93 Z1492 93)⟩,⟨(R u45 Z2393 45),Z5667,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6140 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z906,Z4466,(R (R (R Z7151 u64 64) u104 104) u128 128),Z906⟩,⟨Z1734,(R Z5457 u106 106),(R (R Z7740 u64 64) u128 128),Z1734⟩,⟨(R u49 Z2588 49),(R Z5733 u106 106),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3489,(R Z6432 u118 118),Z3489,Z3489⟩⟩,⟨⟨Z1149,Z4576,Z7310,Z1149⟩,⟨Z1937,Z5527,Z1937,Z1937⟩,⟨Z2804,Z5808,Z2804,Z2804⟩,⟨Z3694,(R (R Z6602 u44 44) u104 104),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,Z6668,(R u65 Z23 65)⟩,⟨(R Z1195 u88 88),(R (R Z4622 u103 103) u106 106),(R Z7343 u28 28),(R Z1195 u88 88)⟩,⟨Z1998,Z5549,Z1998,Z1998⟩,⟨Z2846,(R Z5829 u103 103),Z2846,Z2846⟩⟩,⟨⟨(R u1 Z195 1),(R Z4274 u84 84),(R Z6833 u28 28),(R u1 Z195 1)⟩,⟨Z1390,Z4724,Z7536,Z1390⟩,⟨(R Z2293 u76 76),(R Z5618 u106 106),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3030,(R Z6004 u44 44),Z3030,Z3030⟩⟩,⟨⟨(R u12 Z522 12),(R Z4394 u106 106),(R Z7004 u118 118),(R u12 Z522 12)⟩,⟨(R u93 Z1528 93),(R Z5404 u84 84),(R (R Z7667 u44 44) u88 88),(R u93 Z1528 93)⟩,⟨(R u49 Z2491 49),(R Z5689 u106 106),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3317,(R Z6206 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R Z984 u84 84),Z4506,(R Z7219 u104 104),(R Z984 u84 84)⟩,⟨Z1811,Z5480,(R (R (R Z7775 u64 64) u104 104) u128 128),Z1811⟩,⟨Z2650,(R Z5754 u106 106),Z2650,Z2650⟩,⟨Z3551,(R (R (R Z6490 u64 64) u88 88) u128 128),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R Z6726 u118 118),(R u1 Z40 1)⟩,⟨(R Z1224 u8 8),(R Z4650 u106 106),(R Z7377 u44 44),(R Z1224 u8 8)⟩,⟨(R Z2054 u8 8),(R Z5565 u103 103),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u49 Z2895 49),(R Z5845 u106 106),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4302 u84 84),(R (R Z6856 u44 44) u104 104),(R u72 Z286 72)⟩,⟨Z1411,(R Z5336 u84 84),(R (R Z7570 u88 88) u104 104),Z1411⟩,⟨(R u109 Z2320 109),(R Z5637 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3051,Z6050,Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4420,(R (R Z7067 u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),Z5422,(R Z7695 u28 28),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),Z5705,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3353,(R (R Z6290 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z1065,Z4531,(R (R Z7241 u28 28) u44 44),Z1065⟩,⟨Z1837,Z5497,(R Z7804 u104 104),Z1837⟩,⟨(R Z2679 u84 84),(R Z5773 u106 106),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3614,Z6536,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3857,(R Z6768 u28 28),Z88⟩,⟨Z1316,(R Z4670 u106 106),(R Z7496 u118 118),Z1316⟩,⟨(R Z2159 u44 44),Z5581,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2962,Z5862,Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4338 u103 103),(R (R Z6900 u64 64) u128 128),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1474 29),(R (R Z5365 u84 84) u103 103),(R (R Z7605 u44 44) u104 104),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),Z5654,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3094,Z6090,Z3094,Z3094⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4447,(R (R Z7107 u28 28) u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1659,Z5445,(R (R Z7718 u28 28) u118 118),Z1659⟩,⟨(R u113 Z2551 113),Z5721,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3452,(R Z6404 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z1118,Z4556,(R (R (R Z7271 u64 64) u104 104) u128 128),Z1118⟩,⟨Z1868,(R Z5514 u106 106),(R (R (R Z7848 u64 64) u118 118) u128 128),Z1868⟩,⟨Z2753,(R Z5795 u103 103),Z2753,Z2753⟩,⟨Z3652,(R Z6570 u104 104),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,Z6812,(R u65 Z126 65)⟩,⟨Z1349,Z4692,(R (R Z7515 u28 28) u44 44),Z1349⟩,⟨Z2225,(R Z5600 u103 103),Z2225,Z2225⟩,⟨(R Z2997 u106 106),Z5966,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4368,Z6950,(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1496 93),(R (R Z5383 u84 84) u106 106),(R (R Z7637 u28 28) u88 88),(R u93 Z1496 93)⟩,⟨(R u45 (R u15 Z2397 15) 45),(R Z5673 u106 106),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3183,Z6154,Z3183,Z3183⟩⟩,⟨⟨Z927,Z4472,(R (R Z7169 u64 64) u128 128),Z927⟩,⟨Z1750,Z5461,(R Z7744 u104 104),Z1750⟩,⟨(R u113 Z2602 113),(R Z5737 u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3498,Z6440,Z3498,Z3498⟩⟩,⟨⟨Z1155,(R Z4592 u103 103),(R Z7315 u118 118),Z1155⟩,⟨Z1946,Z5532,Z1946,Z1946⟩,⟨Z2815,Z5812,Z2815,Z2815⟩,⟨Z3706,(R (R Z6610 u104 104) u118 118),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R Z6680 u118 118),(R u65 Z27 65)⟩,⟨(R Z1199 u88 88),(R Z4626 u103 103),(R Z7347 u28 28),(R Z1199 u88 88)⟩,⟨Z2031,Z5553,Z2031,Z2031⟩,⟨Z2853,(R Z5833 u103 103),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z227 65),(R Z4280 u84 84),Z6839,(R u65 Z227 65)⟩,⟨Z1394,Z4732,(R (R Z7547 u44 44) u118 118),Z1394⟩,⟨(R u45 Z2300 45),Z5624,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3034,Z6014,Z3034,Z3034⟩⟩,⟨⟨Z558,Z4399,(R (R (R Z7015 u64 64) u104 104) u128 128),Z558⟩,⟨(R u93 Z1535 93),(R Z5408 u84 84),(R (R (R (R Z7672 u44 44) u64 64) u88 88) u128 128),(R u93 Z1535 93)⟩,⟨(R u49 Z2499 49),Z5693,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3321,(R (R Z6232 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z990,Z4512,Z7224,Z990⟩,⟨Z1815,(R Z5484 u103 103),(R (R Z7786 u64 64) u128 128),Z1815⟩,⟨Z2654,Z5760,Z2654,Z2654⟩,⟨Z3564,(R Z6498 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,Z6742,(R u1 Z44 1)⟩,⟨(R u29 Z1255 29),(R Z4655 u106 106),(R Z7383 u118 118),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),(R Z5569 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),(R Z5850 u106 106),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4312 u84 84),(R (R (R Z6862 u64 64) u104 104) u128 128),(R u15 Z314 15)⟩,⟨Z1446,(R (R Z5345 u84 84) u106 106),(R (R (R Z7577 u64 64) u88 88) u128 128),Z1446⟩,⟨(R u109 Z2324 109),Z5641,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z6058 u28 28),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4428,Z7085,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1592 93),Z5427,(R Z7699 u28 28),(R u93 Z1592 93)⟩,⟨Z2522,(R Z5709 u103 103),Z2522,Z2522⟩,⟨Z3375,(R Z6354 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u93 Z1082 93),Z4536,Z7248,(R u93 Z1082 93)⟩,⟨Z1847,Z5501,(R (R (R Z7814 u64 64) u104 104) u128 128),Z1847⟩,⟨(R u113 Z2720 113),Z5780,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3619,(R Z6544 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R Z6795 u28 28),(R u1 Z92 1)⟩,⟨(R Z1329 u28 28),Z4676,(R (R Z7501 u28 28) u88 88),(R Z1329 u28 28)⟩,⟨Z2189,Z5585,Z2189,Z2189⟩,⟨Z2970,Z5866,Z2970,Z2970⟩⟩,⟨⟨(R u1 Z420 1),Z4346,Z6907,(R u1 Z420 1)⟩,⟨(R u93 Z1484 93),(R Z5370 u84 84),(R Z7612 u44 44),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),Z5658,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3101 u128 128),Z6114,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4451,(R (R (R Z7117 u64 64) u88 88) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5449,(R (R (R Z7722 u28 28) u64 64) u128 128),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z5725 u103 103) u106 106),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3458,Z6412,Z3458,Z3458⟩⟩,⟨⟨Z1138,(R Z4562 u106 106),(R Z7278 u118 118),Z1138⟩,⟨(R u45 Z1873 45),Z5519,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2787,(R Z5799 u106 106),Z2787,Z2787⟩,⟨Z3677,(R Z6582 u118 118),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R (R Z6818 u28 28) u88 88),(R u65 Z130 65)⟩,⟨Z1356,Z4699,(R Z7519 u28 28),Z1356⟩,⟨Z2237,Z5604,Z2237,Z2237⟩,⟨Z3004,Z5980,Z3004,Z3004⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4373,(R Z6959 u88 88),(R (R Z506 u76 76) u78 78)⟩,⟨Z1500,(R Z5387 u84 84),(R (R Z7644 u88 88) u104 104),Z1500⟩,⟨(R u109 Z2420 109),Z5677,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3209 u118 118),(R (R Z6168 u64 64) u128 128),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4483 u103 103),(R Z7177 u28 28),(R Z932 u84 84)⟩,⟨Z1761,(R Z5465 u103 103),(R (R Z7749 u44 44) u118 118),Z1761⟩,⟨(R u113 Z2612 113),Z5741,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3506,(R (R Z6452 u28 28) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z1164,Z4600,(R Z7321 u28 28),Z1164⟩,⟨(R (R Z1971 u104 104) u118 118),Z5537,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2822,(R (R Z5817 u103 103) u106 106),Z2822,Z2822⟩,⟨Z3715,(R (R (R Z6626 u64 64) u104 104) u128 128),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R (R Z6636 u44 44) u118 118),(R u1 Z8 1)⟩,⟨Z1172,Z4610,(R (R Z7331 u64 64) u128 128),Z1172⟩,⟨(R (R Z1976 u104 104) u118 118),Z5542,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z2837 u103 103),(R (R Z5822 u103 103) u106 106),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z155 12),(R Z4262 u84 84),(R Z6825 u88 88),(R u12 Z155 12)⟩,⟨Z1376,Z4706,(R Z7526 u118 118),Z1376⟩,⟨Z2273,(R Z5609 u103 103),Z2273,Z2273⟩,⟨Z3012,Z5990,Z3012,Z3012⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4380,(R (R (R Z6981 u64 64) u88 88) u128 128),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1505 29),(R (R Z5393 u84 84) u103 103),(R (R Z7655 u88 88) u118 118),(R u29 Z1505 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5682 u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3237,Z6184,Z3237,Z3237⟩⟩,⟨⟨Z955,Z4490,(R Z7204 u28 28),Z955⟩,⟨Z1786,Z5472,(R (R Z7765 u64 64) u128 128),Z1786⟩,⟨(R u113 Z2617 113),Z5747,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3533,(R (R Z6468 u44 44) u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3769,(R (R Z6700 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1206,(R Z4640 u103 103),(R Z7357 u118 118),Z1206⟩,⟨Z2038,Z5558,Z2038,Z2038⟩,⟨(R (R (R Z2887 u104 104) u118 118) u128 128),(R Z5838 u106 106),(R (R (R Z2887 u104 104) u118 118) u128 128),(R (R (R Z2887 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4290 u84 84),Z6844,(R u14 Z265 14)⟩,⟨Z1403,(R Z5326 u84 84),(R Z7552 u118 118),Z1403⟩,⟨(R u109 Z2313 109),(R Z5630 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3043,(R (R Z6026 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4405,(R (R Z7026 u64 64) u128 128),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1557 29),(R Z5414 u84 84),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u29 Z1557 29)⟩,⟨(R u113 Z2509 113),Z5698,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3333,Z6256,Z3333,Z3333⟩⟩,⟨⟨Z999,Z4520,(R (R Z7231 u44 44) u88 88),Z999⟩,⟨Z1822,(R Z5490 u106 106),(R (R Z7797 u44 44) u104 104),Z1822⟩,⟨Z2666,(R Z5765 u103 103),Z2666,Z2666⟩,⟨Z3574,(R Z6512 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R Z6753 u28 28),(R u65 Z65 65)⟩,⟨(R u93 Z1286 93),(R Z4662 u106 106),(R (R Z7397 u64 64) u128 128),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z5574,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,Z5855,Z2942,Z2942⟩⟩,⟨⟨(R Z323 u8 8),Z4326,(R (R Z6873 u64 64) u128 128),(R Z323 u8 8)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5352 u84 84),(R (R Z7583 u28 28) u118 118),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2330 45),Z5646,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3081,(R Z6070 u104 104),Z3081,Z3081⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R Z4437 u103 103),Z7091,(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5435 u103 103),(R (R Z7708 u28 28) u104 104),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2527 49),Z5714,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3390,Z6378,Z3390,Z3390⟩⟩,⟨⟨Z1101,Z4544,(R Z7257 u104 104),Z1101⟩,⟨Z1858,Z5507,(R (R (R Z7822 u44 44) u64 64) u128 128),Z1858⟩,⟨Z2743,Z5788,Z2743,Z2743⟩,⟨Z3639,Z6554,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,Z6803,(R u1 Z103 1)⟩,⟨Z1342,Z4683,(R (R Z7507 u88 88) u118 118),Z1342⟩,⟨(R Z2213 u44 44),Z5592,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2985,Z5871,Z2985,Z2985⟩⟩,⟨⟨(R u65 Z447 65),Z4354,(R Z6920 u88 88),(R u65 Z447 65)⟩,⟨(R u93 Z1489 93),(R Z5376 u84 84),(R (R Z7622 u64 64) u128 128),(R u93 Z1489 93)⟩,⟨(R u45 Z2384 45),(R Z5664 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6132,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z894,Z4462,(R Z7137 u104 104),Z894⟩,⟨Z1712,Z5454,(R Z7733 u104 104),Z1712⟩,⟨(R u49 Z2579 49),(R Z5730 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3465,Z6426,Z3465,Z3465⟩⟩,⟨⟨(R Z1146 u118 118),Z4568,Z7307,(R Z1146 u118 118)⟩,⟨Z1931,(R Z5524 u103 103),Z1931,Z1931⟩,⟨Z2797,Z5804,Z2797,Z2797⟩,⟨Z3689,(R (R Z6598 u64 64) u128 128),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,Z6658,(R u65 Z20 65)⟩,⟨Z1187,Z4616,(R (R Z7338 u88 88) u118 118),Z1187⟩,⟨Z1990,Z5546,Z1990,Z1990⟩,⟨Z2841,(R Z5826 u103 103),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z174 72),(R Z4270 u84 84),(R Z6830 u28 28),(R u72 Z174 72)⟩,⟨(R Z1384 u28 28),Z4716,(R Z7532 u44 44),(R Z1384 u28 28)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5615,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3025,(R Z5998 u104 104),Z3025,Z3025⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4388,(R Z6994 u44 44),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u29 Z1509 29),(R (R Z5400 u84 84) u106 106),(R (R (R Z7662 u88 88) u104 104) u118 118),(R u29 Z1509 29)⟩,⟨(R u80 Z2474 80),(R Z5686 u103 103),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3260 u128 128),Z6196,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z979,Z4495,Z7212,Z979⟩,⟨Z1791,Z5476,(R Z7770 u104 104),Z1791⟩,⟨Z2647,Z5751,Z2647,Z2647⟩,⟨Z3545,(R Z6480 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R Z6719 u88 88),(R u1 Z37 1)⟩,⟨Z1214,(R Z4647 u103 103),(R (R Z7370 u44 44) u104 104),Z1214⟩,⟨Z2051,(R Z5562 u103 103),Z2051,Z2051⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z5842 u106 106),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4296 u84 84),Z6850,(R u72 Z277 72)⟩,⟨Z1408,(R (R Z5333 u84 84) u106 106),(R (R (R Z7560 u64 64) u118 118) u128 128),Z1408⟩,⟨(R u109 Z2317 109),(R Z5634 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3048,Z6035,Z3048,Z3048⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4414,(R Z7042 u28 28),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5419,(R (R Z7690 u28 28) u44 44),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2513 113),Z5702,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3341,Z6272,Z3341,Z3341⟩⟩,⟨⟨Z1008,(R Z4526 u106 106),(R Z7238 u28 28),Z1008⟩,⟨Z1830,Z5494,(R (R Z7801 u44 44) u104 104),Z1830⟩,⟨(R Z2676 u84 84),(R Z5770 u106 106),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3595,(R Z6524 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3850,(R Z6757 u44 44),(R u65 Z69 65)⟩,⟨(R u93 Z1299 93),(R Z4667 u106 106),Z7492,(R u93 Z1299 93)⟩,⟨Z2156,Z5578,Z2156,Z2156⟩,⟨Z2953,Z5859,Z2953,Z2953⟩⟩,⟨⟨(R u72 Z380 72),Z4333,(R (R Z6882 u64 64) u128 128),(R u72 Z380 72)⟩,⟨(R u29 Z1470 29),(R Z5359 u84 84),(R (R Z7596 u64 64) u128 128),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),Z5650,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3088,(R Z6082 u118 118),Z3088,Z3088⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4443 u106 106),(R Z7100 u44 44),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u80 Z1638 80),Z5439,(R (R Z7715 u28 28) u44 44),(R u80 Z1638 80)⟩,⟨(R u49 Z2531 49),(R Z5718 u106 106),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3437,(R (R Z6398 u64 64) u128 128),Z3437,Z3437⟩⟩,⟨⟨Z1111,Z4550,(R Z7266 u104 104),Z1111⟩,⟨(R Z1865 u104 104),Z5511,(R (R Z7839 u64 64) u128 128),(R Z1865 u104 104)⟩,⟨Z2750,(R Z5792 u103 103),Z2750,Z2750⟩,⟨Z3645,(R (R Z6566 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,Z6809,(R u65 Z117 65)⟩,⟨Z1346,Z4688,(R (R (R Z7511 u64 64) u88 88) u128 128),Z1346⟩,⟨Z2220,Z5596,Z2220,Z2220⟩,⟨Z2994,Z5954,Z2994,Z2994⟩⟩,⟨⟨(R u14 Z465 14),Z4362,(R Z6947 u88 88),(R u14 Z465 14)⟩,⟨(R u93 Z1493 93),(R Z5380 u84 84),(R (R Z7634 u28 28) u88 88),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),Z5668,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3158,Z6148,Z3158,Z3158⟩⟩,⟨⟨Z907,Z4468,(R Z7154 u44 44),Z907⟩,⟨Z1735,Z5458,(R (R Z7741 u44 44) u104 104),Z1735⟩,⟨(R u49 Z2589 49),(R Z5734 u106 106),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3491,Z6434,Z3491,Z3491⟩⟩,⟨⟨Z1151,Z4580,Z7311,Z1151⟩,⟨Z1940,Z5528,Z1940,Z1940⟩,⟨Z2805,Z5809,Z2805,Z2805⟩,⟨Z3696,(R (R Z6604 u44 44) u104 104),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R (R Z6670 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z1196 u88 88),(R (R Z4623 u103 103) u106 106),(R Z7344 u28 28),(R Z1196 u88 88)⟩,⟨Z1999,Z5550,Z1999,Z1999⟩,⟨Z2847,(R Z5830 u103 103),Z2847,Z2847⟩⟩,⟨⟨(R u1 Z200 1),(R Z4276 u84 84),(R (R Z6834 u28 28) u118 118),(R u1 Z200 1)⟩,⟨Z1391,Z4726,(R (R Z7538 u64 64) u128 128),Z1391⟩,⟨(R (R Z2294 u76 76) u106 106),Z5619,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3031,Z6006,Z3031,Z3031⟩⟩,⟨⟨(R u15 Z525 15),(R Z4395 u106 106),(R (R Z7008 u64 64) u128 128),(R u15 Z525 15)⟩,⟨(R u93 Z1530 93),(R Z5405 u84 84),(R (R (R Z7668 u44 44) u88 88) u118 118),(R u93 Z1530 93)⟩,⟨(R u49 Z2494 49),(R Z5690 u106 106),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3318,Z6212,Z3318,Z3318⟩⟩,⟨⟨(R Z985 u84 84),Z4507,(R Z7220 u44 44),(R Z985 u84 84)⟩,⟨(R Z1812 u103 103),(R (R Z5481 u103 103) u106 106),(R Z7776 u44 44),(R Z1812 u103 103)⟩,⟨Z2651,Z5756,Z2651,Z2651⟩,⟨Z3559,(R (R (R Z6492 u64 64) u88 88) u128 128),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,Z6734,(R u1 Z41 1)⟩,⟨(R Z1225 u8 8),(R Z4651 u106 106),(R Z7379 u44 44),(R Z1225 u8 8)⟩,⟨(R Z2055 u8 8),(R Z5566 u106 106),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u49 Z2901 49),(R Z5846 u106 106),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4306 u84 84),(R Z6857 u104 104),(R u72 Z289 72)⟩,⟨Z1412,(R Z5338 u84 84),(R (R Z7571 u44 44) u88 88),Z1412⟩,⟨(R u109 Z2321 109),Z5638,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3052,Z6052,Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4422,Z7082,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),(R Z5423 u103 103),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),Z5706,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3357,(R (R Z6291 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u93 Z1070 93),Z4532,(R (R Z7243 u28 28) u118 118),(R u93 Z1070 93)⟩,⟨(R Z1839 u44 44),Z5498,(R Z7805 u104 104),(R Z1839 u44 44)⟩,⟨(R Z2680 u84 84),Z5774,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3615,(R Z6538 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R Z6774 u118 118),(R u1 Z89 1)⟩,⟨Z1317,(R Z4671 u106 106),Z7497,Z1317⟩,⟨(R Z2160 u44 44),Z5582,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2964,Z5863,Z2964,Z2964⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4340 u103 103),Z6903,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1476 29),(R (R Z5366 u84 84) u106 106),(R Z7606 u104 104),(R u29 Z1476 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5655 u103 103),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3098,(R (R Z6098 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4448,(R (R Z7110 u88 88) u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5446 u103 103),(R Z7719 u28 28),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z5722,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3454,(R Z6406 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z1119,(R Z4559 u103 103),(R Z7272 u44 44),Z1119⟩,⟨(R Z1869 u104 104),Z5515,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2754,(R Z5796 u106 106),Z2754,Z2754⟩,⟨Z3653,(R Z6572 u104 104),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R Z6813 u118 118),(R u65 Z127 65)⟩,⟨Z1353,Z4694,(R Z7516 u28 28),Z1353⟩,⟨Z2229,(R Z5601 u106 106),Z2229,Z2229⟩,⟨(R Z2998 u106 106),Z5968,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u12 Z475 12),Z4369,(R Z6952 u44 44),(R u12 Z475 12)⟩,⟨(R u93 Z1497 93),(R Z5384 u84 84),(R (R (R Z7638 u28 28) u88 88) u118 118),(R u93 Z1497 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z5674,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R (R Z3205 u118 118) u128 128),Z6156,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨Z928,Z4478,Z7174,Z928⟩,⟨Z1751,Z5462,(R Z7745 u104 104),Z1751⟩,⟨(R u113 Z2603 113),Z5738,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3500,Z6444,Z3500,Z3500⟩⟩,⟨⟨Z1158,(R Z4594 u106 106),Z7318,Z1158⟩,⟨Z1948,(R Z5534 u103 103),Z1948,Z1948⟩,⟨Z2817,Z5813,Z2817,Z2817⟩,⟨Z3707,(R Z6614 u104 104),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R (R (R Z6686 u64 64) u118 118) u128 128),(R u65 Z28 65)⟩,⟨Z1200,(R Z4627 u103 103),(R (R Z7348 u28 28) u118 118),Z1200⟩,⟨Z2032,Z5554,Z2032,Z2032⟩,⟨Z2856,(R Z5834 u103 103),Z2856,Z2856⟩⟩,⟨⟨Z244,(R (R Z4282 u84 84) u103 103),(R Z6840 u104 104),Z244⟩,⟨Z1395,(R Z5313 u84 84),(R Z7548 u44 44),Z1395⟩,⟨(R u45 Z2302 45),(R (R Z5625 u103 103) u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3035,Z6016,Z3035,Z3035⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4400,(R Z7016 u44 44),(R (R Z559 u76 76) u79 79)⟩,⟨Z1553,(R Z5409 u84 84),(R (R Z7673 u88 88) u118 118),Z1553⟩,⟨(R u49 Z2505 49),Z5694,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3325,Z6238,Z3325,Z3325⟩⟩,⟨⟨Z992,Z4514,(R (R Z7227 u28 28) u88 88),Z992⟩,⟨(R Z1817 u103 103),(R Z5485 u103 103),(R (R (R Z7790 u64 64) u118 118) u128 128),(R Z1817 u103 103)⟩,⟨Z2659,(R (R Z5761 u103 103) u106 106),Z2659,Z2659⟩,⟨Z3566,(R (R Z6502 u28 28) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R (R Z6747 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u29 Z1266 29),(R Z4656 u106 106),(R (R Z7387 u64 64) u128 128),(R u29 Z1266 29)⟩,⟨(R u45 Z2089 45),(R Z5570 u106 106),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2927 113),(R Z5851 u106 106),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4314,(R Z6863 u44 44),(R u15 Z315 15)⟩,⟨Z1452,(R Z5346 u84 84),(R Z7578 u28 28),Z1452⟩,⟨(R u109 Z2325 109),Z5642,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3076 u28 28) u44 44),Z6062,(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4430,Z7086,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1594 93),Z5430,(R (R (R Z7704 u28 28) u64 64) u128 128),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),(R Z5710 u106 106),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3378,(R Z6358 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u93 Z1083 93),Z4538,(R Z7249 u104 104),(R u93 Z1083 93)⟩,⟨Z1848,Z5502,(R (R (R Z7816 u64 64) u104 104) u128 128),Z1848⟩,⟨(R Z2731 u118 118),Z5781,(R Z2731 u118 118),(R Z2731 u118 118)⟩,⟨Z3620,Z6546,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,Z6797,(R u1 Z99 1)⟩,⟨(R Z1330 u28 28),Z4678,(R Z7502 u88 88),(R Z1330 u28 28)⟩,⟨Z2205,Z5586,Z2205,Z2205⟩,⟨Z2973,Z5867,Z2973,Z2973⟩⟩,⟨⟨(R u1 Z421 1),Z4349,(R Z6909 u104 104),(R u1 Z421 1)⟩,⟨(R u93 Z1485 93),(R Z5371 u84 84),(R Z7614 u44 44),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),Z5659,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3103 u128 128),Z6118,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4452,(R (R Z7120 u28 28) u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5450,(R (R (R (R Z7726 u28 28) u64 64) u118 118) u128 128),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,(R Z5726 u103 103),Z2575,Z2575⟩,⟨Z3460,Z6416,Z3460,Z3460⟩⟩,⟨⟨(R Z1142 u88 88),(R Z4563 u106 106),Z7280,(R Z1142 u88 88)⟩,⟨(R u109 Z1905 109),Z5520,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2791,(R Z5800 u106 106),Z2791,Z2791⟩,⟨Z3680,(R Z6584 u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z139,Z3927,(R Z6819 u88 88),Z139⟩,⟨Z1357,Z4700,(R (R (R Z7521 u28 28) u64 64) u128 128),Z1357⟩,⟨Z2238,Z5605,Z2238,Z2238⟩,⟨Z3005,(R Z5982 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4374,(R (R Z6971 u28 28) u88 88),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1501 29),(R Z5388 u84 84),(R Z7648 u88 88),(R u29 Z1501 29)⟩,⟨Z2435,Z5678,Z2435,Z2435⟩,⟨Z3211,Z6170,Z3211,Z3211⟩⟩,⟨⟨(R Z933 u84 84),(R Z4484 u103 103),(R Z7181 u44 44),(R Z933 u84 84)⟩,⟨(R Z1762 u106 106),(R Z5466 u106 106),(R (R (R Z7753 u44 44) u64 64) u128 128),(R Z1762 u106 106)⟩,⟨(R u113 Z2613 113),Z5742,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3517,(R Z6456 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z1167,Z4602,(R Z7324 u104 104),Z1167⟩,⟨(R Z1972 u104 104),Z5538,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2828,(R (R Z5818 u103 103) u106 106),Z2828,Z2828⟩,⟨Z3716,(R (R (R Z6627 u64 64) u104 104) u128 128),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35143 ok35143)
