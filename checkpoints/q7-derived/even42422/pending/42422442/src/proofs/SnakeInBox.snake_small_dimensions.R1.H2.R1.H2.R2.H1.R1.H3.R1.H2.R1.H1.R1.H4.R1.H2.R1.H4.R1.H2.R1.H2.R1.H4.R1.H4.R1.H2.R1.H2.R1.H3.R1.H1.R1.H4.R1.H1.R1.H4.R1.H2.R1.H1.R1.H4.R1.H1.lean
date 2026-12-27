import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s31752 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819744752848519196) (lf 57349) (lf 57349)) (node (lf 130304812884133) (lf 7527172387765978988572) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197556239) (lf 1008923970718318670) (lf 61028197556239) (lf 61028197556239)) (node (lf 69827109511255) (lf 101164465389580) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 13490004103) (lf 1116987276527599660) (lf 13490004103) (lf 13490004103)) (node (lf 134702322458773) (lf 783720898397323308) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272279) (lf 1107970729880502284) (lf 15101272279) (lf 15101272279)) (node (lf 1720444884026638398) (lf 101165136478230) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10537312403) (lf 918839888039215168) (lf 10537312403) (lf 10537312403)) (node (lf 2056347) (lf 864786791201767470) (lf 2056347) (lf 2056347)) (node (lf 942181) (lf 891803996086911014) (lf 942181) (lf 942181)) (node (lf 3326247) (lf 891803990382641190) (lf 3326247) (lf 3326247))) (node (node (lf 88255274414894044026257412) (lf 1117010363385823267) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687948871) (lf 9371810780636921724982) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943819) (lf 1130534361642156102) (lf 16040943819) (lf 16040943819)) (lf 3318163))) (node (node (node (lf 1335435) (lf 1008895937198424092) (lf 1335435) (lf 1335435)) (node (lf 61026049810471) (lf 9371909845535072895004) (lf 61026049810471) (lf 61026049810471)) (node (lf 1990867) (lf 1130485978969063432) (lf 1990867) (lf 1990867)) (node (lf 140204444672183) (lf 6125057700878335901710) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 42333143932939) (lf 963865988708352046) (lf 42333143932939) (lf 42333143932939)) (node (lf 135802102669491) (lf 7896026213243641315372) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056413) (lf 1130534357884059662) (lf 2056413) (lf 2056413)) (node (lf 17248821441) (lf 9076861016248450646038) (lf 17248821441) (lf 17248821441))) (node (node (lf 118209782145159) (lf 1116998268757762112) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 1116988373153202222) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 16844881968) (lf 1925315) (lf 1925315)) (node (lf 3391803) (lf 17180524592) (lf 3391803) (lf 3391803))) (node (node (lf 10847144912193109418018) (lf 900812294920405020) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933166964805) (lf 9371954895824997842998) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324303) (lf 17181139024) (lf 69826438324303) (lf 69826438324303)) (lf 3309929))) (node (node (node (lf 78582687194285503361908741) (lf 105564391891008) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 35737416622125) (lf 900818892795478068) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 1062934733338279944) (lf 1761367) (lf 1761367)) (node (lf 9372058511608756486326) (lf 140747018371086) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7527046286980775231620) (lf 918833285130903604) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101717107974313) (lf 7896125292435443646508) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810589) (lf 101165472858134) (lf 1810589) (lf 1810589)) (node (lf 3547567) (lf 140748494602276) (lf 3547567) (lf 3547567))) (node (node (lf 1286299) (lf 1144024267454660680) (lf 1286299) (lf 1286299)) (node (lf 17114341567) (lf 7527136372163099492404) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 12349300816) (lf 15906676901) (lf 15906676901)) (node (lf 3342661) (lf 1108019661100728436) (lf 3342661) (lf 3342661))) (node (node (lf 8486322024707295297670) (lf 6715398554930970476572) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416009) (lf 1144019866924728384) (lf 5436416009) (lf 5436416009)) (node (lf 17248936173) (lf 101164197117960) (lf 17248936173) (lf 17248936173)) (lf 3277175))) (node (node (node (lf 4764917767) (lf 878297596391964716) (lf 4764917767) (lf 4764917767)) (node (lf 1482805) (lf 963882481718313036) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1130494775330652172) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284664) (lf 81369229721620) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1204243) (lf 918834384642424867) (lf 1204243) (lf 1204243)) (node (lf 417835) (lf 7379508373079091216430) (lf 417835) (lf 417835)) (node (lf 139653010940118) (lf 138001058660388) (lf 139653010940118) (lf 139653010940118)) (node (lf 3522845) (lf 9002902910864219226148) (lf 3522845) (lf 3522845))) (node (node (lf 1843357) (lf 1144026463994478659) (lf 1843357) (lf 1843357)) (node (lf 1153027620231151800) (lf 9371864822732938641460) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 138004547862596) (lf 16040911015) (lf 16040911015)) (node (lf 3162451) (lf 140753863868484) (lf 3162451) (lf 3162451))) (node (node (lf 15772000427) (lf 9371756723147742019612) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 8265105225299742343240) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852679221) (lf 6051207673089068548108) (lf 7852679221) (lf 7852679221)) (lf 3473791)))) (node (node (node (node (lf 548871) (lf 878307490923020316) (lf 548871) (lf 548871)) (node (lf 1062952877763674276) (lf 9371846795140289593372) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929465358) (lf 1144037459110920270) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826975260759) (lf 140749837533196) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 13490266249) (lf 1144021519279570988) (lf 13490266249) (lf 13490266249)) (node (lf 9002839869819446395028) (lf 9371729710346070769708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930391) (lf 85221681004558) (lf 136904298930391) (lf 136904298930391)) (node (lf 9445881521099734106334) (lf 140747555078166) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12147990677) (lf 105564055650368) (lf 12147990677) (lf 12147990677)) (node (lf 4362575917) (lf 9371810776238875213870) (lf 4362575917) (lf 4362575917)) (node (lf 876579) (lf 972868789379727398) (lf 876579) (lf 876579)) (node (lf 3506479) (lf 140748629082150) (lf 3506479) (lf 3506479))) (node (node (lf 99517145063557) (lf 1144031961552699459) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821732469624815622) (lf 918834384776822838) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742765) (lf 140750777180230) (lf 7315742765) (lf 7315742765)) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 1116978477548462108) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169870) (lf 783720904437121068) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309182611) (lf 85221278351368) (lf 16309182611) (lf 16309182611)) (node (lf 140204310421719) (lf 7305649321597894688782) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10537246859) (lf 1008901984982138926) (lf 10537246859) (lf 10537246859)) (node (lf 135802102669463) (lf 7527136367765052981292) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056415) (lf 85222083657748) (lf 2056415) (lf 2056415)) (node (lf 3195139) (lf 7305658340891777351716) (lf 3195139) (lf 3195139))) (node (node (lf 963870385950048390) (lf 1144021520621748288) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592311) (lf 9371909855430677545006) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 16844980272) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 1108019656671526960) (lf 3350935) (lf 3350935))) (node (node (lf 100617059377319) (lf 1144006674798854172) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 7896107289032050409536) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438094895) (lf 1130538760896692312) (lf 69826438094895) (lf 69826438094895)) (lf 3162479))) (node (node (node (lf 10000375941) (lf 112163273637964) (lf 10000375941) (lf 10000375941)) (node (lf 167130062790700) (lf 918834390816620598) (lf 167130062790700) (lf 167130062790700)) (node (lf 47834326425623) (lf 1098963530357309448) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147481) (lf 6051207677487115059220) (lf 8121147481) (lf 8121147481))) (node (node (lf 3154239495) (lf 963869287243235380) (lf 3154239495) (lf 3154239495)) (node (lf 136901614297257) (lf 963864884029276204) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510338127) (lf 891797948437413910) (lf 6510338127) (lf 6510338127)) (node (lf 3293449) (lf 972878685588357156) (lf 3293449) (lf 3293449))) (node (node (lf 1279055281468375052) (lf 112161125417036) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1581121) (lf 9150449850652492824628) (lf 1581121) (lf 1581121)) (node (lf 909415) (lf 138004548485228) (lf 909415) (lf 909415)) (node (lf 3260743) (lf 1062958370958917700) (lf 3260743) (lf 3260743))) (node (node (lf 101716168319113) (lf 783712102304301084) (lf 101716168319113) (lf 101716168319113)) (node (lf 118760746303624) (lf 9150593972437638709312) (lf 118760746303624) (lf 118760746303624)) (node (lf 2097390) (lf 891787497708224520) (lf 2097390) (lf 2097390)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 864785697394393132) (lf 11208302727) (lf 11208302727)) (node (lf 11363464594523139899412) (lf 117659019165774) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076770979996205891734) (lf 138001058463756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058410180837560) (lf 6125057705276382412822) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 5570224147) (lf 963870386754863158) (lf 5570224147) (lf 5570224147)) (node (lf 1548459) (lf 8264952088618760306734) (lf 1548459) (lf 1548459)) (node (lf 1585320401457315920) (lf 90170356006948) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473695) (lf 1071946878650286116) (lf 3473695) (lf 3473695))) (node (node (lf 303139) (lf 117653516173379) (lf 303139) (lf 303139)) (node (lf 614467) (lf 1144013269854961716) (lf 614467) (lf 614467)) (node (lf 1108016365720617126) (lf 138005084799044) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342675) (lf 1153040265150922822) (lf 3342675) (lf 3342675))) (node (node (lf 1417261) (lf 819740899323330588) (lf 1417261) (lf 1417261)) (node (lf 12248998395249496195084) (lf 9371954905720602493000) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13724918087124272316468) (lf 6125057699778824273932) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 136350381572163)))) (node (node (node (node (lf 1204357) (lf 918823944650850332) (lf 1204357) (lf 1204357)) (node (lf 1062952877763625100) (lf 9150503880653881835548) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750412361) (lf 9372062999808240975958) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826975162423) (lf 891789697402585100) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 5033287691) (lf 819750800632234030) (lf 5033287691) (lf 5033287691)) (node (lf 30239992635415) (lf 810742496161595436) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885001) (lf 891797947900542990) (lf 16711885001) (lf 16711885001)) (node (lf 9408965512754617893054) (lf 1107986673470193686) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 188435) (lf 963875884313002048) (lf 188435) (lf 188435)) (node (lf 4094074909) (lf 9150485876150976970798) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 1071947981182058534) (lf 1990885) (lf 1990885)) (node (lf 3277107) (lf 12348686384) (lf 3277107) (lf 3277107))) (node (node (lf 125906229436549) (lf 1117015865977405536) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023044231) (lf 9371864823832450269238) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429720636300764741676) (lf 129752774836304) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3195235))) (node (node (node (lf 2483101701) (lf 1144021518205829148) (lf 2483101701) (lf 2483101701)) (node (lf 131404458746023) (lf 1008900885806055468) (lf 131404458746023) (lf 131404458746023)) (node (lf 14832836757) (lf 85221278515208) (lf 14832836757) (lf 14832836757)) (node (lf 140204310323383) (lf 9076536752677232869390) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10537246853) (lf 1144009973803499566) (lf 10537246853) (lf 10537246853)) (node (lf 135801968320663) (lf 9150449846254446313516) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728667) (lf 137998641954836) (lf 1728667) (lf 1728667)) (node (lf 3318163) (lf 9076545771971115532324) (lf 3318163) (lf 3318163))) (node (node (lf 5972877333) (lf 963880277192015907) (lf 5972877333) (lf 5972877333)) (node (lf 4228309039) (lf 7084369478396991160372) (lf 4228309039) (lf 4228309039)) (node (lf 827429) (lf 138005084799024) (lf 827429) (lf 827429)) (node (lf 3506497) (lf 118759604551748) (lf 3506497) (lf 3506497))) (node (node (lf 127005875314855) (lf 7379472334386467536924) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852101) (lf 918839882334961728) (lf 48933703852101) (lf 48933703852101)) (node (lf 17114718443) (lf 1099009161364930670) (lf 17114718443) (lf 17114718443)) (lf 3309935))) (node (node (node (lf 1006706695) (lf 117660831776854) (lf 1006706695) (lf 1006706695)) (node (lf 92487031301390908245950482) (lf 1008911880922333248) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103366625961301253300994070) (lf 140747891343368) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775554745) (lf 738671707312914452) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745222795) (lf 1008913530995081268) (lf 11745222795) (lf 11745222795)) (node (lf 136902151184553) (lf 8265105209906579554348) (lf 136902151184553) (lf 136902151184553)) (node (lf 8523604055) (lf 1062934734277804054) (lf 8523604055) (lf 8523604055)) (node (lf 3244303) (lf 90165322743844) (lf 3244303) (lf 3244303))) (node (node (lf 14832345229) (lf 963882483530252364) (lf 14832345229) (lf 14832345229)) (node (lf 1441187619047702576) (lf 7896107282434980642868) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986864231) (lf 138005219573878) (lf 7986864231) (lf 7986864231)) (node (lf 3391821) (lf 118753162035268) (lf 3391821) (lf 3391821))) (node (node (lf 828755251310133384) (lf 9371729701549977747484) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5302231115) (lf 7896125307828606435400) (lf 5302231115) (lf 5302231115)) (node (lf 7986896979) (lf 891787498379329544) (lf 7986896979) (lf 7986896979)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 918828892922937388) (lf 13355835527) (lf 13355835527)) (node (lf 99517816152213) (lf 1008923975550238806) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769431) (lf 1130512367516958732) (lf 66526963769431) (lf 66526963769431)) (node (lf 25502318700) (lf 7305649325995941199894) (lf 25502318700) (lf 25502318700))) (node (node (lf 7748434236364146507923) (lf 1008913531129298998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564843) (lf 7527091332868290822190) (lf 1564843) (lf 1564843)) (node (lf 15101321433) (lf 1130533259848810532) (lf 15101321433) (lf 15101321433)) (node (lf 3195173) (lf 8781623046772594769956) (lf 3195173) (lf 3195173))) (node (node (lf 1351843) (lf 123158389325902) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 9371954894725486215220) (lf 1728707) (lf 1728707)) (node (lf 1621361843396968520) (lf 17181925444) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3490135) (lf 1108015258624950352) (lf 3490135) (lf 3490135))) (node (node (lf 26941055082509) (lf 9371765730346996776988) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756131049612) (lf 1117004865827618892) (lf 129756131049612) (lf 129756131049612)) (node (lf 16712114405) (lf 7305649320498383061004) (lf 16712114405) (lf 16712114405)) (lf 878296495806578716)))) (node (node (node (node (lf 1204359) (lf 107212853329948) (lf 1204359) (lf 1204359)) (node (lf 26941189316623) (lf 1116978477548552220) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513262256791060552) (lf 698136016694919176) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 136905775538391) (lf 9076861010750892507148) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 13624270987) (lf 918829992434565166) (lf 13624270987) (lf 13624270987)) (node (lf 11437260579116744491030) (lf 9371756731943835041836) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 190221820510282) (lf 972862741193359374) (lf 190221820510282) (lf 190221820510282)) (node (lf 17249067233) (lf 891795194960723990) (lf 17249067233) (lf 17249067233))) (node (node (lf 5838659591) (lf 1008911876090257472) (lf 5838659591) (lf 5838659591)) (node (lf 499741) (lf 9150503890549486485550) (lf 499741) (lf 499741)) (node (lf 1990887) (lf 1130538757541249062) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 108856349327408) (lf 3359031) (lf 3359031))) (node (node (lf 8412526037914533249156) (lf 1144050655733727352) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 1144014369366589494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676909) (lf 134150821412944) (lf 15906676909) (lf 15906676909)) (lf 3342691))) (node (node (node (lf 4630618117) (lf 98967322124340) (lf 4630618117) (lf 4630618117)) (node (lf 1071952929991475342) (lf 95668786544686) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269854691476) (lf 85221278613512) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 9372063017957968363702) (lf 140747018207246) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 13758603405) (lf 864790088998453300) (lf 13758603405) (lf 13758603405)) (node (lf 9076626847213796245654) (lf 8265042159511796252716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843421) (lf 1062934734143586324) (lf 1843421) (lf 1843421)) (node (lf 3449251) (lf 90165322580004) (lf 3449251) (lf 3449251))) (node (node (lf 1261056275651919880) (lf 1008916274136809539) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8523341871) (lf 8264961099116549947444) (lf 8523341871) (lf 8523341871)) (node (lf 7852564549) (lf 12349300804) (lf 7852564549) (lf 7852564549)) (node (lf 3195205) (lf 118759604551760) (lf 3195205) (lf 3195205))) (node (node (lf 6715398561535624495238) (lf 8264916049926136627228) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166948361) (lf 9371864829330008408128) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114718383) (lf 140754334695542) (lf 17114718383) (lf 17114718383)) (lf 3309941))) (node (node (node (lf 1543626759) (lf 136352529449080) (lf 1543626759) (lf 1543626759)) (node (lf 12282388627) (lf 963880282695057480) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 698140415009931276) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303956283577) (lf 140747420860436) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1171597) (lf 1144021519816441908) (lf 1171597) (lf 1171597)) (node (lf 1116998273120780456) (lf 9371954890327439704108) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1040479) (lf 747687708499165220) (lf 1040479) (lf 1040479)) (node (lf 3391773) (lf 891802891542118436) (lf 3391773) (lf 3391773))) (node (node (lf 157236471513110) (lf 1117004865827602467) (lf 157236471513110) (lf 157236471513110)) (node (lf 17248559295) (lf 918833285265195060) (lf 17248559295) (lf 17248559295)) (node (lf 7986798631) (lf 16844980292) (lf 7986798631) (lf 7986798631)) (node (lf 3457359) (lf 135247849717828) (lf 3457359) (lf 3457359))) (node (node (lf 3154485291) (lf 810733700068573212) (lf 3154485291) (lf 3154485291)) (node (lf 1053954476615417994) (lf 963880277192065096) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577880243) (lf 9076861008551869251592) (lf 16577880243) (lf 16577880243)) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 963864884029186092) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973625493) (lf 6641611587432091074604) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901719) (lf 1062934733606715404) (lf 8120901719) (lf 8120901719)) (node (lf 208914994790460) (lf 9076536757075279380502) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1946329093) (lf 900825483422728227) (lf 1946329093) (lf 1946329093)) (node (lf 1466523) (lf 9150404811357684154414) (lf 1466523) (lf 1466523)) (node (lf 17248821465) (lf 91269867372582) (lf 17248821465) (lf 17248821465)) (node (lf 3162407) (lf 101166210220070) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 139646433083459) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 864791189248278582) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449960523) (lf 1130522267014070342) (lf 7449960523) (lf 7449960523)) (node (lf 3440987) (lf 9076870070726705397868) (lf 3440987) (lf 3440987))) (node (node (lf 59926403915789) (lf 7896071240443822080028) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806791) (lf 9371909871923351961676) (lf 61028331806791) (lf 61028331806791)) (node (lf 1117027414004498612) (lf 9002749775282748817420) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 810733698323603484))))) (node (node (node (node (node (lf 90117) (lf 878301993364799516) (lf 90117) (lf 90117)) (node (lf 130303739076749) (lf 900805692616146972) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197523471) (lf 1117010363385823310) (lf 61028197523471) (lf 61028197523471)) (node (lf 69827109511223) (lf 1098955282677366796) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 11342520453) (lf 1116999921515298860) (lf 11342520453) (lf 11342520453)) (node (lf 6936804533563976614036) (lf 7895990184446622285868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384969) (lf 698140415144149006) (lf 14564384969) (lf 14564384969)) (node (lf 14093884494345342271550) (lf 972859988790083606) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12147925139) (lf 918839882200670272) (lf 12147925139) (lf 12147925139)) (node (lf 9224227824150015983770) (lf 7896071250339426730030) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 827427) (lf 1130512369261789222) (lf 827427) (lf 827427)) (node (lf 3244331) (lf 91264834371622) (lf 3244331) (lf 3244331))) (node (node (lf 99517413531813) (lf 1117010366271782998) (lf 99517413531813) (lf 99517413531813)) (node (lf 47834057990151) (lf 900819986267308086) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943787) (lf 1130537660177088582) (lf 16040943787) (lf 16040943787)) (lf 3375457))) (node (node (node (lf 1597579) (lf 1008892084880957468) (lf 1597579) (lf 1597579)) (node (lf 61026049810447) (lf 9150593952646429409308) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728659) (lf 738675560167014408) (lf 1728659) (lf 1728659)) (node (lf 136905775440087) (lf 738668407435853838) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 42333143932933) (lf 963865983540813870) (lf 42333143932933) (lf 42333143932933)) (node (lf 135802505339063) (lf 8264961094718503436332) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810587) (lf 1107970730014720014) (lf 1810587) (lf 1810587)) (node (lf 1157564758855778496) (lf 1153052356557783062) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 100065692762246) (lf 1116999922857476160) (lf 100065692762246) (lf 100065692762246)) (node (lf 12685058205) (lf 1144009971320078382) (lf 12685058205) (lf 12685058205)) (node (lf 1990851) (lf 108862053597232) (lf 1990851) (lf 1990851)) (node (lf 3440955) (lf 140751984590896) (lf 3440955) (lf 3440955))) (node (node (lf 10847144907794593103878) (lf 918826693429919772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899528773) (lf 9372062982216054931510) (lf 4899528773) (lf 4899528773)) (node (lf 69826438324271) (lf 17181925456) (lf 69826438324271) (lf 69826438324271)) (lf 3342697))) (node (node (node (lf 9463472261) (lf 105564391104576) (lf 9463472261) (lf 9463472261)) (node (lf 167129056133164) (lf 963869287578779700) (lf 167129056133164) (lf 167129056133164)) (node (lf 65426915254343) (lf 1130533257969762312) (lf 65426915254343) (lf 65426915254343)) (node (lf 2039929) (lf 891790796914212878) (lf 2039929) (lf 2039929))) (node (node (lf 1171471) (lf 918841538447507508) (lf 1171471) (lf 1171471)) (node (lf 136901614297269) (lf 8265060173910305767468) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832738461) (lf 138001058545686) (lf 14832738461) (lf 14832738461)) (node (lf 3178761) (lf 101166076166180) (lf 3178761) (lf 3178761))) (node (node (lf 1269907) (lf 1144024264971190339) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 864790089736650804) (lf 12819292335) (lf 12819292335)) (node (lf 16443547813) (lf 16845832272) (lf 16443547813) (lf 16443547813)) (node (lf 3162439) (lf 140753864425588) (lf 3162439) (lf 3162439))) (node (node (lf 101716168335525) (lf 7084333436405832597532) (lf 101716168335525) (lf 101716168335525)) (node (lf 5973286921) (lf 8265105220901695832128) (lf 5973286921) (lf 5973286921)) (node (lf 17181819116) (lf 891813890416492552) (lf 17181819116) (lf 17181819116)) (lf 3342711))) (node (node (node (lf 4765048839) (lf 810742494416699427) (lf 4765048839) (lf 4765048839)) (node (lf 64324987412517) (lf 1008918477992099916) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061571270) (lf 85221546786828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 140747421024276) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1543675923) (lf 918834384642531382) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371881738282) (lf 7527082325669036064814) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1843297) (lf 90170355908644) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 9076689887159191650340) (lf 3359007) (lf 3359007))) (node (node (lf 1843393) (lf 1144026468625399884) (lf 1843393) (lf 1843393)) (node (lf 1597507) (lf 963869282075787316) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 130852286480452) (lf 16577781959) (lf 16577781959)) (node (lf 3195219) (lf 972886377069412422) (lf 3195219) (lf 3195219))) (node (node (lf 11745452171) (lf 7084369465202851627036) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 9150548940839411433544) (lf 59928820162573) (lf 59928820162573)) (node (lf 8121131109) (lf 828744804203675660) (lf 8121131109) (lf 8121131109)) (lf 3506559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900809546141335580) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062944631225090188) (lf 918820091125661724) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644899552838074382) (lf 1144050653250650190) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826975260727) (lf 891789696731480076) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 900812293645844612) (lf 810743593928343587) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002857884217955877012) (lf 6715425585324827770924) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136903762043081) (lf 138001058480142) (lf 136903762043081) (lf 136903762043081)) (node (lf 9445881521099734106302) (lf 101165136642070) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12147925125) (lf 105558351306816) (lf 12147925125) (lf 12147925125)) (node (lf 4362575901) (lf 900815588220796974) (lf 4362575901) (lf 4362575901)) (node (lf 942115) (lf 1130522264866586662) (lf 942115) (lf 942115)) (node (lf 3178801) (lf 9076861025044543668262) (lf 3178801) (lf 3178801))) (node (node (lf 125906229469349) (lf 1144031966183538774) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023060679) (lf 7896125297933001785398) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693645) (lf 140754334302278) (lf 7315693645) (lf 7315693645)) (lf 3514795))) (node (node (node (lf 1089541) (lf 1116999920441557020) (lf 1089541) (lf 1089541)) (node (lf 91277957943849737030778894) (lf 900814494748966956) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443449555) (lf 137997836484616) (lf 16443449555) (lf 16443449555)) (node (lf 140204310421687) (lf 738668409583337486) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11610988683) (lf 1008901980485607470) (lf 11610988683) (lf 11610988683)) (node (lf 100617327796375) (lf 864785691690139692) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826971) (lf 101165472841748) (lf 1826971) (lf 1826971)) (node (lf 3219847) (lf 747687703466000420) (lf 3219847) (lf 3219847))) (node (node (lf 117659959222406) (lf 918844288233209928) (lf 117659959222406) (lf 117659959222406)) (node (lf 4362592303) (lf 9150593962542034059310) (lf 4362592303) (lf 4362592303)) (node (lf 893029) (lf 118757658394672) (lf 893029) (lf 893029)) (node (lf 3375425) (lf 140753863868464) (lf 3375425) (lf 3375425))) (node (node (lf 96218610196615) (lf 6641602571436743295004) (lf 96218610196615) (lf 96218610196615)) (node (lf 5973286983) (lf 8265042170506912530496) (lf 5973286983) (lf 5973286983)) (node (lf 13503584176538450182222) (lf 1071986464089030764) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3211631))) (node (node (node (lf 11074117765) (lf 11274928163) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 100066833055798) (lf 1466419) (lf 1466419)) (node (lf 65426781003799) (lf 1130537656016338952) (lf 65426781003799) (lf 65426781003799)) (node (lf 8121131097) (lf 675621311187435540) (lf 8121131097) (lf 8121131097))) (node (node (lf 5301723143) (lf 963869282075697204) (lf 5301723143) (lf 5301723143)) (node (lf 106115288703145) (lf 1008900880974069804) (lf 106115288703145) (lf 106115288703145)) (node (lf 8523620447) (lf 85222218137622) (lf 8523620447) (lf 8523620447)) (node (lf 3326217) (lf 1062950678135930916) (lf 3326217) (lf 3326217))) (node (node (lf 156134677913620) (lf 112163272900684) (lf 156134677913620) (lf 156134677913620)) (node (lf 1441187619047702576) (lf 9371810779537410097204) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 974951) (lf 130854233006190) (lf 974951) (lf 974951)) (node (lf 3293511) (lf 1071965570347876420) (lf 3293511) (lf 3293511))) (node (node (lf 828755251310133384) (lf 7895990175650529263644) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490503816) (lf 9371954901322555981888) (lf 13490503816) (lf 13490503816)) (node (lf 2097388) (lf 74772159954952) (lf 2097388) (lf 2097388)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 864785690951942188) (lf 13355786375) (lf 13355786375)) (node (lf 11363716799950764785684) (lf 123156577386574) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9076798002144061472918) (lf 85221546950668) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089211) (lf 738672805482364950) (lf 2089211) (lf 2089211))) (node (node (lf 10134659219) (lf 963870381587324982) (lf 10134659219) (lf 10134659219)) (node (lf 1548443) (lf 9150395804158429397038) (lf 1548443) (lf 1548443)) (node (lf 193520556818520) (lf 137999715794980) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490079) (lf 1098968476817162276) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 117660831105102) (lf 319523) (lf 319523)) (node (lf 680003) (lf 8265105214304626065460) (lf 680003) (lf 680003)) (node (lf 1621361843396968520) (lf 135250333057092) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3359063) (lf 9076861042636729712710) (lf 3359063) (lf 3359063))) (node (node (lf 26941055131685) (lf 7896026204447548293148) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 9372062992111659581512) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712114419) (lf 738667307924226060) (lf 16712114419) (lf 16712114419)) (lf 92369916755996)))) (node (node (node (node (lf 1335429) (lf 918820090991370268) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 9371864809538799108124) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 9372063005305799114848) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975031351) (lf 1153030365653811212) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9597722763) (lf 864786790262095907) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258023) (lf 7896017206044386557996) (lf 65424633258023) (lf 65424633258023)) (node (lf 136904298930377) (lf 1130512367651176462) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249067257) (lf 140749837615126) (lf 17249067257) (lf 17249067257))) (node (node (lf 188423) (lf 963875879145463872) (lf 188423) (lf 188423)) (node (lf 499765) (lf 9371846805035894243374) (lf 499765) (lf 499765)) (node (lf 1876163) (lf 1098969578946330662) (lf 1876163) (lf 1876163)) (node (lf 3326259) (lf 129754720993328) (lf 3326259) (lf 3326259))) (node (node (lf 6641602578041397330052) (lf 1144037461594194016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575462789314) (lf 963870381587415094) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906726093) (lf 138004547862608) (lf 15906726093) (lf 15906726093)) (lf 3228003))) (node (node (node (lf 4630585349) (lf 94569275613228) (lf 4630585349) (lf 4630585349)) (node (lf 131403384938639) (lf 819750800967778350) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443449493) (lf 137997836648456) (lf 16443449493) (lf 16443449493)) (node (lf 140204310192311) (lf 1153011674090078222) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11610988677) (lf 1144009971319988270) (lf 11610988677) (lf 11610988677)) (node (lf 7010591510958326464662) (lf 9371810775139363586092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056395) (lf 891797948303196180) (lf 2056395) (lf 2056395)) (node (lf 3326211) (lf 101166076002340) (lf 3326211) (lf 3326211))) (node (node (lf 5972877321) (lf 963880277192015939) (lf 5972877321) (lf 5972877321)) (node (lf 516151) (lf 7379517383576880857140) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 135250333057072) (lf 7852630117) (lf 7852630117)) (node (lf 3522881) (lf 17181376580) (lf 3522881) (lf 3522881))) (node (node (lf 100617059360903) (lf 7527046286976412385308) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436416069) (lf 7896125303430559924288) (lf 5436416069) (lf 5436416069)) (node (lf 16040943791) (lf 1108016360619688046) (lf 16040943791) (lf 16040943791)) (lf 3342703))) (node (node (node (lf 1543577607) (lf 123156577935456) (lf 1543577607) (lf 1543577607)) (node (lf 12282405043) (lf 1144019869743693888) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215052822) (lf 140754333794312) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956299993) (lf 7305649324896429572116) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 11745222791) (lf 1116991674574110772) (lf 11745222791) (lf 11745222791)) (node (lf 864792845495992488) (lf 9150548925446248644652) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778327) (lf 1071941933532561430) (lf 778327) (lf 778327)) (node (lf 3408153) (lf 972867685371641892) (lf 3408153) (lf 3408153))) (node (node (lf 8117414155484147122316) (lf 1008918477656555596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 175926223028272) (lf 8265042163909842763828) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449927751) (lf 108862053597252) (lf 7449927751) (lf 7449927751)) (node (lf 3457357) (lf 129749620490308) (lf 3457357) (lf 3457357))) (node (node (lf 101166412513416) (lf 6715425576528734748700) (lf 101166412513416) (lf 101166412513416)) (node (lf 99740291179273090748661770) (lf 8265060189303468556360) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577896691) (lf 7969885227341442498568) (lf 16577896691) (lf 16577896691)) (lf 3441021))) (node (node (node (lf 11208417415) (lf 918841537910636588) (lf 11208417415) (lf 11208417415)) (node (lf 103916265447589) (lf 1117010366607327318) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288983) (lf 85221547048972) (lf 6510288983) (lf 6510288983)) (node (lf 208914994790460) (lf 738672807629848598) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1220629) (lf 1116992774085738550) (lf 1220629) (lf 1220629)) (node (lf 1564827) (lf 819750794927980590) (lf 1564827) (lf 1564827)) (node (lf 17248821471) (lf 1071946881670430756) (lf 17248821471) (lf 17248821471)) (node (lf 3227941) (lf 9076861023945032040484) (lf 3227941) (lf 3227941))) (node (node (lf 1368227) (lf 136347495546915) (lf 1368227) (lf 1368227)) (node (lf 11953940561512800755778) (lf 9372062981116543303732) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 197920146899016) (lf 108862053679174) (lf 197920146899016) (lf 197920146899016)) (node (lf 3539287) (lf 140753326932048) (lf 3539287) (lf 3539287))) (node (node (lf 59926672416805) (lf 7379562406379015110684) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472097464460) (lf 1144026463994495052) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 136905641205941) (lf 738667310071709708) (lf 136905641205941) (lf 136905641205941)) (lf 783712100156727324)))) (node (node (node (node (lf 1335431) (lf 963856087935901724) (lf 1335431) (lf 1335431)) (node (lf 61026184060967) (lf 1144000075715428380) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728595) (lf 1130481580922486792) (lf 1728595) (lf 1728595)) (node (lf 136905775538359) (lf 6051198666989325418510) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7453250302387237781643) (lf 918841538044854318) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512784544503578662) (lf 7084369473998944649260) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827037) (lf 1062934733740933134) (lf 1827037) (lf 1827037)) (node (lf 17249067201) (lf 972859988790345750) (lf 17249067201) (lf 17249067201))) (node (node (lf 5838921751) (lf 1008913531800387648) (lf 5838921751) (lf 5838921751)) (node (lf 12953559221) (lf 9371864819434403758126) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 12349300784) (lf 1892547) (lf 1892547)) (node (lf 3408183) (lf 5369266224) (lf 3408183) (lf 3408183))) (node (node (lf 8412526040113556504708) (lf 1144050653250650179) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 8265105215404137693238) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906480301) (lf 138005084799056) (lf 15906480301) (lf 15906480301)) (lf 3178857))) (node (node (node (lf 2483200005) (lf 107214464679988) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260750) (lf 963865989043896366) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134154915823764) (lf 137997836746760) (lf 134154915823764) (lf 134154915823764)) (node (lf 9372063017957968232630) (lf 891813890819145742) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 13758734477) (lf 878307492533633076) (lf 13758734477) (lf 13758734477)) (node (lf 9076653869361651826838) (lf 9150485875051465343020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305037) (lf 1071941933398343700) (lf 15101305037) (lf 15101305037)) (node (lf 3457285) (lf 972867685371478052) (lf 3457285) (lf 3457285))) (node (node (lf 153937533648916) (lf 1008916280780783688) (lf 153937533648916) (lf 153937533648916)) (node (lf 1040447) (lf 9150404814656219037748) (lf 1040447) (lf 1040447)) (node (lf 7852564517) (lf 16845832260) (lf 7852564517) (lf 7852564517)) (node (lf 3227973) (lf 135252279214160) (lf 3227973) (lf 3227973))) (node (node (lf 8486322024707362447522) (lf 9150359765465805717532) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4899512329) (lf 963875879145553984) (lf 4899512329) (lf 4899512329)) (node (lf 140203773485231) (lf 1153003977105915912) (lf 140203773485231) (lf 140203773485231)) (lf 3162487))) (node (node (node (lf 2617368583) (lf 139649252352126) (lf 2617368583) (lf 2617368583)) (node (lf 16308953267) (lf 1008916278968844360) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415303) (lf 738675560435449868) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641107641) (lf 101165002522644) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1171593) (lf 864791194952532022) (lf 1171593) (lf 1171593)) (node (lf 1116998273120764072) (lf 9372062976718496792620) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 15101321431) (lf 90170355744804) (lf 15101321431) (lf 15101321431)) (node (lf 3440925) (lf 7969885242734605287460) (lf 3440925) (lf 3440925))) (node (node (lf 157236471513102) (lf 1117004868713644108) (lf 157236471513102) (lf 157236471513102)) (node (lf 12953559225) (lf 7896125296833490157620) (lf 12953559225) (lf 12953559225)) (node (lf 6912794663) (lf 118757658394692) (lf 6912794663) (lf 6912794663)) (node (lf 3178833) (lf 17180524612) (lf 3178833) (lf 3178833))) (node (node (lf 90068884478223274941366282) (lf 7896017197248293535772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 1008916274136858696) (lf 1679437) (lf 1679437)) (node (lf 9224480056519836713138) (lf 6051171644292049518604) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3383707))) (node (node (node (lf 1122313) (lf 1008900885470511148) (lf 1122313) (lf 1122313)) (node (lf 134702591025317) (lf 6715398563727063498796) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288969) (lf 1130533258238197772) (lf 6510288969) (lf 6510288969)) (node (lf 2089087) (lf 828753600967917590) (lf 2089087) (lf 2089087))) (node (node (lf 3557007381) (lf 900825489529700416) (lf 3557007381) (lf 3557007381)) (node (lf 2056371) (lf 9371765740242601426990) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942040) (lf 138001058676774) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211559) (lf 1098969576328527910) (lf 3211559) (lf 3211559))) (node (node (lf 55528894275589) (lf 139651063988302) (lf 55528894275589) (lf 55528894275589)) (node (lf 11953940561512599404548) (lf 7896071254737473241142) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040960235) (lf 1062958374113345606) (lf 16040960235) (lf 16040960235)) (node (lf 3473755) (lf 9076897092324469669996) (lf 3473755) (lf 3473755))) (node (node (lf 95119232770189) (lf 8265006121918684200988) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 9150593979034708475980) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023543) (lf 9076536751577721241612) (lf 2023543) (lf 2023543)) (lf 810737553593761820))))) (node (node (node (node (node (lf 286725) (lf 864780749122306076) (lf 286725) (lf 286725)) (node (lf 130304812884109) (lf 7896107269240841109532) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929465414) (lf 1144031961552699470) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66528440279127) (lf 140746883989516) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 13490004101) (lf 1144008874291871788) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424759972) (lf 8264925065921484406828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711885015) (lf 738675560569667598) (lf 16711885015) (lf 16711885015)) (node (lf 141304358953199) (lf 1098960780235505686) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 99516339626117) (lf 918841539252813888) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548349) (lf 8265006131814288850990) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 91269867634726) (lf 942183) (lf 942183)) (node (lf 3359023) (lf 140748628983846) (lf 3359023) (lf 3359023))) (node (node (lf 95119098552453) (lf 1117010363385823299) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821735768226848834) (lf 7896107283534492270646) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1941613) (lf 1107994370387132486) (lf 1941613) (lf 1941613)) (lf 3408225))) (node (node (node (lf 1335443) (lf 1008913529384468508) (lf 1335443) (lf 1335443)) (node (lf 61026049777679) (lf 9371954881531346681884) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 747682759421771784) (lf 16309215443) (lf 16309215443)) (node (lf 136905775440055) (lf 828752500919402510) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 42334217805837) (lf 963877534318641198) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107859607) (lf 9371765739143089799212) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827027) (lf 140747891392526) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 747687701318516772) (lf 3162371) (lf 3162371))) (node (node (lf 117657878806662) (lf 1144019869408149568) (lf 117657878806662) (lf 117657878806662)) (node (lf 12684992669) (lf 8265105211006091182126) (lf 12684992669) (lf 12684992669)) (node (lf 1990819) (lf 138001997414448) (lf 1990819) (lf 1990819)) (node (lf 3506491) (lf 1108015258624950320) (lf 3506491) (lf 3506491))) (node (node (lf 10847144912192639614982) (lf 963862689703706652) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852103) (lf 7527172407557188288576) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438291535) (lf 1130533263338471512) (lf 69826438291535) (lf 69826438291535)) (lf 3244397))) (node (node (node (lf 10000343173) (lf 109964250382408) (lf 10000343173) (lf 10000343173)) (node (lf 1369129474381430828) (lf 1008905283852566580) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 48934106488855) (lf 1071941932593037320) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147509) (lf 140747018469390) (lf 8121147509) (lf 8121147509))) (node (node (lf 3154239499) (lf 107214463942708) (lf 3154239499) (lf 3154239499)) (node (lf 106115288719529) (lf 9150503889449974857772) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826911) (lf 85222218039318) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 891813892295540772) (lf 3211529) (lf 3211529))) (node (node (lf 1269899) (lf 1144024269602144328) (lf 1269899) (lf 1269899)) (node (lf 17114325175) (lf 7896071253637961613364) (lf 17114325175) (lf 17114325175)) (node (lf 134156258156708) (lf 138003206307928) (lf 134156258156708) (lf 134156258156708)) (node (lf 3211591) (lf 108857020432452) (lf 3211591) (lf 3211591))) (node (node (lf 92919941079177) (lf 7379481341585722294300) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125705) (lf 9150548936441364922432) (lf 119310502125705) (lf 119310502125705)) (node (lf 1949932) (lf 101164197216264) (lf 1949932) (lf 1949932)) (lf 3424633))) (node (node (node (lf 9597689991) (lf 810742501865848876) (lf 9597689991) (lf 9597689991)) (node (lf 64324987412501) (lf 1117004869049188428) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191327264458147414166) (lf 137998104920076) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1121531563521802424) (lf 140747421122580) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5570207763) (lf 100060793061411) (lf 5570207763) (lf 5570207763)) (node (lf 1564861) (lf 810743595673223214) (lf 1564861) (lf 1564861)) (node (lf 53332690018385) (lf 891802896575283236) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408159) (lf 1153030367264423972) (lf 3408159) (lf 3408159))) (node (node (lf 15033958556) (lf 117653516173347) (lf 15033958556) (lf 15033958556)) (node (lf 565315) (lf 1008905279020580916) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 138004682096708) (lf 16577781927) (lf 16577781927)) (node (lf 3227987) (lf 1107994367903793222) (lf 3227987) (lf 3227987))) (node (node (lf 15772016811) (lf 7379517370382741323804) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 9371909869724328706120) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121131061) (lf 7969669056758351577100) (lf 8121131061) (lf 8121131061)) (lf 3539327)))) (node (node (node (node (lf 1106053) (lf 900805692213452828) (lf 1106053) (lf 1106053)) (node (lf 1062952877763674252) (lf 7896125283639350624284) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523156041) (lf 9150593984532266614870) (lf 44535523156041) (lf 44535523156041)) (node (lf 65428660084791) (lf 76971183210508) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1006739467) (lf 878300895061114926) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424645268) (lf 7084360466799689891884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272265) (lf 85221681168398) (lf 15101272265) (lf 15101272265)) (node (lf 9445881521099733975230) (lf 101165136740374) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 810733704834072708) (lf 107215269249088) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532541) (lf 7896107279136445759534) (lf 532541) (lf 532541)) (node (lf 106994141370981130044981282) (lf 1062940781927301158) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244337) (lf 1153055656166457382) (lf 3244337) (lf 3244337))) (node (node (lf 99517413499013) (lf 1117015863829921888) (lf 99517413499013) (lf 99517413499013)) (node (lf 118210990497927) (lf 8265060179407863906358) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693613) (lf 118757658394704) (lf 7315693613) (lf 7315693613)) (lf 3539297))) (node (node (node (lf 872488965) (lf 1144003926019784732) (lf 872488965) (lf 872488965)) (node (lf 96218744414351) (lf 918828893258481708) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564352149) (lf 101165472743432) (lf 14564352149) (lf 14564352149)) (node (lf 135805995245751) (lf 7969732108252646506510) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 13758472331) (lf 1008913530592428078) (lf 13758472331) (lf 13758472331)) (node (lf 135801968418983) (lf 7896071249239915102252) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728715) (lf 138001058529300) (lf 1728715) (lf 1728715)) (node (lf 3227907) (lf 7969741127546529169444) (lf 3227907) (lf 3227907))) (node (node (lf 963870385950048390) (lf 109962102161480) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532543) (lf 9371954891426951331886) (lf 532543) (lf 532543)) (node (lf 958565) (lf 129752774836272) (lf 958565) (lf 958565)) (node (lf 3408193) (lf 108863999754308) (lf 3408193) (lf 3408193))) (node (node (lf 127005338443943) (lf 6715389547731715719196) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964745) (lf 9150485886046581620800) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503584176538450182190) (lf 1130534364192292972) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3244399))) (node (node (node (lf 11074183301) (lf 13087604814) (lf 11074183301) (lf 11074183301)) (node (lf 3691421747) (lf 963870387090407478) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 1107970729612066824) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693419988264583256) (lf 6125057704176870785044) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5301985295) (lf 1008905283517022260) (lf 5301985295) (lf 5301985295)) (node (lf 136902151184565) (lf 1116987273641574444) (lf 136902151184565) (lf 136902151184565)) (node (lf 794719) (lf 137998776270870) (lf 794719) (lf 794719)) (node (lf 3244301) (lf 140749837729828) (lf 3244301) (lf 3244301))) (node (node (lf 156134677913612) (lf 963882476215304227) (lf 156134677913612) (lf 156134677913612)) (node (lf 1441187619047702576) (lf 7527172400960118521908) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843847) (lf 138005085356148) (lf 843847) (lf 843847)) (node (lf 3342663) (lf 1107994367903711300) (lf 3342663) (lf 3342663))) (node (node (lf 101166412513444) (lf 8264925057125391384604) (lf 101166412513444) (lf 101166412513444)) (node (lf 118760746303624) (lf 9372062987713613070400) (lf 118760746303624) (lf 118760746303624)) (node (lf 7986913395) (lf 972852292208853000) (lf 7986913395) (lf 7986913395)) (lf 3375485))) (node (node (node (lf 10134610055) (lf 878307491996762156) (lf 10134610055) (lf 10134610055)) (node (lf 11363716799950764670996) (lf 136350717116494) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9076798001593970114710) (lf 137998105083916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056435) (lf 828752501456273430) (lf 2056435) (lf 2056435))) (node (node (lf 12013707411) (lf 1008906383028650038) (lf 12013707411) (lf 12013707411)) (node (lf 2056381) (lf 9371756733043346669614) (lf 2056381) (lf 2056381)) (node (lf 193520556818512) (lf 972867689868099620) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522847) (lf 1107975676206120996) (lf 3522847) (lf 3522847))) (node (node (lf 352291) (lf 123156241842254) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 9150548929844295155764) (lf 1630403) (lf 1630403)) (node (lf 197920146899044) (lf 138005219033156) (lf 197920146899044) (lf 197920146899044)) (node (lf 3408215) (lf 1153055658313941062) (lf 3408215) (lf 3408215))) (node (node (lf 59926403964941) (lf 8264961085922410414108) (lf 59926403964941) (lf 59926403964941)) (node (lf 129757137707210) (lf 963882476215320652) (lf 129757137707210) (lf 129757137707210)) (node (lf 136905641320629) (lf 828752500785184780) (lf 136905641320629) (lf 136905641320629)) (lf 107213659275292)))) (node (node (node (node (lf 1597573) (lf 89620667285532) (lf 1597573) (lf 1597573)) (node (lf 26941189349415) (lf 963856087936253980) (lf 26941189349415) (lf 26941189349415)) (node (lf 1513254010252525640) (lf 698134917183275016) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 113038991888536552793096246) (lf 140746884251660) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 11476770955) (lf 864786790463569966) (lf 11476770955) (lf 11476770955)) (node (lf 65424633258007) (lf 8264952087519248678956) (lf 65424633258007) (lf 65424633258007)) (node (lf 1117015867454570696) (lf 85221681266702) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 141304358969569) (lf 82468741349398) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 450583) (lf 963877535526600768) (lf 450583) (lf 450583)) (node (lf 4094009373) (lf 918829986730311726) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 1130537658029604902) (lf 1876131) (lf 1876131)) (node (lf 3391797) (lf 135252279214128) (lf 3391797) (lf 3391797))) (node (node (lf 8412526040113757855906) (lf 1144037459110920259) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 963880284776317062) (lf 1008906378532208694) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726061) (lf 130852286480464) (lf 15906726061) (lf 15906726061)) (lf 3260771))) (node (node (node (lf 1409392645) (lf 95668787241006) (lf 1409392645) (lf 1409392645)) (node (lf 855780147877691534) (lf 900815594260594734) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134155184308434) (lf 891797947497889800) (lf 134155184308434) (lf 134155184308434)) (node (lf 135805189939383) (lf 1153012773601722382) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 13758472325) (lf 819754099167117364) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925158) (lf 7527172396562072010796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1663131) (lf 85222083919892) (lf 1663131) (lf 1663131)) (node (lf 3350935) (lf 90164517273636) (lf 3350935) (lf 3350935))) (node (node (lf 5972860937) (lf 963880284506996808) (lf 5972860937) (lf 5972860937)) (node (lf 8523341879) (lf 7527091336166825705524) (lf 8523341879) (lf 8523341879)) (node (lf 7315693637) (lf 17181138992) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 108863999836230) (lf 3547567) (lf 3547567))) (node (node (lf 127005875364007) (lf 774704903049543708) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 8265060184905422045248) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718439) (lf 140753864188020) (lf 17114718439) (lf 17114718439)) (lf 3482023))) (node (node (node (lf 2617319431) (lf 123158389915744) (lf 2617319431) (lf 2617319431)) (node (lf 12148170899) (lf 918844286421270600) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 698136016963354636) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775325369) (lf 738671708118220820) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 95667109314694) (lf 1144013272338382900) (lf 95667109314694) (lf 95667109314694)) (node (lf 1116998273120780468) (lf 9371909854331165917228) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8523604047) (lf 1107970730551590934) (lf 8523604047) (lf 8523604047)) (node (lf 3424537) (lf 1071946878650187812) (lf 3424537) (lf 3424537))) (node (node (lf 157234323701774) (lf 1008918473160097859) (lf 157234323701774) (lf 157234323701774)) (node (lf 175926223011888) (lf 9150485879449511854132) (lf 175926223011888) (lf 175926223011888)) (node (lf 7449927719) (lf 138001997414468) (lf 7449927719) (lf 7449927719)) (node (lf 3359055) (lf 130849266335812) (lf 3359055) (lf 3359055))) (node (node (lf 101166412497032) (lf 7084360458003596869660) (lf 101166412497032) (lf 101166412497032)) (node (lf 15772262603) (lf 9150503904843137646664) (lf 15772262603) (lf 15772262603)) (node (lf 16443662515) (lf 972852292208951304) (lf 16443662515) (lf 16443662515)) (lf 3506557))) (node (node (node (lf 13355901063) (lf 107213927071788) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447573) (lf 1144031964371599446) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426882121) (lf 137998105182220) (lf 66526426882121) (lf 66526426882121)) (node (lf 25502318652) (lf 7969732112650693017622) (lf 25502318652) (lf 25502318652))) (node (node (lf 1946329107) (lf 1144014371850010678) (lf 1946329107) (lf 1946329107)) (node (lf 2056383) (lf 7896026214343152943150) (lf 2056383) (lf 2056383)) (node (lf 15101305049) (lf 140748495478820) (lf 15101305049) (lf 15101305049)) (node (lf 3309861) (lf 9076870031144286797860) (lf 3309861) (lf 3309861))) (node (node (lf 1400995) (lf 136350381572174) (lf 1400995) (lf 1400995)) (node (lf 11953832472922519257092) (lf 7379562420672666271798) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 197920146882632) (lf 138001997496390) (lf 197920146882632) (lf 197920146882632)) (node (lf 3359067) (lf 140753863868496) (lf 3359067) (lf 3359067))) (node (node (lf 33538393350157) (lf 7527136358968959959068) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062970472097464460) (lf 8265105227498765598796) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16712114357) (lf 7969732107153134878732) (lf 16712114357) (lf 16712114357)) (lf 783715955829489692)))) (node (node (node (node (lf 1597575) (lf 963859940924637212) (lf 1597575) (lf 1597575)) (node (lf 61026184060943) (lf 8265105201110486532124) (lf 61026184060943) (lf 61026184060943)) (node (lf 12470512451469747699730) (lf 698139315229851656) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140204444672231) (lf 6051207674188580175886) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1155085) (lf 95668451000366) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578646) (lf 7527091331768779194412) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810643) (lf 1130533258372415502) (lf 1810643) (lf 1810643)) (node (lf 17249018081) (lf 140747555340310) (lf 17249018081) (lf 17249018081))) (node (node (lf 5838921751) (lf 1116998268757737507) (lf 5838921751) (lf 5838921751)) (node (lf 12953559213) (lf 963865983540903982) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 16845832240) (lf 1892515) (lf 1892515)) (node (lf 3424567) (lf 17180426288) (lf 3424567) (lf 3424567))) (node (node (lf 1368103) (lf 783718704608559132) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9150548930943806783542) (lf 1646665) (lf 1646665)) (node (lf 1067481769849749676) (lf 135250333057104) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3211625))) (node (node (node (lf 4630683653) (lf 100066833752118) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664227982) (lf 1008901985317683246) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134155184259220) (lf 972862740790706184) (lf 134155184259220) (lf 134155184259220)) (node (lf 9150697582724241866934) (lf 891790796243107854) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 95118293049477) (lf 900827139937992756) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653868811560468630) (lf 9371846803936382615596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 747682760361295894) (lf 15101304989) (lf 15101304989)) (node (lf 3482023) (lf 1098968476816900132) (lf 3482023) (lf 3482023))) (node (node (lf 1261056275651919880) (lf 1117002666804314179) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953575607) (lf 9371765743541136310324) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 108864000450630) (lf 6778560549) (lf 6778560549)) (node (lf 3260741) (lf 17181376592) (lf 3260741) (lf 3260741))) (node (node (lf 8486285992611741450374) (lf 9371720694350722990108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 1008911876090347584) (lf 5973352521) (lf 5973352521)) (node (lf 140203773452463) (lf 738665111048454152) (lf 140203773452463) (lf 140203773452463)) (lf 3211639))) (node (node (node (lf 4764852231) (lf 139651064332414) (lf 4764852231) (lf 4764852231)) (node (lf 16308920467) (lf 1117002670025932872) (lf 16308920467) (lf 16308920467)) (node (lf 119311441649815) (lf 1130493675819008012) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956054201) (lf 1062950677062189076) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1155209) (lf 864791188510081078) (lf 1155209) (lf 1155209)) (node (lf 516157) (lf 6715425586424339398702) (lf 516157) (lf 516157)) (node (lf 17114603743) (lf 137999715532836) (lf 17114603743) (lf 17114603743)) (node (lf 3473693) (lf 8707755005684329529380) (lf 3473693) (lf 3473693))) (node (node (lf 1288081174635397134) (lf 1117004865827602499) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 17248559293) (lf 8265060178308352278580) (lf 17248559293) (lf 17248559293)) (node (lf 16577847527) (lf 138003205521476) (lf 16577847527) (lf 16577847527)) (node (lf 3211601) (lf 140751984590916) (lf 3211601) (lf 3211601))) (node (node (lf 11745468587) (lf 8264952078723155656732) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710733) (lf 1117002666804363336) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007157) (lf 1152999579327774732) (lf 2007157) (lf 2007157)) (lf 3408255))) (node (node (node (lf 1188989884648439812) (lf 1008900880973979692) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 134702591025301) (lf 7084333445201925619756) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120967257) (lf 1071941932861472780) (lf 8120967257) (lf 8120967257)) (node (lf 1720444884563640414) (lf 9076545764274534137878) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 29139004465157) (lf 900825483422752832) (lf 29139004465157) (lf 29139004465157)) (node (lf 1400987) (lf 7379562416274619760686) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 91269867536422) (lf 843877) (lf 843877)) (node (lf 3227943) (lf 140748628820006) (lf 3227943) (lf 3227943))) (node (node (lf 10773348923200854310916) (lf 1008923970718318659) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 8265006136212335362102) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1130533262130511942) (lf 15906726091) (lf 15906726091)) (node (lf 3490139) (lf 1153056760375722092) (lf 3490139) (lf 3490139))) (node (node (lf 130303739125925) (lf 9150449837458353291292) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232238784527) (lf 9371954907919625748556) (lf 52232238784527) (lf 52232238784527)) (node (lf 69827109511283) (lf 1153011673955860492) (lf 69827109511283) (lf 69827109511283)) (lf 810733699330375708))))) (node (node (node (node (node (lf 548869) (lf 864776894858919964) (lf 548869) (lf 548869)) (node (lf 846771849111306380) (lf 8265042150715703230492) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100948774286038799349235726) (lf 1117015860944044110) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528440148023) (lf 1062950676525318156) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 110512261111941) (lf 1144008871808360492) (lf 110512261111941) (lf 110512261111941)) (node (lf 9002857885867424759956) (lf 9150368781461153497132) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509769) (lf 747682759824424974) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304358953183) (lf 1107967979624464406) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10537312389) (lf 105558351282211) (lf 10537312389) (lf 10537312389)) (node (lf 4362575925) (lf 9150449847353957941294) (lf 4362575925) (lf 4362575925)) (node (lf 843843) (lf 137999850012710) (lf 843843) (lf 843843)) (node (lf 3457327) (lf 891803991053746214) (lf 3457327) (lf 3457327))) (node (node (lf 125905692598437) (lf 1144031964036055126) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 8265042165009354391606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742797) (lf 1130538759688732742) (lf 7315742797) (lf 7315742797)) (lf 3440993))) (node (node (node (lf 1597587) (lf 1116982328255512604) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122169894) (lf 9372062967922403770396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 1130494775062216712) (lf 14430134419) (lf 14430134419)) (node (lf 136905775308983) (lf 738668408778031118) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 9887797121270128132100) (lf 1008901980485435427) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802102669479) (lf 7379562415175108132908) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827019) (lf 747682760227078164) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 747687702660694052) (lf 3187075) (lf 3187075))) (node (node (lf 117659959222418) (lf 1144019866924638272) (lf 117659959222418) (lf 117659959222418)) (node (lf 1564735) (lf 9150548926545760272430) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 10402529328) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522875) (lf 140753461166128) (lf 3522875) (lf 3522875))) (node (node (lf 88859811120685952352403462) (lf 1008898685977493532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416071) (lf 900825483825446976) (lf 5436416071) (lf 5436416071)) (node (lf 69826438291503) (lf 1071975468972752984) (lf 69826438291503) (lf 69826438291503)) (lf 3309933))) (node (node (node (lf 11074084997) (lf 112161461657676) (lf 11074084997) (lf 11074084997)) (node (lf 167130062790702) (lf 1144013272673927220) (lf 167130062790702) (lf 167130062790702)) (node (lf 65426915254295) (lf 1130534357481406472) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528440393817) (lf 9076861011850404134926) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 5301723147) (lf 963869282075574307) (lf 5301723147) (lf 5301723147)) (node (lf 136902151184567) (lf 9371864818334892130348) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338135) (lf 137998776172566) (lf 6510338135) (lf 6510338135)) (node (lf 3227913) (lf 101166076264484) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 112155421147171) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 8265006135112823734324) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 129754721378412) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 972886377069330500) (lf 3227975) (lf 3227975))) (node (node (lf 101716168335497) (lf 7527055294175667142684) (lf 101716168335497) (lf 101716168335497)) (node (lf 14497161414) (lf 9371909865326282195008) (lf 14497161414) (lf 14497161414)) (node (lf 17181819116) (lf 1062950676256882696) (lf 17181819116) (lf 17181819116)) (lf 3449251))) (node (node (node (lf 10134560903) (lf 819749701120606252) (lf 10134560903) (lf 10134560903)) (node (lf 64324987297813) (lf 1144026466813460556) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 101165472776204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315055288) (lf 9076861015148939018260) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3422740499) (lf 107214598160438) (lf 3422740499) (lf 3422740499)) (node (lf 1548467) (lf 7896017207143898185774) (lf 1548467) (lf 1548467)) (node (lf 1585320401457315920) (lf 1130512369127571492) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440927) (lf 972867685371740196) (lf 3440927) (lf 3440927))) (node (node (lf 1335331) (lf 117658683621454) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 1116991671688085556) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 134150821412932) (lf 15503777959) (lf 15503777959)) (node (lf 3293523) (lf 140750776565830) (lf 3293523) (lf 3293523))) (node (node (lf 8633859947400709554314) (lf 7527091322972686172188) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124497688531386436) (lf 9150593976835685220424) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7852564533) (lf 1153003977374351372) (lf 7852564533) (lf 7852564533)) (lf 112163272884259)))) (node (node (node (node (lf 1138821) (lf 900827138327379996) (lf 1138821) (lf 1138821)) (node (lf 8707709974640019669132) (lf 8265060165114212745244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 9371954913417183887446) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826975162455) (lf 140746884153356) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5033271307) (lf 819750793317302307) (lf 5033271307) (lf 5033271307)) (node (lf 1499191) (lf 7527082324569524437036) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 137998239301646) (lf 16711950553) (lf 16711950553)) (node (lf 9445881521099197104318) (lf 1062950677196406806) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1237015) (lf 963875879145439267) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 8265042160611307880494) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 1130533259983028262) (lf 1892581) (lf 1892581)) (node (lf 3309873) (lf 12348588080) (lf 3309873) (lf 3309873))) (node (node (lf 125906229502117) (lf 1117015860944044099) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007083520135) (lf 9150503894947532996662) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315497005) (lf 138003205521488) (lf 7315497005) (lf 7315497005)) (lf 3162467))) (node (node (node (lf 1409359877) (lf 1144000075715338268) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971431) (lf 94569274916908) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443482329) (lf 138001058430984) (lf 16443482329) (lf 16443482329)) (node (lf 140204310323415) (lf 8781388847497343172622) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 112710479093899) (lf 1116988376039227438) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802505322663) (lf 8265006130714777223212) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056403) (lf 85222083821588) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 8781397866791225835556) (lf 3293443) (lf 3293443))) (node (node (lf 1543675913) (lf 109964249645128) (lf 1543675913) (lf 1543675913)) (node (lf 8523358271) (lf 9372062977818008420398) (lf 8523358271) (lf 8523358271)) (node (lf 827461) (lf 138004547862576) (lf 827461) (lf 827461)) (node (lf 3440961) (lf 12348686404) (lf 3440961) (lf 3440961))) (node (node (lf 100616656707719) (lf 7084324429206577840156) (lf 100616656707719) (lf 100616656707719)) (node (lf 4899528713) (lf 9371846814931498893376) (lf 4899528713) (lf 4899528713)) (node (lf 13503516619794991923246) (lf 1130537662727225452) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3285391))) (node (node (node (lf 1105927) (lf 117659019165763) (lf 1105927) (lf 1105927)) (node (lf 7717953587) (lf 1008906383364194358) (lf 7717953587) (lf 7717953587)) (node (lf 103367511432038939215151174) (lf 1130538755527983112) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956300021) (lf 738671705970737172) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 9961593105863866925062) (lf 1008905279020490804) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 136901614280873) (lf 1144008871808450604) (lf 136901614280873) (lf 136901614280873)) (node (lf 6376054863) (lf 1130522263792844822) (lf 6376054863) (lf 6376054863)) (node (lf 3211535) (lf 891802890871013412) (lf 3211535) (lf 3211535))) (node (node (lf 10537312397) (lf 963882476215304259) (lf 10537312397) (lf 10537312397)) (node (lf 175926223028284) (lf 900818886755680308) (lf 175926223028284) (lf 175926223028284)) (node (lf 843815) (lf 135252279517302) (lf 843815) (lf 843815)) (node (lf 3293515) (lf 140750776483908) (lf 3293515) (lf 3293515))) (node (node (lf 92919873962120) (lf 9150368772665060474908) (lf 92919873962120) (lf 92919873962120)) (node (lf 14497161352) (lf 918844280381472840) (lf 14497161352) (lf 14497161352)) (node (lf 7852679251) (lf 140746615717896) (lf 7852679251) (lf 7852679251)) (lf 3391869))) (node (node (node (lf 11208351879) (lf 900827139401121836) (lf 11208351879) (lf 11208351879)) (node (lf 101716973740197) (lf 139649252048974) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 891797947766325260) (lf 1777753) (lf 1777753)) (node (lf 2056427) (lf 738672806824542230) (lf 2056427) (lf 2056427))) (node (node (lf 12013723795) (lf 1008906378532118582) (lf 12013723795) (lf 12013723795)) (node (lf 1564851) (lf 7084369475098456277038) (lf 1564851) (lf 1564851)) (node (lf 193520556769360) (lf 1062939682415673380) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178789) (lf 140748494864420) (lf 3178789) (lf 3178789))) (node (node (lf 417827) (lf 123151745400899) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 9371909858729212428340) (lf 1663171) (lf 1663171)) (node (lf 197918938923080) (lf 17181139012) (lf 197918938923080) (lf 197918938923080)) (node (lf 3424599) (lf 140751984590928) (lf 3424599) (lf 3424599))) (node (node (lf 33538393350181) (lf 9150404801462079504412) (lf 33538393350181) (lf 33538393350181)) (node (lf 120960038027404) (lf 1008918473160114252) (lf 120960038027404) (lf 120960038027404)) (node (lf 16443662517) (lf 738667309266403340) (lf 16443662517) (lf 16443662517)) (lf 774708756574732316)))) (node (node (node (node (lf 1138823) (lf 85767142006812) (lf 1138823) (lf 1138823)) (node (lf 26941189349391) (lf 1008892084881047580) (lf 26941189349391) (lf 26941189349391)) (node (lf 1513262256791076936) (lf 1130480481410842632) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140204444672243) (lf 1153040261258608652) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 13624254603) (lf 878307492130979886) (lf 13624254603) (lf 13624254603)) (node (lf 65424633159703) (lf 9150395803058917769260) (lf 65424633159703) (lf 65424633159703)) (node (lf 778315) (lf 137998239399950) (lf 778315) (lf 778315)) (node (lf 141304358969537) (lf 140747555242006) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 712727) (lf 1008911880586788928) (lf 712727) (lf 712727)) (node (lf 499757) (lf 8265060175009817395246) (lf 499757) (lf 499757)) (node (lf 1925351) (lf 1107976778201088038) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 17181376560) (lf 3424565) (lf 3424565))) (node (node (lf 8412490009117514285188) (lf 1144037463741677664) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035937878814244998) (lf 1116992771199713334) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676941) (lf 138004682096720) (lf 15906676941) (lf 15906676941)) (lf 3309923))) (node (node (node (lf 2483134469) (lf 107214062026798) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260774) (lf 918829992770109486) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120960776290452) (lf 1130512367248523272) (lf 120960776290452) (lf 120960776290452)) (node (lf 9372063017957968363734) (lf 101164599607310) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 11611119757) (lf 864790095440904244) (lf 11611119757) (lf 11611119757)) (node (lf 9076653869361651925142) (lf 7896107278036934131756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956932425629850) (lf 137998642053140) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3416479) (lf 891802890870849572) (lf 3416479) (lf 3416479))) (node (node (lf 153933104447496) (lf 1008916274136809507) (lf 153933104447496) (lf 153933104447496)) (node (lf 516143) (lf 819754093462863924) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 17181925424) (lf 7315693605) (lf 7315693605)) (node (lf 3178821) (lf 140750777417798) (lf 3178821) (lf 3178821))) (node (node (lf 127005338427527) (lf 7895981168451274506268) (lf 127005338427527) (lf 127005338427527)) (node (lf 5973286981) (lf 9150503900445091135552) (lf 5973286981) (lf 5973286981)) (node (lf 16040911023) (lf 140753998405750) (lf 16040911023) (lf 16040911023)) (lf 3277173))) (node (node (node (lf 4764803079) (lf 136350717468792) (lf 4764803079) (lf 4764803079)) (node (lf 16308936883) (lf 109962437705800) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748119) (lf 698139315498287116) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956283609) (lf 1062930883168043028) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 9597722761) (lf 1144013269854871604) (lf 9597722761) (lf 9597722761)) (node (lf 1116994424628740264) (lf 9150593961442522431532) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 778319) (lf 140747891458070) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 1098968476817063972) (lf 3375389) (lf 3375389))) (node (node (lf 157236471185422) (lf 1008918479804039244) (lf 157236471185422) (lf 157236471185422)) (node (lf 141300197744825) (lf 9371846808334429126708) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986798663) (lf 10402529348) (lf 7986798663) (lf 7986798663)) (node (lf 3408207) (lf 134148203872324) (lf 3408207) (lf 3408207))) (node (node (lf 1400875) (lf 7379508363183486566428) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 9371864833728054919240) (lf 13758980235) (lf 13758980235)) (node (lf 16577880275) (lf 140746615816200) (lf 16577880275) (lf 16577880275)) (lf 3539325))) (node (node (node (lf 13356032135) (lf 963864884028997667) (lf 13356032135) (lf 13356032135)) (node (lf 134702859493557) (lf 1144037461929738336) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973401673) (lf 972862741059141644) (lf 5973401673) (lf 5973401673)) (node (lf 25502253116) (lf 8781388851895389683734) (lf 25502253116) (lf 25502253116))) (node (node (lf 29139004465171) (lf 1144014369366499382) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466539) (lf 8264961095818015064110) (lf 1466539) (lf 1466539)) (node (lf 17248821469) (lf 140754334023716) (lf 17248821469) (lf 17248821469)) (node (lf 3326245) (lf 1153055656032239652) (lf 3326245) (lf 3326245))) (node (node (lf 1466531) (lf 136352529055822) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 7527136373262611120182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449976939) (lf 972886381565771846) (lf 7449976939) (lf 7449976939)) (node (lf 3391835) (lf 9076861052532334362712) (lf 3391835) (lf 3391835))) (node (node (lf 59926672416781) (lf 864776895597117468) (lf 59926672416781) (lf 59926672416781)) (node (lf 129757137707148) (lf 9150548943038434689100) (lf 129757137707148) (lf 129757137707148)) (node (lf 16443547829) (lf 8781388846397831544844) (lf 16443547829) (lf 16443547829)) (lf 878297595318222876)))) (node (node (node (node (lf 1204363) (lf 963856087936163868) (lf 1204363) (lf 1204363)) (node (lf 25841409253391) (lf 9150548916650155622428) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761491) (lf 698140414741495816) (lf 1761491) (lf 1761491)) (node (lf 140204444672215) (lf 7305586271203111387150) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 24740957888523) (lf 107214061289518) (lf 24740957888523) (lf 24740957888523)) (node (lf 101717107957927) (lf 819749695416352812) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810635) (lf 1071941932995690510) (lf 1810635) (lf 1810635)) (node (lf 17249018049) (lf 1153040261929697302) (lf 17249018049) (lf 17249018049))) (node (node (lf 118209782145171) (lf 1116998271643877440) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559197) (lf 1008901980485697582) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 10402431024) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 108857020432432) (lf 3359035) (lf 3359035))) (node (node (lf 10846928735012479320070) (lf 810740302372831260) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453701) (lf 9371909859828724056118) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 138005219033168) (lf 1957999) (lf 1957999)) (lf 3228009))) (node (node (node (lf 4630814725) (lf 107214598897718) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 1144009974139043886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134155184308372) (lf 1130522262853320712) (lf 134155184308372) (lf 134155184308372)) (node (lf 9372063017957162926262) (lf 78070694838286) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 112711552966797) (lf 918833290969448500) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115288719541) (lf 918828887218683948) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810637) (lf 85222217875478) (lf 1810637) (lf 1810637)) (node (lf 3514795) (lf 1107975676205858852) (lf 3514795) (lf 3514795))) (node (node (lf 153937533648904) (lf 1117002671837872200) (lf 153937533648904) (lf 153937533648904)) (node (lf 12953575599) (lf 7379562419573154644020) (lf 12953575599) (lf 12953575599)) (node (lf 16443613413) (lf 138001998348358) (lf 16443613413) (lf 16443613413)) (node (lf 3293509) (lf 1108015263054217324) (lf 3293509) (lf 3293509))) (node (node (lf 8486322021408760414342) (lf 6641611578635998052380) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933703852041) (lf 1116998268757852224) (lf 48933703852041) (lf 48933703852041)) (node (lf 1144045712696983726) (lf 140746615554056) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3252619))) (node (node (node (lf 2617434119) (lf 783720904101576748) (lf 2617434119) (lf 2617434119)) (node (lf 8929043885775664726162) (lf 1144024267790205000) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415255) (lf 747682759690207244) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153058410315284696) (lf 140749837598740) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 9530605704) (lf 878307492667850806) (lf 9530605704) (lf 9530605704)) (node (lf 516147) (lf 7084360467899201519662) (lf 516147) (lf 516147)) (node (lf 17114587351) (lf 101166076878884) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 8781541981979301953572) (lf 3490077) (lf 3490077))) (node (node (lf 1581213) (lf 1117004870861127756) (lf 1581213) (lf 1581213)) (node (lf 17248559289) (lf 9150503893848021368884) (lf 17248559289) (lf 17248559289)) (node (lf 16040911047) (lf 129752774836292) (lf 16040911047) (lf 16040911047)) (node (lf 3244369) (lf 1108015258624950340) (lf 3244369) (lf 3244369))) (node (node (lf 11611234443) (lf 9150395794262824747036) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 1144024264971239496) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121131123) (lf 666609713886167052) (lf 8121131123) (lf 8121131123)) (lf 3441023))) (node (node (node (lf 11342520455) (lf 1008913530458210348) (lf 11342520455) (lf 11342520455)) (node (lf 103915996881045) (lf 7527055302971760164908) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901705) (lf 1130534357749841932) (lf 8120901705) (lf 8120901705)) (node (lf 1720444884563509310) (lf 1153012774138593302) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 99516339626131) (lf 900827140743299136) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056363) (lf 7527136368864564609070) (lf 2056363) (lf 2056363)) (node (lf 876645) (lf 137999849914406) (lf 876645) (lf 876645)) (node (lf 3309863) (lf 891813892429758502) (lf 3309863) (lf 3309863))) (node (node (lf 10773348927598900822020) (lf 1008923977362178134) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47834058006599) (lf 9150449851752004452406) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726059) (lf 1071965573368102982) (lf 15906726059) (lf 15906726059)) (node (lf 3539291) (lf 1153056760912593012) (lf 3539291) (lf 3539291))) (node (node (lf 130303739125901) (lf 9371810766343270563868) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028331806735) (lf 9372062994310682837068) (lf 61028331806735) (lf 61028331806735)) (node (lf 69827109511271) (lf 1153012773467504652) (lf 69827109511271) (lf 69827109511271)) (lf 878300893853155356))))))
set_option maxRecDepth 524288 in
private def p31752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0428687290f3110b621684b6a22f0db488b47ab86da01d423083988f2316bc28687ab0f961e4288bc39d072d40662659018a22b14e42f447ad8f7e1eb2889c1f70a6a0f942c851118426090a887c16b21aa068c14782130246007e00f80d4a21b04bc739505382d6414a885c04501151c7e3ed871f05c544261ce808aa1a305ac86850d38e8a1f2c39c90e921a5441e2a98403070d44160b98fd0887f189c15c443b8876127421f5103863a081a880c62708d143fe1c390fd819e1b443a350fb85ee08d287cc0db1c55414e0d1824720a61be287bc5110c6d43a621990e91da143d622f90f38552049a878c27d05b543be15482d88b2315dc2c850ed8a36147401450eb86ce0a5c85190d5218343043a550e98a723baa157c6170a4d0ab615682af0605439e03e8133026a00ac8528ec71ce639540a7827d210943963e587910a191cfe0b981be8d631ac439f50e38f921eea870c2a7037d437e22f8ffea1bb0d940198378a1b71b6437250d983ca0c0a86bc033216543560b5855b034911ae2358ee8a1a70de476850d18432068a867c0e1025143360998e72a19713e424a50bda17a1252864c1351ca9431e08d8388a18b0de4861cfd30e8943063c086fea17f197477750bd89f23bba85dc55d0c82147c2df445788b2115c25b50b98ae242de81e879aa16b086c0d150b386ca14e41bc446b8d0a3bba234c469094a11aa858c0771fd942be20f8466a15b0a5c84d50ab873a42a62b890a78a5e3b42852c031005a37ca851c557089a0e22850c7810d91427e033808a8577158c035839885730ae417782baa13b0164046800aa13705ac84950998dfa1b463df86d0a12f00440068122a12b003409250938a9e017c0d246518ba6194431e439386da0e4a146c071072d0a2614682e705114246265833b211f19fc846cf8b02b13f4603b8fd0a1170c3418b8a8c8257128424d83450d19049e0958019024d4226310900ca10f05c40258192a04b0cb42669024a10b03ac08650838a9a15c2151c5d30bf10a8615182a1060542061a182b2a0ff03ac092507d8e521e8a0bec169006e07e40be507b8ba641c283cc109050d18fe2bd859c8c7718ec28c863e838305cc2b281c0a0ef0cfc7f050758fca1c9e17187350e4d41ce14e87df0e3b1f1c38e50718aba1a1431c506f8c7218dc1588464a0db10842ed506b82ea077c014504f80ae413a834c01b0a4d419e2ad838786ce0e1a832c36700c60e223dbc7af0f6d418e1298302a0c305cc2b08526a0bf1ccc361504b8752412a82ec1c70ac201a40de46f180fa1bc43e586c4a0b71e7c386c7bf0e1941662b7905783464156399879aa0a71f24385504ba086412c03e5051a07a1d6a827c367070e413603e874320971f24361504987820e9c61b504783ba08d2822c5270cda175c25b504386ce05ac37c8743034a181c1c447cf86560d3235bc7cf0d6e1e14275504186560d3a3e2c30b069d1ae635c87c4a07f0c34339437786ca0dda81ec7c90e8540ee25184b507dd40e60b4817ca06f0c4c339503586ca14bc1d98376a06714bc1db8570a04b40942755031897e0fba817c66b09be18cc346502d8d160a9c11e502b866604540ac5029866e03340ad4f3b86563cea813c3170b1e19da812c35120471e243c58730a0430d04347501f9f961b9a355c00b0d561aa280ec58107b1406e33586170d1a12942ed501989da405e34090158fb21e0a36ac7c70da9404e1a38690a02315242b9500f8a6205f2806c3450d153f3630a85010ae1002600480011f99402e12d8302a01312fc1f950078bea1992802c25305693cee18683509e733ce43248f3aa00711741cd5001803e04927ffc0eb02511a4633586909943107c25b47b983ba081a3d4c7c90f511ac635887b8993f328464f84b69ffb1e0439f4ffb8f961bc237bc26105a91ad635a86f68137051404d4fcd8a5e15c47e283788dc73f343714ff986da0e527fbc36d072d3fb61b68fec9feb133426b8aca9fcb3f943714ff38b3e08ea203c4071fe31af43744fef8cd607042b085650d213fb62b383969fd705cc0e04fe981de048a7f3c0eb02453f963ed87829fc7041c08080289fc3077411d4fdf897e10da7eec36d07353f6e1b68fd98ace0e6a7ebc1730ace07027eac73b0d9b1efc36647558fb61d523d2c7bf0f493f4e3e587389fa3159c0df476b8fb61daa3acc6d90f091af635e87589f9f3e443c24fcd8fb61f323b8c78b0ee13f2e35c876e9f930c747d84fc78e2e1f1c36d468b8cd61a2a7e2c7390f961e727e1c5e5062619d27e0c7170f8e1f4a7dfc1dd046d3ef61aa87d49f7702742c28fb09f73157431c4fb78fb21f327d6c3111f593ed615e82f7047d3ece0ba817706053ec60ee820c9f5f0ba411b4fad8bca19d27d5c3290f1d3ea67cb834e9f4f1cb436cc7d10db13e967cb834c9f47060c19082068e2b1f4438a4fa186de0dc425b4f9f81e6177421c4f9d86da157c03a83969f37094c7ccc1dd06420c0a7cbcf910e591e3e126829c8e671f2437c46c18d821cca353c6a70f1e1432383c7b50e0d1c163ed87049f2b03ac0144f93883e10e27c8c7d10f9d3e3e3958f8d8fb61b8a7c5c7e30dd71e2c37547d98fb61f627c4c09d04193e1e17382b49f0b0c8410446bf8fb21f6c39543558d7e1b7a1a9c35505ba0d4a7c1c30b02953e06266832d02b1) (ReplayFast.packedGroup 6 0xaee73980ef1d5605ac2a7805f073601ac2358ee70d52424c38087290f461f0c3dd82bb0a151eee2a7839d1da21ece297856e8d5303bc02f839b00d63ae42358ee70a9e05ac14782971dda158c8798e2b0432068c38087290f461ecc7fb8563073a400c3bc450b9fee158c77686490c2a14042b6446b81de43e4077805f073611ac776854f052e426c38087290f463f443228eeb0a161bec3e586a90f7610cc72a4fd1a14e15b23ddc0ef02d6038c06e90a91be5142e1b28ed085770db415d80ee8a133b442978365073605cc0778ec7038e3f4414785091dce39cc86f8eed088e19242a580dd1be6036c01c8e2b011a04442b5879d0f361f2c3e486a90f76002c28586148577110422382bb1dd9410e0358ff69ddf02340674ceb807a0de2284c0ef0736429c2358eed0a9633ac77485091d56416475c4ceb878a33a603585ad8abe3fda284c3c500d63fb2235c3c506da116c15d439b9db2443428490830c863b640778ec708d63b9c324864b1dda3bac77790df0552174c1cd8eaa88d73ae484190a71db215342358eed0b5a3aac82187c90f3615ba2d6c50921063b1c2d68e551da200f48538ed906ce4314852446ba14e3b1c28490830c863b642a680ef21be117c1548eab0c76416423545099db244342848eb88e97430c1c345099ce6431c72a90a71d8e038c84186431db215341b380ef19d633a48388eab214a437c0e387450e963bb43e587810c8a1aa43d88eef1dd60d7c16d8ed104ee00f40df8ee901b603747158df3213a100c10e85090b5d431e76c910d1ce6431c75590a720e33b642a6836721de1ca438090d502360e243a587810f4241c2863d0831d8e190c07781c721be447c77650a9806a4272841ced9221a3ae407790a7215205ac76c854d21061e6c3e486f90346086487c474382d615341b390830f361f2437c8743218e06927cdc3431f3542a676c90a9221b0e8c76846df8dbe0b8c3c58724837f071c034817320ba15841178231037d42a67558ed90a9a3b1c852874b0f021e8485450a581de437c7768ed90a9a0d9c1c490a30882429286fc069038e4322838c54d0add415e39487008b5b03bc03384331dd6191477682a921bd06fe0df829f06050e6e8388ee91d7205ac2a68367043641640d184ff0e021ca43a687b307120e6c2d6501182d6404410d9056873711041cd50f381b603ba52ec55d14b943be2a687a30add41660b5821b20b143a682a856ea1cf137c80950d3a0aa15c285bd0b70add4336153865505b1432e0b982a70aca06ea864c17321a542fe32e90ca86f30d942978378a16b1594153865081df03bc75c4fd986ca0de26dec16b034929763428636873719ec31d40ef9b7a03bc1e1839b08823f6476c8ec7216a297485f8eab026639cc03a84611dda192409a8e551f9a0a3c7f34fcd8a9e05ac0d287010e521e8c3e18fcca17f115c86650b59d8e36f4077839b08823f6476c81cf00ee04cc73982a5026a3f9c72a50038c86192c7758eef0ba641c431c8ee90cf615242d684ff0add3f661e183670a9a015c1c4874b0e861e043e487a10d863f648738eea9fb314b43259082873736f407790031d8e3f6452e81331ce601d422b8eab0a9e0e6c38087290f4604d472a8fff05523bb43248779a0663b4222bc17322550e6e2a7836d08ae1de41cd4fd9a0060db40e780771fb1400e6de80ef08de3b641e68ec72006073c1e18a5908863bb422290f31ce542ae25c84faa00743240998e7300e60a947ff40ef9dce03bc85f8ec68ef3159c2af8eab1dd21b260b590b481df36f407783bb1da1115e03b80711d5644a471540efa0063b9c6de86c91caa03bc22e910c81df36f4773845720061b2472a8ec714ba00bc0978e73217a03bc776877900f9297602a912d02e63aaa3bcc7790d9503be03a856321de0aa41ad82d702521944077828a8ef31ca43d1911c8edf12643b787c70ef11b268018ee708ae36f476386c908b611747768e730a96014c88f8a5d21d242aa88fc6451dd63bbc13e835f05b51b267738ec72006115c6de86c91ce601d40758129051e0a941548eab1dda05ac2a78055034a1c0439487a3223a297421986451dd51b2602991231d561b242b1855f08663bb47748eeb0c8a42b482a90108d93447c364807ca1d3449c76846c98a9e1b243c086ff21d24482896c05500a63aac739912b854a3f42894c54f21a143a60388fdca1c314bc826c5490add400e7738dbd1db20ebc8268ec70caa196c7768eeb21c21e843c086c92006190c8745121a1a238aa874c057075e43a476891272105438629686452105413676c8dbd00ae4132869c56521c1429622c8e7288af075485f8456a00744a472a4457839e4484739807308ae0db42b3900288af07548908e73039e36f476c845709061166152812688af015c1d7854d06ce0a940398173024e11041c487430f921b0c8948e5501d6116402b8ceb19d210c422b8fa121a600ac8528097005144a602b83af005e01f2890c1cf1b7a014c89080770ace3fdc1ce8ed10a5e448c22d8eed0a9615bc893c0330f4244963c086c900f9448e03b8fdaa24336f4029904d879642f4826911f80663b42826ced90a9a0d9c1d78441209a0e22869c54d06ce0ebc85e844121a60e2288eced10a5e0e742a5856ea0fb1b2c83e856ea23741f4365470f8d92090c3c0870ea233)) (q (ReplayFast.packedGroup 6 0x1a43cb81c71d8a0fec06e8e2b0a9a1b3c1c38643209538ae764854d070e1b3c3a3847d1d7137ce08180f094b300e46f947db80d21e5c3ed808b008637823edc1c71cd91d6e3ad8414888b408407087db1c3a29643ed8e21039a038470e902101de3f34714805f01ba376c7158445203a389a715ce2d217e38ca3edd02101c203bc7e687db14b21f423edcfcd2042038407787db07f638ba3edc7d100b2073406e902d0fb638ac6f4901d1d4d38ae08a8e2a8fb7016422684450fb640bc758854d0caa0e1c825c4950e8e138c75c502f823a38aa816cea91d6e37c4738c54f011a39a23e8ce7107f61f4252cc11714b140a617282bc8017002c06750219f9a07d40774e6984321f023e8ce6900b639c43e88e6a80171b44005501d807215346f990c30711404625f900f886e400e25683ee8e9700e46f9854d0e9537866f08e711cde3fbe2a683fb00ba00e43a58df29faf1d7c39d45758f3615ce2ba84fd0ae53f466f084451be93b7e1ff83fb1dbd3f360358ff89f6b0f5c04d4ce799ca339c25b4f8786863ed2776c2f705793bae1f0837681c3038400880670249388e6f483e11d4d1f2e7e287b28dfb41543d943fd9d860f846f641f5874e1f2a070c0670116019c7fc80ef1c46037407081c71c4a3b1402e854d07f61b3c1c38bd90c861d1c23c875f1d92105c271849481c3043c0e680e103ea0fec1fe8e2d0dfa13e471946fd892a0b2409343fd9c420e140e68127051e0aa4718864908863f320face291d523adc6f8854f07fa016c10c8ed120a61bf4196870d02b2090c7c681f51dd31cac1a74ee78f6614bc01e8eab8f3a39ce7e98fd89c5f3aa475b854f1da21ccc3cd87b31d9d388e0338ff901de39cc75581c701ba3b9c1fd87cb87663b3a070c0e10f9638bc3678ee909c6190c24a87da8f973a947118e2b0f960a3c7ff4ee99c5e11f43674e23870a0d9c7118ea51bd605ac37c8e2b011a00d43a6828f219e1aca773c3a701c138be7738e291c4238bc37c4ee7882e1d6c399903d1da23aa41c28ed98a9a0e1a768c05b22513b1e2a781a29d731d7c20b4ead8abe0e62755c3a71d8939ce1d38e289cab19142b64e4d8a9a0e1c717d051082d38ae37c8e1ba1821de20cfcf8706c104a61fd8219011a156c3e040e19c5237c40468ea91d6e086402d80e1019e03ac36881290dfa0a3c0cf4df387c240d2675c6690ba6199a3edc3851c5a3aec75687d18ab608643dac7b50df11b3e2a685730f361e7c81e875f070e105402e8ddb07c2389a070ceb71c523aa47298df102d6086402d8035011a033c36786d10dfa067c0d1828f0a0e04a407086aa8f7f1efc75d40a9815200a23e5c3851c9e386c72687c98f76156c10c87b48f8f0a3c32047c387f60fe471747c1819e42640d147bf88863afa3dac74d20ae068a3d7c56103791e6614781268f2f159c1cc45598ab2412a3cac56520dd1e4e1a2902c8f17153c82c47898a9e40423c0c1731fdd1dfe02891288efb018c875477b86ce428a3bbc169201d06060b4818082ff05a40bf437386ca0dca1bac36506e90dee1b2837a834f05ac0d3419f82d6067a1c4c3670711068e0b581a2834305ac0d04735876e33aa376c7350dd91b8639a86e08e9f1e2c3a747298f161e22128c72904a11ace39486b28d971ca436547118f021c421e9c78107a51abe3c086ae80831ed402047538f6a1d4a38bc7c70e2d1c963e887248d771f4435d47518fa21d423b0c7db0ec11c663ed87188d5b1ebc35647758f5e1f020edc7bf03b51d7e3df875e8e431f2c39047138f921c4a352c7c90d4914363cc850c8ed31e5c28647678f2a14323b2c7930a1912663bf84988ec71dec24c47618eea12623a7c77d09311c963bb8498883b1da420e47238eca1072390c76308391c4e3b0841c8e231d9c20e43d38e9e0f4a171c72505c51c0e39182e28d771c8417142518e260942356c71104a1076e38181da80831aec020400b8d5a002a352c6a500151abe357800a8d671acc00547bb8ab6018c1fd83868f57157c1c947a380ba441a3bcc06321a90a361b6828c8e7305cc82e47018cda41b20bec53702f91be603190668d530dbc80e468f89ae40a2346c66b204103c60a180f08bb719b42ed41e782ea079a344c66b0d111946335868c8a1719ac34741bd82e606f20ddc17303750f661b783d882a705040a9419b82e2066a0ccc171033106560b88194832f05c40cb41b982e606e21ccc36d0731097e0bb825e832705c40c94509863219d21cdc5630f550e5e1a2902e872b01dc7eb438580ba018c71042bb85ee0bc415a40ef81de3b641cd805d0ca108462a6836721720e12077c0ef04220e5432182bb1dce0f14285439581de08441ca846b1d8d0e5607783951da20f14773839d1d56153c0b590330f3a1e6c3e587c90e721be41bc80010072068c6f98eb90432035c71543959d560db4077821100ce0e541cb845d0abe3b9c77485090ca343cc715450b88ba42f2284c54f02d6016c11281a30e021ca43d1877888d7071c22b42bb842219243258ec71dda3bac2308563055219420d2c54f02d6434c0d2421185763b1a105c20b05d2084215dc0ef057601a42358ee70a1614241cd450b81de11ac77382bb00d239cc0308ed90a13159c1e28ff688d703bc739846b00b243e2235c0ef0576071c0348e7302623954885839d0a11) (ReplayFast.packedGroup 6 0x37d613c810c8e8f15241fc87468d9315543644df187fe3dc26f7c279033137ae29e83768f6b14f477545538aa600b43da4de184a60ada6edcfd90f971d04365807c8f8701f482f81a28f6b0fe4827474b825e3a82280c0371bb204bc79f82791ccd0ea62b381bc82530ea47b8403781ba04a404481291e7e071c7858f250e963a8402f854f03923bcc70c803703e21ddc377873321a2391c03281a304363de47fd879d0a0216b47b58f7108630e9c2b741299ee2386421881290f6a022c1ce83c51ed61f0c7af47b59c323c940238f5f1de6082c0f887b482533c94027806b00d201947b58f0b0252391a3a5ce1908623d7c3a5839d078a3dac7b887c38a9a03823a5ce190e963d7c792909f008e3bcc10581f11ee21ed61f083f114591d2e79f84311e4a07240e38ef31e1614c40f8854f0da21bcc7fd870d0f3a3dc42b78243073a0e9c10d8f6b1ef211743d54747a16e0e1a368c03703e240e2280c52f1ebd11ae2a181988887094c1a182b688633cfc3a38f770da23bcc22184311e1609e423585008e93090c82d8572888710c478587491e7d10c63da874b088610c23a4c74700d61b447798749008e06642878fdd0a8611ac20f84350f7f126c23347bb8a1e3fda3dac74700d61d243688ef30f5b011c045479786423ec23a6c0bb07e11d2e3a3806b0e921b44779804722111d263688ef303923cfa3a3cf6b1eee036c06e8e471ee2386402e83a507f61d2c7af47459ff61e742b746fd87f63932368cf5f007e14f47bb8f2501b603747238f711c320ec40f883e1011a1e5a367c0630ab61b22221c39d1ebe110c7b8457f808e082a280c5011d41140e39f81bd03323e6c0cb45018262399a22cc2f10419110e2a780d701c23862218cf5f1c8e3c941fbc54f0df90fc61f8849f07ed10b62ad806304360fe43da44178b3617121fec2330ac23faa0ffc2330f5d03863e58a58819f10c4216400381de038420b80030f7638a40678e1d00c20e747138e2521be38c4226901d0d9d033e00184171c5e1eec71480ef01c201a41ce8e27019e1f0c2b0873f054a3892067c0dd1bb60f8475c400381de37c41fd805d01c20e742a683870e8e1b443a28fd307fa105c06e837d08b207fc6f08e2d0886140439c82131cde033c0018fd88a030fec02e854d070e1d147e985011bde37dc7ec80030f4514061fd805d0a9a0e1c3a28fd3011a29643d18ed488870374281852d0a5e3b5c2198e5083ff03bc1fd805d073a15341c387470da2071c06e90df03fe110c2bf808d0f46033c28082130e7115fe6fa86491bf5140677a86491de1110e02e854d070e40f43cd87490eea1d1c3d686d121be071c034856b09fe14043e884430ac21ce439f8213051e033c0468dfb1fa21852221c05d070e1d243ba8ef51de239dc22181150c2907fe02e854d070e40f43cd87490eea1d1c36880691d761d343df8ebf1bd615ac0468501019e1854109828f037102560ff857f01290ff607780e1073a0ff46f84ecf867a0d82762c4eb1d6f1c943c243fd80ba0fec2a683870e8e1d7c20a80dd07f91e8e02e87a3043a43f2711c253050537c620b806901c20e740778ec508de0f1476780dd1be229641f0873b0ebe3adc72984151dba388c2e08ee49d8b03843dd83c69d53096c3804e6f9cde37bc02c8eee83cb07942934ea79f8a15ca711cfdb1dbd388622386149bd31e742b547dba07a1f6a3e8c21d0b5d1eee20b80691fb5079e2c18095812a079a3a6c6491d66437c75f4417882e388407780e1073a389c2a787b30f3a3f4c52c86cf81ba376a20bc0e1073a03bc20b83fb00ba1b3c2a683870e8e1d7c06e8e2308291b3e070839d082e03bc3dd874d20ae156c02e837d0d9e08640d39021022a1f42367c0e1073a105c077805d07f60374716441781c20e7407786cf1d5201ac20b80dd1d4e388c6f48eb9882a3ad67eb8a589ce33f4c1b94e538a6a023401c81f70f2f029c7ea83768d9f03bc0708e2f0d9e3adc10c805b073a153c76d8ed120a6190c39983490f3615bc3d9852d1d9e3b84762864905b60b643cb827d0552394c09887d08d9f016c1ce83c501ba1b3c6fa8ebb1d7239c2367c05b1d6a153c367902f1da239a4399808d0f361ecc6f74eb59d6a37ac2a78a5907c21cec3af9051205e1052828ca591fa61e74297856aa097138c0b250218f32069a76dc6cf1d6d39467e9805d06ce39446f780e3011a40843554eb99db601ac75c502f80d640ba769c3df20693b3e76983c51d9d40be1ff8fdd0c92158c2af8ef4a05b0d14181502194b200d47284ee38a5615aa764c06720fd3b0e2af8fdc9d730ffc7ee855f1de13abe13e84349c671d8436b4e2f81120382715c4b9086d1f2602d87c88fb71e6c3d9479780b63b8c3e48ebe8dfb1bf476846cf9da21ccc2ba44458ba6193c52e441787fe3f742af8eae81c303bc0709021088a01a43cb84171c3a38a4367808b0086389c6ed8061203a113471890c91c491b3e0e38e24882f111403487972042038407787db00b21b3c045802b0086011471583fb1c5e38cc2a683870e8e40f43af879b082e138c24a86430cb615ac296852f1dad38ce719854d070e1d14758cfd306f138ce72881311da538be6f6874b1d8538b675a874b1bd538ae02c8ecf1be2394c1b28a59011a038c39b86a5022e24c2367c0ef01c2408422287db00b2))) (q (q (ReplayFast.packedGroup 6 0x2ad28b2c14101f626ca655c0fb1955458e25184b1087945860a2915f84660352729c3e51ca5457603d80de8f4f1e9c7fe8376a2b7036c11d4e299c521bca8acccaf025e331469c9157854a425a8aac4cd21f1454e02b915180fa446c3d9513da2a244f463c515183e207dc6775143828a035289fc2eb05fa083425a84a3227e34b4631914307e6336c0fc887107c6349a8a1cc631a5a0bac17e820d096a050c251814502e2452401483f51a3e0db41f285350072348c1d1892b06ee02243a08c290d96450a8a5ccfd043232328a4c143028a452a89fd13f05d60bf410684b50286128c0a2914903e607dc62d817100520fd4635836d0a2631bc0cb914118e60e7c495914f81120f2a8a6c14501aa084c3e1514b832e05c42898028a2930bac17e820d227e128c25a83f5228221c28a2c32d069d21c60a1814510e221cc014513f8286051489f80291abe0bac17e820d02e233bc63c81f1096a128c1fa914510e1451e04481cea27f0bac17e820d227e31e4686836d1af6357c01c83a30a5e451c7fe8fd8a28f156c3d084311b2144fe25a8143094605140b980290a260fd489f8c79228e33bc0cb8d478386351a8a3cd5f03e221cc8a2c3e11b21450e02b807ca27f128c25a83f5227e128c25a83f503e621cc8a0d14118d60f7c639513f8a2644fc0fb887322830f941f18d56a27f316c0cb81c318cd21860a1814510c2217c014513d83e6316a89dc11702ad44e613d8194a26f02940a651358b26165c293513386e20db423251318a7e10d2897cfa90ced44b638e872ea25705d40b98234a253132c3925125883e11b2890c41f090610da88fc1e3047544761b783eca22f132c750901509d5443e26384cb178d3a8619a8ea0a21b1d6427551098eb213b2883c38b078d43f625684a708cd43e60ad90f39fca13aa877c1a9047143ae2ce85c4a1ab187c11ec4df0ca108e611e82f104713d7e7af9026a1a706a415c50d18d32430e2dc90c2a19f06a4863c2bb046d43163608498a1870d1c28541bb8aca06ea860c42701e142fe24e8466a17b0cec26c8680a173137c34650b78a82065a7bbc0f31eed42a613e85f8a0eb180c12690750cfd3fce3418f8b02b91c260618ff284531c2411450a78a820652852c6210ca1428e35d871b05311c263758708a13b06a411b4ea189963a8284cc58f0cf1424e34990838b72422283ec2df04d541c60d99080a0df1abc3b4506d8b3216542934fd189a23f42833c32f0cfd40862f29020a0bb02cc82e505f83ba0d1c11d505d815600a282dc183039541661298286a0ab129c1f94fa59f4a19d2829c5fb20a3043c15c502f89b23afa1a6c34d1f2e19da810c24d1dd50a6e0ce829a9dd70c4c7758674a03b1c743734ff18ac206ea7edc5b9068e08dc037823a9fab06cc06982349fa3180433f4fc189ae03340ae4f95840e3df62a081989ef70c642c286769ef3107c2324f778bba0a1a7b8c3d108113dae03780289ebf1f5439484e69e7f166c05d820c9e4b3fc42044f0b867619fc77acf8b02b53bce2c2820c9de316a43404eef81f6052a775cfc104d53b967c88fc29dc30a2c76fc2f704113b7604e81489db7135475f442b885612da76bc37f08a53b56309867e9d7f0cd4750c6030cfd38c6126871e826f38c409b47718ee21f8a739c5632085399e2a181949c8f0f6425b4e318db21b4a713c04d0325386608785fb056d37660d482348da314f436847d180da3e52075c55b0345007e220801e806f00dc6ec80eb1de638c4029805500ae3a847858f6b1bee3cfa3a5c06f07f9007e036801f02591bc603681248a0300c43788e4c81d700dc6ec80eb1ed613fe02b8e2681d7391c07580d91c3103ae27f855f1c8e01c488b80371bb200c40bc80eb1e4a39340ea81cf0dea0ff485082a500fa014c75040eb9e4a1f4401b8dd909fe391c0ff8f0b00aa03ac779803100fa1b147fd85011c9a38623a1c54f0a6215ba280c0d91c8d04a603885ac81d713fc01b8dd91d7e03ac1ce85ad02523daa075cebf09fe03ac7b5855f0b5a3f7424185011cce39bc7bd80371bb213fc72381ff1e1614b42a78f770c9615c43ce8fd321ae3d7a280cebf01d63dac27f855f1fba00dc6ec81351eee11743a540eb9e7e13fc72381ff1e16156c75f80371bb20154075850104f23a84733910f006e376401784ff1c8e07fc78580550dff449437f40eb8e863a840758e6709fe391c0ff8f0b0ab63b9c7af40eb9d7e05c4723804d01d639cc0cc81930a2600a4835809304191d0e01b8dd909fe391c0ff8f0b00aa04bc733804d0e853afe01b8dd909fe391c0ff8f0b00aa0034038806d1ed63a841d78f3f0a021d0e0cc85290e86190c16d835f1ef93aee019837883ff01bc0ff4eb98096065a73bc073054a1cfa739c04d04fe064c19290849cdf01342a18281033139463b6844e9c8f00dc6ec8e4700a238c2726c5310da138c601b8dd91ebe0eec019852f1bb538be73986c48d53025c3544e2d8e5a0d3a714c70d0485389e2a683af006238962988df09c3b14c42a487450da137ee016805100f937de0e1845689ff1f4427f8e191ef215247b880e11ebd37c683e807c8fa300dc3e88dd889ff00dc6ec84ff0fa30f047b844ff9bee00dc6ec80d91c8e014403e80d91c8e3de42a486c321421ea43d08f250ade13fc6f887d09bef00dc6ec80331ebd) (ReplayFast.packedGroup 6 0xecc61843fd87760f046ab439b9b4e43846ad4189810e30b41cd814518ee00b4379818907fa153402b84ff209e03bc1fc83fb19e632148a680d5046633621fec4b50956128c2588ce70a02387402a805100a635fc6808c91199207fc1fe82a503a9268e6a984ff19c5062601684b5094605141f783cb0312354c6ab854d209e154c1fd8d63191a457c8b64189805a06246b9854d22a506260b88143028205141f080e112562954500854d005206240268b4d01f632ca379cc2d010e0e6c63b8143094612c40a2836d0de6308c67681711345308e2808e1d00aa01446d38d0922c23262379c195010e0e6c6168c7702821bcc65485c9184613e40b2835f19bd308e0ca8087185a0e6c63b8ca906da050c0a28171005201346118caf025a04bc662451f8a3e1672611c36d18461e747e98cb514b204bc0968cca984743843d985470a96308c6d94ca98de60db4016857b0b82157c65486c521423f4c3d08cf502e215042938d6f14b21ecc859854b1b32174c6ce4cb5828605140b88029009a32d452c8cae995300b46fd807d00aa014c0968cbd22c2320a379c1f11c9a1404379805100a61c341218213025a450c6414c7798ee32a467c8c5b0062335c3628fd318d6316c01885311fb1335e03e805319ad33e6654836d028605140b88029009a315c0978cd7825a3162654cc6f0a9a015c6358c5180664542624cc5b09fe31ba616cc49186230540a08c390b9229641f0873b0ebe30b420c84e31be11e8e04684030f4531263da81949847116c7ee479588b642d21cdc39b0f2a30c23dac5c118a11e56043879518d61ed42b949a38052013421b47b5805a1e743d08ffb2142393403e8ce30266015c02a8d39198a354c6fb8cfc8f2b11bc0ca86430c96192425184b11a72359c3ca8d6a873711bc04381950f6a190c32586490736128c2588c2d189231343cac53f0ba642a421b439b9d763f4c3ce87b3010e06543da8ebb1fa61e7487086490c8611bc25184b10a9a153c21a9131086e1e541cd8db31a96174c8544795895612c46bf8d851b12340434285d30f290e6e23785c1079e36dc1cd89a28f6b1ed47538eba934704cc66b47b5982a30b43da85470a96153c6268c25054e43247f581c30426308c0f887488f6b00e42978eab0ae106962bd9060810f346c043814313460494091828f054a0aa467c8d33195234ac89f8649034a318c02a879d18523f4c3da4ca9896211bc255846306da34cc3248143028a34ac014817119b614c40d2805500b630a406d8c889347021c65f89a308de32a40a18141094612c4757810c9347268c0434d2b876e347a4d1ccbf13460114654c1311951268e4d18cbe98c7152c3248570934704cc61447b5808a347c39a8ca8810f021c68f83b31a4d04b60a1845d0249021e3da913f0056318c25a8141094604b402380451a3e336c6548d2707de29641f087410d6a05fc07d89a3010e2802096c7b5227e00ac6958c29025a44f403e513f8a5e347a89ec6c51fa600ac7ec8d1e9b570634103412d8286015c02a80531a4633e465f845d025a0a9468d47b5828605143da802902e633e42a78daaa1db13e46f8c35f02c936ae6938c631a3e28b61d980e08f6b349c63184b509460db468f83ef1a460ecc1f0892b0796296439d875f07c20ecc06d841507f63222368c143028a43b229bc5170b39065629b8d1f0a6e318c696913f05d60bf410684b5094614d41f283f50da207e466d8047009a30a46548195026a34aa0cac04d008e30a401584a309621ed41dd83770e6e1ccc51681951973150c21e4a2d809a32a40238c29028604bc65f8d1b212e04940e1828f08ba33e43bc8d228f6b011c61483bb031229540268ca9008e30a40a18141025e32fc68d9097024a0afc24381648da3128c25a83f50a6e318c69683e5227e0bac17e820d0da2013468d9163195209ec8b28a8e8da314dc6318d2d227e00ac66d83e50a6a0dec3a086b502f914de29b913f145a31040238cef1abe31e401586d107663642368c6d10dea3ff43da4a2d8a6e44fc6af8c79005628b4677804d19720eec6f8913d207236aa89ed143046645ac68650398a923b9a6f8c537227e357c0158c79077614bc64d8e2f1bf528b636886f521420eec6fd807d1c3a326c02a8dab228608cc68647b58f6a364229bd13f145a14dc25884a3008a10da29bca2d227e171429b90391be1448604680a6a07330f40fb82eb05fa083425a84a307e630e41f180df079e2ad409483a5186928b617582fd041a44fc2e285371be200ac25a84a3145a0fcc61c80df186207dc1f18141028a14d481c839d06ee1cec38680d5042609141a4848d02c940e655a8129073e30d2516cdf1096a128c1fa81f72282020c5164df1805630540238c6b227a316c3bb86f51ffa3b4c63945378b8a459c6f88c6f0abe44fc2518537009a3fdc8908fdc8a6f459c03d913f005644f462d853722d240e26f8d13f005637c281cd13d2072316a6f8c0570a560ebc2a68df0a2db45ac67e5167a282459a8b4c6f30e1a090c109914301bd459e8b384b509460fcc03d85c5227e00ac17582fd041a051406f91691ae604a41ce80d5046634148b5c0550a9e45328b4c0c303ee01ec0a285cb07822ad41e7846f09f22b0c7fa80d521f216e419d8ac6a2cf12d425183f303ee0bac17e820d22820df403d83af0796)) (q (ReplayFast.packedGroup 6 0x376a387c14121d9035e17e82eb028205140218209018101e60ca8c79028605140b8804b0f82343462b80790052357c1b68d7b00c6156c38780d7188200cc8a6470f832a31e40a2804b028601e4696817100520db46bd87c11a1a0bf41798c9b046a33b203cc07919a21f2469640798e1e35ec62b87c11a1a043c55a8c9b00f234b23e4c70f1af6315c3e08d0d00da1f2464d407985fa0bcc06183fb043201e411a808116151c3e0278c570f8234340ca8c79009612d40a084a3028a01ac0388c411936357c1f68033018207a469682190e1e01f262bcc5718b601ac6394c5b832a31e402581710286051463b80288f83316c6358c4100d21f0463bc36d18e7357c1cf8d7a98d7316c1da8d5e98b7316c037806900ee326c6a38d7b07f60f2c52b4c5b832a31e4025817102860514014836d1af62ad464d83fb125e05140a18171032a31e4025802906da03741e54ab5832a036463c4195813a065464d8c5b18d62ad4620802d00aa01f43628fd314b2357a635cd0d00de021a62dcab518af0f046204ab5832a326c04e8ab48f83050c0a28cb4832b02743e08c4118ae0fec6bd806b0329315e62b8d0d018612d4251809d07e60bf4175814105e6083469682350432272458a80a51501315e3e08c41013a01a40ca47c1818602748ae4555844a15541ff87c098ab0f042a78e24982b13640ad4ab580ca065251cc071228528be0269148945314ac2b7494999a604cc6d3489d891a13ea44cc3190ced21c669383f91a45217e34787459f1e0d3a37eca57019a28d21d4c07707511b46396834a8a030e9c37e4457872e16fa1c2c4d9205e3e2c81540e1810e0e1460c8071186a01bc612855b182a30e41d380e118610e1606180de838f187c23141898286050401785011bea315a043c08708ae32cc0ca408783120e140b98087028605140e386d1038a1d141b688708e8b12d425584a3096221843a28a5901c21d042a686b51c9a339a3a2cd5319c6153472685310e891b4642f86d110c30e9c1d98d528da3217c1c284570ac206f410981c70b3e06743688d5318ee153402e808d07f643fa368c14502860e140b986d10052071c25a84a307de0f8442446d190be021c1c2818908ae07fc0e382fd05d6011c10386d107c2296439d87410ebe1ad420a8e4d190a0fec672485f870a06240b984570ac2050c0a2836d113a00a2368c04710c2021451541c7870a115c0e381ff031205cc63583b318aa050c0a286d100520db463783fb10991b46635804518ae319c8648c810a963b9a0e3c189070a071c6334457896a06241c284a302e60fbc22b82eb05fa071410381950106217a22bc189070a05cc0438143028a115c3688c7311320db41d480290426011c077889b9c52393244cc6d11b2a06246ab8c73010e35cc1d187a319891b460c4838505fa0bcc44c80470da2226a44cc08703120e1422b84b5094605cc1f7819505fa0bac103885f1132159c44ec0851fed226625a84a307de28bc64c889907c202141d98ab49133354c1fc8d6290bf050c0a280290a2614842ce445783d2217c22b889890bf011c8a4445790c20ecc0b98861028612ac2588145113a217c1b68567005201144a481f119be115c8648fdd1fee0f14233494998fa40e462b489d90c2050c0a2837d113a32644268a57010a00a244ec1f107c233cc75a8c5a9137456c0de489998e607c407748619a1231aa1c2ccd70709217e25a84ab094612c463781f119cd0e1667a8861010e226c1c2885f1c9a1bd47fe8a592295217e66c821919090e1644d82f305fa08d41758cf5040e05041c2885f0fea029481d8898870b2184043889b05e60bf411a838505d633d41038189096a050c251814507de22746548029129207c41d98ce29293020c514489d90c20bcc17e8235070a062425a8143094605141f78ca9005202140418a3491370bcc17e8235070a21840c4808718de317c62a821906da050c0a2889b0da200a47fb80891069226e25a84a307de02140418a39146a103451b438590c2062404382fd02860bcc0a2889b19ae08d41c28c5f18aa0fec10c8a39113a21c60418028870b0bcc17e8cd7046a12d444d82eb19ea081c4308189010e128c1d383ef1a360f84438838503e2021455a438599b20e14642855b07f6023410c90fe90e3050c0a2802910e225240f883fb1909346e6718c8d19fa07c41fd82191501308e17e82f31845226e66b889a9a1307c4671489b85fa12d425183ef10c2021c179889a913f153444f4cf590c2062404384b505fa050c17984a3028a05c402383ef005232a466b889b846a33d444d8d09190e33f41d38fee9a13156c10c8c8d113f0e7c070489b9136227c1f08cf987f6323267acc5f18aa33b61fd8219113d335e06d818899530db40c4808718de354c1f080db06da340417e82f3046a324410c889a90c306240a18145195235cc1b68861196b05c4023802890c334146398189010e0bf417582f3040e03bc0f880db046a325410c8a2901062182654cd05031232a465a4cc581b6325265acc73010e06542ad8063028a035464a808d1cd2100c6ca8cb38b823682654c2fd05e6036c11a4c9998de0fe463e4c779ac632340ff8cfc98b70fe420a4c2d826a3422611c23722852806016803318d51bce16182868a0300c40168c5a89ff30d41d18c30831306241fec3fd1872) (ReplayFast.packedGroup 6 0x13643e687d71f1a1f64360815b217a087479d4871867619fa430c3190db23e440a58f770a1120de0d490808fb7134476a47c98c36189489a47c189ba0d1432847b5897613ea3cac4cb09d51dfe2fa84388efb1a6c34647778642050405b8f9b0942054a3a1c1151f011cd626384ea8e1f134c08b81588dff3ebc1b046fd89d61bde80a867e8deb0d0c6ec46cb85ee0b9c0c18208812708dc11d80931ed51b0e1908edf050918ee2c285c68ab30d1c2dc868a855f18741574083816e0c940c182cf1f46075417b807f01060a0c07f906a89ff14fc0d2442d80aa3b1a1fec47f08fa11e45f0403182860514018438788b618ea1bcc54b0c8a15c2070c60921c9035e87481a280f301b406a402d81c200b461c8379183201e461e83bd01ae30d41fd805d0a9a0e1c3ed8c3081af01e401680e1187a30e41de8c2906f230641b683fd01ae30941fb8c3087fb30f461c83bd1852003461883cf07ee3fb46124379805a03841bc439b873635dc6b983b11aa50e6e1cd8d5b074a355a1cdc3a1073e363203cc07901c30e6c035853c80f300b41fe839d073630c41b6842d01ae03840248c1d00f240e46224079805a1ed403c442d986230a41ce8c250a9e0fdc3d98c190f3601c4399842d0abe28e47ee821308ba068c02f8c1e885b01c461143fd87fa00b40708c3118520e6c1b6842d01ae309406c83f7183110b6297800d0d861e74870856f188a152c756845b18990e6e216802d0ab213fc618852f186a153461c84310f3a1e6c81e839b0d873f4c297802b1fb10e6e01680e10d86013c1cd83868d871b0c1cdc3fb073510b6216853c8d87050c0a2892d125e00a225ac8611ae60e8c6ab442d8ab20bf4179806900ca08d42168d7319222184361442d8ab21b2c0348065095612d403c84a309621bd464a8c87074e10b46358c9e8deb1564179806905fa019411a86c307460e9c6ab46cb85e601a417e8065046a348c6938c89074e1b0e03f86fc8ab31f241e5439b81b230621bcc0d901c10dd60a18145106a20dc01441c19a821c3c6d0412d803a41a2060c0d9010d00b603d83fd005900c60b8804b005100b601680310066355a018c02d1aae00b41ba8031025a013c0388d2701823412096c031005a341402a8d270a9e4534060cc950dfe1dfa029c0550f1500c61ba852f005a38bc2978eab00ee01f4018916121c23652018c051192900b61ba802d006203040068049009604b42ac805322c245642978eab21c21ecc2b98cf31976152c3218db31a960a9c0e0821306f21cec3a0870d0d6a091c0bf83490ded0de687090b30e6a36c43ca839a80a7012c024836d00f2014c6718caf191a14c4028807d0d8a42847fd87a102fe15bc133854b0a92359c6b586c31ac5014e1bc87411fa61b2c3ce807d0f660144029854b1906328c15890968d8715ec2e9853f20c1156601680311a3e44fc06c87c1191104b601680c10092003401883750ab201f402a8053194e32f40968c2c8ab300b4060804b002600c41ba90a10f421564361805518a91b0e85087a10d8a3f4c1b6807919fa315c2bd855f21661ecc689854b0a7e345c2e985268ab3338c66c85538a5e06262a7856e818300c41ba836d0286051406b80c107b6154c2ac807d0d8a1b0c7e98733031240d46718cfd02e21dfc0148071191915660a18145009e0154014817119b1154e016803101820dd41b680d70ab20f6c36290a11fa61e8481a874319f903061ba836d01ae00c40168141028a03040f485530eee1bd4850855980fa015402880d9190d154e03c814502820304101836d01ae336c66c80550a9e01f436190a10e661e843bf8ec70f661562018c37506da00b403d8079005600cc018802f01ae154a2accc8d042628e22a9cce3195e150455a8203033609e40e94375805a01e41ba802b006600bc4d18caf0a82080c0cd82791a710dd62ac85531ae6015c03e86c51fa61df41ed83751aad1df602b807d0d8a3fec03c8141028a03040f482030eee03ba2acc5590d8a01f402b805101b232422accfd306f2354c2a6904f01b233e22a9c04b0aa61b1403e805700aa014c6808cc922ae34f22a9ceb1134506261ed8d27206a347a016c08718824574037802d18b6062462f8d011a22154c6824189a2ba00b46208c5b1402153c043804f00fa1b0c3998ec70312086c6918871209d0626043804f0a9e01f436187331b7a0a3c81e82f300da12ac6bf8cd312921df41c48db30882352c32a863b0e1e142a016c0790af6021c8ae806d00de3104027802d0ab2034c0c44559810e45740378c410036007403d8079028244d429385410b320f2c62d81cf1892268451580a514a900b62ae855918de34046648d731b0a00b41e086ff2159156662c802d0a8e0ebc03e86c3214240f43d085730f66319c65e8ccb0ab23352633c77b1ad5316662c8c5f19020ebc3be4189810e0034639802d0312319a639cc4100f217046c4851900f217042bd8087009e12ac17983af0a9a01f485087a10b7e15bc328852d0ba636d2635c5c11949316e1d783c11ae53106043807b1881315e68890e119f9310603880de956b012c55a46b18d62445255ac5410406065a3e4c0810a7b0374043407980f236420cac39d1fb1035e0a1814502e601dc014407980f233bc6af853d007e128c25a83ed156a326c0ca8c7901ae31041da87c180a2)))) (q (q (q (ReplayFast.packedGroup 6 0x43c2fd859f1f0d0a6e19a824d09b221c461890750fbe030c0eb871d053608d289dc2d106c134b61a28d2ca2730cf41628360a26f0b9c15b513183523e1a88ac34303520b1488a86eb0fc621c485e85fb0b3e431a88ac2c50676136460a81590186043c88a86f4a25b17746fa419f867a1a5c310819ea22b0bdc41b4eb99d721b6a113c2b5033a089a84cd099185943fe10390d78a82435a876c1b3046943a61558234a1cf096c86cc5eb0e01435e0238198a1933e343ec8d1105ee1c2285ac1dd1f761f743728708a15316142e5413781f604da852c58507e1426637087d71f593eae84c8faa8b7717c42f585baa13344b41a550978e5a35027ddc3190db23e447dd470986761c2262cc33318b1423e28785f8a11b1f347e14fbb984a3eec33b4f438bca3d0a840c7d90bf6419a83cc6d90295407608e84d3053a40740ac5069867e0d8282acfc704d5413e3ea8355185940ee2f88526a0730c646bf8c24a05f0dc421a4dfb809601241414c799bf61caa2ddc5bb18f1406e143804d0509404e7c58d4a9ffb136419d8158982b0cec60a43f5897e0fd4256843c8aeb1ccc1ce85749fef3bbc02382829f6b0d3c7c78d4a815f078c0578fb49fdf167c06182389fdb1b543734faf8906107c7ef4191852a1f32082c10503220a227bbc5650c793dae68986809e7705d40b982369e1706cc838806d04713bd61918c7d1d6304247584ef1a17a0cec26c8ef49ddf0a0c73481969dbf184c34145ed84a617cc2f68c4c9dbb19bc86c422d845a420276ac41f090636c625f8434852b1f646d883331f1a1f6460a829501861c7c0eb823a9d8f16146714295866a1364438829502b1326e3368c9a994308ec11a85610e7d1dc625f8ca0889f1dc42274eb383f23aca1a8c30906a13aee3738eb98daa04ea75ac95312ae00a2665c5f5199538be2fa84c11c5d3ac67348eb905053abe3e686769a23136419d8f8d0fb23442755c345214939a61418543050d38be0848df499c7338c3724e298dd60b8a712c59f1c3b1f8c34141d5839a07540348fea9c331f8c375870e9bf71f644384df5890a3e4a6f8cf970a1137ae25f83ec82731b6c36a81389bb70d0434d83609aff1b846bf4dd9895e128421b4db79f4e0d3a6dac06500d208d2021c321031a010a6d9c5fb021e423a6d8c59f2179369e18c814a9b3b17741424cbb884a18642f68cba9b330cec26c908d217936561d18dd09ab70cec6ad4d9184a60aca11ec5fb0479358e04e8d629b1b39640978e889b0b3e346a54d05863234126bfc7d70cf135ee17b82069aef134c19d87db023a42326b9c3391fa104de18c8137029535ae13883029acf1c6436b4d6386aa30926afc2530c420ad2021c043040d356e0ee82351f7e030c2cf8c151f1642f26a9c115053931f62608c7c9a9713648154d4787c619da0dcc1bb072a06e403984689a57094c67a8f9b0cda34aa6a0c329069d34f60798edc9a730bdc1454d33861a19d2696c6330d2134ae1298f9b068619bc6264d278aba1902691c183041516f62de90129a3f166c1054d1b89aa3bc268bc1a90569344e63787e49a2321c470c81589a1b05dc6524d0983ba0d1c2dc8559193e15947df4709a17a1c2460a4d058cee3ef46124d018b0a1e5a67ec49b20a933e633781e1060533d6190818f19e717cc1424cef8b3e1712676c6932111339e37186788d8716142ee86c299cb075c1044ce39f2219da66fc14304aa3e6266dc31902963ef42844cd98bba19d266bc8610dc932be03981bc81ff03fc082802899470d141298693195e42243108ca3072e16c42da82b5056e04b483080270249335626b902a99a70cb43a2870e99a31774665c32320f1332619082f704e2081a662c11b027532f617b82e905fa07925cdc117173532ee12b85da8d631ac460c4cb5850a0a1c0268196996721ec43f8526995f095c2f6901a9953135c4b84ca78c3e439a652c2550051328e2f9866098af12fc62b843484531a3c19b822898ef18c463b4c9f846e327c11d41e59f6607941814c9f80de1cfa64dc257060532661b683c68a8b17dc2a24c958a22143c31e4c4998920a2a648c3031f6607842934c8d831e082a644c7452055321e7c7834a990b0f3c1e3806b1fb9320e0c6820a84df09bc1814c818bd21edc3b34c7d8212054a63cc5bd0a4d083e137820e98ef18ac2934c7386523ea2637c6c1069d31ae28480f30bba10ea633c5b90b89317e196815a98b70c9405f820c8b8716e42e14c59823a134c0ac46cb8642060c365828a98af12b41f64c5583160752626c527188a06d415a4c4985ee083a622c61b0c4a149a620c5b30b6e149a4d1c4c113451bfe19f86fe8aab016c2aa4a298a9e28a261ec30d225d1d1e1d387468863153421843f787660fda379c5f50de530e62a48ee286f314b41bc4c3589a644ea618c4d91e1530b61888eee8e230dac388472386d61c8a389c36b0e251c861b58720883b0dac20e425182de0942356c16f0d59076e0b681da87a70da41e94c29862a44da438c4d910e11f6e19a87da984b0c640a64c23807e37aa075c06301d5307e2a19138983b0ee486b4c19807a42ca3bdc31721310186030877a94730cec7c687d909b221c40ac85fb021e119a515c3470b7a06b47df4a01862211f427587591ddd268e55a85410332252608381528de7094c08486f2925b) (ReplayFast.packedGroup 6 0xbe017839d07820ebc02a8d291da21b246cb8d750252325a216c66d04f6196c8c2402fa44a19b4017827b230a19646b880331f8900be88d87a1214248ac02a92251a621e84850879b207a1b24768854f1b7a0a3c21682131aca323c89390ad198e01b467d8d5520ca11047ff807d005e32c2893cd650cde19ac90e8d6ca237486c0c44d318a9e015469080331f8a34c4893911a9f8b14bc336827b230a190c7ec8fc50ae1446e296856e8edf15bc88d876ea45b09ec8c2522b80661dba914c66f05fe0bd4335855f025208d42df4e1b8cda19ac31b863908820a3c70d9064a44f19bc2598301095212846b68d5506da4112912cc8b03a5488e1f28376a443190c8198c3e9a3b116c3204c8b9916072468e8c8b0392071433782ff05ea19ac06e80db046a48949109222a44b0ecc6a1522399fe31b46ac8c8f1aca02342aa46498c92354290fd21f074e0ecc6aa521f9aea0e8c6ac4d1d9a7e0e9c6a14cfb8cde19ac9104c8b81b607140e4921f1a3a1ccc67d8ed1191548862af85be9a8b19246a2521f8f3607240e28552a43b15742df455399f6154c69d4d038a9a153c681521b8a5e14b46b4405b80b6086406b52198d3e0b3483445718a9e15c2801c4bf200610f206bc54f01ad387626c83390d1e16a43758e1ca1d30bdc87451f7865e47da90bc59b0b8d14ee08a8ebb2055060616d82b6807700ec29d8180a42b019c8854f69a42a3d9c7a783b11ed1485690a8f5d073e3dba90ac37d074a484a889c0b907e11dbe02a807c88ab1dbc22a50658ab641923d3c3e500721e9c88952139eb60e847b3521183e63c5a689cd1320cd472e26591cb20cd483e25c8434893f12b424f8434a41b12e421a920b894a13ea37bc4cb0ded482618d91c706c1481e08a833304e53e4e25c84811f25312619081831891083e19082f7041d48162738fcf0a11480e3c292018db23e448ffcc251132027485251fd9b4e436c0ac51fb985a436c38751f989960c3419791f509d947de186879523eb31bc3c651f388fa13ba8f8c3470d1547be811913ea3db12441e351eb860e0d3a8f4c0cd1e4911c6263847109d5455e188814aa0f70ce437e4f3b8f7a18526afc2c31abd328e1618ca28a0301742804d1b8996455a327c64f20f51bce19c8d1a88530c8c379425d84ba10a2175c2fd005a1614175820c81273cec0494db7861636da496c32b1259405e265901709d537361d98dcca3cf11f42398ad2a3cb0c5c33a51e3862a05328f0c2e5056d36de6db814ca3bf3ef481351dd865a1c3a7c4c861184a0bdc7c4510d899a44323e2c32d0f89476e3c284eca3b3468c27651d78ace149a8eacd110f99474e19d9018a3a311f423d8bea9b8337041d18dc29ba746ec6e98dcca39f12b424f8438a39b0c540a551cba33e1f8a37bc6f709d947262659066a38f0bbc1728284a37b05c48de51af865e406264fc2f704a6327a63ec32318f90956211825484af095c8d751c587763d428e1c657050d47064308784a37f0c2c0a651bd82ea08226e9c3a31ba546ee1d783bb1e8d46e62a0859ca36f043c23451b5867645527c7cf8f06a11bf626586fc8a3f144428f51b3866e09ca0e5c171039537ce62c8910816b02d4014425584aa37ca29bc50f0a6d43ce26690f302ad46c62fb8284a35f17bc380442f886e0a0421a442b885e10aa648c321192146b61728690a3572edc5588c2913f9072e0b981caa3531b6461451a7866e2bfa770c3211dc14696186834ea3473f940ac4273899a43cc0ac426f84e609ba816c66b04a640b28d0c06d00de3642652cfb3194a0c0a8cfc72909d9467626684ec9f4b0c347d2519b9f22409a8ccc4cd065a465e2768fe502b543e6266832d21f146562c78c3ca32711cc23e8bc4a323148c28d863c8e131f647c681dd06861c2281dc5eb2075463e19b870e88cb01cc232516586321b647c88c250cee02748b2518d88f2462e08b8ebb0e1d462620f8a38a30f3edc33b516b8bba45aa5cdc1151735354e1998d52a30b150c2fc5183859206a415d86f4a30315040cd517f898210da7d5c3291f5543260bb80250036049415e501d866640724a4cf970f9d02f62608325017a25227f4c0731fd13b7e19a8edea14f0d0c8644e679cce429c8438e2707e945f6313812485c30cf41704efd844a3bf28bdc5dd08de45da8bcc30d0ced45de2fd865ea2e718648b951758c32188c83651738c4644d210ac215053141162b190449aa71b9c38e8d52a2e30ccc19d8ba0861f076418786ba98b7166c62d4d53849a354a8b7c07b027d45b6287854103a945ae079826a9c330cec70c8fd0a2d3138425b47df81861f7a6d9c34303520cec26c88371b660ad28b3c1990415061e0c3820a813302641ec51418c3e45028b2c585041538c61988e30a2c711e466245d58baa17e27e3cfc718591b7e12686dea2770d0434b913aa16b0cfc18e90b4a2c30cbc8a54fb586763ed28afc25b056945760d483431ab5456e0d483431f7d3dae1978f6a885310a42ed51599f1a1f64384515789a21354600515389220f3a8a8c307227d3b7e2688edea29b16142ee8678a25b052c28480f32259452e6db8c2ca29305c40b981cc85c30b1c1b0422785c2092c11351438d3e44ea8a0c485215d44fe197834ea27b1cac3ec8fd08537180c14d5075822e04ea7c3c6d9029130c62698c0e8fbf)) (q (ReplayFast.packedGroup 6 0x2b140fb8d2881d700046ba8d59009e00240259087032e09842a18d9b01c2350c13c8cb70a5e30643588fd30a0a37a2070c6450c96367c6a1805f1b1d01860048c1f1a8501762c285c48003013c00480011ab201846588e6f0a9a486c0708c6d0ade1e6c81e805d01b2323a02ec05d07f63b62070c09d00020184658804d044a09e469d406180020df4027800900c2358455a8c6d1a4203841e580eb1aca1e8c06d8c8e81c30384075c5c11ae103860c48d5880c303cc00081a7009e0024337866d0cd605c42c2854d0a5615bc3cd8061108a171407080eb20c235b41088cfe81c312842578cb880c30004295854d009e15bc3cd873301e60df4336866b078e0f2c070850f00c235b41548cff1c361de424587c6855303cc86f865480c30004287852b0a9a013c2b7879b207a03cc0d380090cd601841088cc719fe39dc32a40e186fa0f2c02383c7000214ac2a6804f0ade1e6c81e8585034e0024337866d05da19ac17d8199055235b40e18061198e03841088cff20c2158442c8e772386172a108d03d0e660d9c0b5877920ca183430986a70b0e299a070c52b0a9a35642b7879b0f521e741b38d6507f215dc2d5821110960382154c37d078e161433685cb0b8a194c2418a5c831335941fc8a56803f37642168d4280030004027854d1dcd000622d889f08b60aa4027852f00020f7c1b98fd30f3a0622000c0090a5e013c337866b003e0a3413c850f0a82389c0f48d2f08621e743cf8fd30e1a3f6400087471b5a44442df401f871235240278009156a007c60b445b8552116c6c9854d001239bc6cd8539009e15bc3ce8fd321ba11742948c3a88b7013c22d8c3b003f007c0c4452981ba31d222ec0392445116e0048ab518ea34a422d8d970b82368a22dc04f0f46036c64b438981ba31a2154c4a1095e10f46ec842d195903ae81e87330cde19b4335884514be149c2b2855d19fe359437c85a901d50a360268dee800b00147ec423f871200247378dd8834f00240d38ab5096612841f641a7896612841f7404f809e487a0d1c1a3034e35e41cf8d8e834f0ec41d08d74834735546ac83a51ab9013e1ce804f0346069a112c00905fe0bb40c981990a8208320d1c0090345013e02783c11ab1070e32186451a7615b46b441a79866013e1b6866f05fe12cc336830109520bd4250866b05f605c41b2852f0776070c1c390450a4e151c2af828d009e01d4038806b0722308415e823f1836309c6278c47052e08940b58af515e62bec0d385a10c124462146c3bb073a0ecc61d80090f59070e1db83bb073a150c2a0850f0a5e0d9417a82fb051a1eec027807500ee01ac6108c27187e310c6258c1b0a9e48a46238577044a070c627805f056604a20e1c16b0b9a0a5c2869057034d068e03587ac825319b433585631a3900260048129073a42c42b94129801204a40e18d428253068c00481c302e204a42a1845a82530aa400481c302e204a422e8573070e14a42b7879d1fa613f469d46559a763b9c6564573834600240e18d3e89fb00cc769445d8012070c22e85411a9111760d18009038605c422dcd3f070f19bc336836d23ad04a600481c303460aa42a38c8b02e204a4337866d0a9235242a0852706da36042e08d8a825312cc250858507da151c337866d1a760f7c0948c550a4e0db41e5892a825312cc250858507da13f401983df06ee1cf47e987b70f3a15cc6a685e50a0a13f4250866b095e17a45b08b4d0c8617fc21a848302523542154c0090386322c61741a38012070c6458c2f075e153402b80090386314469d41298cda19ac09441898a9a1eca094c5650c6d002664592250012309c67f83bb005e340c3d9879d1fa600246458c271b0e33fa017c3bb005e342c2168d1500be346400f837880bf19b4335865508b500be1b683bb0cde12cc18084a9094205c40178d19208a150c68a8c1d0c963a9a017c3bb0a5e318c00fc79d1fa6361a004cc8b005e002437d802f191606243cd87331856002461b80630d92311c075821300be157462790ad1842153c7688c1b0d9e0a3c81e801f20c9017e337866b0b7d00261c3802f191606243cd87330a9e017c0948cfb042630cc00481a2825300bc6458c4718a6322c912802f185606243cd87330d920004154805f0f3a3f4c32c8c4b216630ca02fc02f191630ac0c4879b0e663b4460d8071073a04a462386c900be30843cc8c3f08ba3fe2154d2250ada0aa41c44799877a30ea1c4c4a1095e10d2154cc8b005e48942a78c2b03121e6c3998ed118361b3c1c3903d0552313c8568c211a6230dc031879908821bec1c44d3180da11747618c2b05fe0bd43358237188e086c5978613164d1b3e0d087790426086c61b8cfb188d0e1e0c4879b0e66322c912802f1856190c2b68c4b0c8a192c6278c3f05530e1c14782a9213630821c3c66d0cd60e1c7dc8c370d9e311a0c4cc8b005e062461946fba09230ea2b6c66d24590626645802f0a9e14bc0c48c4b0ada1bec61f866d0cd6190c3228c4f0f660e8c61b845b8ac6116c31b46fb8c9640ca0c4c02f0a9e4894645866d04f646142169220805f00bc399879b0df63f4c91281891f8a486c7ff8d311ad2192c6ae4fff8a9e15b27e2c66d04f6461432c8d711b0f14bc6984d839b0619146c34189a44a10b401787330f36486c0c483c107763562698c3bb21b9) (ReplayFast.packedGroup 6 0x3d146ab8d590a42146c28983630a4613243b080e5007603bc02d8f0302d6018c2ad906e807703940b4803b0dde1a941c18712888f0db48a7442ba3e6257a067c0cf19320382067c0e109060f7c1fc836d0a463d6c7a28447019e38fc4b884031eaa29742158f58819f355c6ac802706de1bc40678e951cc204bc06d8dca8857111c6ab8d5913220dbc21586451ead111e1b68f4512fe009c00e84311eb211340928e948863146c29186870c6d0fe627c8f5a87bf038421883f919320f7c248812919320f7c1fd8483091a111a22dc4a30942116a223c3790dca111a22dcd41069e23c41958f9b1159111e4bf8027003a04948ee8e19022e3a5c48d869b132d10b6267897087f712344c843df993211bc1fd83790f0a0f7a1fdcc9907f61e1421643fb993210b43c18f8d0db2309404e8f91113216141f88c9909062544248895f0a120db4291894b186a0ffc1fd8f4b1e9e29743228f4c8863038464c846f06020fe4094842d0f061e147c888990a1214e436c8c25013a16141f880550e761e94248895f09060e1c4a885df1b4e03d43f3875f0d9a1cdc01e87870daa1dac1b18415023216442184119813e162435286a702320e0c302845288631b646128755193211bc1b680a7011a023c2058761089204fc03d83ca885b11bc1efc48307bd0fe62468c988253255c25f812887bf0e1c275438989e613dc7d043878992131c4b5437986320a9e36c8f910313351c61240e1854e24ec0c4836d06e203841bc84ef09da131426384cb126a2514231861f08fa24fa1bcc1890f0a0dce36c8f9118d6369a070c2a712760624497840f01c224aa123c24708690c061f083df1a090aa67de8898854f06240e1c3710972070c123c437047f17740798cda83870dc490741898312070c25c82110dca058c8ee88fe844b19ac26e8fa084230dc436c8f911b4e14240d3c0f30343177421e418988de062449581a1034d070e23781891256068449a8481034f24ec27587850db23e446d38c251852142444c80f3013a21bc2ee8585185a22f462488448343069c49a84810341069e267892e8313062409484bb034324ec264892e831304a425d893b025b480c275412986de44741f7858501d7027468240e186de0dc425f84351bd60fbc2ee8585013a40e2030c4731269017e1b683bf075a3d1202dc1730a4e04b400a850280ab14d422e404f9a8a19246d4402f86323ea444c40098586401a000c0e1000201dc2b3805b00f642c47ee8483079d001623e91f680030004070805b009e14ac0028d2119fe0154030878b042633ec6b24005800a0004027805b01c213f47e9879d145200bc2a9400180b6013c0008d61006614bc0048d0f00a7153c3b74009800205c4336866f01c20db40298dad0abe149c2a18daf00b63584019804f00120ea40ff82131a5e3274028807d0d8a1b1c8508fd30e1a1e8460e824706f236941a48037219a3522029ccef0003017c070836d00b600140d3804f001219b40b88ab50a82084483683870abe00041f08c7f18ca31842978052800305c40708541070e016c000804f0312489c6908cff038601543c4405f81c2069c00482ff05ea05c402f8d61031215042cf83871a4208dc67f821b146d017e02d803300f6038400280eb079e069c02780090cd614bc81a87371fa61ccc3ce8a6700be41340d0405f8a5e038402d804f00be343c2a780550ae236f41478603025200da02fc0e1009e05c41c385431b5e0de401b805f1a9103ae0d3804f00122952070c05b00f600140d38001009e00246aa83cb01c235f455a8c7107c22952070c0011aaa001402d807b0796069c027800907be295202dc00101c230dc0008009009e00146aa805b1afa349407580dd18e103ae29787a71ca603ac6c081ff1925016e0008d550a5e00140d3804f00122ad41088c7103d200e41f08a590e763f4c366879d2242324c07581ff1b0215242b58d3f00b6437c6c140eb9a0628b2070c005001203840758c4318662ad40d08c170a9228b2075c0eb047d06861b68005001219bc3368171156a150429385470abe28b463f418986da19bc33681711ac235942a0855f0a4d03ae0358047001203aa070c0e10b0a0db4004866f0cda128425781710b8a157c2938543086a01ac25084af078a442c21e40eb878a022a070c0d70b0a0db400281a7009e0024337866d02e2311c619852b0abe0f7c2938543189603840758ee31ce21e72075c54b189e295453283cf0ca6172a070c6450c96313c61f805f185d035e2c28cee80c3015406b405b801239bc075401f80aa1f0a002c001009e002433782ff096619b418084a905ea128433581711aea35641b68061000a364c2a0906d070e411469485470abe341c11b8d9f1b2e086c8708a3f146a1e6c1c587331476184c0d040059a8600046ba801f1b3603846ac852f009e002402d8d07220a01dc6fb828f054e33346cf85cd0a9600146cb81ff192e01642b5879b0f42438c85086150882111c7568d8f078a30ec019807c800b152c2e6852f06ca15dc61c879d1fa60014872405b800235d400f8d9b01c23564297804f0ae21e747e9845d18ea34a402d80d9192d007e0048e6f003d03ae2168dd880c300046ba81a701d631d41088d93031201846cd41898312350a108c66f237106260708d5907ca177425084af1b46062432e84348313))) (q (q (ReplayFast.packedGroup 6 0x1e520abc0c302ad10c619c9016885b015424683888857043c2fd8468882f0c7c18d87fe88130d146af43fb821e3e021efc0dd07910ee680a84e6807b00f426088088763103c486403d8736246c052803c874b018c41843a1895613ea112c141097a08921cdc36d078e02940b0838980c6203a1c0c06310110dce19f9046814b02941c08372814b0dcc1d083b101490e0e031882487030db41d583bd1e890dee26d84fa86e70dcc1b68f4707663d8a1b9c3a707463d42124c3c3237507d626f84b683470c6c6ed417d8a260054070913b0636066a0b5c36d02d504a6266833323b1018e01d805f00ab018c1b6836f06e204a402a84f909e213d41cf8d891b1612da094c36d02fa0e6c094417d86da068a094c36d07123da2031c36d06de0dc40318f6909ee13cc0d1839b096d018e27c84f109ea35c46b78fa080bf00ec02f8063077a02961b683b71e89018e1d5803a80bf00ec05283b3014a017c031803b06da04a406e814787763652094c03b06da04a40a386e10fae22641f283a31c21051e094805f028e148428d85130a46369c61480f3196630b4468818306423e8c17b828305960592031c03b06da13bc3c286d91f22018c6d38c250a12226401a809d0a7216141f8837b0e821ad40be80ef185a230c0c1887303ee0e8c78f40a583ea0db47a2803b014a03740e140a583ea0db47a2803b014a070e1d78dca814b07d47ad836d1e8a036c71f80a50b0a170444c8f550faa100c39484ef12e102960fa8f1b1c1a3d6c02f8f5303ee070c27787850db23c6c6168e0d1ea607dc1f8805f014a21d469188c483870c6412481c321322642124c5210a36144c2918cb31a4623420fac05f00760db41b98f4f0782372406e80db1c1609241b681f50b823d2a124c36d1c1600ec7a483f107c609244a541f586da38f40468f19078237242cf83ff0aaa25c47808413038a252c0fa841703e221d21b9c3a700750926013801d002a008c20684111d69017e01d839d003a0054045803b00be09221b1cdc9074a372a124c36d049236546e5424987660db41d38dc880bf00ec42a82490f0a017c1e084ee80bf0ee402f42498db23e441248c25113202742c283f110910aa623784ea849300ec1b6837900c60ebc7a242438642060c69c8fa284230aa46d341c38d261a7c4cb9161123507068ef8c2882d73cdc1d18f3281c30c7489d40a5807611ec277878506e61b646128f91113207dc2c285091b4e03d46168319014a038446188731a462122070c4c908f613bc3c686c10f060f447af87610b9e1c4c38582492082090a052c39d06da11041bf84951e9e1974796409f82da05bc35d405b8636486202ac4f909e213d46d08da31f4100ee070803b091a070a01dc0e1013e326401d8015004e008c00e803d097e3ad403187dd0946128402d899700aa038424883fb09063afc4bf88f11ae60294456409f807a016c4cb80e1013e12441fd84831c3225fa02dc03d01c20c64013801d00b612441fd848312fe4264468816b0936084409286e518b2334c38788f112360c9c15f831b06c210c46f0416b803a07043ea8355184a027404380e1007a016c24883fb03821f541aa8c25013a071c241866b02d63e820e3c36f206107061b788990b0a37ac02d866b07be071c0e08fa0838f00f4070805b09220fec241816b807600540138023003a00f475a80630e5a4264468897f07be0c64290851b0a26148c0b581c70dc21f5c8138cb3024a116c08b891b048f1a6c74e41c7807600540138023003a00f475a80630e5a426446883190a42146c2898523185232cc22d891b06821a6c328416b894625fc3359191014a22b418c8cd312360cdc8fd870f11a21b940b4c31b0233094c067c2bf10c10296290851b0a26148c06787d506aa30a461680a4819f148428d85130a46409c7e180a599663e6c468405b80aa00f41b6837106e61b9404f849b00b625fc23191330c66043c478833302b1027e1b88246811f177466d405b8882038428d8c8480ab016c01e80e10906123402a405b807a070c6544055885a25fa01ec3df01c2015402d92030079016e01d805b0f0a018e36c8f91184a0f9444c405b87be038402ac4ef09da132402a847d12ed0156262805a807b0f7c01e842b09da131404f403d8fce00ec1ef80e106c61e0c3c287550ed61b647c88da7184a142444c803d00aa14e403183730e6e1cec4af846f09061e9436685df12a203d4263894b0232029c046808f0b22102204fc36d06e213bc276846f098e132c4a881c712c500ee01d80e106da47b202dc36d06e2131c26484cb12d6016c4bd406389220dca02dc48b038d00ee1ef836f019e00ec61286dd0db21b843a987850fae13b444c84970b0a0fa46f5842a807702741b7803b00b640c44a5405b87be033c04e803b00b60db47a280e106c6132427687850db23e446d3850911323f0c07980350bba14cc2ef858507e21f9c46183730906254407a83810706018c439809f0b1241ba031c3f11892212202dc95f12ee0fc4264858509da3f3c44c403b87be033c0708513002a028c05280a100b625dc441844709920f4427687830f0a1d843a88f9122ca0f9c28481990b0e173c130803a80b70f7c06791f30142029405187830f0a3e4428488991f86177c1ee858700773e4444c85090a661b646d383df019e0384223884d06da) (ReplayFast.packedGroup 6 0x1de60e4859f0ebe1dbe19d90168ebf11bc64c47518916326237ccc8723b9072601181c91252057c1d241c98046017c4b1836d0df217043a889450ebe0294209843708de13bc06e878d0d821dbc10581c91e5e0e8c79a476f91120c248a2475180461d423afc01d002a25142098759811610da37cc02300be258c37c840f12f51be601186f9128a1d46223885c8a9b0c6c2a6474d83e637f222dc45b1859017e2b88023074a132c02f859f06de406427682dd0f0a3e4433b85851bd5017e1b7805f1bd51d1e0618ef08e7b461c85e405f80be166c2c2802306da15c441887f11032132c18b84110cee203c3ea83c70e520aa239bc4110075017e271805e8e1b02dc0a946fb8002082237cc36d1eb60e8c7b346f1862a07dc0a646cf860e3502365c2c921a51ac68848c2c8c8b0c6c32245398682188416382b705ce112634b82e087070c941c14437886e0e8c0e1443786da051c7a2438786920592011c023086d06864958935125e0f442248ec4804714e40d081410cd6008c2608fa08047008c1c3896b0d620cb42398272870f13142b880230d96103c01185390d260e1c8cc84ed018603343c18785114a3e347c885b920be1d0c813908915410e1e239838723b91b2e19689510d9311cc08b82728d8f3e4469946b1822e25aa29cc4370ae210dc29c802309820c340a0866b1f42137c66989508a7310dc0a0866b09823e8426f86b10a72008a358c02312ee25ac196856b08e11a962b5868788fa13aa2b5c30d23e914ee1a3856a8a73103c18684c909da0cb48fa44e7881e13b221bc02307030d24825403d80c620aa01dc0631031008e01e8023007605f618d82cd1bb500ee01e80230d36009c00e834121aa049429d817d02be00ea0bec69b0a3605f416885c90b72075201dc7ed107e214419991fb1075008e01e815f0a26009c00a852306e20e04011810d0bf210f2011c03d003a008c0d185390b72035401e869b02be00ec03188190fee03347224381807a0d0434d815f099a00ec1b68027003a126c861865107020c6c0d18ddb024646441658f7908de13a43c18f8d099a40ac41f4381899a144c01380150a4604342fc843b08de13a43c187851f1a1b641c0902b066e1a3c473870f072e25aa1c0c7f7185a223201ec3710d0e139c01e843702120e02273c687121a00ec335846f0992139c3c18f8d070205042b889051ebe21b4903868f11be3e6c44b46878d0e243401d88bb09920db47b386a509ce3dbc3c28f911f86248c2428491122a0dfc47f46a586da11bc90983c711fd1a1e45d890d099200ec289852306e21a4c49185f90bca0c4c33a87d50e52139c237803d0869183677287848ae70ba46ed45398d360d043be868b09be464220bc4e9073f1d6461643879fca13a201dc41704c214e42898027003a0054291857100760e1c34d8397021a04941cf853b868a0b1c310913705c10e7e2fc8371097e10f21c3c5390ae2183216bc33723f500ee29c8571082e18342b8836d0d3600ec40c8411101e111c8f682610a26148c41585f905ae3d0a01dc69b04c2144c1b685230ae60e1c2fc803b12ee17947b6839f1ec10e1e473834121aa0e1c4b5847301f614ea20bc539082e15c434388e70ae6200a343c5390ae21a1c306c60d10111a1e0d188c50ae61ffa20bc063082d195e2cd874c882f14e42b888090ffe0d0434d841706c20b34415865588fa481a324c473240d191616683608c1b24342b9c411007514e629c894b082224ac223884883470afc0d145398826103c49784471099140e07d813a87630ec44824497890a10d21d7c0010a050e0e05b8fb0838b043421e416b870600540138023003a15c475a84c10a72246c0b5832d061a144c1b8834f0e5a3e4469986770bba161424b843d016e04248b3416b82d623440318825021214e448d816b00c600540138023003a20942b88eb511a20c348a2872d1f2234cc33b85dd0b0a1b2c24b41a186da009c00e83710d260e5c26f861f024611b20b5c3830a72246c196830d06e205ac0a8814f069e1cb47c881a11a6505ae30689910a72246c0b581c50b0a0ebc2ee84c1205e11bc242897f23ba045c75d43af8a72246c186816b206e1f4c3eb87170d8241f429c91a5123507162b983250a72246c1058fb1041a22b417b82f10656130429c891b02f215cc192860d13220c340b5836d003a054c322826d04d21774126902f11e2124424282c9127641fc15981c5075d191629c891b061a1c54716460d8a72246c0b585e5061a3f0c302ceeb0fae0b7c6374573870615cc43f45ab848208a60ec80cd045115c61b785708ae714e448d830d06de45143968f91204e255c2b8c4c101720fba29cc0630a7115be05c8c7c8adb3edc85e456b8b7208ea2b3c11523f905ae1c184c102d5150e7cb914482d703cc1b88553087a150c248865b0cae05ac49d454381e6057c48d830d06e210f42ee85130a4617e42a18c7d0ab602dc4ab887f228a3e5c3bd455b898602e40a94555860e334a2a9c37122fd153e1a38fbe8a9b0afc7674549861a334a2a3c0b718f9150e19183828a73057c41244fd863613f21d7cdc1075e0eec7964535a27a44fa295c24d0c0e4072294cfa7029514167ad83e51c2913f612982bf050d13d61868d4089e3094c15f84bd867a0aca24bc58f10fd11762078f5e88b71d64277444da3de)) (q (ReplayFast.packedGroup 6 0x940498013028208940868801195622d2049c2f302e6006c0128177012508960bb81710bea0a120d2c8810bca21920d0c4dd2185051626684d909ae3022049c2b300ef45f415a40718f364032037c5b90d2101860d490048093050c0a28029018244aa018c225067e0c6c1b0821303d2077466f804900c212c417c84ab05d637ec1418287012605c40c18031034236d4038864f1a9e058c05d80d9046a01cc236806f00ee06945318a4f173629ac20686070e9232fa0d2c1a5081e192452541a58c922922037ca6114d229c4207807680c3089419f831b1f6607740378f85031e326c0308cdf00961d6404940779d1a396c0978dc480df018419f81dd0636326c0248203051214fc06c80638476069411a4061844a3e6c19f8f9903ba0c6c7d18207031a01843d980d11941018618d81dd067e326c03180d300c1018e83b806f00c501260ee822506360cfc0248cc905d60c0a038c07100ee08d2024c33f03ba212c7c2831b044a09c418180311b6a060c14084ab094612c48de81a10092337c049814f06c203640b18235220a01cc21a8851090611b434284b50f912146882805b07961252425c1dd067e0c6c112804919be024c2e083608f93297c85a89a089671f241e3422586360bec0008283067e0d8433782ff0cda212c0858103109a12cc42882250b8a0004337866d0a5a1d6442ac1cd1065214606c80930a5a08d2259c66f05fe12cc250859d0b82024c1f7484d80020bfc37d82070b82024a425c2fb000246c2424c6272305211675c8da6907f047430383330f1d20ee3a281589063167c80c482b84821f3a412c62f0c52149a39ac4730e6920661978fd10d7e14821a6c30d069901860ee82351f620184103480fa1021caa294c30b0a521482404c6d91f2244b2401c4df0d111ffe19787f7860e452a3f8c6d91f22369c7cf86748fdb3e343474201a3d21a3a0fec1fd04020c0a053c1f7014d1f9e28b82c304a6146428787788fa318843e047cb80e23fe23e4c57b0abe149a3e3c4930cbd1f0e34e85c88afb13348d184e8812f15f404b83d8802b00543e847bb802a32423d9c0151a191eb600a8ca481ff005407f47a9802a40ea3d3c01522e51e8e00a91748bdb00542f645bb802a16ea0f2c01503c91e8600a8cbc8f3f0054695479b802a31da049c01501250abe00a82ae8f3300543e44031802a00c20d2c015034913fe00a84fe810700540414789802a41b23bcc01518991d6600a8c408ea300546224571802a44d22b5c0151fc5154e00a905c8a970054835452d802a4182293c0150a4d00a600a80288a47137c30f868889c3152c2968e54888f132c3bc442b861a31cc6994267800233846a6826719590896000822519ba31940fc8d2e87630094091439ba3361cb2112c00107360894678439b83e607c463d43718cb217e2112c1f718b9072620f84810869068600a834303ba094c7cd8cdf028a0bac6fd8029234243b20b5c2f705d20a0a05ac1f1113502a600a80ad0169029600a80b10151018600a85410349017e00a8031010d00ee0089094804f1bcc7c5868e80470c2c6a0401d8e56451200ac015003a0894011401d807607240b24015804e0184240816b007611bc2418165034213bc3c18f8d014a133402f801d002a0dc448688ff0d1e40ac60a889711be030c877875886e3009c030848102d611bc8fb80a486df1e34360836d861a45120d0c5710f1102960138061007612040b5848308de24a44bd8945065a10442b584ee80c300ec052839b02d6059426685530212018449488d9128a0c1c8a290230a45018601d839b02ca154c084816b099a0294013837100c2243447f85710762474c29185a90f06111c3a8889714720b6c853836e80c30cec2a98109073605ac052836d00c21cac3c1852323d622f2030cf8d0fb23e04215906680ab0c34028d1f509d5009e01d805f00c225ac26b802708de01540b5816509c205042608fa100a20bd417f80c3019a08ec4524055891a015449a406189a6009c030816b091e123402a893f1c322512030c4d3004e11bc27587831f1a47743cc4027804e0074092803b07360594270814109823e842b88c99073605ac052836d00c235e40d08cce8f3300ec494838912291dbe19791a48ebf0ffc80b4737a1f2409410e90168a471d7c2754521861644fa28dc3450a15008e011816a87bf0cf41ef4513857e40121dcc47d08b50e9671c8efd1e4d018e19f8fbe807f02dc103403b80761a7c02f85c8807b0ee4750403b82be058c0b58023007a0e94265847d09d61e0c01d816302d61f6475086f300c600fc40187090fed0f7e15f8de087130cec387436f8a36148c31c836d004e0074091846909c1071e34f8666807f14841b79031038e0db41ef816302d6008c290815f038e0e9401d80150a26111c0cb839d07b611bc06c838909de03bc3c18f8d0fb2037460a90bd080600fa1c4c16302d6008c0af83a506760e2421bc3ff22a90e263b783a480a346d44c5403f86da3d146e88e43184600fc02887ca838f1e641c4816302d61cdc1c4843701ba071c29047998ae214821c4c15f07111e2e34f85c68a43017c290851321d51de635b86768df70bfc37d442d874e0f046e4405f80be05ac0b0805f02d60726216839a80bf017c0e4859f23a5017e02f87790f131e244a58413125d1e2620784111255) (q (ReplayFast.packedGroup 6 0x6c0128171123e21a41ab891702c2201418a8359058222dc08680fb1f262444092811708f2392c724813b03e23e1c36943598036009409188db022a247c25c835901e6072446d89110c923fb48b1435991b6247c28e852502e23e4c31e89110c92181c3728e871cf21b640f891e286af133448f847d240e13ac46d878505823e447e188b6852f05dc0b881090515086e8a48037059e0b24047821b11b6245c199816509820a5c36489108437452416781eb0592023c01b81650436334c47484c1052f107c24b421ba2920b3c0f582c9011e072c6a0872b1f1a1d0a0f7c17302ea0d1c2dc823683d70c1c184886483972334476832d060e045441d84d712d9071661687f482bb204461688be827b393c6ef81f91cad013e63c8520806f013c19e8037027a0b9416684b502b904f60ae8037009e0cfc19e8341064e0b9428e801b004a149431c81c5110a22c44cc813d024605cc14b82cb10b504f60ec817302ee05c442d82cb03960224141807b03d62504079811508fe39ec7368e91027a0a4c0f786d50e050716292804f06820cf428e863902ba00dc19f832702e6006c01281c50596048c1ab84d9106a215c30181151cfa086410d8ff286af215c30181151d0d0a5e78a8e81052e3be20f5c01b076107160b8804f05ca00dc0bb8283050a10cc1ad803682bb00dc027833d05ca05dc0b8883d05960a1414180f30bba04243274037806e20cc01b804f0682216c01b804f067e20d40ae8037038a20e20aec037009e0cf441e403786b2013c19e833f02ba22441a088f510ce00dc28a85250bf210f418b817302e23cac7868375043615b4339415d806e013c19f833d0682147428a852506b218e42fc83ed02ba22bc3018f4106ae3dfa0aec3ed09b2145429283590bf207ac01b804f064e12844698881049a0c3c372871b022a0a6410c815c894314941a0833d0a3a0d6431c86031efe10f61ab914887db00dc027833f06820c9c46a888511620c4c12681d90e061c5c13580fb02be20b20f5c037009e0cf41a083590a3a145429286390bf207ac794435985a245220f5c1731df6006c012829702463a120e2c04f064e071201bc037009e0cfc19e8341064e13340f588d5110a23d4458831303b2093435d86e5205507ae1ac90bd0b3e07aa1d2c59f074a087410d8e3483d707ac2e44359809e0cf43f186eb06b2352c45a43598fba1b64027833d2026057c616880083d70d640274037806e023c027833f067a0d04193887b132623b445488cd038b093418780778dca352a01bc04f034a00dc2c28341067a0cfc18b81eb00ee179446a84d9230e3afa03bc1eb062e234c03b8998806f0d0419e833f006e0c9c0e241eb91e6179445a4077915e076419385e5049a1c9c3f286f312e900de25f84c10a4a147431c80770b1e409c01b87d503d60d546148826838b177425083ed07e212b421e814f03891286292851d0c720c5c03b858f006e07ac46988f3115e09340ec874c83d7179446a8603116901de42988be809f01dc02781eb02be0094009810d0a2a14942fc84a1095e10f20f5c53d05a220cc03b86df009e14f416882c70cd605c441c885b107a0c4c126833519ee34dc0f581f30e9b1c7c75746df86be14f603b82ed0d3e0d82219c5dd01e6042466d87ea809f0d6c03b8171009e1a7c16685f524110d6e1659148809f0bb40bb8171009e0afc0af8285050608fc3f5404f90ae19ac176851d0a4a05dc0b8863906b60a141418433009d0d6e41e85250cd6147431c885b0c060d7c6dc40778dbe01dc0ba801b02ee0d6c29e46df8dbe05cc0b888548dbf01dc36f874c90a717944ad474d82ea006c0bb853d8a7a0c0a36fc35d00ee216406e81710dbe1d3470286df82e207e40fb8ec08127024c0fc81f71d79024e6fc81f31c0501de049835b039601da1bacf2b03e63bda049c09302e6004c0ba801b02ee05c418183610282021c0248163013a0dd40e787eb10ae214c612847d22190dd60a0801300360b4416382cd0fd620cc1ba883d10720c5461281d9066e1b7a049c17502ee0d74181835f0036021c04e81410396058c3f58c250126214c26686d910ae1e1434341c58026009425f83ed095a071242cc02d10b23eca42ececb1e2607c4703485980ee0d6c8a4484ba09e226203bc31f0fd60c6c41c835b02c6214c61684cd0dae1b847c687d720563eb441e807710ad1f3e4c685e511991afe00d8025024912f637986bf0f9d01de0b9801b004a05dc19e807709791f468b29096897b05cc0bb84bc8c9f336c400408f811e05840b1869d109603ec45b848f06f60c2c46491dd1f1a1cac32788b70fa2350445a484b8ff62014247837b060e2142047c16102c6023c3fd8805091e0c1c425837b10a3334c40e484b860e123c34a84f3228a334c416872b23122072047c16102c60094009810d011e212c6d384b90dae3e34428869519b624942ee833b1bea47ec4884851891e0dec32489110fa21c3c19d892486f712e41bd484b865a1fda3e4c4b9091e13ea047c8b70972369c36b8f8d23ba23240478df48e931cb48a2464f8a422352324cdf311b512d6012809302ea006c0bb84b50606048c08a83591d2512d600d80250246045466144b19b0a0be636b8c2c83a305cc0b881d10fd50a063eb86c123d509c626f91408127006c0128093024609c408a8cc084e3) (ReplayFast.packedGroup 6 0xbc40e8409787d6025a16fc2ed0df5089e16f822689130d0c3bc440986463ac21fdc3430bd909be1778c9e844b0c1c7d5420b85861e7a0f6c00104dd067e163819e83a30bfc3d041a589be2094328417784b6176a0aed0a70e55023e1a0869721a900960ee8c5a804302ec68f401387f6004c18e817502e2081c05b8021063a46f42c2802d011e05d40b88207013a3414012815d057e03740e8415d83da209a047c17502ee19ac1a08302804b0c741668224804305d40b8831d040e02748de85851a0a1fec18986770f9a1f547c687290042209c0b183591041008618e869f011e0b8441083b11001004e1fd8021237a0c940d28171041602748de8325100a309437087d702ea3e140ae8fc3123e14242ee91650f0a023c48b8013004a043439a8911038b121421d402188120fec244858502ea05c401f80210942341444c809d0faa081c1aa8321038a0572250c17102ea00fc19580210b0a00ba244c58507f6122404e8d05016e2012244c58507f605d40b88207064a0c84402884b116d102624483fb02e605d40b884a1063a10241b944a182e205d401f880502e605c48b287dd0dca086c0f7892489130fec0ba8171007e0084185817122ca1d22219c3470605102606c8206807f0c9401f43fb812620ca1facc15043a42f21ccc6e31ff905760ae88b686eb179c2f0850c834b006c1c341678db21e1439a415d8036008446681a5073205743c187851f1a1b647c88f831a6603cc2ee837523ba23220aec3f502ba17740b38d3287eb004c012810c82bb0e64185815d07ea05320aec39902ba0fd636b8f8d06ea1cd44644375883e12146fa862709360fec233415d8616059c0ae889882cf059c3eb415d8e6a232489684bf06ea05721ccc8b506520c2c21e8d41005e36dc2ee872d0b0a027436c8f8301e60e641fa88be87330c2c0b881c10fa221921bac3e32339069600d88cd0042234c196830b034a11f4812401b8042006c1adc30b05670cb4148c34f087a1cb42ee86d906e90a2e2ee835a851342fc27d41a5861605c41a7843d005e36dc39681f722ca069200dc021003604ec1858cd3228a22843958f8d0521059e18586c12289048e34a84dd0f910186160806080470a1411f82828037008c047851d02e6006c012852502ee048c32082c3044a0b9409282b2824700841858cd30046023c0918021061623a47da8986824705cc161828a8047008418581670046048c19782890fd2260c26887ff0a4200bc21e872b0a661f6434090670aee183c3048c8085171afc15c428982460cbc292851d0c6e0c2c0b9817702e2206421e85290bba179407988c905160b94864412393320c2c3a481710db23e446d385091f8603cc2ee88d505120b0442d40238042048c4c388f500461cac7c68c5882470cbc290872b0fb2048c7e888e91db6259a091c9830fb623ca010c30d0042209c1cc882d065e048c29a881c82470e64416832f02460c3426d8481083e0d3c51c872a83d713740f543998a92207409184dd061a120420f8433228a1cac7c6832d107640ac08788010c66119a1abc4b90902068626e869909f504ee26e90d082470c344288021104e208423e91f7105a0c340b98177024620041a28633057a0cb4087835682470084413882108fa13d43988729027500861c3851d02e6006c0128021011e1a7425084bb095e20b420484dd0342200409184fb0fea04542448493103a202c1cc881501aa03341bf8e1e895f12bc3fa802710291286047830d02ea05c440884a1105a12bc3fa892d204e45e43f785851f0912be0b9836d0e563e343ec821a89430cb40b984091002045441d843389ae20521f6c69d0f690d5e266883a84ef0c342a18fc283d71a643da41cf9f9e11c20e5c6d91859024e0b981712292024c2ee835702c209dc16782c90cb6073c04480dd039610cc19681eb07d910ce012801b024600dc0b8886911b623ec08a847b1bca39d40f88e82839700dc0e5891684ef024c28a85250bf20d5c0b08093229200dc160827d04ee156c219891f11b6245c480847d022a0ccc2be840f121110ce04985dd061a0cb41f6c34f0d8e1cb21d8c4cd20550d5e049914906ae145429282c1059217e21abc0372292024c2ee83b107da0c3421982cf104e0d5c479443d9be20d3a219c0370126145429285f9011e05921f6c91f10d2201416782c9062a22dc46d8c2d01f6093482a43b1812617748a480370a2a149432185f905820ec4402850911b61f347c6902b09ae24221d8c5dd061a0cb41a7872d1f220dec8f287ee86f7177428443579be2350214bc47d222d0a463478966843730547f790bc83db20041c2882c827713ac2648814812704ec10d9149006e024c440829702c207b441341f989020dea0f6c309065a05cc00d802502e2452c8a2802f1b6e234c39581f703f207b41608ea50e3e048c47982911cd50a5e1968165187a16142c7911312b5024e1ab829702c204ec0f5821b228a1cb43988f910e5205c41ac88cd10f61f3c81b9027012602e44a94359899a1a1a14bc35706460a5a1abd149006e05941ab82c102760c3466991450e561cb47c686d906b2200447483759b4e0d6e0798f9286b340ac26b8967039312e40e44357827607ac0128013021a00dc0b28f9310a23e4c1ac80fb06ad0d6666988c886af369c36c87488277086c8a480370026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x135c06687430eae102a255d02704822522254c5b50a4511460c48823080f133420341cf839e3f0a203c36b06d23b120f5c4cf12dd06860af8918831306240d081631226134c0f58927095223f423b87990ee61bb43878337080d0fa61b583670fdd07ae0b1833b0312068448984d10955062624081a102c6062449381eb12160fa4203c13b11290fa619b840683d7058c0d08189124e0fa40f5890287d3058c0d084a911fa103448541898342058c1b5836908a2240c1f48161100e13643b086d70f9a0c640c443e982c60684228890306ca0dac1b48161100e13643b187610ea61b5c1f383e9185230b42c2809d10d622e4691884288a30684254816311fa136c1b5836907da248448584d508fe1c943ee86e508a2149685e851387fe3052228c3651ea1113e7198da6869704c46d3429186d60d9c22841a18d2a12a40d08161101a0cb43f3830b069e24cc396828b9f221b646d3828b0a1106860d0832d0d2a058440b830b08fe1e6c148896883431a540d0847f069612040fc86990f421eca1a5c1610ffd068634a847f03420c2c227851302761a642928357069514963f386948697135c196836706d2228c34780cd0dd23e3435e872b08160d2c2cf8241242e2002289c79b13121f6c0fc444f89ae0cb434a844f004e144c7c687d902b6056485e88710186043c2cf85fb08ce17ec451879f0c01119e26d8466834314943b684b90342258434a85250eda0cb4227894f0f43136c3e7476d88de1494240876c8d2b149434a895d100a266c0f58695095224f427c81f9130a1fec3cd4695891e12e434a87a10f451db63cd894e8a4b1db426e86990a4a42aa405c4d30955113e23a844e8edb12a41b2836b06d220144a18979065a1e840b0840d080e0a7c3b1882f11661b843a98c29185a30941f3876d110d201626c87a28c070dac1b486028ff711dc23f89848a4b120429287fb131211bc3cd48018f3621e23fdc48102c211bc3fd87ff8f36207a3fdc48109ba13e4861846f0f36228c19587f5a15200ba3f7c7431ca11ece0b0882e8c0713643b046018c02180c475452589020d24292479fa262213a3cdc4d30f32407c8ee4407819a101a3b6c09d1a02235a38dc72d0a411806197844f86d60d9c2688601089e3f42075c71b0bba315c24f858501d640c2228c7430eda1142393c5dd0cee161462b440786ce0da426b840702b5149629284d906d60da44898161103e4314290452589b20cec255c1170fd512a63f784a90f66123425c84fb09ba262408b84c50fd60cb43cf44a98fde1fd408a811711d613643d9848d097213ec4b4872711461e6c25584a906d60da418c87610dae30b429288cb129e3e6c61488788feb136419d87ea8fdf1ecc0fc47eb86d60da424c86ed02b11fa626c86828fcf134c8ee84790dce3f2c3cc47b38d321e843d947db86321a8415989268f6b04247c947b382c61a643d987b502c21f6c41747e58ec21f1a3edc30d091a13cc669881f0f9f107c51c87c78e560db23dac7b302c2201a3d9c48d06d60da418c87610e4a1b5c39587cd0dca369c6168675205603cc2ee87b30f6a045c8a28f9312251ed67fe8159065a249a3d9c0f30f663ff446b84fd11ed1ece098835f06ca3cc23d4cdb110251e9e1b583690ec21c943e687dd1a66191c43847a3861a0dac1b4801d8ec200723d0c4d709b225e23cfc163124d1a5626e869509f51e6e0b0881e8f330dac1b3811708a11c9e1b4879909ae1c9a3ccc6e50d1d1e3e18d90628f1317bc049477988fa2efa0fdcc7d02120c8c77a81fb0505012e0ee82e704b208247d8804b00511d667c687d907e918760ee853b0d26156406c861d0c2e15ac1064751863a450a3a6cc2d1ace1e3a3a1c3690e4f0dac392471b897e336c28480f30faa358c807470386860b1486746fb8b363f2236fc1e3013518e62e686471c41004e00986388bf3004c2fc41438026050a0d2c013034901c600980708967004c25946d380261f9a052c013014902a600980a8802b004c00a40ff802603fa363c0130f511afe00987a68d13004c3d143fb80260fea2ddc0130b75082e009820a8cb7004c3cd42af80260aba2b8c0130f3115ae00987888913004c244455380261d62293c0130ea107be009857082eb004c2b541718026154a049c0130a4d00a60098028806f07f40cb401b8b5208a2009c01b0026024a00dc0371082006c009883302e2163c42381738b0a444a0b8c32d002620cc0b99179069a1f341208f8d0fb220d410d81ef10b5006e01b88410036059201bc17502e200dc32d831d013a08242c2815f1a0a1faa009c1e90025196e0ba8171220600da285c2f30956142a328c4b91139193e19585e51f4918f63ec8f8d09b218f40ac46499f1a1f647fe863da0a621c2233c41f0902119a31cc7a90bf118261868fb48bf313042b58df483773fc40dd86888bdb17242bd85ca8adb06343d9453d83a6011c0e6400b80b20234005453584b24302294c5f50cc5149625384a5206234f47ef429f87a21262078c2a5053e03c20a1c1430aa60baa28ec4cb1ed5145652389a914ee29d40b3c1671859144e39585208a1b077429d44b5a28a0c2c395872d1f1a1b647c0813102950fee16183fa89471a743e341fd800207f21d0c4a30741051e1d98146895f0bbc87444a1863a41a2037c34700dd0fae19e851283a3) (ReplayFast.packedGroup 6 0x372a429c6c71071214623e8bcc909f03342c0484789be430a296c52d057515160c7854490870b3c8034841883e118c03a90ae907b11f45ff4839890a187c349865e847f3b5411f8fae803f137c00f4835890a107c26f861f04e21a4c4018f9d08c520ce7c687c6886719ac0ee84328b0313348cb40998b020262417c121023e00a239fc54b0419097e12f85190e7d20b61928141060633e40ee85be8f7f12743df482984a60af2413c3d702e920960008d6a8387051c0e18f4490472d2c7e18bcc8bb710942ed482180d611a240fc5b9194d0e361c683c8903b30b45b64097812e45a240bc65b0ab1205668887829027154c2e34811822a2e2a406c25900510d9e21183668b8728ac2dc83470d26170c34586170ad5202e1a1909c8017002c4e542ad855a17647bb45918a661642403c311029920167c687658d1e2eea2c8c7650b21200634d90c28d5f1abc3b447ff89da1ff67e790268ff71b647c447ef89aa3daa3dbc32f06522e7a2f4c5e90f6e1d9a3f5c66d20151f9e2e687a58c2a1dd63ba87668ecb1e943b2400b94421bcc50a4007800e002a1bac00706e91ace00386b28ecb001c3b24769800e1da23f2c00721c91d9e00387668d4f001c35346af800e1aba355c0070d551f6e0d487cf8dea1ece06d81d28f532c9c3478c028f4f124c33447a3863a00723d0d02b17251e7e2cd85ca8ac70f1c2b18c848cfb3e442ee86708aaf169433e855708091e6e56981c117ed1e6623e8c028f231c3450f47578f061e143ec8f910d0219dc31dc59f0c751d3e34f86448e4f1c9c33a4743800e0c5c3c187850fb23e4485e887123ca19dc2e685510a6616243c8470d9f86276a376c25310c1101e15f84068d6f135c600460d8c1a0d6224cc47d0931012e2b5804a842b1b9437386bb0e3a0852323c4cb081e180e1e8868f019a16a479246019aa640aa011c3210306094c0114507888e035c80b44998d6e3f0a22ac253057e4702228d0271f9e139a227c32d04823e3c34744078636094c1f4c86105210f9e34f81c70b9633ac2e4855d0ad50dee12982c11b650dae0ee83431f36356c64d82df036a15aa1b4c6d70f9a1bc444c436782023f7a1b2c2e51a210a4637287dd10e23ff40d0c5fb021e0f7a00ec69f05c1005636b87830f9a30946a384ec800f0054203800706d20dac00a84cd0e9e1f540d0837b0039068600a84cd01e6068200ec0070632001c1b4836b002a13343a787d51ef6001c00a84cd06d20dac24c86e1029a027423791cf0e9e1f548048899000e0054266836906d61264370814d0e861e1427683e3003a240c148833311c613f461688c08523001c00a84cd06d20dac24c86e1029604c43f5401d86d20dac00a84cd003907ae2cf85c883131b1c33040738c4618640494015831218040c48015132a001c1b5836912de13540f5895500e6126436b86ed0d1e352c6168c29115623bc467887d044b0afc01841eb831200544ca896f09aa001c1b5836903d603cc07d88cf063601cc24c86d70dda309460a868f1a96027406188ab11de1bec88a82bf04a63fdc06f41eb831200544ca896f09aa0686003836b06d2113a039c189002a180c4ca401f8c6601ba00ac18912de062400a8919000e0c641b5836909ae007200ac18906d60da400a898f011e1a5c4be84d30e4a1b944b78c590d1e23bc84188aa802b001c0c4836b06d200544be847900e623bc4b784cf0ec2007c1f486d7021e17ec1ef8c2d119d01ce0c4801512fa11e430381eb07d1007e003836906d61d843e68319003e0a443238674803f0dac1b3836908a900560c484df12de007c3768014803f0da41b584d7093100560c4869b218625bc34788aa800f0f9c0c481a1131e11443cd83e703121e644ca84df10460504260866b083e12dc228846f000e18cc87e896f021e135c3868919065a0c3441d40078e1a0f9c0c481a1131e23bc228847f1272208c48c80070eae1774215400783120f9c48c81a1131e23bc08a845108fe24e43cc899509be208c20f846f06ca001c2838367020e042446782d50f3e05d41c684631ef217ec0338073002a08946e18eff1c76086400f479f802e3f9c745479b88f225f23ccc3e7031206844c7870d1232114426c87a68e1b06241f3815f1045102e192870c834306241f3882303420cb40c483e708161e8c26c89948d7b07840ef8e4688170624205880b12f90a0614091788a27199c35f85ca87cf144c228847d08e620a440f83e7105e023c35e880687cf144c2288473103e11f441484cb102e1e6420784cb0a26114423e882907ce16142e585c50d3e167c8d788068f33107c228846f06d60da43d485dd0bea1ff418986750ec21f3224fc49f07dd1af61b58369099a1f92289c5130d7a1142302c30d0c0a34ca3b1c61f0a4612a432f85b10d8d1af61b58369099a1d84395836d099a1d0c37284cd02be249c23e847320561af448988dd0ea71a4c1cb43e786ca0dac1b483e70ea61d8a289c4cb06d60da42898eb709d9144e0af877309960dac1b4833b0e4a242c3ee86e50a261a023b9c4cb065e0c343b6cf6b01ae30f23abc4c1083e1d5a34ac5850705114634a84508eaf120c21c445d8992117234ac4070d291af60af89208d2b06240af860192320cb4186836b06d20d3c395876109ae25ba205c4df03120d9c1b486932186148c4b788ab0b3e)) (q (ReplayFast.packedGroup 6 0x103c43445458b321512135c31104d509fe13f88248a631a743d3417f8a6205fa0fdc2f703f5185619e878e85570aac7f4443d83ba1bd2030c34300c10bd61a186d285e70c6440441f585ea21320c6c30b087905ee196883a80930bcc02440538782014a06bc18d01ae05ec0fa8b15179e0cac23d851d899a01520fac615031b05ec0c6841301ae103c585832b03ea0c3441a8bdf125a1cdc699846f096a1774501841f098210d220ac30d099a09b206bc0d7073a05ec0c686c3162a251c19584cd061a09b45f8848b082a11b43ae8bf3125a3ed48bc8d33171214cc313800916b2178428e85a70b461f92361c0d70c2b05ec2648615065a1b0c236830d0eda2c6a361c17b065a1a3c01386e51f1a3e4439591eb105611b45b08ac70d86299a30ac4c9065a12ac3528b18895720cc34744a988fa12a216fcb1b107a03348aa40d783ea122c0bd818d081e11b429184b501ae38bc3b9830d065a13345918b6909560a04567883b0b0a02dc192810f0a6a171416f820d08d20bdc178838b1059035e18684cd1392286c49680d722f117ce06b828083eb06340bd840f09c617cc0fa86a3061a0cb4266840f04da2c84605892d06fb42a48bc41f5861a050419684cd04da2c842558acd016e0c9420f84c118fa07d45b3837d1de60a022f9c40f0a4611f450c84b5861a12d2291c4cd09530cb402a426d88fa0142127c30b1ed50886185805082f706340bd8221176210445d242218826103c5d3417b831a12a4291817b15fe2ec4013846d177105ee25484cd081e2c0419b89070916190c22085f31782107c7178b4306261d8c11088390f9a1f4c7c687d90e2e056460a90bd10e2044c0888131018a088c2d185a70e3e093c30a87bd0fca1aac2f3817b04d920e65a1831309821fb633a85dd0869088619b8d4b022a093437286e71b321aec38e82208ec70cdc275920720f6405c3c285a30b4e3e4445645f38d261d8a291c8ab081e2efc1ac87851f223f0c8138b430a8e2aaa254c7ed091612a457f8bb113ea1a3c37286d9185a2d042fa8839004e2ee2254c7ed0c861334220840f160227dc19b831909522f0428383790fba1b9485e887102b240ac2d185a70bf604c45bc8da700123ef445644a98d26187c29184a9072e197c2d88b790be604545a188af81f647f23f6c7ed11572bfc5d88bb7114b0cdc449c0cd08fa45523f6c40f13ee2efc1ac82a786320a9c3c247e788fa405a3d2c1eb202d13a6266857d09d204543c187ed172d1ce66148ab286a7161c2c587e6831b1ce41a9818d08822c242668aff11260cec80c86f709da15443c187851f1a1b647c8902b02b2044c08887ff14fa229432188a9138638bc56f83130cee19d42c387a4915314242e680a2914b224c5848b070bfa3f0c56f80a30a8e270a051cc251132028c05085870b161aba1a9c8a51152132c27687830f1a1b041a946c3a2f234cc0c182cf0d8522a6452832b11520634266919909da03343c187850f1a3e347c886c1205620ac8f587c511562da4567808314dd22ae4d489bd13e227846998183059e094c1908d9c914b13344548643088213b43c187851f1a1f647c888a50672406437b86f30b46169c81588ab115b241c5d88b43062619dc33a87a58b1617843d248ab9152229426684ed0f063e347fe810f20560ce437b85fb0fb21bcc3c288970586094c6f082e510c238bc4fb43538eb20d4a454c739031a13342768783114a1d6427186a31e4122960c684cd09da1e0c7c6868f1781228e23280a490a70e5c5c4418d831a1ce6266836f09d911b63498523095216c4429440581120f321bec1df03c20f620c6c4df0e722bfc26684ed0ffe1e0c3c28a7d1f1a1d547c8902b15de0e5c69686330b3e1a4c5808b0707a23f0c3b0840515be106c1be846d0242047c0c6817118fa270a450c4cd09da1e0c7c688290f0a3e44815889ba04e2a6a414d02b16ed1ce626f84e3099a13b43c187851f1a3e4444d83971a5a18cc1a283370d1e16040ac8bb10186043c8138aab0d262efc7e18b431bc220a439c889f81be227605b81649137133427687831f1a40ac44b48958642459444a87fa912f1a3c5bc484f866e213a44ac18305b122465138adb03822ffa446cab313fe07045dc48899c8a3c2410c8f20910f0c843fd4885959a070450c473f8992139c3ff878515623b94546418d9f2222642c2916502e20c840c6873e91071c443b4488193fa3f0c4ea482b861220aa255c30d095521fe0b8820c8443088414c403d88fa132c01e487d977e2f045bc8779222d21ee5808a7d15fe13243ff48798be6471a06bc0d71ed517ce65d85f30125012e0ee804a90eb120c85747fb9f221fea021c047008a05ac02148738752432c15284688ff73dec3fd45698716188c2b441a58b620692437cb7308b6289a436c47b08fa2c42435c47d144d21a62648f70834b0d040d24867a0562be2025c1b30096017c181425f97062f741c28bde830b00440c2825e8097096c0da804a83db07b410341f58cd607d2432c3b114651e0626f8d2c8c5b481c5c84535841a17140f0921c884b273c7e189be82ef10940bb4465823e14d20bbc62d02ed0e5626f8781072a119242dc1dd063a3e547e448598b9217b42df43a5874a40621c8c39100d215a242bc20d0a82081a42ac1b3024210fa135c24d01f609aa1e1c3c3076e) (ReplayFast.packedGroup 6 0x29ba2bec33901ae016422d815f01ae1a7c0478059081e104c3d2846f00ee13a62e5853710b101de34f808f0f4601dc2e485cb10b2167c344838b236e366203bca0317060de403b44e58d360e5a22dc45b02be13a423e84e5081e28641bc86e518161a6c8158397172d13a62748507881e133427587851f220de47e18a1b13b2481c0d189e889d3103c50c83790f0a11a626684ea88b7057c22d847d081e286419c84cb081e0de43ee86e50cfe1a047fe902b172e25cc2fd85510b46043c09883df19b62d9c2f385cd0eea18e222dc4cb081e13ac3c28379099613ac3c28f910f061f6450c8ea11f8641ec2fd91b3021e27a41ef89d8875311f44dd42aba04e2a22122c15f139106ee23e888481cb409c9038a9e80b3039406b84cd09da1e0c3c287d91f2206ec02c808f0d3e172c2e4858502be167c85e889913a1016602c81bb099a13b43c18f8d048a0ea434d839705550ea623e8b2e848b016423781bb099a13b43c187d91f1a3ff4438810f0bf611a412282ab899a11f4433424582be1e0c3ec88710bf63e347fe810f07be42f42cf87851f221b642128c290b920cf43ec88710bf63e347fe810f06760d741af863d0752116c79c8a8680b309140dd84cd05560e540af869b072e01621cac4ed0f0a3e4459787ff0eba3f0c5448aed063a0afc0af8838855706ec41d84cd09da1e0c3ec88710bf63e347fe810f067606ec3c283df02be3e4421283190a0d06ee26684ed0f063e3419b868f0b02030c0dd82ab072a023c34f885911120e962b085c8872b11bc20f82e30d360e5c1ca42e388fa302a155c4cd09da1e0c3ac87bd06be3c420ddc1bb048b122c34f8f6e83770cdc2c080c3048a137c34d877d034a22241cb81bb0afa172c165916c848b091415584e90f4d0aae0af84cd09da1e0c7c6868f0f0a0b8c155854c85c73e441dc4245899a13b43c18f8d066e056408785810d1e1f642528871217a1ef419e85fb0446057c1af83df05c5039606b80e5048a0e923b6c47b16250e9604784cd09da1e0c3c28f8d1f220e94813902b15121e8c57d43a5899a13b43c287831f1a1a7c19d86f71ffa17ec087825f0eda11bc3df82f307491db634f84851edd0e960af8d4b1381097e19e82c705c20b9c688424581ae0394122808f0d3e11bc19b8581019a0e9423d8bde848b035c0af84ef0f063e3434780d701ca1a7c047876d09de1e0c3ac84851e45039606b824501ca21b43f9841f08de0cdc2c080c3019a097c1cac341072a22223f9c46f072e47441d2c4cb06721bdc27685810bf61e0c0618f8d074a3ff43c7d0b1236d039612280d701ca20c40af80598fe60c6c27787850db201643c784df0d1a376c0d282cb105a063c8b2899c8fe71fcc27787851f22137c346815f034a109442688248fe71fcc3ae483181ca091441880d690d31664646484d8b32172a418c57d06361e9c6ed82cb09de1e0c7c6868f240e292a3d3c4a509de1e0c7c6868f0f4d15f60af883081cb13bc3c28f910db2091406b8349088215340af857d084a133461488991b4e309428483dd07ca1c940728f1c8afb0e5c27787831f1a1a3c3d384ef0afa1e0a122c0d70d360914426886d23a20ce480c85a904bf11ec12f484d848a035c34d84e90eba13a441dc15f00b313bc3c18f8d1ffa305402c833b202e1bf42a887851f221b649038111111e22a44e047f382be13bc3c18f8d1ffa305402c833b202e1bf42a887851f221b6421287f3022222a2274c4ef0f0a3e4434d84a502be0d741af84e90e261b643fd920710111c4e90389f08e1722443fd8a2689d3481c4378fc31679129619b8581019213bc3c18f8d0d1e46cc3c28f910db241ec80b8551240e13a408888e50bfa028c0af89e8848b035c34d824508de21b48e884cb06721bdc27685fb0f063e3419c8ffd021e11a4858835f0c79091606b815f04890ee66058fc316d1091612284ef0f0a1e0c7c680d70d361a3c15583b909de1e0c3c282ab066e16047c6868f0fb20cf485e822306be0b8a132c4ef0f0a1b643c183191b4e481438f80e30b9a0994128449ba04e22147e18a9085c71ca43c18d1104960b8c18c831313b10aae7c6833d0d360c6c15f82aa88b70adc15c82f704b2096c0d881af10750ee643787d307722da2155c2531a2221843e9424581ae1a6c426815f01ae0d7c15540e5848a173c07287130e150aae06b82ab09de1e144e8883908b60c6c57642ab899a13bc3c28f910db21e0c3ec80d7067a0cec4388d110c7a17ec12982ab0752109489284a5093648140d38da6909b057c16284ef0f0a3e443c1833d0d360d7441c833b1a2218f417b825904a6096c0d881af084a209441dc56b10fd209627787850db2209241ccf91165e27448138fc315121fec576482da40e20b241ac561195d20c627787831f1a1a3c19b920709d227a484c8b36905b27046148a7a904b116c6148a788afb1d64790455789de1e0c3aa87d90996155c19d90bd10e215f476285a10ba2044444147f38fe6116c445480993e230a455247e5821600a23e9c68f14351ef619c88310b911e9e605847d099a481c2758b990f0a153436c815f16d230b450d478f8eba27442a6845b15d91db650d920708b62e642a68b688ec71324273475da40e2bea369c41517fd0e463118390830b00340c240378a8200da0dcc8730371069634d81a48d87))) (q (q (ReplayFast.packedGroup 6 0x38bc59b840f23f10b8e19684cd0c4e0b8c273863b0d13207c7178b69050216142c78383159d012e000804a8c770cb471787230e721cac3e691eb204e2a42171c32d099a1e0c3c68f8d0d823e040ad91eb021e030c221806321164512105c4cd0416139c31d82e30d1216142c7838315551a267178b79168640ac1898ce28c77207c5e042e38e721c8c55587cd204d082e26687830f0a3e347c8902b0416226c1c185850cee0c4c7178b3084171e147c88783103e0504171820b0586429c1dcd02715650b8e3c28f91103e0b8c5a5902706262acc34a867685c71c8c3c141ab87720cb426686c300ee0164171801f035613ac273847d0d122e5a0d5c5b9065a13343c1878d1f1a1b048158f8102b647ac08780c320be06ac11c42e387720cb426686c300b21ddc31d82e30f063e3481586a5174518ee03b83b909c61a8c266830d04df06dc31d8f6a836f0cb461e41ab8ef231f412a80a5035606dc16c826f1de91de619684cd061a09b459d4777865a13343bb82e30f061e147c68f9102b6030c03186a5204e2b6a031c34302820c940ee80b707061fac42b80628eef0cb426687230e561e0c3e691eb09d6139c23e87390eee0dec5364777a04e2a5a39cc141064a07741c1915d06d6268c01f43b9899a1b0c03b80590772137c037801f0c5218bc39c87830f0a3e347c8902b11361d562b583828773016426686c300ee0ee417188510f0a481c7c8875517011dd61a18239223e06cc0ba4755868605044119027156607743bb827f007d0ee602c84cd0d8601dc39c87830f0a3e347c8902b0e460ee444d4739899a13ac27387788e470d0c2608f8d0fb2456410d82e903c606cc0ba88a302a50ee602c81dd007e0e0c05b8325099a31f44d183b90e46139c43e47238f061e147c68f9120562dfc7e18b308d8701dc82544438586110a344c30d191119f626687830f0a1e347c686c120560db40ee8b8113c645641728fba8cc71b644ff8c2d1f760c845a5463d8e7227fa1dcc4cd003e45748ad843d05c6167c06187830f0a1d547c886c3077101de0af80768c731e0c3c28f8d0db240ac6168c291515161e3c291a90b0d162e3c187851f1a1b64815880885c713ac27382e2802b0c6400a4191985a30a454c40e9822a0ccc457407781d20164047858b0c461a7c04784cd0c7213ac2738a1b067e11bc03b89b513d2409c18b81908c731e0c3c28f8d1f2240ac81389ad04be26f2311c33f03ba1e8c34f84cd0c461e0c2738a1b082627a2311cf8d22b240ac4f8458b811e13bc0e0869f00b6023c266858709d613b4273846f06f21b948158077153d161e3c187851f1a1b648158c2d1532097c54544ef863a1e8c7dd86e50f0a133485a902b09ce2e62074c05901d213a626f880081d3016422080e908fa13a427743dd88fa0f72283c1130222154445444ef88fa084c0ed83dd88ba132c88b84eb0f061e147c890271f8626b44d58251857e429a0edc47d03820c6484c84ef21320c640e0847d099a0d6490387830f0a1b647c88c250296142444c80a107ba03cc07a85dd0bbe161c7628723083a13f40ed8251154a0cec38f44e9863a13a43c187851f223eec7e1846983ba0cfc8ac8713044a2782074c059067e1104234889101d22212277ca991522218c22383d1081e162c2ab44e989d613bc265850684cb07741328a1b13b2456484642659f761e141ac40e989960f4420784e70ffe1e0c3c289bb1f1a1f6436c8f9122520c6414a833b22b23ff4438814b0a12173c074841d03ae04c41324469899a0c7419f846909ce286485a8c0a88d307743c187851f764564513445d943611744de445b891601da1f3cc2d151d01de313807685bf2ffc41e84cd0c5a13ac3c28f911f862d8418d815f057e094c4308a12848b42a444c41bb858e0b843138663060a336206bc4cb17e20e145c4854d02be11a202cc05901ae06ec58a84c909d20f9c34f845b0d3e097c2a6815f0dae071e5718c2d138d06ee0e3831701ae01640dd8245011e2fcc34f8622848b06ec0e3831701ae016412282df0d36188e3478ec70b9506ee0e3831701ae01640dd869f0afa1bcc3ee8f91215219da2bec69f0afa104c5c4457d8d3e097c2a6815f0dae2d646168a0a85bf0cdc16f4469941628045ac41c780b2035c0e38b1514fe132423484e99636023c34d8b19072e11f49038af088d30f9c34f87a308b72bc4209c11503d636621f3cb1908fa13ac88b87830f0a2bc47c687d91f223ff44388fc3021e17ec1ef8ae2838f035c02c81c707ce023c34f8bf3158e13243d18b9120561b947c885cb0b0a22640af8a1287cf071c06b8059066e091434782df0dca137c0af869b0efa06947c885cb0b0a166444c89b2848b2fc45f9847d0d36481c42941c78672132c33d80d700b206ec34f81c7091617242e588590b3e161431186810cbe19f43ee41c7804e2f3c55f847b0f46481c5c441bb8672009c5f8847d070a0d6483d827317121e142fd810f1f220f7c7e18b5880ef0b1c0e3405981ae01dc0f48059081e06ec047869f09d106ee0f481bb204e1f5439484688377057c0dd407787ce016406b8077081e2c8c047815f164211f4283407781ae0f9c02c840f08262a0458582450916057c03b4245881e132c590847d09d61e141bc824487cf016406b845b0afa103c209808f17be2b3c24583e705a2) (ReplayFast.packedGroup 6 0x104051437b8ffe26b21a8ca21142a26dc2658450818b27fc13f89f88147028c13f80c4814728844e586471429010601e80a300810d2e5848133178d028e266834b06a2028c23981330eb9028e26680a3173d0d461a887350f0a1b6461686c902660c9c584874f15d90d465e387a3054d0d2e13f835106962dec6c2801486970dec1a584ed0d3e0e561bc87dd03d642f21a5c7850db21e0c7c6834b1ff90dee27587831f1a40ac57a84eb0f061f6437983759f1a1e821a8c4e3055613b4275846f02ca1a7c16383790fba199c2fd887085571e0c3c286d9185a30a41558aad168a0b0c44342ab8d3e097a005c7d90015098e0998b08808300f40208263099a0aac23e84eb0f061f643899117138235cc4f542ab939e04cc50f4263807a010426682ab04c611f43ae81330603481c5cf42ab855611f488b84eb0f0a38645bd8af506f21292155c27f01932e74051d02b1f1a0052020c03d0082032405142a783822b52064c4cd0192224423e84eb0f061e147c686d91f2230a4155918f15a90326153847d09d61e0c3c287d90db23e4470c8c2908fa2a0c43b833b22aa09cc43880c9022217fc45442a78f3609fe39a87831f1a0e22020c03d0082028e0518a21018b04cc4e840a386761b2450f89f913960d6423e907b23661e142fd810f1f220f7c3c84041807a133402080a3018a098e5978c1102670cdc36440a3807a133402084ed0f061e147c686d9185a04cc23e80a3178e463c58440a3899a13b43c286d9185a0c741ca83370d92028c5b7413396e62f3419082bf0e15028e15f87fa8083028c02080c588fa0a9c275404181460cec3648b27178a260413f8301002a0c643ee86e50f0a0a4443890bd1ffa056c2758b6d103a15442d1811102260314111813302621b74370871f19b61f5c13183751a8e010435940a386761b2427686f720321e0c3c285fb0aa23e3436c8f911ffa30b40878111022609fc2fe80a307be243c454427f8db220745e280d7857e221a051c8c701450166395836906a100f601e80d700b209fc653841f098212142dd843484ff0dec03b8413061a09fc1968b9105eb1334644427f8ee6104a082c6270686050419182c305ea094c65d844310aa3b74049811f07f639a40828029050a078c13f437b807a189c03b8413061a016406b837b099a05ec08786cb14cd0dee39187c68377078c17484c102a61dd40698174820f16140db403d80ee104c083803d00b20dec0dd832d0b7217142c28c3c886f0cb4644437b89960cbc18686a519122e3a083c413007a01dc02c801f061a06ec083841301ae01dc02c87230e5645445af837b14c9104e02c8077007a104c06b84cd086e2ddc41481150dca3e447178b41103e2ee46cc83130b3e017433b4437903e06ac5dc8aa9062e107c26084850e461f343f64413807a01dc5db847d07d2016401e8077176e035c00f8bb90e461e0c1ac43e9a40e2dda1f3c30b099a0cb425a805085c3072c3ee42df86120c2c4d94295a2de037a128c83d0c5906ee5dc832d0da5035e825803d82be016427480770376284c06b805b16c230b436b8f8d007a13348158b9108b62f5c2088bf28377016406b803d0d3e06ec02d833f00ee15f4128846f052a104c4f342958676132c18c82df052a1f3412242df966a30b42e486950dae1f64341425186761d7c8aa41bb81ae1a7c02c833f05c20b1c31382e7056e043c19d825f04e61f3423781ba81af01dc06b805909d20b7a06bc0d7007a016403b83e681af0164128854d007a01dc06b821307d20cec358855708fa10dc3f34251807a016403b825107cf0cfc10983e90d620f9c13087390676084c2c4847d070a1f9c1ac868722a9162618b895914222e3c14a81150f9a424444c91e50c22182c29985890bd11ce6562838515390f9e19d84cb0aae0f9c23e83850fce4554275868791c20ffc3a143e983ba132c19f91590f0613ac23e90b51421094626586870636094c12882bf09d611f41f48a108d0f1a1c26582130d62155c23e873909d51ac636b8f8d0fb2305485e83ff0f491a1e2658709044a1b5c3c186870aad00f60af803d00b201dc34f805b09d21df45098b61099a1ac23bec4cb09da1e0c3c28f8d0db2097c8158725966a30b44f3403d80ee0164274803d05bd155e5088c2d16bd0f9e1f389b2807b1ef42658213088213b43c187851f1a1f647c88725007a40ac60a90bd11c22e3c3a191e508fa178c20085568e4b132c27687851f221e0c3ec8f8d067e1ef410984410efa1e9419d91591ffa305485e887103ae04442d285a108021c942e883170cee1c7c2c6816f11051ef6265833f03ba13b43d3d1590f0500f6562803d15391e965f88947157e1d0c1ac47398e721e0a128c2510f051df63c28f910f062b147e190a7057e2a3a341c59f0b661a0c36391768ef3106c3b047778f0a1d8a083c4cb065e09b2080c10702021dd20abc1a921a60ad40878157095d1ce61af90a68d870d0c83146958b6e1722344c32503ba02dc42b41fd83ba00fa0d5c34302820c940ee80b7007e3ec403181ab03f918ee083810182020b8e06880d30051082e0d48eed0de906ae05e80d101a6203203bc6c300ee01640d5820b065a1334171863b09ce1dcc344463b903e13343c187851f1a3e44815863b204e45e434a8aa48c771e0c7c6832d0f1a1b048f584cd2056)) (q (ReplayFast.packedGroup 6 0x1cc439481288257133419281410cd606bc0ed81dd068e07f434481ab025610cc2dc8fdb046e14ec0c281990baa0ab40d680d1005209743aa41db865a1a9459341af865647ac0ed8b6d035e0d4a0edc32b082906be539807f16d90646160905881ff16d404940f19f220df2072c3810081032623d8bd8818b1a4c2dc85c319da3422020c0c900820314825803d002a039423984c709d61e147c881af098e11cc27587851f221e0c7c68323028240b40c883d1081e04cc61a887b01863b142dc81e3083608e487781b301fe31f40fd80f10149039655684cd204e1f343ea8f8d0e5240ac0948ca316f5032602080c50192005401e869b08e6131c27587851f22068c09380e5081e045c74e40c98082031400a803d02be068c26680c909ce1e0c3c28f8d1f2240ac8138aa0835f481c44d4041835e0314020815f098e11cc27587851f2200540c8840f114204cc0ed8ced0b7221ea0edc40f0e7d06be062804102be00f455684cd03b501062718165018a005401e8041098e11cc27587851f2206bc31c80e5081e481c1bd41af8d3606bc132c2c7033e188467685610b6206220d7c4c708e613ac3c28f910f061dac7c681af0b7215642fd849b022e30d422980c3080608e41588ea2835f131c23984eb0f0a3e440d7840f0266209421241af898e11cc27587851f22126a020c4cd008206bc3b180c8835f1e0c31c8f8d076227aa064cac903822852020c4cd0d36010416386210ab20d4433380c90551010609487851f220102094c7630f3213aa064c7830f0a3e3436c83dc818b04a42a380c502520324825412b8cd60d1c66f81dd064214ec7ed80d1028605c46d587ac8193057c00a803d04ca032400a83211bb60b2c23984c709d61e0c7c6813310c9032600a803d04ca005401e83410e9e1334095847d0192287a095d20715ea2e4c207884e8253031400a803d025606bc09482a1016e131c23984eb0f0e1b543c18f8d064a13040a980f3198a225c57741af835e131c23984eb0f0a1b649038b31185a278a095c12b002a00f4132c1dd063a0d0433585b90d36153c285868b0c3a0ab4219412b82be031401e812b08e6131c27587870daa11cc0999207054e270407d8adc8257057c266812b09ce2e4c5b18a15163a0cc408a88ae82571e0c3c28f8d0db20f7413240c5818a151c82580c503460052062c0c50356031400a803d025606bc150c473098e13ac3c18f8d0a1a030c61a41af835e1b643bb8bba8257031400a81dd063a19ac2dc869b1bb647c428582a0818b005401e80c502be0e6c19280b707f61884263847309d61e1c36a86930256054c07982a687f704cc56f81cf160d0e6e58184cd073620143c140c5802a00f4062416b8d263aaa062c0c5082605ac1fd4413898e11cc27587870daa04cc1538adf01f6270a1fdc4c708e613ac3c386d502660a9c1fd840f08250fee36482dd02660fea209cae501f627221fdc69b098e11cc27587851f221b64212814d0cee027428240c5818a13341cdc4eb09ce1e645dd816b863a1122062c7830f0a3e3436c81af063a1124062840f07350316266816b08fa03141eec68f073728546168b62835f27e46168b4482d7207450f40a3865a47aa00ac3dd0146005401e81af02d60ee456a83090f6e0bd45cf41af87ba028c00a803d02d606bc1dc8ad5099a0c24196826d085230420d7c03d002a028c1ee83b902d62b545b7832d073647aa0b5c3b9016e133419683fb18fa2dba03fc0b70582060c7d1816b03be03fc03f81af20b50fee8f587310e52139c60243dd8146005401e83b907ce28821dcc4c708e60d2e27587831f1a4772051c0150696028a1cac2f705d20a1a180c6ad0ecd028e1808015007a132c3b7872d0e623e4439484e701450d4654181c113950c061808015007a0d2c265876f0e561cb439887d90e5247243ca84ed0a8e11bc2fd800506a20de442189a486a713d45ce808314990d461bc8a1e8603005401e8301069711cc8fb43018602103c5b1832f09960c1c2f94301865e132c8e584ed235e15443c2878d1f221b048a888c7061a1a9427a867706a619d2155c32f0be50a9e239907484cb40ac57a40c595ce105c4e540a3a04e2b2200ac03d002a028c0af910f04ca11cc27587851f22057c06283830b0a19dc16e86c884cb057c887815f04ca2ab40af81db83b61ffa132c1ab02532dec08a812903b7103c5dd4191a04e2aaa062c27f0771028e01e80a3069609fc58186471775028e0af80148083409c5698fc31525005601e804101460054062803d0c460644239827f08b906463118350802b064400a81db0e6a1e0c3c28f8d0db20e2431e41db83822ab200ac0150e6a1e0c3c2867d0e12198a00ad10f178e00547c687091a962dea0c8c69f00b6133427781910b0e1cd20c8c2a7099a1a7c02d81910c720e542764191899a0aac27381c11591028e020803d014603140c88a21144e11cc1ee84710f06073c2344191899a064413f83dd143d064619f81dd04fe28548ac878309cd05a664d8552814701042718165099a028c39a827f0f0a1b640ed819102d2162a067c31b019d076e18e8fba814700f426682130146304423e8a0106022dbc11281da814700f410980a303b61e6a051c33f099a077405180c908fa1e9c27540a3867e0c7426682250146139c1328c0281473eec3c24041807a) (q (ReplayFast.packedGroup 6 0x11cc23a4455899a13ac903878308aa3e3457a838915f5126e052869f059a126c23785128937057c266869f059a0c6c27592070f0a11544e0847790c20bbc322417d823205f423844758872272a22ac7850f060b3418d833d04a6076c68889d0825b0fc48a69002823311c422a847d02be0c6c0968475099a481c27587830f0a3e343ec86d91f22046457d888f182a3ff485e8871184a369c2848899011a044c08885770bfa17fc01a85e30d5d11d623a89d1067a094c15f881506b104b623e80a502be068c23b84cd0259069e20f81a688ef481c4e04455814a057c4e7843902be273c266831b240e13ac22a8af888eb27041c289d085970b2c6ed4471814a15bc82544698a32423a22ec1cd0a7a460222dc4cb09d61e147c890170632111c33a809f0b2111463c2847b09d511260f785ca8887132c2648a1a887311bc07544358b2e172a219c4910e4d08667c88726842f186c8734155822a08540aa8219042e428a212c32d0df1106e34d85b90dfd105e318862b082b07bc1f843f5866e033437985a90fc21f8c38386eb04560fd4209c3371f81103e16485cb0ae21982078c6930c4203c467644038d260ffa057c4c11bea18ec05785f887ff16e42e443fd8d1e072e0e586e487f7161467e43f5833a414206ac07901a90f0e173902880f30ef41e1406d80da400403c40d59b9a375203ac0750249003e00780d487d302140408028854f0a9c1fe8c0c87bb02cc641439b8aba024a1c9c00d021906b619681ad23d50e060a2902a86970d2c5e5437d8fba1b941fa437b81a2447a1b5d0db1ff90d8e0938e9286a7090451e435189b2180a054c0a907e10d2e0138bbc863f29141268a4e823b0cec08e861320e63b7a17ac4751dad0ab608b8d988553135c21b42a788ee11e45f342a589b230c2150c4d30d6d082e1a1820a82df43ec15e415d82ba0d3a0b6c16d02de1c7a12fc1271d110946714868e849313643bc8a38844312e421c4041808231620fdc32106d5071e18c87f0835f196c3e0419983320e4a0d6c7590e55006e120801a82af0b240ab41998f9606620d0cdd304920d8a0ccc55f216208e206ac00d01a906362f2818c8313043c233415b831230b2052c0a5002a00f40ad819917162ecc196830d05e9066639a87831f1a11cc1f481171f01056e0ad805102fa033a0adc0a5002a00f40d0819902b506860af8015014a068401e81ad03331cd43c18f8d08e6131c0cc84a907d106b65c58a0d17ee2ecc23e8329035e08820d0c03d002a033c052815b08e6049c90381170e6a1e147c886d913ce22640998c250b0a2bc404e8fc9153a07dc34d8e8882b72e2c32a8bf68257133450040518256029401e801502b611cc0d0815f07d20cb402841a1a40e2cd2028c473098e0c1c028415b97162d6c1898115099a05ec0d0412b814a005401e812b08e61cd43c286d9240e1c92095cb8b141a04ac5ad40718a1e01c2052c015035a033c266803d1946071c0ad8141064640b412f82510b7231f406c823921de06cc0fd80a504db0a9412a425184a23e343c1873484bf2ecc2548bf684a347748d3870e835b033c00a803d038e094439a87831f1a097c31086930ab206b212fc199039e47745a0425197662d6c186832d04ee13340288bf708f618843498ced17a216c42da8128838f057c0ad41af89922fb2038c5b500e1056e0ad904a835b47740998afe833347745db415b807a0054067815b03320afc129831b0e6a1e14430869b20d204cc4e34199807a0054067815b0e6a1e1436c87831f1a04cc61a81c70186039634d85b901c9056e50684cd02b62d6c18d82bf04a621843c2835909d62fdc23786970c4214a20adca01185a06645fb40cf802a00f40d680cf07722fe2067c1ad019e005401e81af02b60cbc2658015007a094419784cb061a32242148b8a82b700f400a827f065e132c4a68b5b061a454414080511ed605ec39587310aee11ec0988f8d0fb21ca4302815b239213b42f385e10aa20ffc353875a835f0cbc26581af04a311cc02a41af800a2fda0d6c015035a2ee400a81af16c2033c01e801517f21cd43c28f9108e618b43648253057e0b746688674835f00f400a8bf9035e073c5ff41af8d3e033c18f803d002a2fe4239862d02660b1c8348b1a835b033c00a803d04fe06860af8bb2819f033c00a803d061a0f9c5068a13098e11cc197805083331a7c37087d70489033e0cc8015019e1cd40d687830f0a3e3436c8c2d035e06820edc2c30dd906be39a87831f1a0e240998bb900b62c6a0d0c38916c1033e0cc8015035e033c13f8250819f00540d081ad019e15320d7c27f1771033e12987350f0a138c06786a2835b09fc50941a18e6a1e1436c87831f1a0e245098c2d16c1066601e84cd002a2fe45068bb3007a00540cc8bf70d3e06845ad854d06360b343228b8b05de335c1d841a1867630b407d86d723fa097c4084199867611f488b8a010dfa09cc5c581a116b5062607d8eb8830b0c746ed41298d8e04a2095c4cd01d104a6248865e81e316c42da818881cb14ec3c9857280831bac3f18ede802b039402080150d260db4078872c81cb010401e80e50252131c23987fd09d504a618484cd02520cb4136412988a2300a072c0e5008200f48f3812915a6133425440e581ca0ee40204129898e0d2a072c0e50082005401e84cd0256) (ReplayFast.packedGroup 6 0x504052803d0cd61dc41eb8265160e007c5bf83b1240e1b94237821884cb2efc1b281cb17590756306831303aa13341b780a509d611bc8a282190e59075601e81331789072e7d7848306ce0fa41c681748257102c31d8062811f00f482540718c1a286201ec15f007a023c018869b099a0294099826508061e7c0ea8a4300e2269201ec0310d3600f4423812b014a04cc4ed8b6d24060d62095c69b0b72430c26285590bf6211c05281330b8e165c2c98817025618044f5412b8c0228045ce403d807a029409980510d36114419b8b6d11262d8a01ec69b026604ac01e89cb143e229450a412b814a04cc34d84510256072c3d44375890a0b441ba43b987b617ac76a43758cd2199c67585f10d7e204a10dc6d9100d00f685c84350079000e06d800280e303a45264015802a2ecc3cf8aad00e227e461686d71f1a086a038cb0301720cdc10d86e5061e09340388b7a862b0b9c8f04119952e0c548e691e301e604620eac2d10b96172422e856103aa11748b6819b001a3faa16ec1ef0b8d08ee2da85c8839f02e48a9849120620f1c0358827202104ce052847302d600c40e782dd0172057c1dc8117240e1b2409990f316620c9c02880c30b7206ec11d42dd877205ac23984c709d61e147c881cf00620294364813305ba014433b85b90b0a171c34d920113a9073e0b5803108e6131c27587831f1a073c0af83b907122d2a0e7c16b08e6131c27587851f221b6401880a504fe47fc4f0416b88e6131c189816b09d61e147c886770b0a10741ba831308e6131c27587851f2219dc2c281cf02d6057c2aa813318ce2c1a1bac16b062611cc26384eb0f0a3e4433b858506ea412a20ec6930b9505ae1898473014a131c27587851f2219dc2c2911302d5098e23984c709d61e3436080a304c505ae1898473098e13ac3c28f910cee16143c18f8d039e059c0b5841d099f1a7c2e5441d8712289a0b5c16704fe05aa0bec3e922a505ae2aa89fe80e31a4c676816b0c4201c42d88cfd0d8e3aa40f74021a2ba0082065c02503520b2422e9112818f05f45df4007800e100406580c70ec21acc22585d1083900862cd802109ce02ec3cb42f5899e0bd2276c343218d080626b820089cf195c73344a9865a12a21bec0b306f90a9626682a48543133415040718a2e01c2271c05115d101de130807682a70c94260815289933ec429a42ed86561cda10ac331042907d617681f48863133421884ea896b409c85387cc87a715e42d783d30f6112a619d83371611129636b86d908ea476a114c22915f9126e5848baf06ca2f0223acf8d0fb2149221cc10f02f50ea64e88a1b14120d9619b80cd0822160210dc765160507b61a282bc83b70d940ed40e78b721a4c2e3406790e23ff410d85fb0f1d00c6271826100ee019c05280e70642077419f803101760bac0f6406780ce0292180d0170dfa45543ef827280cf15bc825815f04c201dc02d806708de11f418081a308720ea451383170e4e3e44148430180ce11f4237826100ee016c21c83a913de0c5c1d881038dc61c9a033c4cd04c201dc18d84eb0f061e147c8830104a6068c15f90a710c202b44de91e50bba13f480d8103005206cc838806703a626a2180c26100ee0ffc130807700b60cfc18084cd09d61e147c886d9240e47fc4f84301899a13ac3c187d91f1a1e14903833b22b23ff485e887103ae044404f830113dd027e2a88f910a12173404f4301899a13ac3c187d910e242f42a88f8d1ffa04448ac81d706761e147c892070bfa027c4f489ad0b420c5c8f285e308e9027e7c883191132142404f871f0a6615dc18044758fb23e3419d91591ffa42f443881d70222154404f83010e3d0ffe34d83fe88e3121480340c181a60302056c1e301a20f5c056809a88b700ec777445584a61b0c0008284889312446d84431a0f21e120d0cdd3076e06821edc69508910df60ee83211b55079e288850f0c8101de03b813300a102560f380950b890dd634d85ca81cf151c0b2407780ee195c052407780a211c403b845506360dd407380a507b60b3434f864505de2184372868f180a0df478b43db87b610e421840e780a211c403b845506ea0c6c4db881b1442039c50f82cd0d3e007409389eb022a3a4a073c47d01cd0dd616581a3134a0dd421c80a486eb0cdc26684eb22aa1e0c066837488ab057c238401587b6005203bc45507b601da22ac05108e200f40af845508b610c423e847b08ea009c5f5823f144d116e166869f0bea12143344431866e13348aa84eb240e03343c187851f22126c5cb89e9173223940738509086241ec2e685a30b4e116a23ac4751431126e18d833d04a60afc6888861143511d611f8bdc81cf0c5c0734455807a1a6c228c4df0d1a10d621a81a485970c6c16540e783b20cdc26684eb04e6445c37e9017088e1e0c2ff85fd0b46163438f876701ce1ab2149c293045508a60138ba682fb009c5e6412d8d1e1b9436c86f10451046604e812c80a305f408c84550d3e0144573847304fe481c576826515b9014608c817d00a21154266815f137e12fc11f82f308a22b8222ac11900a205f457583590f0a057c90089be82fb046456f832d00a20f9c4df817d0d922b9c05c852308de11ec5708ed507e217c488385eb0b26024a0bec11915be0cb426686a515d5046608c8471014a05f424d815f08aa))))) (q (q (q (ReplayFast.packedGroup 6 0x4c01e848505e61f743728066807b005405280050026132c18c80cf00a200f41098077094a052c61280f901ea001c3c187cd06b2046203bc0130676001403880a5047e005418c803d169e2d9c23d8297088e10c459b858501e6119418081b3015101c6002801309960c6400a80a5019e0144099803d0426231c5498b63094a01c40a58c2516da03e407a80070f061f34275843308f62d42009c00506320294099803d00262dbc2668b69097e08fc5ab847b082210c40d39204800b00f403b8015014a04cc4ed89d90ff2004c4f0800513aa01444d5807113be1a7c05d847b0772275a05dc077007a00144ea801313c21fe40998015014a276402889ab00e2277c34f83170676132c3ab84ea80e30c5c19d84cb08fa0d643f386fd04e6455422387830b4a16842fe8111080216343b487110ec1014605d86fa800b00f403b8015014a04cc4ed801313c202b4002830d1f6a277c4e98627133e1b2c16481a90a7a20ba01ec0a50396029401e8077002a004c028847308f601c45048a050996027c4f9869f06ea2682038c03d014a00542398051062602b423780770e4e05f41e387d708461b047ef8db101da17c42f5855307b60dc42e2869f0b2607bc244838b00e244fc4fc409f86260aaa028c313014a11bc03b80c70996014439387cd013e1f52063c01310d501c603b801313e227fc12686cf060e11cc23d872d1442031c504403d80e2032407b803d01960cec80b859f0626111c2c2878a807b481c03b803d13dd032e2668077019613aa07bc4cd002a084c188843109d603f407b87830f0a001c10d40cb8f061e347c686c1076245444f140c980e201dc06580130e2501c603884cb0192040a003c7d91f1a0cec60a8ffd217a21c40b680068207005406780710996040c16390a70f0613aa081c07100ee132c099805106760a3c80b86fd22aa09cc2a8840102223b142e88721007a3cea067c077209501c603880cb862203ec218407180ee005400981331442110c24c84eb144e1e0c3138f8d00e226a2064c39f09d501de00a8013019e00c403b80c9020611cc23e847b02560c347da8157011e2d5459980cb1481055e5a881cf16d904ae5b7808f16ad040e064832d0a3a03260af80770062004c06780c902be01dc01880131696033c05c80150206422c85284468207057c00980cf098604ac0b540c988e611ec5a2808f167d01de1b3815f00ed031e38a8faf22d63b5203bc31300ee004c0678015019211cc23d80c7039e2ea488985850cee1f347c6872307622dd2064c013019e0c4c03b8173088d031e00980cf08fa11ec8c9808f175901de0af8031002a004c0678133178e023c3068baf179a11ec9038a5301962e02038c34302ad012e0ee83430fd6154c0ee83430fd63efc0da804b0ad6082202ac4910cc9014601e8a18802b0294266807100a2005419d83130d92015461680fb094a10c458e847b047e2c2a02ac071002a0cec36480510c1a133402a89cf1396272403b89c301461cac398809f88ea467a03bc4851392004c34f80c9138a11ec2088f6e80ab02940388015097e0144266815f0172015404780770146203c0ba4077883e01443068313099a2c1c57e848508f6111c275858503aa1e0a02ac15f00e2005419d86c900a2183418980a516062c9c0e78b0d08f6113200ac07100a20294009831300aa274400a80fb165210c411f876c80ab004c0388051099a02940af84a91612098c02a8b2908f6023c5894071899a01dc05283370206009c038831904fe031c5b1823f169e11ec218901709d6481c83d915501ea1e0c3c28223013d031e038831902ce0292038c103004e01dc05280c713b201c4189821913ee24b4176843308f6280a10cc27f004e2854242833700261a7c0648a0308f6405c8aa821d1e450326242910710b1031e03b810304fe009c052815f018e2d8c5a1808f061a0bb423d8b4e818f029405c815f02060cdc30683130192023c20f80c705da028c140846f0e5616140eaccfd1471031e19b8013018e08a4242847b20f609cc22385fb021e161487e90088193057c13f8027014a300c5dd81cf01920bb2081c077014a004c099810303962dbc5b4823f03a9072e18c8167985a03ec37084310fae11bc39341038266029403b801302ce278451083a90fa60c4c241810282cf04cc03b80a5002602e40b381cb16de2da404781d586ca2d5a0e5c33704c9059e0af80a500262f1c24d808f8172072a01ec4cb09310056028801302ce2742009c0310266023c201801500261334196830d0d4a10dc5b6801f16750056009803d168a2d2400f801482d7481c598408f802601440478133014a004c01e84cd02d61a4c3cf908b086e07543a98a8b089e2cda0eaca93089e2d8a0b5c4cd011e0cac09980a500260c341f386a5086e277c5b68b3b0f020e5c2e09112811f04cc009803d168a023c23e846d1691023e19b8013007a45540668b42802b19545984013811e029400a81d502d61a4c201879f0026073c266832d00aa11ec5868ab7089e2f620bac307099a0cb40bd828100aa043c2c2846f21fa0fca00ac1d5014a0054009c61f09be0504335841f0ee2121423183d507ae210400981750abe46b42ad401583aa00f40b58693080600520e5d03107ae072a0eac60d0626023c0ea821906cf0cb405280b904cb4294140421989be) (ReplayFast.packedGroup 6 0x20bc87b40618352106a025c31d06e60364068804b1f9100460b180a900c20044000821306be42a4072410b81ba0fc2072c3190cee341410887cd01f603e407a800706e902a6008835f0ab101860b1801102be0b141114053a15240da008c16300221c0c0af80530d3e1a6c03080a904fe08fc18990a70bca1f3433a40a980221c0c029869f0d3601840b180a9015b426409940a980a60044381869b00c2429c17c406182c6057c000826306ea42d485383a901821b5c3e6836909ce478c759889880a7058c00884ed036a06cc381834302be0004250868b06c20b9c18282b7021e171c2c2806105ba014c2ee80a906ea339c7fe406180c2017c054c223045203ec0a2833b23f9017e131839f06ea0dac614401180020d0c0af801102c60d8417382b7056a06a4119805e80c30a0c1d481191fea0cec457405f821e088c1808c2d0dae3e347fe80e50451014e2ed825d02490046030804506ba0042022c3431fa900460b1815f008a0044029805f015206a404d40a982c60d0c0af8061046a036c0e9809b85da088c0e0821c80c308bc15d405f808a004402ac5c10151014e0b885c11f6101161a1815f0002011417b825b04b2043401482e3015a08d425786f500c2014c0b8885a80a7058c0c980c10b82017c045805300a9017e2e0805e80a7037402940558506426402a835880a7088c07d8053027901860b1846b09fe082402f80dd0116026c253806101830ea413181c1073d018634d81630b3e1a7c43a85151b32045c200909907ad017e09782ed0b1e0872022c04902c6167c1a1815f00020ad415b81a9045e043c84283030cd600ec13385dd044603ec278403b9b320dd2000c22506360afc0af8163000203cc01d83eb00c2011401d83eb036a042c1ef403b80760ac4277803b03520004079816302be0afc18d8225008b08bc02285dd09e101160d481b304a60a145178454807700040b1854d057e094c18d82250686364402f80c1008a1114764803b050a1a1434f863703a614440cb404586863644230845f0792036c022823503c620ba060c253057e0004085805f8aba18d4785907e80030afc18d82250686017c000855d0aca08e406d845680030c6c129805f057e0a1c2e98e6900020d0c0f281d109d60304876445784a618d42b28d9103a6116a02fc31b057e388c00083eb07be06cc0da805f0c2a08bc085c253057e3c2c18d834308ae094c15f8f0b06860dec83f810b105d13c666d822289df094c15f8f0b06360d0c1bd84f1036a13ac12a87e489d7094c1a184578002388c1438e6900be17bc0f2416f868605ba20cc5950b82115a1f0c3e114b23f5c20c433989d605d419c815689d70cbc195812a89a3040c06483350e3e0c7467244cd86ea1fbc0b5400789b2001a265cba913e6134c08b91fc855305d40be844f061a0aa2216c0cd1385070e01d909e828f070c0a3842c85fb0bf435e44c781e60842244c30b19a50bee164848885eb0cbc68942978e56107c2408a3883b70b0c129872b03b61cb2141c2970506058c4d7428385f626ec17a89bd1c3226dc14b848105050bd614b8699052e0a0c17d8481137626d44db832d052e045c8ee86e70dd63f2c3f18fd1137a12344d882f50bf6181c3e089ac85f70a0c247829685070a0c4d7832d052e0c34669834f136e1cac26d841f14720d5c4de428382c60a5a097ce8f1cba04bc6e3400185f600041414269849a03ec13444a5819a113a1e4c3c90342074c10d449b83820d62059c32106061eb42b680b309330b9c6bd434d865a0d32248c4d702b1120e013821888fb0054347812a854f05d434781d4800b0014153431f800a0c7a1a9c00506a511ee0028b9a88eb00148b84473800a1402232c0051509118e00288a688b300145f74451800a2fea20cc0050831113e0028af6889b00144f6444b800a2ce2223c0051719110e0028b86886b00145be4433800a2e82218c00515a110760028c00882300145f04401800a28721f9c00517e90f9e0028bc287af001460643d5800a303a1e9c00517690ee60028baa876300145e443a9800a2a521cfc00516b90e360028b6a871700145a34375800a2dc21b8c00515450dbe0028aca86cf00145614365800a2aba1acc00515ad0d2e0028a708603001452242f3800a28f2176c00514610aae0028a4e852f00144dc4281800a27ea13fc005144909ce0028a0684cb00145074263800a277211fc005144508a60028a76844700144d3421d800a298a10dc00514b508660028a1683ef00145ca41d5800a2ef20e5c00514d5069e0028b16831300144e64187800a2c920bec005163d05d60028b0482e70014595416b800a2d920b3c005180d055e0028bca829700145fe4133800a304a095c005165904660028ad8820700145f440fd800a2f6a07bc005126d03b60028bd281ab00145f340cf800a2d4a065c005161d03260028ab8818f0cec26c828b0fba1b9443881590bf6062205dd1dd144102962cc8186809716142cc802d0095024631785bc80eb108c03a40798cda19bc049407785ca1162029c85d03e607dc6f64033806614bc029405989a20cbc02c81c11f1a1f647fe8c1510e242f4307844b0ec2024420083d280e3051462f405181aa01e41e091c4807b00145284031800a0d2c5824015800a3022009c6271a2d0016018800500e2029411f84bf002a)) (q (ReplayFast.packedGroup 6 0xb8c36f419f873a0dda002c3bb000905e61db800482df1034002416b88fe00120aec3b5000905561d98004829b0efc0024147875a001209fc3ab000904be1d38004825b0e8c002412587820012091c3bd000901f634b807c82370bfc17e40138686004a089c3b307c1024626f8090821b0cec0ae41038662055207ec0790f7503e67e68050803300641c940d38242034c0d9816e81ef04bc27140f599aa05f2076c35305d90356099909906e9033e0ee831d067e0c0a065d0db054d032608f825480a301441e7800481430dfc002407d800242240cf88350a71019e84c816a8097056c025917b0e9901661b881c1088d015e1e681a1000900861e58147000b016407b81e3000a0ee40648baf00422ea402b839703a62e9c145812480af016400283b901921a645d7402180b200145d380c9175e0ee401080cb088203dc0f184dd00ae2bf4347833705ae1a6437284cb167e146c36c80f30b6230a40d7810d154d015e02c800501922ebc09d83b88043074c02b80210666019a02bc1d30c0e11e402c800501ee078c08d884501ea03e4065831911f2134c62c86e50dce1b6436a8fcb029a04fc22980a100ae1aac362807c819701640028ba501961b9407b920103c5032e02c8005174e0ee40648baf02761a3c57e40c980b200141dc80f703c603240638ba88193032470c80208193001402c833b07721a7403381f91751019e22080f703c6016400283b90d3a132c8fd80f3045e2cfa002c16300ce001437280c90a9a03540e940c980ce03dc0f180cf01f630b484c8cdb04221b5c36d80210b0a1c5c06481c101da032c0e985dd058e03dc0f180cf01f648440f48e5f1d9a103c71340cb819e019c07b81e3185a1b5c84c802101f608442c286db0e2e0324188826903e6086c1688f16819303dc0f1831101921e8c18e81d3049a09a40bc84d1041203140eb8e310195001607b81e30db2001461680ce800b3e4436c806701ee078c18d8da7113203cc0028021059a11da002c0f700ce15340e9811503c6190c1c28005020613a485c80cb0b3e069407e812d021a0322033c0f703c61a7c34d80210206426406780670db23e446d3850901e6177427e838503a5019e07b81e30d3e008484c80cf0d36040c1c2806681ab03548154005824e12540028e9e81ef058402c815f0771019e14881d280b303dc02c81db02c20c340f1806700b2044c196828b0da103de09180f703b701640b081e30d320cb43fa41838b2a16c42e340f7804203dc033805916260cac120830d157a297c0b081e3031a060c5ab412380ce016434e81db024601620c1c02303061f440e940f780b204ec07b41db83f2044a07bc0670226016407b835b03c5008e160802280cf019c186832f069e1cb402c81610516078a07bc16100b1019e02c816103c6019c18681e3065e1fdc7da81d306da334c0ed406780423864498811080b30c34033832d01ee0164081830d003e032c42f80fc81ef074c186843701ab135c07e4059861a0164033ccd30821016602c80fd004e032c186832f069e1cac7c687d9090a019a02cc30d1f6a074c19780f7004204441a781e30e561c8c065802701f9008606a820104662f740108beb004e2c440108beb00b22eb406a816103c61c6c0ee8fbb05ca45643e3405982c60352010c05903c60084119cabb046607045ea402181aa058c5d6832d06321a6411a8245110e459413d80211f22226436c80d517aa0de48df83e507f24832122c749175908d65d687f716a908ce06a802102c62eb2010c0d500b2078c0108beb06ae01640f1830b046501660b080d4804303540638be317ba35dc01381d3162201640108aba8467334c5f141db83b62d420c0c2e705ca0602117c4b9091e08b43bf411397ca044c0f1822f09122eba117c1630205044e0b0810282230c34197834f0e561f6485e84d91f1a317c0bd872d1f221b646d388990a12309429985df006a013c0898111011a17fc2bb86ae845b1274905422589b60a22100c16103c507962c1852c83c709cc0f1816313e5078e0f2827309b6078c504830d052e45120f2c5491409078e13986990a9207e450241d383a62dd4186844302c227940f182b31709078e0e9854916e9074e0b1844283a30f4410041cf865e46520cdc0d918f904be196819702e60c4c23187f70aaa06240c391450e561cb436084851f1a1f647c8817d09ae0564087811104e2440409586810b4a1684097819b034d04be14f8d330b9e04ba0cdc1cf2162192416482f2832f064c13b81748327057c84c8188831f098c226852b047d04f634781f6825f1c442f38768824b1b9466a410d8b32063c2fb8ee08167050c05940e589b205ea068cf91048902a6186831706c9017e02f838b0616098a02fc30706220a02025cfc704d5004617b822c8003058c00885fb00020ffc0af80a90c361894313869f0f46012c1ba838d07520a9419d81170712017c3758e2505b9012e054801102be0ffc02582230452189c19d91fb069502a6054800100960c02054c15f07fe00442fd80d104fe04cc0548fac81a3012c0af8223002217ec170887081531f343ea87d906aa21c4616827e80c30ea4813839e80970b140548061009502a616281a9067e0d8417487ce80970b1419f80110fb60bdc41b81e306ba06a40258001228602a43d990ee815315740e6853d0336) (ReplayFast.packedGroup 6 0x1fc81391791a6616142ee80bf01da026404782c104d604241ca40bf816e0c9408d820c813f15bc05f808e8123137c00f809100de18a43aa809f0172105204fc099204e0acc66a845881330b7c1b7401781820d240308015013e0c34196834f0e5a3e443958705083e137c3358165068a1e0400f8633028213042cf85b10b6a170425b80c518fa065c08c83f1021a0f6404c82db002e38dc11381bd0e3e087c77c411982ee17747d2410d87e2024c052818f204e0952062c0b90d510306186832d069e1cb47c8872b1f1a0e1c06080b9016e0acc66a829b22f103061a4838718fa0b547888e0102263c3a04fc41f09be19ac78b83971a6a0a040b280dd029e054405c8dbf1cb212dc09a8d8d0d523c8c87a8802811f0c340cb8241018a0dba038c30d065e44ba030c3490cf60c34197806100b9018e0d68300802b08a40418015095604ac1a18145061a06a403182c108723642031c30d00c605141968375069e05ec66987f70e561cb4397810f07aa03847c68f910d7201c408c80c3011e21241058133046a17ec0b5864c80c70cb421e806181861d14038405d828a0c347b5806300c20594041859f013e05f4496805d22f1027e013842901ed018e0a2830d0d4609ba030c165061a020c0a28f6b0b3e018435185c880c30d0c196830d069e1cac8ac872d1f2205141868f6b0b3e018c060830d021a0b0c04f8060818302e40dd401b85da0bcc114801b0395020e142843502ae020c6bb83e681070b14041828502ae10d41c283b081070a140ab82dd073203040a9828502ae07dc0e283d302de409c041835106ca161415441c5a226195c05c84c30b0a02a41f78673095a177424b40c183ee0a140ab84d505ba10d423a80e1063247f41c280c10cea03cc1d885dd0389020e813867706ca0c4c041838a82a70a140ab81f705c209cc2cf84d5086a11d40b283851a960ec437286eb09163e443f185c50cfe16142fd808f07a6409c33b867106ca0c4c2ee80b703fa0e2c332827902a50b8614282dd1b32055a154c38305510a161428107061a07dc67787ee85bf33541b841f783ee0752142c157050a10ca16ec115086907de18681f6858b0aac01e86090451097e06d8050829711ec12f41198232409c0a542b386e2409c22342b183ba07ec0228142850b0c34142429f83aa05bc1e9429b86de163c22c429987b6108422442979efa172a05fc59b017e0fc2149c3750c0210ca0f2c1e50419069e1688668818b0cac42f40c18fae1b043e68f8d1a82352c0ab409b88b203140d380270296135c07480c10596026a144c15f01c10a160a2843683ef00540ea8fb503ed0a060b28c7d05a905ce2278173070a04aa0f0c1e10a4e0aea13fc1f7004e10ca13dc4cd071509ce0ab81d50b5205d20cbc19709c509c6425838a81ff1a4c20185c90bda45b407f426ba05a0c8c0b242678306099607f85c884c715d4768425d885a27da11fc30d097908f62878c8484470c2c184828284330b0c313847083af3e34038418f88b20d9c2d581a681db03b401e41898382119203fc1a7048201fa081c549086103860b280c584ca1134062826301c208fc1c2827f0596088a070c0e10312031402d8262818b03140818218818b0994226826101c2062419f80c5043608fc0c78401053613a413f410389ae0994226824d01c20624199833f018a086c08a902b0dca1b9c37586bb0e3a1f8c0eb8299033a08dc2cf8223217a0b4413f869708da0d8a070c265089a0384131824d018a0a0c198830f0dca099a070c0e1047e1d3c062828303b20994226833104360d0413f8d4b0dca1ba435d8707043203342d482931c39038632180e0818b0314070c265047903160c2826504ba1134131824d062603140c4833101c209fc0818d4b04461b9437382d10d761c7414c819d043e1ecc71b40e181c2088a062c26b018a09fa135c265089a0ccc12e833f04c609346a586e70e3a0a640ce8d5a84d33cbc0968f3484cf1a3c10c426584ce099411f4267867a1a7c32287a3058e00040c4821904460cdc066868f0dd21c1c2e5828303b211740ce822b01e216a413f423d847e11341c2827f06821a6c10c84d704460b2c131818f0c0208f4200426580020624241827f0d36068c10c82630d1e17943728f9100a504f609e844e84bb0454226406782ce019c10c425b89260fb203fc3d300fe114212ac3590752193c23241958a5e00e40ca42458f861a742988667109a17b40ed4235826617941ba4197832e05ca0c9c7ab004106360b9819309c501fe11a807f088e0634194830d0c860d241a7872d0a8e2254132418d873e1794215407f846a0cb403f8265048a06341cf4245846a01fc1328023043901fe122807f0439091613b839e846b0d9c0b0828305be0d9c1228ac7027608d453f424586ce148440c872d05162b0211ac32b10be2afa103c66103ce32d201bc25306420bac0ee837d0f2e0d0c01b8206830b0b3434f8645030a133c2ca82ef19ea19a433381db0b9108ce25281f6830b11bc34f831d0c8a058c0af832705de0b340c287a300b617d4242828708f603cc1198da70dae3e34100cffd040108ce8c58400845f0ec41f38fd102ad086e18c83170505082608c81c10295078e0f1803c84030f548c7812a83e7109420e41e3884a0d2a0edc5d30735074e17890ff00ed06be190820c8343))) (q (q (ReplayFast.packedGroup 6 0x85c2b581ef06ca12d41e9406780ce170400386590cba161421d80f30202084407040678b92004c00881ff000e424c0008029007900460008007212600442cf801f8026016401e40118472004400385c90cba097a008c007002218942db84ec8023001c1a18067003e004431384ec8023001c1a18067003e172427680110ca63212033c61b22bd007e2cf8001000e424c2c280130ad602a439e8228802306641a18013000e172411b823909da004432981c300ad004e0098107003d015618680e48027007c003801300aa0b3c033808301fe185c12b4067800e01541678013003e057c165831b00b61a7c32280e122da17b417780610cc20a1c03980f31b4e1b64372847b040101862fa800680ab004c00f8585000e0154168869f02be038418c806100ce19842ee86790f9a1f547c68355185a01b2033c061000e1a7c2f685c9003e15740338d27012614fc24281a680db0dd46a5844a80cf001c30c85d70ba6019c003847b0bf601840af80e10d3e17242cf8751064e0a944578293089601041c64067800e1a7c1688ceb08de11ec336806102be03842e4801f0b0a00b422e851f0e9612fc04b900301be03cc03d81391b4d018600382d1003e44ec07f82e70c2e436202ac013000e0e2c041843505ba0c4c349846d080609340ba81d5082608540a54013803e161400980e100aa017413880070592007c00087a30d3e11742e485ed036213fc33086210b7d017610b800680ab001c10b8253000e0b2402e806119e60152030c0130636059202ec253000e328c164801f0b0a062c02a82e5060a0c6c0ab91d50ced0156129801301c2001c00f8585005a007402a805d0196369a02ec0f30bea064202ac3431dba0bea009c00700aa001c0af82c9003e004c078805304e606a40d5845c8027057c0038013000e11b4018401f800e172c2e2869f0d26167c04182c900ba189c009806102ea055c85e87dd0db2019c10b81d5003e0d940ec83f480cf038461682190715004e31382c9002606a48c182590a7a0b8a030c0070b961a4c34f85c50b3e016202ec0070b961a4c34f85c50b3e014c02cc0150e8e00a202ac2530592332a029c157055a0f9a026c06d006b00c4014c05d0029007e05b8325014a13240f24017913a0832003c00700521a6c2e48029003e001c2dc818d0d36005c07080670d1e0344372401f800e00a434d85c9006a1b94003801f0b7204f400385b9006a1b9407a8029000e0b2c01a86e5022a104c0e54035800e00a434d82cb002e038400f86d91f22309444c809d0b0a171c2cf85b9240200d443481a508f6049c1238379043900d60708f9111320acc14d809b06f207440c4402982ca005e00f801702be10d401485470ade0d941e990270f9a3e3481584d703a900a60af80170716005c00f800702be10d4126831305ba0ccc1d884c11f8640843e680f30e321c7c205883f053a0d941f385fb03b2137c0378174800f007c0418289003e001c219813300521b941c0402981063e447d6889906ea16140149201041100a6443835f0b95001e00f80830512007c18c802924021f74372804d217a3ff4109859f0b8a16141088d051132038c01a80070f9901363728c151a9608ca014c083005242d40b9827f004e0e140b3402980b20e1424d8450804b169c2d185e8803f0094014815f01c20afc18d825310c20a44012802904a60c6c0af80e1057e007c43086e5000211f2014c02901c2013400f80ad00520184012404d80520094000818d003e01341ba402982be009600f8025002e0ec4351836502ca00a43e6902707a615bc1c585e500a500a60b28017003e055c19d87d9045e1c8c018401f80fe009400b80a906ca05941d8801f02ea0cdc0ec802907161794047859f03aa0a9c06682510dca1ba4373824b1f221c1c36a877b04560f4c0ce80b9082e07b404a83e7072e048408f8054812b043c220847900da0a52047c165068a1e041f3918f0dca3e443bd83d30172105c04c8690805305940a08c7d012a09aa00fc165068a16e41bd801f0716094c0cd8c7d21de08e40588409036609b4014401f803e0f9c2dc836502ca1794047877b07a602e420b806f01330fec81b408f8f9a3e3461a80c321de00f203fc4e502be03840d18001031a009419b808f0e1e47ec37283a90db230a4900839e804b009403f80010d36057c0d184e5063a063489c80e1011e024616b8300811f0e341fe841c80ff009400b83b102ca06ac2a380b70982065c205833701e646341f384df0f02107c2da841907e202fa012c0250a8e0594012854701c2035c3728001080e11f2012c02502be038406a815f00c300040c6804d804e019a012c01707620e2c84c80e1035600c200bc017061a0d24030801500fe0d1c2dc8025070e013404781030a86409a047ccd307e501362608fe10c76102a012c30d004a03849008748804b01fc00b830d0692018400a80b90ade009404f8091082e451409382d5011e32543958de305463e3404c83f103e239b48c0804d200502461a48061002a005c03f809f061a0244037409f8ade02e42dc810f08f6105c08081bb0ab6202c0c0407f802e01fa048c4c502f5023e23d812705aa3a0203fc30d065a0d3c3958f8d0542334c62f841d019a061a00bc30d0692018400a84df065a107c1a7872b0e5a3e347c88017070e05042608091013e) (ReplayFast.packedGroup 6 0x10c04784d323ba47f437280f31f22025433c406b808600a4032859f0b961614008808f00d62e044f8832d01322e7c08b84d323f647f459e808b81e6022a04cc02900c101ae047807113c60cec26c80991f1a1f641c481590fd201ac5bd409986321b5c3e68da70cf203cc04ac5dd0121022e01d877e80df00a4037806100ff00a42e580650a6e147c31f86410a7e017a037c09d012a129c818406b821e17ec04140598bba01fa026c04d00a100ae01f8058800f0024015800902aa01ac0374003814a00fc004804d000e000c0aa806b825e3d3a023c009009a028a003c06b0141000e0048011008600fc2e480a500060b6c6748268800700242e4803f009a02940e180070086000c045806b005701bc0968f66801b385444480b4800709842e485cb0022003401580470142000c0bf86ef1ff609a4399879d05b20a3c84d809921be026c12b84e109fe3dd2052c009009a00fc051c1930b91001e01f8ce9000d027e035809e81433ab42e4401b80a2025c03585ad0036172204fc0611ff1026e7b2812d1eb10266783812d1e05006e04d80a10012014404f80170036002485890431ce600a4234841f013242bc217827d039a4852050c00901f1027e004805d01f1026e0048097812e048c04b813f02f23d1204cc41f0125025e04b8f51025e3d1a04bc155025a3d8a000c2450001025612d8000812738ac000409184420002047c22d0001020e112800080ff1ed4000407d8f920002039c0c7000101be1fc800080db0a2c000406988ce0002033c651000101963e1800080c704ec000406183f2000202fc4a3000101760e4800080b70e840004059a41a0002029c4db0001013624080008087123c000403f891a000201ec487000100ee25c8000806b1a64000403189ba0002014c69d0001007e3508000803b13ec000401b89ee000200bc4f30001005625d80008027136426b8c048023058c000400f82c20002004c4f90001001e74a812d1d31000600480d9003a059400d80010026001c00780170d26004430b85470bd600543804017803a000419c8017061a3ba400480c303ad005e00e800100610026004801b003a227a004c01d000e006c02680090b92167c008801e802b0a5c24c4009802e00d400d8007009a00442e28585007a004c00d8009003a001c02680110052000400a80f700c60d3201ac59f002e000400e800700360134008802900260024029801501ee0c34031823f03e5005e014801b0002004c0038627006a167c2e0803f0086197401d80170242208200bc029000e189c00d801705ee0bc40ef82bd023e20bc0b8857e802f006c00e80168077006c0048007009a0044014807b07860c9408780e1026e00ea021c2b90576048408f8171041a01dc02c403f80d21eba01ac013001200a40038627003600d42e290d700860c9405b803f03a612640ef82b7017a20ba01ac01300360004003804d0022007432e85c5037215ac1c885690069013602e8028808700740b240298012006c00e8013000e020c3498183109a0abc00885eb05a61982008c693109a099a004c01b003a001c00480830d26060c42682af04ae0992004c01b0642001c12982c319ea002400881e10086085c0144043800e000465182c3003a189402682b88053006c00e856b002d00460088081000e000465180130f5e17142c2801b0a8e00a201ec01d000209cc02940298002007419c80e1005e00c2008c0090036001c16180431946094c67a8321003600740098007011601a4032806b03c23cfc01480108013006c00382c30086004c004808b213e01a421f4009800e189c2458008806b022c00780348037004c00e8001007a006c0038013003a02a400080ed08da007400981e2803b000400980070d3e007403e846d02be0d0423d80e10c8a0c0415088af01d20cdc227401d800e1a7c2e480070026167c00e805b00be0b341558229063e04741a5405f800e007402d869f00be061418d864505de004c0038061040d017e0af80e10026019c02dc007003a1a7c2a6815f01c20004009834b01220bca02cc2e7062a20d415a401d8002004c0038059067a0074163862705ce0c5415a81210f5d0166003869f00da016c35f8059059a0184330405b80da15ec003869f00b2061416686450b3a14dc2a0887880b3057c070801300cd00461f381d5053e028479a4001800e0044073800100b2016c041810502c9016603780070022039c04180010b8a167c2d985b700be06ac02c80830c4e034c0ab8365217a1f747c8902707a61b1c057405f81c2017c13d80fb22ae1b5c36c87d90e5a028c85e815680df0044036c4cf000d019e155822909620c02000c0070022039c00084cf0105000603380070022039c000832d002a0c341a7806d0e121caa036c0070022039c05480151a3633bc7b540678002004c01e4011800e161400884030106016c0af80e10632019c036806f01f6455c2ee8d7e80df004400384030106019c093847b02be038402d806d02b604dc237806f033205340a38e9880df019c00380110806020c34f8585005a172434a8299047a17b432f80790b3a154c2ec80ce80db020c003869f08960dd41c681eb0081019e00880070806020c34f80670b9217b42db86c680cf001c24280110806020c0af80e10b0a131c21d40118b0a06dc00080072126055c0338011036a)) (q (ReplayFast.packedGroup 6 0xa0c0018001001a004c003887702222b52005c00f0506000c111801f22890016001836d000a000c3968f911a66177402e4005801a000c0008013001e00140038a21070a0db44f5872b0e12002a003c54900050016001830b19a6001c00685450006002401f803b065a004c5fc836d005e36dc396858507c6027444381c707ba01dc0d7800505d6083c211842101fa0e3c2a5400780060c2c000832d0a421cac0b681108003003400180010026003c0038011144e287c08b80548023000c1858007001a000400980090f8a334c395872d130230445fb8f8d0db23e4426c824f009e141c7fe4007801a00fc001832d0002004c0078053083e0c341a7872b0e5a28e40368a26800700540068013001200440078007002e000c5dc8bc7022e134c23c815b169622342a2801b0dca40ac00c8b808037003401f803b06f2071c00280751d350066190800d002600443878c35064e12a406181dd008a0df47f0804902d1000e00380110012005c70c8bb3070a2dec00a81c121322ab45a2800305622c0a001c0270005005e0038015001a000400980090022003c48e8bcd178a0cec08b91fb0712005c6cc8b490dca1bac1908f910fc63eec284889910e22c1c29985cd0049001e00a800d0002004c008800700e62f32003c011001a0054009801900da1b940038b81022a0ccc2488002800f004400680150026002400c806d0dca107c030803b21322d2c007888d00a6008c064800d00260024008800302361a3c584834306fa00dc0fa8045000d00660398015801a000400980090022003c4fa89ff13fa0e1470c89e313f2014c01e89f7004e0f444e1824906861f348138881050607ec6ad81b302850026004800d007e03aa004c00f0022005400d8585001a002400e89fd0026166c4ff821b1c3219cc4fc87cd00a600f40268f8d14723054256842700320972004c5dd0011005600485dd001e006c2cd82230b0a45143968f91207d0026006803f002a00ac24f800901ba014200dc00d007e042c1e7401980320032002c00d078e006c00480051bad006e03d8020801b006c0068047003500360048004800f02ac0594005800a001c016808f0125001606d800d000a0214040808901ba021c0188f5b1c8a385401983e51ee600a43a0819480533c8482b86b51da2393478480ef0a8200a2019c08d007214bc790819f0e761d0436686b52242029c72681e91ee642dc077403188e637740898e40801b00141e28f671e9e044c006402d80c23b22003c007078e0012014c3a5075d003606e8e12800f037406d802d000e38547078e051bba0fdc0188dfe800f001406e8007005200b409880db00b600440064031a1be020c891400d811200042e482db001a044c6b88f1d1c82398c87882751ec206fc32582631e0900366d18f211cca09e413a80ef037e0032016ce091e7a044c79940079ede3d740898e16800b001c04f802d000a04947ad402d9bae05546e740299d3a3a5c01480dd0226379a014cdbb02ba014401e8dbb004200cc8918e7e802f045c00b4007800e025a00fc06d0e59005e8d5836b1799000e008800f0006004c00f801700c200a2001c003002e018401640298b921eac003401f802e018400780110036004c01680038006007602180010035000e0018011177d000e007801700c2300c8ee8f8d0e561b9c36a86e50db2134c08b8041181600c401d801d000611bc0318b21065628642818b67047647f461280f3013a007c5f88c29159a060c42687890485007e00b8041181600c401d801d000608ec0318b21082a17bc41582431599005e0148017006a302c00f8bbf00830cbc0078a1910661c3c0398c02802f00d400f8017001e00b60168965180a2eec0888a14805b152470c8bc0802f00b40048017003500b600f8035178201cc00789f6802f004c00b836d0e5a3e440368a1b1f8634cc02c8b68802f0c34197834f0e56005c00491888033037404281a107d1004e01a803100cd00060148001006201f2000c0290b96004c29f800100ca010c10b84b280270004021805f0c4e158a000c02900c2012c0218029011e01040f385cb001e01942f685850aba349c0ed802d00f2176403784c52176004c1968449012601fc079800100d6080c0ee80dd040a0c0c02b82311d86451c00c8071061a022c04d8a208117477437286d9029226a2009c0290082079c02180650bda076c0478449008600a4008804100ca157403790bb098a349c2ec81e700f2172c2c2802d0b3e003c047807f000201ac0ee8093040a0c0c07983270026159c4ff406f805201f2020c05f0bba012c045806f005200442e5800f00ca16142cf90390082278a045c05f0bba012c03780290022172c0078585207227fa037c05f00520d2403285ed0086199c2fa812905a6157c202404b801e0274037800180520264035804300ca167c2e585850022023c00080710027004c020c04113f1004e19a8043022a1364020804b23fa022c5a240018052026403580430022023c0008bc713fe045c2698333009647f40458b4a80030c34014884d013201ac2e5858500860004032808f0026288405d84d30dca3e4433c85dd00be17ec30089e1059e0c8404a809080270cb404c801300d5025614687b92175004e01481150096010c047809516de004c04dc1150086022c8fe40958052045418685cb0b0a) (q (ReplayFast.packedGroup 2 0x1b45fc40018006003c0028223001200048a2872b1f1a001c005832d09b20bd47fe816d0bf6043c03481cf02222832002c005000e004426c800300020cb4007830d06da015417a872b0e5a043c2fd816d1f2201a4088870c8023001c0018001001a004c007830d228a1cb413b89e100da2dba005c00b001e) (ReplayFast.packedGroup 0 0x140058003001e088c00391450e5a00047c8800d0026002400790271426)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31752 : (runProg 6 (evenMask 217) (s31752,get4 s31752 0) p31752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h20 h28 h46 h52 h62 h64 h72 h76 h80 h88 h98 h103 h104 h106 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s31752 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4142,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1139,Z5148,Z1139,Z1139⟩,⟨Z1993,(R Z5823 u103 103),Z1993,Z1993⟩,⟨Z3005,(R (R Z6971 u28 28) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u72 Z174 72),Z4358,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1353,(R Z5423 u103 103),Z1353,Z1353⟩,⟨(R u106 Z2269 106),Z6094,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7332 u28 28) u88 88),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u106 Z492 106),Z4518,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1498 93),(R Z5534 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2492 49),Z6414,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3506,(R Z7588 u98 98),Z3506,Z3506⟩⟩,⟨⟨Z908,Z4681,Z908,Z908⟩,⟨Z1782,Z5662,Z1782,Z1782⟩,⟨(R u113 Z2719 113),Z6588,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4170,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1161,Z5182,Z1161,Z1161⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5968,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3032,Z7082,Z3032,Z3032⟩⟩,⟨⟨Z256,Z4398,Z256,Z256⟩,⟨Z1390,Z5448,Z1390,Z1390⟩,⟨(R u109 Z2316 109),Z6156,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u120 Z3310 120),Z7390,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z558,Z4543,Z558,Z558⟩,⟨(R u93 Z1531 93),(R Z5563 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),(R (R Z6456 u88 88) u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3591,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R Z958 u20 20),(R Z5078 u20 20),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1820,Z5701,Z1820,Z1820⟩,⟨Z2801,(R (R Z6626 u64 64) u104 104),Z2801,Z2801⟩,Z3799⟩⟩,⟨⟨⟨Z61,(R Z4270 u20 20),Z61,Z61⟩,⟨Z1203,(R Z5342 u20 20),Z1203,Z1203⟩,⟨Z2189,Z6010,Z2189,Z2189⟩,⟨Z3051,(R (R Z7136 u64 64) u98 98),Z3051,Z3051⟩⟩,⟨⟨Z298,Z4435,Z298,Z298⟩,⟨Z1441,Z5475,Z1441,Z1441⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6250 u28 28),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3339,(R (R Z7511 u64 64) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4586,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1583 93),Z5599,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2555 113),(R (R Z6502 u28 28) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3641,(R Z7730 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z988,Z5103,Z988,Z988⟩,⟨(R u52 Z1837 52),(R Z5731 u103 103),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u120 Z2868 120),(R (R Z6829 u28 28) u98 98),(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4316,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1307,(R Z5384 u20 20),Z1307,Z1307⟩,⟨Z2235,Z6052,Z2235,Z2235⟩,⟨(R Z3100 u116 116),(R (R Z7249 u98 98) u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z406,Z4477,Z406,Z406⟩,⟨(R u29 Z1477 29),Z5511,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6360 u28 28),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3458,Z7536,Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4619,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R Z1654 u88 88),Z5624,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2614 113),(R Z6552 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3697,(R (R Z7767 u64 64) u98 98),Z3697,Z3697⟩⟩,⟨⟨(R u93 Z1077 93),Z5126,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,Z5774,Z1937,Z1937⟩,⟨(R u62 Z2953 62),Z6918,(R u62 Z2953 62),(R u62 Z2953 62)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4148,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1143 u88 88),Z5156,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2001,(R Z5831 u103 103),Z2001,Z2001⟩,⟨Z3011,(R (R Z6991 u28 28) u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u72 Z186 72),Z4368,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1357,Z5430,Z1357,Z1357⟩,⟨Z2274,(R Z6122 u88 88),Z2274,Z2274⟩,⟨Z3258,(R (R Z7342 u64 64) u88 88),Z3258,Z3258⟩⟩,⟨⟨(R u106 Z504 106),(R Z4522 u103 103),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1502 29),Z5541,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2501 49),Z6422,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3542,(R (R Z7611 u64 64) u104 104),Z3542,Z3542⟩⟩,⟨⟨Z923,Z4691,Z923,Z923⟩,⟨Z1789,(R Z5672 u103 103),Z1789,Z1789⟩,⟨(R u62 Z2743 62),(R Z6598 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4179,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1172,(R Z5313 u20 20),Z1172,Z1172⟩,⟨(R u109 Z2128 109),(R Z5982 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3037,Z7086,Z3037,Z3037⟩⟩,⟨⟨(R u72 Z275 72),Z4402,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1396,Z5455,Z1396,Z1396⟩,⟨(R u109 Z2320 109),(R Z6186 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3319,Z7492,Z3319,Z3319⟩⟩,⟨⟨(R Z562 u76 76),Z4552,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1554 29),Z5576,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2522,(R (R Z6464 u88 88) u104 104),Z2522,Z2522⟩,⟨Z3613,(R Z7685 u88 88),Z3613,Z3613⟩⟩,⟨⟨Z967,(R Z5087 u20 20),Z967,Z967⟩,⟨Z1825,Z5711,Z1825,Z1825⟩,⟨Z2807,Z6648,Z2807,Z2807⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4280 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z5354 u20 20),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2204,Z6018,Z2204,Z2204⟩,⟨(R u52 Z3060 52),Z7174,(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R u15 Z317 15),Z4446,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1448,(R Z5482 u103 103),Z1448,Z1448⟩,⟨(R u45 Z2384 45),Z6258,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3357,(R Z7515 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4590 u103 103),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1606,Z5605,Z1606,Z1606⟩,⟨(R u52 (R u49 Z2576 49) 52),(R Z6516 u28 28),(R u52 (R u49 Z2576 49) 52),(R u52 (R u49 Z2576 49) 52)⟩,⟨Z3647,(R Z7736 u98 98),Z3647,Z3647⟩⟩,⟨⟨Z1029,(R Z5107 u103 103),Z1029,Z1029⟩,⟨(R (R Z1866 u98 98) u104 104),Z5744,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120),(R Z6839 u98 98),(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4326,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1328 u28 28),(R (R Z5391 u20 20) u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2239,(R Z6060 u28 28),Z2239,Z2239⟩,⟨(R Z3104 u116 116),Z7307,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u1 Z421 1),Z4490,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1486 93),Z5516,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6370 u104 104),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3464,(R Z7542 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4627 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5631 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2626 u116 116),(R Z6560 u98 98),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3706,(R Z7781 u64 64),Z3706,Z3706⟩⟩,⟨⟨Z1095,(R Z5130 u103 103),Z1095,Z1095⟩,⟨(R Z1946 u46 46),Z5782,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2970 u42 42),Z6946,(R Z2970 u42 42),(R Z2970 u42 42)⟩,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4154,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1147 u88 88),Z5162,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2035,Z5861,Z2035,Z2035⟩,⟨Z3017,(R Z7001 u104 104),Z3017,Z3017⟩⟩,⟨⟨(R u1 Z207 1),Z4374,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1374,(R Z5435 u103 103),Z1374,Z1374⟩,⟨(R u106 Z2282 106),Z6134,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3263,(R Z7351 u28 28),Z3263,Z3263⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4530,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u29 Z1506 29),Z5548,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2508 113),Z6434,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3559,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3559,Z3559⟩⟩,⟨⟨Z929,Z4700,Z929,Z929⟩,⟨Z1811,Z5679,Z1811,Z1811⟩,⟨(R Z2757 u56 56),(R Z6610 u104 104),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4188,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1192,(R Z5322 u20 20),Z1192,Z1192⟩,⟨(R u106 Z2175 106),(R Z5990 u98 98),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3043,Z7093,Z3043,Z3043⟩⟩,⟨⟨(R u72 Z284 72),Z4418,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1406,Z5461,Z1406,Z1406⟩,⟨(R u109 Z2324 109),(R Z6196 u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3326,Z7499,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z569 12),Z4565,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1564 29),Z5587,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u52 (R u49 Z2526 49) 52),(R Z6484 u88 88),(R u52 (R u49 Z2526 49) 52),(R u52 (R u49 Z2526 49) 52)⟩,⟨Z3618,(R (R Z7690 u28 28) u98 98),Z3618,Z3618⟩⟩,⟨⟨Z971,Z5092,Z971,Z971⟩,⟨Z1829,(R Z5717 u103 103),Z1829,Z1829⟩,⟨(R u120 Z2815 120),Z6690,(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4292 u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1278,(R Z5368 u20 20),Z1278,Z1278⟩,⟨Z2211,(R Z6026 u64 64),Z2211,Z2211⟩,⟨Z3082,(R Z7205 u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u72 Z329 72),Z4452,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1457,Z5494,Z1457,Z1457⟩,⟨(R u45 Z2394 45),Z6274,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3385,(R (R Z7523 u98 98) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z712 80),Z4600,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5611,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2586 49),(R Z6528 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3672,(R (R Z7741 u98 98) u104 104),Z3672,Z3672⟩⟩,⟨⟨(R Z1039 u116 116),Z5114,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u45 Z1873 45),Z5755,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2907 49),(R Z6848 u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4334,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,(R Z5403 u20 20),Z1341,Z1341⟩,⟨Z2248,Z6068,Z2248,Z2248⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z7311,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z455,Z4496,Z455,Z455⟩,⟨(R u93 Z1490 93),Z5523,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2468 80),Z6384,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3489,Z7548,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4632 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5646,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u52 (R Z2652 u20 20) 52),(R (R Z6568 u64 64) u98 98),(R u52 (R Z2652 u20 20) 52),(R u52 (R Z2652 u20 20) 52)⟩,⟨Z3722,(R Z7810 u104 104),Z3722,Z3722⟩⟩,⟨⟨Z1107,Z5137,Z1107,Z1107⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5793 u103 103),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u106 Z2986 106),Z6950,(R u106 Z2986 106),(R u106 Z2986 106)⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4160 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1154,(R Z5169 u103 103),Z1154,Z1154⟩,⟨(R (R Z2056 u8 8) u56 56),Z5958,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3028,Z7029,Z3028,Z3028⟩⟩,⟨⟨(R u65 Z233 65),Z4386,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1381 u28 28),Z5442,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z6142,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨(R u120 Z3298 120),(R Z7362 u104 104),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u12 Z521 12),Z4535,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5556,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2512 113),Z6444,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3572,(R (R Z7643 u88 88) u98 98),Z3572,Z3572⟩⟩,⟨⟨Z933,Z4726,Z933,Z933⟩,⟨Z1815,(R Z5686 u103 103),Z1815,Z1815⟩,⟨(R u120 Z2773 120),(R Z6618 u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4262 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1197 u88 88),(R (R Z5332 u20 20) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2185 106),(R Z5998 u104 104),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3047,(R (R Z7117 u64 64) u88 88),Z3047,Z3047⟩⟩,⟨⟨(R u72 Z288 72),Z4427,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1410,Z5468,Z1410,Z1410⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6214,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3333,(R (R Z7504 u88 88) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4571,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1568 29),Z5593,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2530 49),(R (R Z6494 u28 28) u98 98),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3633,(R (R Z7705 u28 28) u104 104),Z3633,Z3633⟩⟩,⟨⟨Z983,Z5097,Z983,Z983⟩,⟨Z1833,Z5724,Z1833,Z1833⟩,⟨(R u120 Z2822 120),(R Z6712 u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4304 u20 20),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1292 93),(R Z5376 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2222,Z6038,Z2222,Z2222⟩,⟨Z3091,(R (R Z7237 u64 64) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4468,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1464 u76 76),Z5502,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6350,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3452,(R Z7531 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4609,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u80 Z1642 80),(R Z5617 u103 103),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2590 49),(R (R Z6540 u98 98) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3684,(R (R Z7746 u98 98) u104 104),Z3684,Z3684⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5119 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1920 u103 103),(R Z5762 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2934 113),Z6876,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3880⟩⟩,⟨⟨⟨Z139,Z4347,Z139,Z139⟩,⟨Z1347,Z5418,Z1347,Z1347⟩,⟨(R u12 Z2252 12),Z6082,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z7318,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R u12 Z470 12),Z4513,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1494 93),Z5529,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2480 80),(R Z6402 u88 88),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3498,(R (R Z7567 u28 28) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z883,(R Z4647 u103 103),Z883,Z883⟩,⟨(R Z1736 u42 42),(R Z5655 u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2693 49),Z6576,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3737,Z7844,Z3737,Z3737⟩⟩,⟨⟨Z1114,Z5142,Z1114,Z1114⟩,⟨Z1983,Z5806,Z1983,Z1983⟩,⟨(R Z2994 u126 126),Z6956,(R Z2994 u126 126),(R Z2994 u126 126)⟩,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4144,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1140,(R Z5149 u103 103),Z1140,Z1140⟩,⟨Z1996,(R Z5825 u103 103),Z1996,Z1996⟩,⟨Z3006,(R Z6979 u88 88),Z3006,Z3006⟩⟩,⟨⟨(R u72 Z179 72),Z4360,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1354,Z5425,Z1354,Z1354⟩,⟨(R u106 Z2270 106),Z6106,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3237 u61 61),(R Z7336 u88 88),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u106 Z495 106),Z4519,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1499 93),Z5536,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2494 49),Z6416,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3521,(R (R Z7589 u98 98) u104 104),Z3521,Z3521⟩⟩,⟨⟨Z920,Z4682,Z920,Z920⟩,⟨Z1783,(R Z5664 u103 103),Z1783,Z1783⟩,⟨(R u113 Z2720 113),Z6592,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4171,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1164,Z5184,Z1164,Z1164⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5974,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3033,(R Z7083 u88 88),Z3033,Z3033⟩⟩,⟨⟨Z265,Z4399,Z265,Z265⟩,⟨Z1393,Z5449,Z1393,Z1393⟩,⟨(R u109 Z2317 109),Z6162,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3313 u126 126),(R Z7394 u64 64),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4544,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1532 93),(R Z5565 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2518 113),(R Z6458 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3593,(R (R Z7672 u64 64) u88 88),Z3593,Z3593⟩⟩,⟨⟨(R Z959 u20 20),(R Z5079 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u52 Z1821 52),Z5706,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2802,(R (R Z6628 u64 64) u104 104),Z2802,Z2802⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4271 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z5346 u20 20),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2197,Z6012,Z2197,Z2197⟩,⟨Z3052,(R Z7137 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z300,Z4436,Z300,Z300⟩,⟨Z1443,Z5476,Z1443,Z1443⟩,⟨(R u109 Z2364 109),(R Z6252 u28 28),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3351,(R (R Z7512 u28 28) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4587,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R Z5600 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2557 113),(R (R Z6504 u28 28) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3642,(R (R Z7731 u28 28) u64 64),Z3642,Z3642⟩⟩,⟨⟨Z1017,Z5104,Z1017,Z1017⟩,⟨(R u52 Z1838 52),Z5738,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R Z6830 u28 28),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4317,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1316,(R Z5385 u20 20),Z1316,Z1316⟩,⟨Z2236,(R Z6054 u88 88),Z2236,Z2236⟩,⟨Z3101,(R (R Z7256 u64 64) u98 98),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z408 1),Z4479,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5512,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2435,(R Z6362 u98 98),Z2435,Z2435⟩,⟨Z3460,Z7537,Z3460,Z3460⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4620,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1659,(R Z5626 u103 103),Z1659,Z1659⟩,⟨(R u113 Z2615 113),(R Z6554 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3699,(R Z7769 u104 104),Z3699,Z3699⟩⟩,⟨⟨(R u93 Z1082 93),Z5127,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1940,Z5776,Z1940,Z1940⟩,⟨(R u62 Z2957 62),(R Z6921 u28 28),(R u62 Z2957 62),(R u62 Z2957 62)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4150,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1144 u88 88),(R Z5157 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2003,(R Z5836 u103 103),Z2003,Z2003⟩,⟨Z3012,(R Z6992 u98 98),Z3012,Z3012⟩⟩,⟨⟨(R Z191 u76 76),Z4369,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1358,Z5431,Z1358,Z1358⟩,⟨Z2276,(R Z6128 u28 28),Z2276,Z2276⟩,⟨Z3259,(R (R Z7343 u28 28) u98 98),Z3259,Z3259⟩⟩,⟨⟨(R u106 Z505 106),(R Z4523 u103 103),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1503 29),(R Z5543 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2503 49),Z6424,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3545,Z7625,Z3545,Z3545⟩⟩,⟨⟨Z924,Z4692,Z924,Z924⟩,⟨Z1799,Z5674,Z1799,Z1799⟩,⟨(R u62 Z2751 62),(R Z6600 u64 64),(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z3763⟩⟩,⟨⟨⟨Z35,Z4180,Z35,Z35⟩,⟨Z1174,(R Z5317 u20 20),Z1174,Z1174⟩,⟨(R u106 Z2165 106),(R Z5984 u88 88),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3038,(R Z7087 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u72 Z276 72),Z4403,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1400,(R Z5456 u103 103),Z1400,Z1400⟩,⟨(R u109 Z2321 109),(R Z6190 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3320,(R Z7493 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4556,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1555 29),Z5578,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u52 (R u49 Z2523 49) 52),(R Z6466 u88 88),(R u52 (R u49 Z2523 49) 52),(R u52 (R u49 Z2523 49) 52)⟩,⟨Z3614,(R (R Z7686 u64 64) u88 88),Z3614,Z3614⟩⟩,⟨⟨Z968,Z5089,Z968,Z968⟩,⟨(R u52 Z1826 52),Z5712,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2808 u56 56),Z6674,(R Z2808 u56 56),(R Z2808 u56 56)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4281 u20 20) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1254,(R (R Z5355 u20 20) u103 103),Z1254,Z1254⟩,⟨Z2205,Z6020,Z2205,Z2205⟩,⟨(R u52 Z3066 52),(R Z7176 u88 88),(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨(R u15 Z318 15),Z4447,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1450,(R Z5483 u103 103),Z1450,Z1450⟩,⟨(R u45 Z2385 45),(R Z6262 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3359,(R Z7517 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),(R Z4592 u103 103),(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5607,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u52 (R u49 Z2577 49) 52),(R Z6518 u28 28),(R u52 (R u49 Z2577 49) 52),(R u52 (R u49 Z2577 49) 52)⟩,⟨Z3649,(R Z7737 u98 98),Z3649,Z3649⟩⟩,⟨⟨(R Z1036 u88 88),Z5109,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z5746,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120),(R (R Z6840 u98 98) u104 104),(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4327,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1330 u28 28),(R (R Z5392 u20 20) u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2240,(R Z6062 u98 98),Z2240,Z2240⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7308 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u65 Z434 65),Z4491,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1487 93),Z5518,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6372 u104 104),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3465,(R Z7543 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4628 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5638,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R u52 Z2649 52) u56 56),(R Z6562 u98 98),(R (R u52 Z2649 52) u56 56),(R (R u52 Z2649 52) u56 56)⟩,⟨Z3716,Z7789,Z3716,Z3716⟩⟩,⟨⟨Z1096,Z5132,Z1096,Z1096⟩,⟨Z1960,Z5787,Z1960,Z1960⟩,⟨(R u106 Z2975 106),(R Z6947 u88 88),(R u106 Z2975 106),(R u106 Z2975 106)⟩,(R Z4126 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4155,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1148,Z5164,Z1148,Z1148⟩,⟨Z2041,Z5867,Z2041,Z2041⟩,⟨Z3018,(R Z7008 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z221 65),Z4377,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1375,Z5437,Z1375,Z1375⟩,⟨Z2285,Z6136,Z2285,Z2285⟩,⟨(R u120 Z3295 120),(R (R Z7352 u28 28) u64 64),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4531,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5550,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2509 113),Z6438,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3561,(R (R Z7638 u28 28) u88 88),Z3561,Z3561⟩⟩,⟨⟨Z930,Z4706,Z930,Z930⟩,⟨(R Z1812 u103 103),(R Z5681 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2763 120),(R Z6612 u104 104),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4254 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1193,(R Z5328 u20 20),Z1193,Z1193⟩,⟨(R u106 Z2178 106),(R Z5992 u98 98),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3044,(R Z7094 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u72 Z285 72),Z4419,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1407,Z5463,Z1407,Z1407⟩,⟨(R u109 Z2325 109),Z6198,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3327,(R (R Z7501 u28 28) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u12 Z574 12),Z4567,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5588,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2527 49),(R Z6486 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3619,(R (R (R Z7696 u28 28) u64 64) u98 98),Z3619,Z3619⟩⟩,⟨⟨Z979,Z5093,Z979,Z979⟩,⟨(R u52 Z1830 52),Z5719,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u120 Z2817 120),Z6694,(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4294 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),(R Z5372 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2214,(R Z6028 u64 64),Z2214,Z2214⟩,⟨Z3084,Z7206,Z3084,Z3084⟩⟩,⟨⟨(R u72 Z332 72),Z4458,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1460 u76 76),Z5496,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6278,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3433,(R Z7524 u98 98),Z3433,Z3433⟩⟩,⟨⟨Z722,Z4602,Z722,Z722⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5612,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2587 49),(R Z6534 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3675,(R (R Z7743 u98 98) u104 104),Z3675,Z3675⟩⟩,⟨⟨(R (R Z1040 u88 88) u116 116),Z5115,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1894,Z5756,Z1894,Z1894⟩,⟨(R u113 Z2921 113),Z6849,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4336,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1344,(R Z5405 u20 20),Z1344,Z1344⟩,⟨(R u12 Z2249 12),(R Z6070 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7312 u104 104),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z459,Z4502,Z459,Z459⟩,⟨(R u93 Z1491 93),(R Z5524 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2471 80),Z6386,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3491,Z7559,Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4637 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1733 u42 42),Z5651,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R (R u52 (R Z2653 u20 20) 52) u56 56),(R Z6570 u104 104),(R (R u52 (R Z2653 u20 20) 52) u56 56),(R (R u52 (R Z2653 u20 20) 52) u56 56)⟩,⟨Z3724,(R (R Z7811 u64 64) u104 104),Z3724,Z3724⟩⟩,⟨⟨Z1108,Z5138,Z1108,Z1108⟩,⟨(R Z1974 u104 104),(R Z5795 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2987,(R Z6951 u104 104),Z2987,Z2987⟩,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4165,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1155,(R Z5171 u103 103),Z1155,Z1155⟩,⟨Z2083,Z5960,Z2083,Z2083⟩,⟨Z3029,Z7039,Z3029,Z3029⟩⟩,⟨⟨Z244,Z4388,Z244,Z244⟩,⟨(R Z1382 u28 28),Z5443,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2313 109),Z6150,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u120 Z3299 120),(R Z7370 u104 104),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u12 Z522 12),Z4536,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1527 93),Z5558,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),(R (R Z6450 u28 28) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3574,(R (R (R Z7644 u88 88) u98 98) u104 104),Z3574,Z3574⟩⟩,⟨⟨Z934,Z4727,Z934,Z934⟩,⟨(R Z1817 u103 103),Z5693,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2776 120),(R Z6620 u104 104),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4264 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1198 u88 88),(R Z5334 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 (R Z2186 u98 98) 106),(R Z6000 u104 104),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z3048,(R Z7119 u28 28),Z3048,Z3048⟩⟩,⟨⟨(R u72 Z289 72),Z4428,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1411,Z5470,Z1411,Z1411⟩,⟨(R u109 Z2357 109),Z6218,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3334,(R Z7505 u88 88),Z3334,Z3334⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4572,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5595,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2531 49),(R (R Z6496 u28 28) u98 98),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3635,(R (R Z7710 u28 28) u104 104),Z3635,Z3635⟩⟩,⟨⟨Z984,Z5099,Z984,Z984⟩,⟨(R u52 Z1834 52),(R Z5726 u103 103),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2828,(R Z6778 u64 64),Z2828,Z2828⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4310 u20 20),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1293 93),(R Z5377 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2223,Z6046,Z2223,Z2223⟩,⟨Z3094,(R (R Z7240 u28 28) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4470,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1465 u76 76),Z5507,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2409 109),(R Z6354 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3454,Z7532,Z3454,Z3454⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4610,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u80 Z1644 80),Z5619,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2591 49),(R Z6542 u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3689,(R (R (R Z7747 u64 64) u98 98) u104 104),Z3689,Z3689⟩⟩,⟨⟨Z1065,Z5121,Z1065,Z1065⟩,⟨Z1924,(R Z5763 u103 103),Z1924,Z1924⟩,⟨Z2942,Z6887,Z2942,Z2942⟩,Z3881⟩⟩,⟨⟨⟨Z141,Z4350,Z141,Z141⟩,⟨Z1348,Z5419,Z1348,Z1348⟩,⟨(R u12 Z2260 12),Z6084,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3211,(R Z7321 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z471 12),Z4514,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1495 93),Z5531,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2482 u104 104),(R Z6408 u28 28),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3500,(R Z7575 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z903,(R Z4648 u103 103),Z903,Z903⟩,⟨(R Z1737 u42 42),Z5657,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2708 113),Z6582,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3738,Z7846,Z3738,Z3738⟩⟩,⟨⟨Z1127,Z5143,Z1127,Z1127⟩,⟨Z1984,Z5808,Z1984,Z1984⟩,⟨Z2999,Z6957,Z2999,Z2999⟩,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4146,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1141,Z5151,Z1141,Z1141⟩,⟨Z1998,(R Z5827 u103 103),Z1998,Z1998⟩,⟨Z3007,(R (R Z6981 u64 64) u88 88),Z3007,Z3007⟩⟩,⟨⟨(R u72 Z180 72),Z4366,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1355,Z5426,Z1355,Z1355⟩,⟨(R u106 Z2271 106),Z6114,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3242,(R Z7340 u88 88),Z3242,Z3242⟩⟩,⟨⟨Z502,Z4520,Z502,Z502⟩,⟨Z1500,Z5537,Z1500,Z1500⟩,⟨(R u49 Z2496 49),(R Z6418 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3536,(R (R Z7596 u64 64) u98 98),Z3536,Z3536⟩⟩,⟨⟨Z921,Z4683,Z921,Z921⟩,⟨Z1786,Z5666,Z1786,Z1786⟩,⟨Z2734,Z6594,Z2734,Z2734⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4172,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1167,Z5186,Z1167,Z1167⟩,⟨(R u109 Z2121 109),Z5978,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3034,(R Z7084 u28 28),Z3034,Z3034⟩⟩,⟨⟨Z267,Z4400,Z267,Z267⟩,⟨Z1394,Z5453,Z1394,Z1394⟩,⟨(R u109 Z2318 109),(R Z6166 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,(R Z7489 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4550,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1534 93),Z5572,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2519 113),(R Z6460 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3595,(R Z7680 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R Z960 u20 20),(R Z5082 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1823,Z5708,Z1823,Z1823⟩,⟨Z2804,Z6636,Z2804,Z2804⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4276 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5347 u20 20),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2198,Z6014,Z2198,Z2198⟩,⟨(R u52 Z3054 52),(R (R Z7151 u64 64) u104 104),(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4440 u103 103),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1444,Z5478,Z1444,Z1444⟩,⟨Z2382,(R Z6254 u98 98),Z2382,Z2382⟩,⟨Z3352,(R Z7513 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4588,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1592 93),Z5602,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2574 u98 98) u116 116),(R Z6508 u28 28),(R (R Z2574 u98 98) u116 116),(R (R Z2574 u98 98) u116 116)⟩,⟨Z3644,(R (R Z7733 u98 98) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z1018,Z5105,Z1018,Z1018⟩,⟨Z1853,Z5740,Z1853,Z1853⟩,⟨(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120),(R (R Z6831 u28 28) u104 104),(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4318,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1317,(R Z5387 u20 20),Z1317,Z1317⟩,⟨Z2237,(R Z6056 u88 88),Z2237,Z2237⟩,⟨(R Z3102 u116 116),(R (R Z7271 u64 64) u104 104),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4481 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1484 93),(R Z5513 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2440,Z6366,Z2440,Z2440⟩,⟨Z3462,(R Z7538 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z4625 u103 103),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5627 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2616 113),(R Z6556 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3701,(R Z7774 u104 104),Z3701,Z3701⟩⟩,⟨⟨(R u93 Z1083 93),Z5128,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,Z5778,Z1943,Z1943⟩,⟨(R u62 Z2959 62),Z6925,(R u62 Z2959 62),(R u62 Z2959 62)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4151,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1145 u88 88),Z5159,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2031,Z5854,Z2031,Z2031⟩,⟨Z3015,(R (R Z6993 u98 98) u104 104),Z3015,Z3015⟩⟩,⟨⟨(R u1 Z195 1),Z4372,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1359,Z5432,Z1359,Z1359⟩,⟨(R u106 Z2279 106),(R Z6130 u98 98),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3260,(R (R Z7345 u28 28) u104 104),Z3260,Z3260⟩⟩,⟨⟨(R Z506 u76 76),(R Z4524 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5545,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2505 49),Z6430,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3547,(R Z7631 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z926,Z4698,Z926,Z926⟩,⟨Z1800,Z5675,Z1800,Z1800⟩,⟨(R u62 Z2752 62),(R Z6602 u104 104),(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4186,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1186,(R Z5318 u20 20),Z1186,Z1186⟩,⟨(R u106 Z2166 106),(R Z5986 u28 28),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3041,Z7088,Z3041,Z3041⟩⟩,⟨⟨(R u72 Z277 72),Z4404,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1401,Z5458,Z1401,Z1401⟩,⟨(R u109 Z2322 109),(R Z6192 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3321,Z7494,Z3321,Z3321⟩⟩,⟨⟨(R Z564 u79 79),(R Z4558 u103 103),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5580,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u52 (R u49 Z2524 49) 52),(R Z6474 u88 88),(R u52 (R u49 Z2524 49) 52),(R u52 (R u49 Z2524 49) 52)⟩,⟨Z3615,(R (R Z7688 u28 28) u98 98),Z3615,Z3615⟩⟩,⟨⟨Z969,Z5090,Z969,Z969⟩,⟨Z1827,Z5714,Z1827,Z1827⟩,⟨(R Z2809 u56 56),Z6676,(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4284 u20 20) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1255 29),(R Z5357 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,Z6022,Z2209,Z2209⟩,⟨(R (R Z3075 u28 28) u64 64),Z7202,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u15 Z320 15),Z4450,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1452,(R Z5485 u103 103),Z1452,Z1452⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6264 u104 104),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3375,(R (R Z7521 u28 28) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z4597,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5608,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u52 (R u49 Z2578 49) 52),(R Z6524 u28 28),(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩,⟨Z3651,(R Z7739 u98 98),Z3651,Z3651⟩⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z5110,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5751,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u49 Z2895 49),(R Z6841 u98 98),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4328,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1333 u28 28),(R (R Z5394 u20 20) u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2241,(R Z6064 u98 98),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7309 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z440 65),Z4494,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1488 93),Z5520,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6374,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3467,(R Z7544 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4630 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5640,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R u52 (R Z2650 u20 20) 52) u56 56),(R Z6564 u98 98),(R (R u52 (R Z2650 u20 20) 52) u56 56),(R (R u52 (R Z2650 u20 20) 52) u56 56)⟩,⟨Z3718,(R Z7795 u64 64),Z3718,Z3718⟩⟩,⟨⟨Z1105,Z5133,Z1105,Z1105⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5790 u103 103),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2976,(R Z6948 u28 28),Z2976,Z2976⟩,(R Z4128 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4158 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1149,(R Z5166 u103 103),Z1149,Z1149⟩,⟨(R (R Z2053 u8 8) u56 56),Z5954,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3023,(R (R Z7015 u64 64) u104 104),Z3023,Z3023⟩⟩,⟨⟨(R u65 Z226 65),Z4379,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1376,Z5438,Z1376,Z1376⟩,⟨(R Z2293 u76 76),(R Z6138 u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3296,(R (R Z7354 u98 98) u104 104),Z3296,Z3296⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4532,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u29 Z1508 29),(R Z5551 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),Z6440,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3564,(R (R Z7641 u28 28) u88 88),Z3564,Z3564⟩⟩,⟨⟨Z931,Z4707,Z931,Z931⟩,⟨(R Z1813 u103 103),(R Z5682 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2764 120),(R Z6614 u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4258 u20 20),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1195 u88 88),(R Z5330 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 (R Z2183 u98 98) 106),Z5994,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨Z3045,(R Z7106 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u72 Z286 72),Z4422,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1408,Z5464,Z1408,Z1408⟩,⟨(R u109 Z2326 109),(R Z6202 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3328,(R (R Z7502 u88 88) u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u12 Z580 12),Z4568,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1566 29),Z5589,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2528 49),(R (R Z6490 u64 64) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3620,(R (R Z7697 u28 28) u104 104),Z3620,Z3620⟩⟩,⟨⟨Z980,(R Z5094 u103 103),Z980,Z980⟩,⟨Z1831,Z5720,Z1831,Z1831⟩,⟨(R u120 Z2818 120),(R Z6706 u64 64),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4296 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),(R Z5373 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2215,Z6030,Z2215,Z2215⟩,⟨Z3088,(R Z7207 u104 104),Z3088,Z3088⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4466,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R Z1462 u76 76),Z5498,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2396 45),Z6286,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3434,(R Z7527 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4603,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5614,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2588 49),(R Z6536 u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3680,(R (R Z7744 u98 98) u104 104),Z3680,Z3680⟩⟩,⟨⟨(R (R Z1041 u88 88) u116 116),Z5116,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u109 Z1905 109),Z5758,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2928 113),(R Z6856 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4340 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1345,(R Z5407 u20 20),Z1345,Z1345⟩,⟨Z2250,(R Z6072 u104 104),Z2250,Z2250⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z7313,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u12 Z460 12),Z4510,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1492 93),Z5526,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2474 80),(R Z6398 u64 64),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3495,Z7562,Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4638 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1734 u42 42),Z5653,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R u52 (R Z2654 u20 20) 52) u56 56),(R Z6572 u104 104),(R (R u52 (R Z2654 u20 20) 52) u56 56),(R (R u52 (R Z2654 u20 20) 52) u56 56)⟩,⟨Z3733,(R (R Z7816 u64 64) u104 104),Z3733,Z3733⟩⟩,⟨⟨Z1109,Z5139,Z1109,Z1109⟩,⟨(R Z1975 u98 98),Z5802,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u106 Z2988 106),Z6952,(R u106 Z2988 106),(R u106 Z2988 106)⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4166,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1158,Z5178,Z1158,Z1158⟩,⟨(R Z2107 u42 42),Z5962,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3030,Z7054,Z3030,Z3030⟩⟩,⟨⟨Z247,(R Z4390 u103 103),Z247,Z247⟩,⟨(R Z1383 u28 28),Z5445,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2314 109),Z6152,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u120 Z3307 120),(R (R Z7376 u64 64) u104 104),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R u15 Z531 15),Z4541,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1528 93),(R Z5560 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),(R (R Z6452 u28 28) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3575,(R (R (R Z7651 u64 64) u88 88) u98 98),Z3575,Z3575⟩⟩,⟨⟨Z936,(R Z5074 u20 20),Z936,Z936⟩,⟨Z1818,Z5695,Z1818,Z1818⟩,⟨(R Z2785 u126 126),(R Z6622 u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4266 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1199 u88 88),(R Z5335 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6002,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3049,(R Z7128 u98 98),Z3049,Z3049⟩⟩,⟨⟨Z290,Z4432,Z290,Z290⟩,⟨Z1412,Z5472,Z1412,Z1412⟩,⟨(R u109 Z2359 109),Z6242,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3335,(R Z7509 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z4579,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u93 Z1580 93),Z5597,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),(R Z6498 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3637,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3637,Z3637⟩⟩,⟨⟨Z985,Z5101,Z985,Z985⟩,⟨(R u52 Z1835 52),(R Z5727 u103 103),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2831,(R Z6798 u104 104),Z2831,Z2831⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4312 u20 20),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1299 93),(R Z5379 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2224,Z6048,Z2224,Z2224⟩,⟨Z3097,(R Z7243 u28 28),Z3097,Z3097⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4471,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1468 29),Z5509,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2411 109),(R Z6356 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3455,Z7534,Z3455,Z3455⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4611,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u80 Z1648 80),Z5620,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2612 113),(R Z6544 u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3690,(R (R Z7753 u64 64) u98 98),Z3690,Z3690⟩⟩,⟨⟨(R u93 Z1070 93),Z5122,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1934,(R Z5765 u103 103),Z1934,Z1934⟩,⟨Z2946,(R Z6900 u64 64),Z2946,Z2946⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4351,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1349,Z5420,Z1349,Z1349⟩,⟨(R u12 Z2261 12),Z6086,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7330,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z476,Z4515,Z476,Z476⟩,⟨(R u93 Z1496 93),Z5532,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),(R Z6410 u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3501,(R (R Z7577 u64 64) u88 88),Z3501,Z3501⟩⟩,⟨⟨(R Z906 u20 20),Z4675,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1765,Z5658,Z1765,Z1765⟩,⟨(R u113 Z2713 113),Z6584,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3739,(R Z7848 u64 64),Z3739,Z3739⟩⟩,⟨⟨Z1128,Z5145,Z1128,Z1128⟩,⟨Z1986,Z5810,Z1986,Z1986⟩,⟨Z3000,(R Z6958 u64 64),Z3000,Z3000⟩,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4147,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1142 u88 88),Z5152,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1999,(R Z5829 u103 103),Z1999,Z1999⟩,⟨Z3009,(R Z6987 u28 28),Z3009,Z3009⟩⟩,⟨⟨Z183,Z4367,Z183,Z183⟩,⟨Z1356,Z5428,Z1356,Z1356⟩,⟨Z2273,Z6118,Z2273,Z2273⟩,⟨Z3243,(R Z7341 u88 88),Z3243,Z3243⟩⟩,⟨⟨(R u106 Z503 106),(R Z4521 u103 103),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1501 29),Z5539,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2497 49),(R Z6420 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3540,(R Z7597 u104 104),Z3540,Z3540⟩⟩,⟨⟨Z922,Z4690,Z922,Z922⟩,⟨Z1788,Z5667,Z1788,Z1788⟩,⟨(R u62 Z2742 62),Z6596,(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4178,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1170,Z5191,Z1170,Z1170⟩,⟨(R u109 Z2122 109),Z5980,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3035,(R Z7085 u98 98),Z3035,Z3035⟩⟩,⟨⟨(R Z270 u8 8),Z4401,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1395,Z5454,Z1395,Z1395⟩,⟨(R u109 Z2319 109),Z6182,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,(R Z7491 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4551,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1553,Z5574,Z1553,Z1553⟩,⟨(R u113 Z2521 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3596,(R (R Z7684 u64 64) u88 88),Z3596,Z3596⟩⟩,⟨⟨Z962,(R Z5083 u20 20),Z962,Z962⟩,⟨(R u52 Z1824 52),(R Z5709 u103 103),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2805,Z6638,Z2805,Z2805⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4278 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z5351 u20 20),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2199,Z6016,Z2199,Z2199⟩,⟨Z3055,Z7165,Z3055,Z3055⟩⟩,⟨⟨(R u15 Z315 15),Z4445,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1446,Z5480,Z1446,Z1446⟩,⟨(R u45 Z2383 45),(R Z6256 u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3353,(R (R Z7514 u28 28) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z671,(R Z4589 u103 103),Z671,Z671⟩,⟨(R u93 Z1594 93),Z5603,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2575,(R Z6514 u28 28),Z2575,Z2575⟩,⟨Z3645,(R Z7734 u98 98),Z3645,Z3645⟩⟩,⟨⟨Z1023,Z5106,Z1023,Z1023⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z5742,(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z6834 u28 28),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4322,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1327,(R Z5389 u20 20),Z1327,Z1327⟩,⟨Z2238,(R Z6058 u28 28),Z2238,Z2238⟩,⟨(R Z3103 u116 116),Z7285,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4484 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1485 93),Z5515,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6368,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3463,(R Z7539 u104 104),Z3463,Z3463⟩⟩,⟨⟨Z830,(R Z4626 u103 103),Z830,Z830⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5629 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2617 113),(R Z6558 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3704,(R (R Z7775 u64 64) u104 104),Z3704,Z3704⟩⟩,⟨⟨Z1091,Z5129,Z1091,Z1091⟩,⟨(R Z1945 u46 46),Z5780,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 Z2964 62),(R Z6931 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4152,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1146,Z5160,Z1146,Z1146⟩,⟨Z2032,Z5856,Z2032,Z2032⟩,⟨Z3016,(R (R Z7000 u64 64) u98 98),Z3016,Z3016⟩⟩,⟨⟨(R u1 Z201 1),Z4373,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1360,Z5434,Z1360,Z1360⟩,⟨(R u106 Z2280 106),(R Z6132 u98 98),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3261,(R Z7348 u28 28),Z3261,Z3261⟩⟩,⟨⟨Z512,Z4529,Z512,Z512⟩,⟨(R u29 Z1505 29),Z5546,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),Z6432,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3550,(R (R (R Z7633 u28 28) u88 88) u98 98),Z3550,Z3550⟩⟩,⟨⟨Z927,Z4699,Z927,Z927⟩,⟨Z1801,Z5677,Z1801,Z1801⟩,⟨(R u62 Z2754 62),(R Z6604 u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4187,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1187,(R (R Z5319 u20 20) u103 103),Z1187,Z1187⟩,⟨(R u106 Z2174 106),(R Z5988 u28 28),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3042,Z7091,Z3042,Z3042⟩⟩,⟨⟨Z282,Z4410,Z282,Z282⟩,⟨Z1404,Z5459,Z1404,Z1404⟩,⟨(R u109 Z2323 109),(R Z6194 u98 98),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,Z7497,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z567 12),(R Z4560 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1557 29),Z5585,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u52 (R u49 Z2525 49) 52),(R Z6476 u88 88),(R u52 (R u49 Z2525 49) 52),(R u52 (R u49 Z2525 49) 52)⟩,⟨Z3616,(R (R (R Z7689 u28 28) u98 98) u104 104),Z3616,Z3616⟩⟩,⟨⟨Z970,Z5091,Z970,Z970⟩,⟨(R u52 Z1828 52),Z5716,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2810 u56 56),Z6680,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3823⟩⟩,⟨⟨⟨Z88,(R Z4291 u20 20),Z88,Z88⟩,⟨(R u29 Z1261 29),(R Z5358 u20 20),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2210,Z6024,Z2210,Z2210⟩,⟨Z3079,(R Z7203 u88 88),Z3079,Z3079⟩⟩,⟨⟨(R Z323 u8 8),Z4451,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1454,(R Z5487 u103 103),Z1454,Z1454⟩,⟨(R u45 Z2393 45),Z6268,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3384,(R Z7522 u98 98),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z708 80),Z4599,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5609 u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u52 (R u49 Z2579 49) 52),(R Z6526 u28 28),(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩,⟨Z3668,(R (R Z7740 u64 64) u98 98),Z3668,Z3668⟩⟩,⟨⟨(R (R Z1038 u88 88) u116 116),Z5112,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R Z5753 u103 103),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R u49 Z2901 49),(R (R Z6847 u64 64) u98 98),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4332,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1335,(R (R Z5396 u20 20) u103 103),Z1335,Z1335⟩,⟨Z2242,Z6066,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7310 u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u65 Z446 65),Z4495,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1489 93),Z5521,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6382,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3488,(R (R Z7545 u64 64) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4631 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5642,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R u52 (R Z2651 u20 20) 52) u56 56),(R (R Z6566 u64 64) u98 98),(R (R u52 (R Z2651 u20 20) 52) u56 56),(R (R u52 (R Z2651 u20 20) 52) u56 56)⟩,⟨Z3719,(R (R Z7802 u64 64) u104 104),Z3719,Z3719⟩⟩,⟨⟨Z1106,Z5135,Z1106,Z1106⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5791 u103 103),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u106 Z2982 106),(R Z6949 u98 98),(R u106 Z2982 106),(R u106 Z2982 106)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4159 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1151,(R Z5167 u103 103),Z1151,Z1151⟩,⟨(R (R Z2055 u8 8) u56 56),Z5956,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3026,(R Z7021 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R u65 Z227 65),Z4380,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1380,Z5440,Z1380,Z1380⟩,⟨(R u45 Z2303 45),(R Z6140 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3297,(R (R Z7361 u64 64) u98 98),Z3297,Z3297⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4534,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5554,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2511 113),Z6442,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3566,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3566,Z3566⟩⟩,⟨⟨Z932,Z4708,Z932,Z932⟩,⟨(R Z1814 u103 103),(R Z5684 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2772 120),(R Z6616 u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4260 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1196 u88 88),(R Z5331 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 (R Z2184 u98 98) 106),Z5996,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨Z3046,(R (R Z7107 u28 28) u88 88),Z3046,Z3046⟩⟩,⟨⟨(R u72 Z287 72),Z4426,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1409,Z5467,Z1409,Z1409⟩,⟨(R u109 Z2328 109),(R Z6204 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3331,(R Z7503 u88 88),Z3331,Z3331⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4569,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5590 u103 103),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2529 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3632,(R (R Z7704 u28 28) u64 64),Z3632,Z3632⟩⟩,⟨⟨Z981,Z5096,Z981,Z981⟩,⟨(R u52 Z1832 52),Z5722,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u120 Z2820 120),(R Z6710 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4302 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),(R (R Z5374 u20 20) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2219,Z6034,Z2219,Z2219⟩,⟨Z3090,(R Z7233 u88 88),Z3090,Z3090⟩⟩,⟨⟨(R u72 Z380 72),Z4467,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1463 u76 76),Z5500,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 (R u15 Z2397 15) 45),(R Z6290 u64 64),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3451,(R Z7528 u98 98),Z3451,Z3451⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4604,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1639,Z5616,Z1639,Z1639⟩,⟨(R u49 Z2589 49),(R (R Z6538 u98 98) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3682,(R (R Z7745 u98 98) u104 104),Z3682,Z3682⟩⟩,⟨⟨Z1042,Z5117,Z1042,Z1042⟩,⟨(R u109 Z1906 109),Z5760,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2933 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4345,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1346,(R Z5411 u20 20),Z1346,Z1346⟩,⟨(R u12 Z2251 12),Z6074,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7316,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z465,Z4511,Z465,Z465⟩,⟨(R u93 Z1493 93),Z5527,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2477 80),(R Z6400 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3496,(R Z7565 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4640 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,Z5654,Z1735,Z1735⟩,⟨(R u49 Z2682 49),Z6574,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3735,Z7825,Z3735,Z3735⟩⟩,⟨⟨Z1111,(R Z5140 u103 103),Z1111,Z1111⟩,⟨(R (R Z1976 u98 98) u104 104),Z5804,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u106 Z2992 106),Z6955,(R u106 Z2992 106),(R u106 Z2992 106)⟩,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4167,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1160,Z5180,Z1160,Z1160⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5966,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3031,Z7059,Z3031,Z3031⟩⟩,⟨⟨Z255,(R Z4392 u103 103),Z255,Z255⟩,⟨Z1388,(R Z5446 u103 103),Z1388,Z1388⟩,⟨(R u109 Z2315 109),Z6154,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u120 Z3308 120),(R Z7382 u64 64),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z554,Z4542,Z554,Z554⟩,⟨(R u93 Z1529 93),(R Z5561 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2515 113),(R (R Z6454 u88 88) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3589,(R (R Z7652 u88 88) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R Z957 u20 20),(R Z5075 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1819,Z5697,Z1819,Z1819⟩,⟨Z2787,(R Z6624 u104 104),Z2787,Z2787⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4268 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1200,(R Z5339 u20 20),Z1200,Z1200⟩,⟨(R u106 (R Z2188 u98 98) 106),Z6004,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z3050,(R (R Z7129 u98 98) u104 104),Z3050,Z3050⟩⟩,⟨⟨Z293,Z4434,Z293,Z293⟩,⟨Z1440,(R Z5473 u103 103),Z1440,Z1440⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6246 u88 88),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3337,(R Z7510 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4580,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1581 93),Z5598,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2553 113),(R Z6500 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3639,(R Z7725 u28 28),Z3639,Z3639⟩⟩,⟨⟨Z986,Z5102,Z986,Z986⟩,⟨Z1836,(R Z5729 u103 103),Z1836,Z1836⟩,⟨(R Z2839 u103 103),(R (R Z6828 u64 64) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4314,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1304,(R Z5381 u20 20),Z1304,Z1304⟩,⟨Z2225,Z6050,Z2225,Z2225⟩,⟨(R Z3099 u116 116),(R (R Z7247 u28 28) u64 64),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4472,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1473 29),Z5510,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2420 109),(R Z6358 u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3456,Z7535,Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4612,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u80 Z1651 80),Z5622,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2613 113),(R Z6550 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3691,(R Z7761 u98 98),Z3691,Z3691⟩⟩,⟨⟨(R u93 Z1076 93),Z5124,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1936,(R Z5767 u103 103),Z1936,Z1936⟩,⟨(R u62 Z2947 62),(R Z6905 u88 88),(R u62 Z2947 62),(R u62 Z2947 62)⟩,Z3883⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4352,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1350,Z5422,Z1350,Z1350⟩,⟨(R u12 Z2262 12),Z6088,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7331 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z491,Z4516,Z491,Z491⟩,⟨(R u93 Z1497 93),Z5533,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2491 49),(R Z6412 u98 98),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3505,(R Z7579 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z907 u20 20),Z4676,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1770,Z5660,Z1770,Z1770⟩,⟨(R u113 Z2714 113),Z6586,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3741,(R Z7852 u64 64),Z3741,Z3741⟩⟩,⟨⟨Z1131,Z5147,Z1131,Z1131⟩,⟨Z1987,Z5815,Z1987,Z1987⟩,⟨Z3004,(R Z6970 u64 64),Z3004,Z3004⟩,Z4140⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31752 ok31752)
