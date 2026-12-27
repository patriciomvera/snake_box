import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s27109 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 1062952877763625100) (lf 8265006130714777223212) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772262603) (lf 1130537657895387172) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 1071971073677705284) (lf 16577847527) (lf 16577847527))) (node (node (lf 11610988683) (lf 918821190502998046) (lf 11610988683) (lf 11610988683)) (node (lf 101716973625493) (lf 819754093462863924) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632900) (lf 972854491231649800) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9298226494919463764140)) (node (node (lf 118209782210711) (lf 107215269249088) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548459) (lf 13422411848) (lf 1548459) (lf 1548459)) (node (lf 123709622493385) (lf 1107962482066325516) (lf 123709622493385) (lf 123709622493385)) (lf 2023543)) (node (node (lf 12148056197) (lf 9297933719155262193694) (lf 12148056197) (lf 12148056197)) (node (lf 46734412128261) (lf 138003205521416) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101305049) (lf 936856484699471894) (lf 15101305049) (lf 15101305049)) (lf 3440927))) (node (node (node (lf 1335443) (lf 3228003) (lf 1335443) (lf 1335443)) (node (lf 131403384971407) (lf 116559775957036) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323589) (lf 138003205521456) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257865) (lf 1062977069367787624) (lf 15638257865) (lf 15638257865))) (node (node (lf 783713206178758790) (lf 783720904101576748) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424633159703) (lf 12080234548) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 972868784883023880) (lf 134704470204565) (lf 134704470204565)) (lf 131957436235950)) (node (node (lf 5973155861) (lf 13423370312) (lf 5973155861) (lf 5973155861)) (node (lf 12953559221) (lf 117661435084876) (lf 12953559221) (lf 12953559221)) (node (lf 2056413) (lf 936831195394785294) (lf 2056413) (lf 2056413)) (lf 2072701)) (node (node (lf 15503646887) (lf 8855256897381701435422) (lf 15503646887) (lf 15503646887)) (node (lf 8412670170696942895236) (lf 1130531059214909452) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 1062963872275464228) (lf 1876163) (lf 1876163)) (lf 3457327))) (node (node (node (lf 13221666949) (lf 3375473) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446957) (lf 7896026214343152943150) (lf 62126769446957) (lf 62126769446957)) (node (lf 12322920480632667160590) (lf 1130512371275055172) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1941613)) (node (node (lf 10134659219) (lf 918841538044854318) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418967) (lf 9298077847537477845046) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748167) (lf 127557308317704) (lf 119311441748167) (lf 119311441748167)) (lf 1085498367919587536)) (node (node (lf 1302559) (lf 1008922877850550356) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 16912449614) (lf 4228309023) (lf 4228309023)) (node (lf 16980386013) (lf 9003074035555431710734) (lf 16980386013) (lf 16980386013)) (lf 16913400032)) (node (node (lf 1400875) (lf 10603839518) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 1130537656418992142) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 114361557778480) (lf 7047258149) (lf 7047258149)) (lf 3277117))) (node (node (node (lf 73735) (lf 3473789) (lf 73735) (lf 73735)) (node (lf 64325255864357) (lf 112161863598126) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 1130538759688732742) (lf 14430150867) (lf 14430150867)) (lf 139104127639725)) (node (node (lf 14295408773) (lf 954870335466537012) (lf 14295408773) (lf 14295408773)) (node (lf 12416639157) (lf 112163071557696) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571222) (lf 7969660049559096819724) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13724936101522781798484)) (node (node (lf 15033958558) (lf 16107724912) (lf 15033958558) (lf 15033958558)) (node (lf 1441187619047669808) (lf 16846028827) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778319) (lf 936856484565254164) (lf 778319) (lf 778319)) (lf 3358987)) (node (node (lf 59926672416781) (lf 8855220876281263800364) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035271) (lf 1130504671606538262) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 936857586492817464) (lf 15369543845) (lf 15369543845)) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 1106053) (lf 1106053)) (node (lf 61026184060971) (lf 7896107278036934131756) (lf 61026184060971) (lf 61026184060971)) (node (lf 1679437) (lf 1130512369261789222) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 972891882009591878) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758472325) (lf 1008895937332641822) (lf 13758472325) (lf 13758472325)) (node (lf 6936804533563976614036) (lf 100067638165556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400518164) (lf 1071934784021839880) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7584210991)) (node (node (lf 963870386419851410) (lf 12885450816) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056383) (lf 116561655005256) (lf 2056383) (lf 2056383)) (node (lf 123159866671304) (lf 972891878117277708) (lf 123159866671304) (lf 123159866671304)) (lf 13798700558169410289718)) (node (node (lf 125906229502117) (lf 8264925058224903012382) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 138005084798984) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843417) (lf 9076861016248450646038) (lf 1843417) (lf 1843417)) (lf 3178789))) (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 131404458745999) (lf 9298122878036193493036) (lf 131404458745999) (lf 131404458745999)) (node (lf 121509793800333) (lf 138005084799024) (lf 121509793800333) (lf 121509793800333)) (lf 1080992019110461640)) (node (node (lf 95668115988614) (lf 918841537910636588) (lf 95668115988614) (lf 95668115988614)) (node (lf 93696104730989123407757334) (lf 123157382692916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9002984002601856041108) (lf 114361557778440) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 62129856946225)) (node (node (lf 1261056277933637652) (lf 1080976073842098252) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12685058221) (lf 9298167931624653324364) (lf 12685058221) (lf 12685058221)) (node (lf 1728715) (lf 114358739140622) (lf 1728715) (lf 1728715)) (lf 1711436585126035516)) (node (node (lf 127005338427527) (lf 864777995108745246) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217785703672605851654) (lf 1130538755796418572) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 8707836070477622345764) (lf 1892547) (lf 1892547)) (lf 3375413))) (node (node (node (lf 2617368583) (lf 3277173) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 7527136368864564609070) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 1130522266879852612) (lf 123709085556937) (lf 123709085556937)) (lf 68727060930637)) (node (node (lf 14161207443) (lf 1008901984982138926) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 12214452278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881943) (lf 135253889826824) (lf 122610110881943) (lf 122610110881943)) (lf 16443662515)) (node (node (lf 10551960982613777399822) (lf 14228676692) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516127) (lf 138552693194836) (lf 516127) (lf 516127)) (node (lf 1810645) (lf 6789077440436839301140) (lf 1810645) (lf 1810645)) (lf 16107962560)) (node (node (lf 11745468587) (lf 8265105202209998159902) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 1130494775867523092) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 1107986671322202160) (lf 7852564549) (lf 7852564549)) (lf 3440961))) (node (node (node (lf 5033517067) (lf 3383707) (lf 5033517067) (lf 5033517067)) (node (lf 93091568025198314593337380) (lf 1008901980485697582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 138004682899566) (lf 14430134419) (lf 14430134419)) (lf 132507057823917)) (node (node (lf 1237015) (lf 1135006073083625524) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 12885540928) (lf 516157) (lf 516157)) (node (lf 1777753) (lf 936831195260567564) (lf 1777753) (lf 1777753)) (lf 139104664576181)) (node (node (lf 417827) (lf 16912449603) (lf 417827) (lf 417827)) (node (lf 1581241) (lf 137998238859272) (lf 1581241) (lf 1581241)) (node (lf 14967038111) (lf 9076861015148939018260) (lf 14967038111) (lf 14967038111)) (lf 3457297)) (node (node (lf 90673421238057828838834188) (lf 7896017206044386557996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107668971721) (lf 1130522263792844822) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274567) (lf 1044949475108126776) (lf 7047274567) (lf 7047274567)) (lf 3375437)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 34637904994319) (lf 112161729380396) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249124496039062568972) (lf 1130534359494672422) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13282160193960349040712) (lf 1098992671576195142) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1171471) (lf 1080971123556745246) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 8265006135112823734324) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 114359141564424) (lf 117112149942421) (lf 117112149942421)) (lf 7449731119)) (node (node (lf 1543675913) (lf 109964249645128) (lf 1543675913) (lf 1543675913)) (node (lf 1126004373065187498) (lf 131954818023496) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 761883) (lf 8707836057283482812428) (lf 761883) (lf 761883)) (lf 135805928259766)) (node (node (lf 10847144912193109418018) (lf 8264952079822667284510) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 125908377215173) (lf 747674506507804684) (lf 125908377215173) (lf 125908377215173)) (node (lf 843843) (lf 114360215535652) (lf 843843) (lf 843843)) (lf 3326245))) (node (node (node (lf 2483134469) (lf 3506539) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260750) (lf 131952938975276) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707800064226900869260) (lf 138002669436984) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13355938164705535279146)) (node (node (lf 3288440841) (lf 11543273516) (lf 3288440841) (lf 3288440841)) (node (lf 105015777091751) (lf 7822284278442500816950) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254343) (lf 891820483057057800) (lf 65426915254343) (lf 65426915254343)) (lf 1657386792527921200)) (node (node (lf 221203) (lf 1135019269370642508) (lf 221203) (lf 221203)) (node (lf 16980091053) (lf 1080980466318344270) (lf 16980091053) (lf 16980091053)) (node (lf 6510321749) (lf 936849887092736014) (lf 6510321749) (lf 6510321749)) (lf 9335178535360133824700)) (node (node (lf 15637880999) (lf 109961766567966) (lf 15637880999) (lf 15637880999)) (node (lf 127008023044231) (lf 1130504671069667342) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925283) (lf 936849888703348774) (lf 1925283) (lf 1925283)) (lf 3408183))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 12148170899) (lf 8855301942174068244526) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734856) (lf 1130537660042870852) (lf 123159329734856) (lf 123159329734856)) (lf 68726792233005)) (node (node (lf 3556941843) (lf 11678277678) (lf 3556941843) (lf 3556941843)) (node (lf 9076653869361651826838) (lf 117659958689846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 1108004263508508680) (lf 135804116164807) (lf 135804116164807)) (lf 9224480056519836713138)) (node (node (lf 14966579351) (lf 1135024766928781398) (lf 14966579351) (lf 14966579351)) (node (lf 12819292319) (lf 138552827412566) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 8560027921910960783380) (lf 1826911) (lf 1826911)) (lf 3293443)) (node (node (lf 15772016811) (lf 123155906297886) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 1130512368053829652) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 118761215164464) (lf 16443580645) (lf 16443580645)) (lf 3547567))) (node (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740181) (lf 116559910174766) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610195) (lf 1130537661385048152) (lf 64327403610195) (lf 64327403610195)) (lf 139104127590605)) (node (node (lf 5838725143) (lf 918834390481076278) (lf 5838725143) (lf 5838725143)) (node (lf 516147) (lf 117660629778496) (lf 516147) (lf 516147)) (node (lf 6510288983) (lf 936838891842076684) (lf 6510288983) (lf 6510288983)) (lf 139104664330421)) (node (node (lf 1466531) (lf 6715389548831227346974) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 16844718088) (lf 680003) (lf 680003)) (node (lf 1585320401457348696) (lf 828744798566744086) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391763)) (node (node (lf 130303739125901) (lf 9297969755648862617644) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044953874296258756) (lf 1130537656955863062) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449927719) (lf 1107999869891428408) (lf 7449927719) (lf 7449927719)) (lf 3359055)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122169870) (lf 11543363628) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082829) (lf 138001057775664) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621357445551800392) (lf 1062968273274765400) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 5301985295) (lf 13087522846) (lf 5301985295) (lf 5301985295)) (node (lf 31339772698647) (lf 8265060178308352278580) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307415701) (lf 114359275798536) (lf 119311307415701) (lf 119311307415701)) (lf 131957436268774)) (node (node (lf 5972877321) (lf 1080973874818842696) (lf 5972877321) (lf 5972877321)) (node (lf 4094074925) (lf 13690847308) (lf 4094074925) (lf 4094074925)) (node (lf 12765570287955020955674) (lf 936830095883141134) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 1112522164304265398)) (node (node (lf 12282355879) (lf 7527091324072197799966) (lf 12282355879) (lf 12282355879)) (node (lf 117111747289221) (lf 1130511268005314572) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 936856485638996004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326247))) (node (node (node (lf 10000375941) (lf 3309933) (lf 10000375941) (lf 10000375941)) (node (lf 3288719405) (lf 8855247898978539700270) (lf 3288719405) (lf 3288719405)) (node (lf 61028197556295) (lf 1130534360702631992) (lf 61028197556295) (lf 61028197556295)) (lf 16040943819)) (node (node (lf 149536802717704) (lf 819750800632234030) (lf 149536802717704) (lf 149536802717704)) (node (lf 135802102669479) (lf 8855337975369133785142) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 114362497417224) (lf 65426780905495) (lf 65426780905495)) (lf 16175194321)) (node (node (lf 1810581) (lf 639043) (lf 1810581) (lf 1810581)) (node (lf 4362592303) (lf 14362001486) (lf 4362592303) (lf 4362592303)) (node (lf 8389369941) (lf 1062963870799069198) (lf 8389369941) (lf 8389369941)) (lf 16980517089)) (node (node (lf 15570616484) (lf 112160789856286) (lf 15570616484) (lf 15570616484)) (node (lf 8486466154191170060422) (lf 1130522263255973902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 1062963872409681958) (lf 1876069) (lf 1876069)) (lf 3391803))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (node (lf 16308920467) (lf 8855337970971087274030) (lf 16308920467) (lf 16308920467)) (node (lf 1080987069898653896) (lf 1130531063107223622) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 139104396091627)) (node (node (lf 12147925139) (lf 900818886352986164) (lf 12147925139) (lf 12147925139)) (node (lf 3825655861) (lf 8265042170506912530496) (lf 3825655861) (lf 3825655861)) (node (lf 122609976533143) (lf 7969633027961332547596) (lf 122609976533143) (lf 122609976533143)) (lf 64329148440629)) (node (node (lf 1581215) (lf 15033983072) (lf 1581215) (lf 1581215)) (node (lf 11806208975238779568176) (lf 138554572243056) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338079) (lf 1098959680723877908) (lf 6510338079) (lf 6510338079)) (lf 3482023)) (node (node (lf 26941055131661) (lf 7084333445201925619756) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614661) (lf 1130537656821645332) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 135253889826864) (lf 15906676933) (lf 15906676933)) (lf 3293509))) (node (node (node (lf 909820592747806859) (lf 878297595452440606) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702322573461) (lf 9298122879135705120814) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610181) (lf 1130537662861443182) (lf 64327403610181) (lf 64327403610181)) (lf 9298240007368016167116)) (node (node (lf 118208171532435) (lf 12214362166) (lf 118208171532435) (lf 118208171532435)) (node (lf 417819) (lf 138551351017536) (lf 417819) (lf 417819)) (node (lf 6510288969) (lf 891789696731316236) (lf 6510288969) (lf 6510288969)) (lf 1135041812513849524)) (node (node (lf 88255274414894044026257412) (lf 7822194193255813709854) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 108856348991496) (lf 1728707) (lf 1728707)) (node (lf 193520556802136) (lf 7305739397988488773654) (lf 193520556802136) (lf 193520556802136)) (lf 3490073)) (node (node (lf 1062952877763674276) (lf 8264961094718503436332) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5302231115) (lf 1130512369127571492) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 8560181070686570725444) (lf 16040927463) (lf 16040927463)) (lf 3277139))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 286725) (lf 286725)) (node (lf 1433647) (lf 8855301941074556616748) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 137999849750566) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 1098992671441977412) (lf 16040911047) (lf 16040911047))) (node (node (lf 13758472331) (lf 86866653634590) (lf 13758472331) (lf 13758472331)) (node (lf 134702591025317) (lf 7896026217641687826484) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762089264516544363790356) (lf 828740400519954440) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9298240007367613317292)) (node (node (lf 118209782145159) (lf 963877535526600768) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056381) (lf 1135017065582280776) (lf 2056381) (lf 2056381)) (node (lf 1008925627905638600) (lf 936849886958518284) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 7986896951)) (node (node (lf 15369412773) (lf 7084333437505344225310) (lf 15369412773) (lf 15369412773)) (node (lf 97926681115943860034904130) (lf 138004279394312) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843421) (lf 936857584211116054) (lf 1843421) (lf 1843421)) (lf 3473695))) (node (node (node (lf 1597587) (lf 3260771) (lf 1597587) (lf 1597587)) (node (lf 105015105872015) (lf 9298113870836938735660) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724033677) (lf 138004279394352) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145189) (lf 1099008065410072684) (lf 16175145189) (lf 16175145189))) (node (node (lf 86871016292486) (lf 878297596391964716) (lf 86871016292486) (lf 86871016292486)) (node (lf 93694038668630720082395158) (lf 1135006070466002996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406084) (lf 101158828245000) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 131407344877742)) (node (node (lf 5973155849) (lf 1135017070347386952) (lf 5973155849) (lf 5973155849)) (node (lf 12953559213) (lf 9298122895628379537484) (lf 12953559213) (lf 12953559213)) (node (lf 1827027) (lf 936838891976294414) (lf 1827027) (lf 1827027)) (lf 1711436585663037532)) (node (node (lf 15503515783) (lf 100066161770526) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172895966150788) (lf 1130533258238197772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 1071971071530221604) (lf 1876131) (lf 1876131)) (lf 3522863))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 7583703085) (lf 8264961095818015064110) (lf 7583703085) (lf 7583703085)) (node (lf 12322920488879339945998) (lf 114362363183131) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 68726792478797)) (node (node (lf 12013707411) (lf 95668451000366) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 954863182198456374) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 129756331606024) (lf 119311441748119) (lf 119311441748119)) (lf 7986913395)) (node (node (lf 10551816850382935736334) (lf 1080980466318344259) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516151) (lf 117661971955796) (lf 516151) (lf 516151)) (node (lf 1843421) (lf 9076861011850404134926) (lf 1843421) (lf 1843421)) (lf 16913400000)) (node (node (lf 3154485291) (lf 1134993975838097438) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 1130538755930636302) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 972878680487821360) (lf 7852630117) (lf 7852630117)) (lf 3350935))) (node (node (node (lf 4899020807) (lf 3506557) (lf 4899020807) (lf 4899020807)) (node (lf 64325255864341) (lf 9298077843139431333934) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 138003206504536) (lf 16309199059) (lf 16309199059)) (lf 130307900154029)) (node (node (lf 14295670933) (lf 1080962874132160564) (lf 14295670933) (lf 14295670933)) (node (lf 12953526455) (lf 954868679756595264) (lf 12953526455) (lf 12953526455)) (node (lf 9076770979996205891734) (lf 8707529812508821061644) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13724936101522781798452)) (node (node (lf 303139) (lf 1135039060579942512) (lf 303139) (lf 303139)) (node (lf 1441187618913452080) (lf 138003205521435) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6375989279) (lf 936857584076898324) (lf 6375989279) (lf 6375989279)) (lf 3391755)) (node (node (lf 59926403915789) (lf 95669054717996) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906183) (lf 1130511268676403222) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892455) (lf 7969885253729721565240) (lf 1892455) (lf 1892455)) (lf 3424585)))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 1138821) (lf 1138821)) (node (lf 34637904994343) (lf 109962706092076) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928551661581) (lf 138002669289510) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 1044949476047650886) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 1008913529518686238) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759972) (lf 9297978767246163886132) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530437) (lf 675621309442588680) (lf 119311307530437) (lf 119311307530437)) (lf 62129856700463)) (node (node (lf 963870385950048390) (lf 13087801408) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466539) (lf 8265105225299742343240) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 1062963870664851468) (lf 778333) (lf 778333)) (lf 135805995245751)) (node (node (lf 8412526040113556504708) (lf 95668115193886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 138005219033096) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843409) (lf 936839992964333604) (lf 1843409) (lf 1843409)) (lf 3195173))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1409359877) (lf 1409359877)) (node (lf 855780147877691534) (lf 8855446056262632734764) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886822541) (lf 138005219033136) (lf 130305886822541) (lf 130305886822541)) (lf 1925227)) (node (node (lf 1006739465) (lf 107213927071788) (lf 1006739465) (lf 1006739465)) (node (lf 101717107957927) (lf 131953475846196) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 972878680487821320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 62129856913457)) (node (node (lf 1261056277933637640) (lf 13691543628) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1548469) (lf 131955086458956) (lf 1548469) (lf 1548469)) (node (lf 2056403) (lf 972855590743572494) (lf 2056403) (lf 2056403)) (lf 14020088509751603462204)) (node (node (lf 8486322024707295297670) (lf 105563719991326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 1130484879860072462) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 828753594659766310) (lf 1892515) (lf 1892515)) (lf 3391797))) (node (node (node (lf 4764852231) (lf 3162487) (lf 4764852231) (lf 4764852231)) (node (lf 3691421747) (lf 864786791201767470) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579145) (lf 1130531062973005892) (lf 132505178579145) (lf 132505178579145)) (lf 68727060930605)) (node (node (lf 14161436819) (lf 1008913530592428078) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 1135007169977630774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 1044953867785797640) (lf 135804250415303) (lf 135804250415303)) (lf 16577880275)) (node (node (lf 86441664369572064459407374) (lf 14362632278) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 123159664394326) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 936831195797438484) (lf 16980353229) (lf 16980353229)) (lf 3187075)) (node (node (lf 11611234443) (lf 8855401012569777553438) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 137998641790996) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 114362363183152) (lf 7852564517) (lf 7852564517)) (lf 3473729))) (node (node (node (lf 80396297311661228071944203) (lf 3441023) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 93091568025198314593337364) (lf 11677581358) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309182611) (lf 138005085552756) (lf 16309182611) (lf 16309182611)) (lf 139104396091597)) (node (node (lf 2080563219) (lf 878307492667850806) (lf 2080563219) (lf 2080563219)) (node (lf 499763) (lf 1135012667535769664) (lf 499763) (lf 499763)) (node (lf 53332287348821) (lf 7969669056758351577100) (lf 53332287348821) (lf 53332287348821)) (lf 134706483601589)) (node (node (lf 1351843) (lf 16913031292) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 137998641561608) (lf 565315) (lf 565315)) (node (lf 123160269340830) (lf 936838892513165334) (lf 123160269340830) (lf 123160269340830)) (lf 3490065)) (node (node (lf 90673421238059478307602444) (lf 8264952087519248678956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8560262142083443769540) (lf 1130531059885998102) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274535) (lf 1062963873617641528) (lf 7047274535) (lf 7047274535)) (lf 3391821)))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 61026184060943) (lf 963864884029276204) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124504285601153036) (lf 1130537658029604902) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1621357445551800420) (lf 1107999870830952518) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 2080497675) (lf 10603487262) (lf 2080497675) (lf 2080497675)) (node (lf 9002857885867424645268) (lf 105565196386356) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007239381) (lf 972858889278226440) (lf 134705007239381) (lf 134705007239381)) (lf 110620845065368920025317422)) (node (node (lf 3825393685) (lf 963880282359513160) (lf 3825393685) (lf 3825393685)) (node (lf 4362575925) (lf 138551887888456) (lf 4362575925) (lf 4362575925)) (node (lf 778323) (lf 9076861010750892507148) (lf 778323) (lf 778323)) (lf 135805928128694)) (node (node (lf 10847144907794593103878) (lf 98966650126366) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111478853765) (lf 1130494775330652172) (lf 117111478853765) (lf 117111478853765)) (node (lf 942187) (lf 972867685371478052) (lf 942187) (lf 942187)) (lf 3162407))) (node (node (node (lf 4630618117) (lf 3178861) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664227982) (lf 138550008840236) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854109071898132620) (lf 1130522266074546232) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040960235)) (node (node (lf 1225005487863463944) (lf 13087637548) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 105015777091735) (lf 8265006136212335362102) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 114362363183112) (lf 48934106488855) (lf 48934106488855)) (lf 16175194349)) (node (node (lf 221195) (lf 116553870327843) (lf 221195) (lf 221195)) (node (lf 2072765) (lf 14227767374) (lf 2072765) (lf 2072765)) (node (lf 6510321741) (lf 7969822180245194080270) (lf 6510321741) (lf 6510321741)) (lf 210014640652382)) (node (node (lf 15637880997) (lf 9298059819944828796958) (lf 15637880997) (lf 15637880997)) (node (lf 1035945575462789314) (lf 1130511268139532302) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990851) (lf 936856485773213734) (lf 1990851) (lf 1990851)) (lf 3424567))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 16308936883) (lf 105564793733166) (lf 16308936883) (lf 16308936883)) (node (lf 131955422757064) (lf 1130538759554515012) (lf 131955422757064) (lf 131955422757064)) (lf 110016824881924623630630988)) (node (node (lf 5704425491) (lf 13087653934) (lf 5704425491) (lf 5704425491)) (node (lf 9076653868811560468630) (lf 123157516910646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 1108015258624950280) (lf 118211661586583) (lf 118211661586583)) (lf 2007157)) (node (node (lf 12819095695) (lf 15033172003) (lf 12819095695) (lf 12819095695)) (node (lf 12819226783) (lf 131956428636256) (lf 12819226783) (lf 12819226783)) (node (lf 6510338135) (lf 828743699055116308) (lf 6510338135) (lf 6510338135)) (lf 3350935)) (node (node (lf 8633859947400709554314) (lf 131951999451166) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101460469257547055112) (lf 138002669142036) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15638241477) (lf 129756331606064) (lf 15638241477) (lf 15638241477)) (lf 3178821))) (node (node (node (lf 11476787339) (lf 774706001822973982) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025331) (lf 9298113871936450363438) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135158341) (lf 1130538760896692312) (lf 64327135158341) (lf 64327135158341)) (lf 139104127590573)) (node (node (lf 5838921751) (lf 963877534855512118) (lf 5838921751) (lf 5838921751)) (node (lf 516139) (lf 123158187999296) (lf 516139) (lf 516139)) (node (lf 5973401673) (lf 7969732107153134878732) (lf 5973401673) (lf 5973401673)) (lf 134705544077493)) (node (node (lf 1351717) (lf 7084324430306089467934) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 138001057775624) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 114359276011542) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424531)) (node (node (lf 130304812884133) (lf 7527091331768779194412) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044953874766045382) (lf 1130538756467507222) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7986798663) (lf 9076770962947600744504) (lf 7986798663) (lf 7986798663)) (lf 3408207)))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (node (lf 91277957943849737030778894) (lf 1135001672419491884) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886871749) (lf 138001863180336) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621357445551784008) (lf 1071975472529522776) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 43433863667727) (lf 1134996726899245086) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424767508519) (lf 112162266251316) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771093) (lf 972859988789870600) (lf 134704738771093) (lf 134704738771093)) (lf 1080995317913796782)) (node (node (lf 5973155863) (lf 13422362659) (lf 5973155863) (lf 5973155863)) (node (lf 8389107765) (lf 1135019264605536332) (lf 8389107765) (lf 8389107765)) (node (lf 1827037) (lf 7969660050658608447502) (lf 1827037) (lf 1827037)) (lf 2072827)) (node (node (lf 11745419399) (lf 819741998834958366) (lf 11745419399) (lf 11745419399)) (node (lf 8412670172896167502018) (lf 1130512367516958732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 936857585150640164) (lf 1892581) (lf 1892581)) (lf 3391789))) (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (node (lf 4362477615) (lf 98967723868206) (lf 4362477615) (lf 4362477615)) (node (lf 61028197523471) (lf 1130537659237564472) (lf 61028197523471) (lf 61028197523471)) (lf 16040943787)) (node (node (lf 149536802701320) (lf 900815593925050414) (lf 149536802701320) (lf 149536802701320)) (node (lf 135802102669463) (lf 109963377180726) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 972886377069330440) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16175177961)) (node (node (lf 1548429) (lf 1597518) (lf 1548429) (lf 1548429)) (node (lf 4362592287) (lf 1135024762163740750) (lf 4362592287) (lf 4362592287)) (node (lf 8389369933) (lf 1071971070053826574) (lf 8389369933) (lf 8389369933)) (lf 16980517057)) (node (node (lf 127555698213028) (lf 9298077834343338311710) (lf 127555698213028) (lf 127555698213028)) (node (lf 1035945575395639430) (lf 1130531059349127182) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315726437) (lf 1071971071664439334) (lf 7315726437) (lf 7315726437)) (lf 3440955))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 109962840309806) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 1130533262130511942) (lf 1728595) (lf 1728595)) (lf 132507057873101)) (node (node (lf 14295408787) (lf 918833290969448500) (lf 14295408787) (lf 14295408787)) (node (lf 4362543159) (lf 109964048269376) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 8781289767206029213708) (lf 135804116066455) (lf 135804116066455)) (lf 68727329300533)) (node (node (lf 1843359) (lf 16107044899) (lf 1843359) (lf 1843359)) (node (lf 11806208975238779568176) (lf 137998641618964) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6376054863) (lf 936849887495389204) (lf 6376054863) (lf 6376054863)) (lf 3514795)) (node (node (lf 59926403964965) (lf 7379481350381815316524) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125765) (lf 1130538756333289492) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676901) (lf 1062968266563715120) (lf 15906676901) (lf 15906676901)) (lf 3342661))) (node (node (node (lf 1155085) (lf 819741998096760862) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 123156980039726) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 1130538762373087342) (lf 48933972254741) (lf 48933972254741)) (lf 9298240007368016167084)) (node (node (lf 118209782145171) (lf 13087719478) (lf 118209782145171) (lf 118209782145171)) (node (lf 11584834534455200006170) (lf 112163608428616) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123709622509781) (lf 114358604922892) (lf 123709622509781) (lf 123709622509781)) (lf 1103514964915290292)) (node (node (lf 12148121765) (lf 7895981169550786134046) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 138001997414408) (lf 1613893) (lf 1613893)) (node (lf 15101321433) (lf 936849887629606934) (lf 15101321433) (lf 15101321433)) (lf 3522841)) (node (node (lf 1062944631225090188) (lf 100067101294636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7181279307) (lf 138002669273124) (lf 7181279307) (lf 7181279307)) (node (lf 16577798375) (lf 972891881875374148) (lf 16577798375) (lf 16577798375)) (lf 3391829))))) (node (node (node (node (node (lf 548871) (lf 3359067) (lf 548871) (lf 548871)) (node (lf 26941189349415) (lf 105564659515436) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772246155) (lf 1130504672680280102) (lf 15772246155) (lf 15772246155)) (node (lf 16040911015) (lf 1107999870696734788) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835723) (lf 107212987547678) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025301) (lf 8264961099116549947444) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632852) (lf 114358738862088) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1957999)) (node (node (lf 819742003734659206) (lf 12885426211) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564851) (lf 8265096218100487585864) (lf 1564851) (lf 1564851)) (node (lf 123159866687700) (lf 7969822179145682452492) (lf 123159866687700) (lf 123159866687700)) (lf 7986798647)) (node (node (lf 15369281669) (lf 783713201815928862) (lf 15369281669) (lf 15369281669)) (node (lf 97926681079912863791333380) (lf 138004547862536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101272273) (lf 972891878788366358) (lf 15101272273) (lf 15101272273)) (lf 3490079))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131404458746023) (lf 8855401020266358947884) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323533) (lf 138004547862576) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638241481) (lf 1108016364176457838) (lf 15638241481) (lf 15638241481))) (node (node (lf 95667109314694) (lf 900814494413422636) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407855638) (lf 116560312827956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 13959036936) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1974385)) (node (node (lf 1261038683465875464) (lf 112163272900684) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1581245) (lf 8855446073854818779212) (lf 1581245) (lf 1581245)) (node (lf 1827019) (lf 936839991487938574) (lf 1827019) (lf 1827019)) (lf 1711436585663037500)) (node (node (lf 100617059360903) (lf 9297978755151535980574) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 1130534357749841932) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 1098992669294493732) (lf 1925351) (lf 1925351)) (lf 3178801))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 7583834161) (lf 100067235512366) (lf 7583834161) (lf 7583834161)) (node (lf 12322920488879339913230) (lf 138002669535300) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 68726792478765)) (node (node (lf 14161191059) (lf 107214061289518) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322663) (lf 963870381587415094) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610110881991) (lf 130855843250184) (lf 122610110881991) (lf 122610110881991)) (lf 16577896691)) (node (node (lf 10551960965571011592206) (lf 14228414548) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228243487) (lf 123159530176596) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 6051207677487115059220) (lf 14832804045) (lf 14832804045)) (lf 16913268928)) (node (node (lf 3020251147) (lf 8855392005370522796062) (lf 3020251147) (lf 3020251147)) (node (lf 57730333745223) (lf 1130485979774369812) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693637) (lf 1062950674377408560) (lf 7315693637) (lf 7315693637)) (lf 3375425))) (node (node (node (lf 73733) (lf 3539325) (lf 73733) (lf 73733)) (node (lf 64324987297813) (lf 954858784151945262) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 138004280246376) (lf 14295916691) (lf 14295916691)) (lf 139104396091621)) (node (node (lf 117110136283269) (lf 12080144436) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 1008911876090347584) (lf 12953526453) (lf 12953526453)) (node (lf 9076798002144061472918) (lf 675616913140924428) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 13724904574675183108148)) (node (node (lf 319523) (lf 16912449571) (lf 319523) (lf 319523)) (node (lf 1581247) (lf 138005084799003) (lf 1581247) (lf 1581247)) (node (lf 778271) (lf 972891878654148628) (lf 778271) (lf 778271)) (lf 3490059)) (node (node (lf 90673421184014633310388236) (lf 6715425585324827770924) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119311039013061) (lf 1130512368188047382) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449944167) (lf 9076689898154307928120) (lf 7449944167) (lf 7449944167)) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 26941189316623) (lf 7822338316140471222316) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285601153092) (lf 1130522264866586662) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9076870068535266164902) (lf 1062963874557165638) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758734477) (lf 1080953531370700830) (lf 13758734477) (lf 13758734477)) (node (lf 9002857885867424759956) (lf 7379562419573154644020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771155) (lf 81367081844744) (lf 134704738771155) (lf 134704738771155)) (lf 7449960527)) (node (node (lf 963870386419851398) (lf 918844288233209928) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056371) (lf 117661166649416) (lf 2056371) (lf 2056371)) (node (lf 761939) (lf 1071971069919608844) (lf 761939) (lf 761939)) (lf 135805189939383)) (node (node (lf 1368103) (lf 9297942726354516951070) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 1130484879725854732) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 828752495148138532) (lf 843877) (lf 843877)) (lf 3227941))) (node (node (node (lf 2483101701) (lf 3260777) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260774) (lf 123156845821996) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898132676) (lf 1130511270958104632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449976939)) (node (node (lf 3288457229) (lf 1080971124496269356) (lf 3288457229) (lf 3288457229)) (node (lf 101717107957911) (lf 138550545711156) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834291348) (lf 1062950674377408520) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 62129722695729)) (node (node (lf 1261056277933621256) (lf 13690830915) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 16980091061) (lf 138552156323916) (lf 16980091061) (lf 16980091061)) (node (lf 2056395) (lf 1071934784022118414) (lf 2056395) (lf 2056395)) (lf 16980549869)) (node (node (lf 12416508069) (lf 8265042151815214858270) (lf 12416508069) (lf 12416508069)) (node (lf 127008023060679) (lf 1130494775464869902) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 114360349753382) (lf 1990891) (lf 1990891)) (lf 3424565))) (node (node (node (lf 2617434119) (lf 3211639) (lf 2617434119) (lf 2617434119)) (node (lf 7717969971) (lf 7822284274044454305838) (lf 7717969971) (lf 7717969971)) (node (lf 132506252353741) (lf 1130533261996294212) (lf 132506252353741) (lf 132506252353741)) (lf 62129722466349)) (node (node (lf 945853788350218387) (lf 1080959579020197934) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653869361651925142) (lf 8265105215404137693238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 1062968266563715080) (lf 119311441649815) (lf 119311441649815)) (lf 16577880243)) (node (node (lf 10671546511) (lf 14362001475) (lf 10671546511) (lf 10671546511)) (node (lf 12953575599) (lf 131955757547606) (lf 12953575599) (lf 12953575599)) (node (lf 1810637) (lf 7969669061156398088212) (lf 1810637) (lf 1810637)) (lf 3195139)) (node (node (lf 15772000427) (lf 117658348077086) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 1130504671472320532) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 114362497417264) (lf 6778560549) (lf 6778560549)) (lf 3506497))) (node (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 93091568007182266614972436) (lf 1135002771931119662) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8929188018558074372242) (lf 138005219770486) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 139104396091565)) (node (node (lf 3691175955) (lf 900827140072210486) (lf 3691175955) (lf 3691175955)) (node (lf 499755) (lf 8265096213702441074752) (lf 499755) (lf 499755)) (node (lf 5973401685) (lf 8707538819708075819020) (lf 5973401685) (lf 5973401685)) (lf 139104664461525)) (node (node (lf 1368227) (lf 6420241643651337650206) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 137998775795720) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 747680004737122326) (lf 1843297) (lf 1843297)) (lf 3522833)) (node (node (lf 95119232770189) (lf 8855247897879028072492) (lf 95119232770189) (lf 95119232770189)) (node (lf 972891882211819716) (lf 1130533258909286422) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7986864231) (lf 1071971072872398904) (lf 7986864231) (lf 7986864231)) (lf 3457357)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 61026049777679) (lf 1008900880974069804) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124504285601103884) (lf 1130538757541249062) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13282160193960349040712) (lf 8560262136579375169606) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3154370575) (lf 10940039198) (lf 3154370575) (lf 3154370575)) (node (lf 1499191) (lf 8265042163909842763828) (lf 1499191) (lf 1499191)) (node (lf 121510599237781) (lf 82466593488904) (lf 121510599237781) (lf 121510599237781)) (lf 132507192090799)) (node (node (lf 5972877333) (lf 963880284506996808) (lf 5972877333) (lf 5972877333)) (node (lf 4362575917) (lf 963882476215320652) (lf 4362575917) (lf 4362575917)) (node (lf 778315) (lf 666610813397794830) (lf 778315) (lf 778315)) (lf 1112522164304265398)) (node (node (lf 10847144912192639614982) (lf 7084369466302363254814) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907571875973) (lf 137998104920076) (lf 125907571875973) (lf 125907571875973)) (node (lf 876611) (lf 936849888569131044) (lf 876611) (lf 876611)) (lf 3211559))) (node (node (node (lf 4630683653) (lf 3195245) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 810743595673223214) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 1130531062167699512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906726091)) (node (node (lf 149534520999944) (lf 1135014320024813612) (lf 149534520999944) (lf 149534520999944)) (node (lf 135802505339063) (lf 105565330604086) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426915254295) (lf 972885277557686280) (lf 65426915254295) (lf 65426915254295)) (lf 132507192107217)) (node (node (lf 1220749) (lf 639011) (lf 1220749) (lf 1220749)) (node (lf 1564735) (lf 1135023662652096590) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 936856484162600974) (lf 8389402717) (lf 8389402717)) (lf 210014640521278)) (node (node (lf 12349391012) (lf 7896125284738862252062) (lf 12349391012) (lf 12349391012)) (node (lf 963880284776317062) (lf 1130512367651176462) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990819) (lf 936857585284857894) (lf 1990819) (lf 1990819)) (lf 3506487))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 12282388627) (lf 9298023799943902789678) (lf 12282388627) (lf 12282388627)) (node (lf 131956429430988) (lf 138002669551686) (lf 131956429430988) (lf 131956429430988)) (lf 110016824881924623630630956)) (node (node (lf 3556941829) (lf 1135002774548742190) (lf 3556941829) (lf 3556941829)) (node (lf 1515577) (lf 131953610063926) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 6789041407241773760524) (lf 135804116164759) (lf 135804116164759)) (lf 68727329415253)) (node (node (lf 14966579343) (lf 15033720928) (lf 14966579343) (lf 14966579343)) (node (lf 864796144030826654) (lf 9298240000213807661152) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338127) (lf 114359141793812) (lf 6510338127) (lf 6510338127)) (lf 3416479)) (node (node (lf 1417261) (lf 138549069316126) (lf 1417261) (lf 1417261)) (node (lf 12101532535098123534344) (lf 1130522263658627092) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15638241445) (lf 130855843250224) (lf 15638241445) (lf 15638241445)) (lf 3195205))) (node (node (node (lf 13624270987) (lf 878296495940796446) (lf 13624270987) (lf 13624270987)) (node (lf 99517816152213) (lf 8855401021365870575662) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 1130534364192292972) (lf 46734814781461) (lf 46734814781461)) (lf 130307497500845)) (node (node (lf 47832447049751) (lf 1008906383028650038) (lf 47832447049751) (lf 47832447049751)) (node (lf 516123) (lf 9298167925027583557696) (lf 516123) (lf 516123)) (node (lf 6510288981) (lf 747674507178983436) (lf 6510288981) (lf 6510288981)) (lf 1135041812513980628)) (node (node (lf 10773348923200854310916) (lf 7379472335485979164702) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630403) (lf 107756703145992) (lf 1630403) (lf 1630403)) (node (lf 193520556818524) (lf 972859988790083606) (lf 193520556818524) (lf 193520556818524)) (lf 3375385)) (node (node (lf 130303739076749) (lf 819749695416352812) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874766045380) (lf 1130504672546062372) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7986798631) (lf 936857587298123844) (lf 7986798631) (lf 7986798631)) (lf 3457359)))) (node (node (node (node (lf 1335435) (lf 3162467) (lf 1335435) (lf 1335435)) (node (lf 96218744414351) (lf 8265096202707324796972) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 138001997414448) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404873) (lf 1098997070293794904) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96217938911371) (lf 1134993975838007326) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508503) (lf 1008905279020580916) (lf 65424767508503) (lf 65424767508503)) (node (lf 134705007206597) (lf 114360215437320) (lf 134705007206597) (lf 134705007206597)) (lf 1080995317913796782)) (node (node (lf 3825377289) (lf 13423108168) (lf 3825377289) (lf 3825377289)) (node (lf 8389107757) (lf 8855392030659290234956) (lf 8389107757) (lf 8389107757)) (node (lf 1810643) (lf 6124994650483552600078) (lf 1810643) (lf 1810643)) (lf 2056435)) (node (node (lf 15503581351) (lf 7822239229252087496734) (lf 15503581351) (lf 15503581351)) (node (lf 7822338331541218279556) (lf 138002669076492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 972891879727890468) (lf 1925349) (lf 1925349)) (lf 3457325))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (node (lf 7583703087) (lf 9297969756748374245422) (lf 7583703087) (lf 7583703087)) (node (lf 12322920488879339946054) (lf 1130538758749208632) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 15772246187)) (node (node (lf 1204243) (lf 900827139535339566) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 8265060179407863906358) (lf 100617327796375) (lf 100617327796375)) (node (lf 103366625961301253300994070) (lf 1044943972181000200) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16175177937)) (node (node (lf 1810573) (lf 138546787237955) (lf 1810573) (lf 1810573)) (node (lf 532543) (lf 15033172046) (lf 532543) (lf 532543)) (node (lf 15101305045) (lf 1098992667818098702) (lf 15101305045) (lf 15101305045)) (lf 16980385985)) (node (node (lf 15570763942) (lf 963857187447881758) (lf 15570763942) (lf 15570763942)) (node (lf 1646665) (lf 1130533258372415502) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 1098992669428711462) (lf 7852597349) (lf 7852597349)) (lf 3506491))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 9298059828740921819182) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1130534361642156102) (lf 5839167571) (lf 5839167571)) (lf 132507057873069)) (node (node (lf 117110136283283) (lf 918833285130903604) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543157) (lf 918839882334961728) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571270) (lf 9002650696090946486284) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 68727329169461)) (node (node (lf 15101075615) (lf 16107462768) (lf 15101075615) (lf 15101075615)) (node (lf 1441187619047702584) (lf 137999849668635) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778327) (lf 7969822183543728963604) (lf 778327) (lf 778327)) (lf 3547567)) (node (node (lf 26941055082509) (lf 7895990184446622285868) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 1130494776001740822) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 1108015258624950320) (lf 16443547845) (lf 16443547845)) (lf 3162439))) (node (node (node (lf 5167489035) (lf 878307491057238046) (lf 5167489035) (lf 5167489035)) (node (lf 103916265447573) (lf 131953073193006) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327672045637) (lf 828739301008310280) (lf 64327672045637) (lf 64327672045637)) (lf 8855504637150434525356)) (node (node (lf 100615985488007) (lf 1135007172595253302) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564861) (lf 1008916274136858696) (lf 1564861) (lf 1564861)) (node (lf 119311441764553) (lf 972854491231944716) (lf 119311441764553) (lf 119311441764553)) (lf 9298262528114529304756)) (node (node (lf 11611185285) (lf 8264916051025648255006) (lf 11611185285) (lf 11611185285)) (node (lf 46734412161093) (lf 16846028808) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321433) (lf 7969822184643240591382) (lf 15101321433) (lf 15101321433)) (lf 3359007)) (node (node (lf 1062952877763674252) (lf 7527136367765052981292) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5167996939) (lf 1130533259848810532) (lf 5167996939) (lf 5167996939)) (node (lf 15638257863) (lf 1044949475913433156) (lf 15638257863) (lf 15638257863)) (lf 3424597))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189349391) (lf 900814488709169196) (lf 26941189349391) (lf 26941189349391)) (node (lf 1053954476615417994) (lf 1130511269750145062) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781959) (lf 8560262135479863541828) (lf 16577781959) (lf 16577781959))) (node (node (lf 11610988677) (lf 954849988058832926) (lf 11610988677) (lf 11610988677)) (node (lf 134702322458773) (lf 8855256909476329340980) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974708232082422267924) (lf 972855590743293960) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7584211023)) (node (node (lf 963857191810515078) (lf 12886237248) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564843) (lf 8855392028460266979400) (lf 1564843) (lf 1564843)) (node (lf 123159866687688) (lf 8707691942095406694412) (lf 123159866687688) (lf 123159866687688)) (lf 7986667575)) (node (node (lf 99517413499013) (lf 7895990176750040891422) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 138004682096648) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101272273) (lf 1107999867609726998) (lf 15101272273) (lf 15101272273)) (lf 3522847))) (node (node (node (lf 1089541) (lf 3342691) (lf 1089541) (lf 1089541)) (node (lf 131403384938639) (lf 117659287601196) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 138004682096688) (lf 130306960629957) (lf 130306960629957)) (lf 16175145161)) (node (node (lf 95668115988618) (lf 900827139401121836) (lf 95668115988618) (lf 95668115988618)) (node (lf 93696104703966975552176150) (lf 117659824472116) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406036) (lf 118753161773064) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 62129856946281)) (node (node (lf 1261056275651919880) (lf 954875276826345539) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 16980123837) (lf 123158993305676) (lf 16980123837) (lf 16980123837)) (node (lf 2056415) (lf 828740400520232974) (lf 2056415) (lf 2056415)) (lf 1711436585662906428)) (node (node (lf 127005875364007) (lf 7527136360068471586846) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834058006599) (lf 1130537656284774412) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 1107999868549251108) (lf 1990887) (lf 1990887)) (lf 3211569))) (node (node (node (lf 4764803079) (lf 3195253) (lf 4764803079) (lf 4764803079)) (node (lf 11216124835161333678124) (lf 9297978763947629002798) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 100949364644899552838074382) (lf 972885277557686299) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 59930564993069)) (node (node (lf 12013723795) (lf 954858789453594670) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 1008906378532208694) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653084887) (lf 134154378182664) (lf 135804653084887) (lf 135804653084887)) (lf 16443662547)) (node (node (lf 10551960982613777399830) (lf 14227767363) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516143) (lf 131955623329876) (lf 516143) (lf 516143)) (node (lf 16980353237) (lf 675621311187435540) (lf 16980353237) (lf 16980353237)) (lf 138554573062336)) (node (node (lf 7181017131) (lf 116558836432926) (lf 7181017131) (lf 7181017131)) (node (lf 48933166964745) (lf 1130493676355878932) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 1098979471933243440) (lf 7315693605) (lf 7315693605)) (lf 3408193))) (node (node (node (lf 598025) (lf 3359103) (lf 598025) (lf 598025)) (node (lf 93089501971846011145191444) (lf 963865983540903982) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 138004548681836) (lf 16309215443) (lf 16309215443)) (lf 132507057823949)) (node (node (lf 954862087049461892) (lf 13087703092) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532897460) (lf 1080969471202017344) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798001593970114710) (lf 6789077436038792790028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664576213)) (node (node (lf 352291) (lf 16912769148) (lf 352291) (lf 352291)) (node (lf 12953559225) (lf 137998104625160) (lf 12953559225) (lf 12953559225)) (node (lf 15101321431) (lf 1098992668220751892) (lf 15101321431) (lf 15101321431)) (lf 3440913)) (node (node (lf 90673421238059478307651596) (lf 810742496161595436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107668906181) (lf 138002669158422) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986815079) (lf 972891881070067768) (lf 7986815079) (lf 7986815079)) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 61026184060967) (lf 8265060173910305767468) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249052438445024641036) (lf 1130533259983028262) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1908841) (lf 1071971073811923014) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 1080950779504255006) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002839869819446395028) (lf 864790089736650804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319301) (lf 828743699054886920) (lf 134704470319301) (lf 134704470319301)) (lf 7449927759)) (node (node (lf 7896026205551422750854) (lf 109962102161480) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056363) (lf 123158724870216) (lf 2056363) (lf 2056363)) (node (lf 761931) (lf 1098992667683880972) (lf 761931) (lf 761931)) (lf 135805928259798)) (node (node (lf 10846928735012479320070) (lf 7896017198347805163550) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713432342661) (lf 1130485979237498892) (lf 112713432342661) (lf 112713432342661)) (node (lf 827459) (lf 891802890870849572) (lf 827459) (lf 827459)) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 1071952929991475342) (lf 9298167914032467279916) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8117504253868195217548) (lf 1130512370469748792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7181262891)) (node (node (lf 3288457225) (lf 11544059948) (lf 3288457225) (lf 3288457225)) (node (lf 135802102669491) (lf 7527136373262611120182) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 1107986671322202120) (lf 1761367) (lf 1761367)) (lf 1657386792662171696)) (node (node (lf 253979) (lf 13691805772) (lf 253979) (lf 253979)) (node (lf 1548461) (lf 1008922871206674510) (lf 1548461) (lf 1548461)) (node (lf 1126021967398977738) (lf 1098956382188994574) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 16980484317)) (node (node (lf 15637733541) (lf 8855337962174994251806) (lf 15637733541) (lf 15637733541)) (node (lf 118210990497927) (lf 137998239137806) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925315) (lf 1107976775717486630) (lf 1925315) (lf 1925315)) (lf 3359031))) (node (node (node (lf 4764917767) (lf 3228023) (lf 4764917767) (lf 4764917767)) (node (lf 12282405043) (lf 8265006131814288850990) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353737) (lf 1130534361507938372) (lf 132506252353737) (lf 132506252353737)) (lf 59930162339885)) (node (node (lf 1220629) (lf 1080971124630487086) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 8855401025763917086774) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 1071975465952673800) (lf 135804250415255) (lf 135804250415255)) (lf 16309182643)) (node (node (lf 12819095703) (lf 14362894422) (lf 12819095703) (lf 12819095703)) (node (lf 12819292335) (lf 9298239994716249522262) (lf 12819292335) (lf 12819292335)) (node (lf 2072797) (lf 936838892378947604) (lf 2072797) (lf 2072797)) (lf 3219847)) (node (node (lf 11745452171) (lf 9298122870339612098590) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 1130511268542185492) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 1062958370958917680) (lf 15906709733) (lf 15906709733)) (lf 3522881))) (node (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740197) (lf 8265096203806836424750) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 1130534362850115672) (lf 1744981) (lf 1744981)) (lf 132507057627309)) (node (node (lf 3691241495) (lf 918834384642424867) (lf 3691241495) (lf 3691241495)) (node (lf 499739) (lf 116561118134336) (lf 499739) (lf 499739)) (node (lf 53332287348809) (lf 6789140486433576091660) (lf 53332287348809) (lf 53332287348809)) (lf 139104664461493)) (node (node (lf 1400995) (lf 6641602572536254922782) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 137999849668616) (lf 614467) (lf 614467)) (node (lf 1585320401457348696) (lf 936839992024809494) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3358995)) (node (node (lf 130303739125925) (lf 98967589650476) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747652) (lf 1130534358420930582) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449927751) (lf 1098992670636671032) (lf 7449927751) (lf 7449927751)) (lf 3490125)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 91276186993368266130636814) (lf 1080958476085739564) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306155323595) (lf 101158828245019) (lf 130306155323595) (lf 130306155323595)) (node (lf 1621353597059760200) (lf 1044953874765250648) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5301854223) (lf 10603749406) (lf 5301854223) (lf 5301854223)) (node (lf 31339772796967) (lf 109963242962996) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771141) (lf 828744798566531080) (lf 134704738771141) (lf 134704738771141)) (lf 132507192058031)) (node (node (lf 3825393673) (lf 1080973869248479267) (lf 3825393673) (lf 3825393673)) (node (lf 8389140541) (lf 1008918473160114252) (lf 8389140541) (lf 8389140541)) (node (lf 680011) (lf 6789068429939049660430) (lf 680011) (lf 680011)) (lf 135805122822326)) (node (node (lf 88859811120685952352403462) (lf 7379517371482252951582) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 1130504670935449612) (lf 125908377247941) (lf 125908377247941)) (node (lf 942147) (lf 8707691955289546227748) (lf 942147) (lf 942147)) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3244397) (lf 4630814725) (lf 4630814725)) (node (lf 35737416622125) (lf 8264952088618760306734) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898083468) (lf 1130533261190987832) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906726059)) (node (node (lf 149536802717708) (lf 810743601377476654) (lf 149536802717708) (lf 149536802717708)) (node (lf 101717107859607) (lf 8265042165009354391606) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003847) (lf 1044942872669356040) (lf 65426781003847) (lf 65426781003847)) (lf 16175194345)) (node (node (lf 1548437) (lf 1335374) (lf 1548437) (lf 1548437)) (node (lf 4362592311) (lf 1080981565829988430) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 972891878251495438) (lf 6241820749) (lf 6241820749)) (lf 210014103650366)) (node (node (lf 127555698213028) (lf 8265060166213724373022) (lf 127555698213028) (lf 127555698213028)) (node (lf 1035937878814244998) (lf 138002669092878) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8929278100447367282850) (lf 972891879862108198) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359035))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 16308953267) (lf 900815588220796974) (lf 16308953267) (lf 16308953267)) (node (lf 131956429430984) (lf 1130522267014070342) (lf 131956429430984) (lf 131956429430984)) (lf 110016382146554406048989228)) (node (node (lf 5704687637) (lf 1135014320159031342) (lf 5704687637) (lf 5704687637)) (node (lf 35737953558581) (lf 138550679928886) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 936826797213990924) (lf 135804653068487) (lf 135804653068487)) (lf 68727329415221)) (node (node (lf 999903581552427150) (lf 15033172035) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1581121) (lf 138553498501216) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 972858889278455828) (lf 794719) (lf 794719)) (lf 3449251)) (node (node (lf 26941055131685) (lf 6641611587432091074604) (lf 26941055131685) (lf 26941055131685)) (node (lf 12101532535098123517960) (lf 1130531059751780372) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16443613413) (lf 134154378182704) (lf 16443613413) (lf 16443613413)) (lf 3227973))) (node (node (node (lf 13624500363) (lf 783715955963707422) (lf 13624500363) (lf 13624500363)) (node (lf 134702322573477) (lf 117659421818926) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327672078421) (lf 1130537662727225452) (lf 64327672078421) (lf 64327672078421)) (lf 139104127393965)) (node (node (lf 100615985488019) (lf 12215148598) (lf 100615985488019) (lf 100615985488019)) (node (lf 417835) (lf 131954281152576) (lf 417835) (lf 417835)) (node (lf 5973385289) (lf 828739301008605196) (lf 5973385289) (lf 5973385289)) (lf 1135041812513980596)) (node (node (lf 10773348927598900822020) (lf 774706002561171486) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663171) (lf 138001863180296) (lf 1663171) (lf 1663171)) (node (lf 193520556818520) (lf 1107967979624464406) (lf 193520556818520) (lf 193520556818520)) (lf 3424537)) (node (node (lf 846771849111306380) (lf 7896026213243641315372) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 1130511269615927332) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 7969885260326791331908) (lf 6912794663) (lf 6912794663)) (lf 3539279)))) (node (node (node (node (lf 1597579) (lf 3195235) (lf 1597579) (lf 1597579)) (node (lf 131403384971431) (lf 8855392013067104190508) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871693) (lf 16846028848) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175145191) (lf 1108004269548552280) (lf 16175145191) (lf 16175145191))) (node (node (lf 96217938911367) (lf 1135014319085289502) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633258007) (lf 1080962874132250676) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510330671253) (lf 114360349671432) (lf 121510330671253) (lf 121510330671253)) (lf 131957436268718)) (node (node (lf 5972860937) (lf 13422362691) (lf 5972860937) (lf 5972860937)) (node (lf 11658900736126696718380) (lf 116561923440716) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1810635) (lf 675618012652552206) (lf 1810635) (lf 1810635)) (lf 2056427)) (node (node (lf 12282290311) (lf 8264961087021922041886) (lf 12282290311) (lf 12282290311)) (node (lf 8412634141899923931268) (lf 1130522263121756172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 1044949473765949476) (lf 1990885) (lf 1990885)) (lf 3359023))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 4362477613) (lf 819750794927980590) (lf 4362477613) (lf 4362477613)) (node (lf 12322848423038629232654) (lf 891820483057057819) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 9224444023324234301610)) (node (node (lf 82814444134824463330082835) (lf 918829992434565166) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968418983) (lf 112162400469046) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 118761215164424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16175145169)) (node (node (lf 120958896734348) (lf 138551552344142) (lf 120958896734348) (lf 120958896734348)) (node (lf 4228309039) (lf 16107044942) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 9003056021156922195982) (lf 15101305037) (lf 15101305037)) (lf 16175079617)) (node (node (lf 15570763940) (lf 1008893184392675358) (lf 15570763940) (lf 15570763940)) (node (lf 48933166964805) (lf 1130534357884059662) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 1107999868683468838) (lf 7047258181) (lf 7047258181)) (lf 3522875))) (node (node (node (lf 891803995751956615) (lf 3441021) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 31339638464533) (lf 8265060175009817395246) (lf 31339638464533) (lf 31339638464533)) (node (lf 102158438002440724053245970) (lf 1130537660177088582) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 139104127639757)) (node (node (lf 12147925125) (lf 98961281540148) (lf 12147925125) (lf 12147925125)) (node (lf 106115288719541) (lf 8265060184905422045248) (lf 106115288719541) (lf 106115288719541)) (node (lf 8191327264458147414166) (lf 936830095748923404) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 64328208916533)) (node (node (lf 1843393) (lf 16107044931) (lf 1843393) (lf 1843393)) (node (lf 1441187619047702576) (lf 138001057775643) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6376054815) (lf 9076626827968315326484) (lf 6376054815) (lf 6376054815)) (lf 3383707)) (node (node (lf 59926672416805) (lf 8264925065921484406828) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311039013063) (lf 137998776008726) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443547813) (lf 936856486981173304) (lf 16443547813) (lf 16443547813)) (lf 3293511))) (node (node (node (lf 5167751181) (lf 918823944785068062) (lf 5167751181) (lf 5167751181)) (node (lf 134702859493557) (lf 138550143057966) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135043605) (lf 114358604627976) (lf 64327135043605) (lf 64327135043605)) (lf 9298240007368015970476)) (node (node (lf 118208171532423) (lf 918841539252813888) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 1080973869248528456) (lf 1548467) (lf 1548467)) (node (lf 123709622509769) (lf 1098955282677366796) (lf 123709622509769) (lf 123709622509769)) (lf 1135041811574325428)) (node (node (lf 15369347237) (lf 94568603549726) (lf 15369347237) (lf 15369347237)) (node (lf 55531042086981) (lf 118753161601032) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843423) (lf 9076626829067826954262) (lf 1843423) (lf 1843423)) (lf 3408159)) (node (node (lf 8707709974640019669132) (lf 864785691690139692) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99740291179273090748661770) (lf 1130534359360454692) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257831) (lf 1062963874422947908) (lf 15638257831) (lf 15638257831)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p27109 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c4a0d5c5fb1f1e1b340b68bfb1f1a06ac10e8f91844604ec1884f8f8e223e36036819901490b160238f6a857f0afc162831090ab215c40f8598909721544254f8b89420a1437d4f8980da02927c3c1191b393e160b280451e2f17d478b4f8387ba18a27c0c36b005e0e1a7b8c3731ee13d667ac86789eff1b1439686f49efb06c46ca4f7b83a20c427bcc02f1ead3dde1f183b69ee301047b84f7382ca17dc0ca47638ec601aa015c4af0e25009e013802f00563dca7bac5f90d6e1a727b9cd4f1b3212641b985d31ee30f9c1d04f6f841a064a7b6c1231b293dae1b685f309620eaa7b4cda508fe353a7b3c05b022e35aa7b2c009002a126c14280e69ec720343cb4f618b76185a264c5ad0d45130e26484c30a5d3d7e30b87dd10513d7610781929eb719ec7acc5ad0de93d5e1b585c908f20e1a272c14d0211138e271852309c93a7602e8e9c9eab11842704f538d8a17742db4f5188f60e1a3e7c3730f9d3d3e08880b11a9e3d3609a8cf09e970a8437f42d18be612e41d542cf859e0c141684f498dea094c34146ff82ca1bfa7a3c4cd07713d160068009020927c600481068dff17ac026819487670dd41d9429380ae0eda072c18101ca0a3e14982ff051d1be626583b2821b0c5c189831513e10426086801502111a0e37f859f0df119fe341859d0cfd3d0e224853f086d3d0629d807f1de619440f3879d90c221143ce4f3f8bd2185a79ec5e103153cee16382bb036d1246248852e9e731b1437b4f37856a0abc1884f3580fe342a799c34f05913cc606081069c8b391410c417582c600c40f181749e5f03040734f2d81c60a32795c06d01413ca6036808e8e2f1c6c3a247138e26169c38b4f2782da3c9630481aa9e470d3474847bf85f61f443df4f21854a21ac3d9c8530f653c7e1b9859f08d60e8c2a480db094d3c7623186d0908f215c4234f1b80da028a78cc16f0396009278bc29b03293c5600b85b69e2717dc1d4c36d07513c461b680510755212641f88489e1f093c1884f0d82da18142db4f0b8c2a064c35088288f4b21543d24eb3802a3aca784c1c904552f6661d825f17b11ff642987fc8d9716dc38e86cb0a5d3c1e17d87c510d21eda0bcc1631cf205e242dc85b0eab1d5440885729e0b0c5c392438586d60e123eec8550fb93c0e0b181749e0317e43144eff8e3a1b1c2974efd8b7e0f2c30b4efb87f214cc2074eeb9dd615ca77cc12f068203bc0a34ef7825e0d1404d81489d9b0ce47664ef58dda1b9c2db4ef3863a19443944ef1862e14d4777c5531ddb15d4775c35f082b205c40c87cc8823104428784148e9f01041ce474d800e1d3c3a64ee98c72101a773c5751dcb1cdc771ce33101d3b86409877790a61dda76fc5d307353b7635585e50c313b6e2e081749d730dd475c4ed98936141276bc4cb07711276247849d0a5d3b56039821d01413ace00d80a2800b150c0b04001800a00047594ed384ae0c42768c24f05953b2e0a68ecb01413b3e02080e69d9b0c5c1af4ecb8036041a764c0c102153b1e1b9816b00860092762c4610a5d3b0e2f08043073d1f6640687d89d8305340828ebf803602823c5c8570f153af636287149d7717f47584eb9899a0f7c1dc4eb781860c4275ac0c11d4b00fc14380e68f23053475247538ea61e42759c5bf0c2e39cc1c34e7b80ea028a3bece7b0ef90ed61ba83b49d630dd41db4eaf8c06182c1164e9d86ea3a72756c17d00493a5674a877c9d571a141184ea9887e3a9e3ac87828ebf1d7c3be4ea581463a8e00d81049c8f155c34384450e6e1fd672387f49d4318cc34c4e9f86d235c274ec60b076d3a6e0b681aa9d33031c0824e97818204123f8c7f11d2b21a44074e9381c2036c0124e91839208c2747c54509490eee1ba83ba9d1b39f42ba4e8b86ea182c1dd4e8982da182c0d54e8782b626d2742c8690fe120de42888369d0714fc2174e8190ae1f523ffc8690ffd1d663ac87f48f3721743cd475f8ebe39fe40785749cfb38fc4084e7b90d22162401c62707e9200640c88028eaf1d5c4004e798fb220343c74e778a9610d273ac3231cb939ce3ea8857105539c6319867a908321043574e6f8f5a214c42f486790ce21a43d44e6d839208b2735c59b0e2139a62d385ad0d31399e2cd859d0d31399630087109083219c4348840932f0d244cb48438eb2210a731c5610d0e1cca730c2d3061608d272fc16f02e20c4272ec1c903f938b63438e2c9cb71c6c19886770e61207619b881c9cb338dc1ae476b8eb21da405b475b8f9a02dc3ad876a9caf05ec19481f69cab09ac729c7c70f5721743d54e5186ee0de42974e4f88ba12fa726c05b076d392e1278e4983920ca41884e379c7e1f1a40ec24b05491f3e2ee83a08d4321543c9469f8d3e169435040a9812e38da053c0a7002602a23aec75d0f9d1e8e3ae87a28e971d2c40e85989c8b391439b4e47908a21b2722c86d0f4321143d04e43869a1d0a3cfc8690f3d390623084a69c7f217442d4e3d825e091419d835f029238ee3e28e3990d21df271bc563025e1a1c1a48737029238d6437878590321e12719c86910cd38c619481f89c5f16644148855103938b619e85610e6e0d7c715c86710d21f12714c5550ab22702686cd0b19f61aa468643638aaa15d21b0c36305d20d822bcc401085915de2bc850b0aed389e16d833706c1) (q (ReplayFast.packedGroup 6 0x21143f647e5908a1f923b4c8450ed11d9642987648fc7214c3f147ad90a61eb23b9c85d0ee51dbe42e876e8ec321743b0476390ba1d8a3f5c85d0fd51ee643487b8817f21a405f406b90d201aa3d7c8690f5d117e41f845e863f20fc18f43ff90a20ffa318c8310c61166641385988fcf20942cc47c1904616623dec8210b31146640585188f77202428c47b9900a14623b9c8070a31117e3fc845e87ff1f9c1ff431f8f820c7a17dc7bd05f51dc63dd82fa8edf1ee417d40bf8ede02fa3b2c773017d1d863b880be80d71d8403547518eca01aa003c751000d3d6e39685d71eb53d7630183b28bdf012c2f74f5180a23dca162c3c705890a4e1ba82929e7b05ac79e4f1d8e3a3c720bac5c702e93c4e0288f129dd30ddc7744ef78ac63bda3a7c3730e9d3b7e1b98ede9d73016c75c4ed580aa3b52368c71d0da1074e0b781d2880f0ddc203418b82d6062a1cec37307390e8e1b983a28c7f1c7c31f43b986ea0ee212dc17104b511b61bc846c8e631c6c398439f86e60e7a1cdc37307353d3e3038f7c9d1301747444ec386e63b0a72dc54b1cb5108e211839e9e9b0c2c18382ca9e4b0404785c199014d367623084dc84030f2c6ce41fb83f60c041004efd8c063ac275ec3690e850f9e2ec83e69c970d3c7254e4d818239323e1c14d01411e663e187989d170d4c0b04e4d858e042a6d3c4030865369615583109b4718043874da182ca083c3558f0a9b3b00d477e8e731b391be630386f8890312046cfc8110ff721743fd4d9d86d616fc7a84d8b86da362a24fceff0a5e03242364491893e12426cdc165042a064a1c3c36b070d06560b281949b230cb41884027804e36426ccc05902da0b1c7924d958bae3dfa6c5c4b3075535ae0b28f5c9a9f17ac7b44d2380e214ba678c057077532762df85e50d5618523aac7550ff52fee36285dd1f15215e2de8f3e89af18d42974027804e183c0df84d71ad606e464e82b700b22fec05780b11a4633c40a68ec11d323b547c8481f80ba3a2a26bcf4f19390ede3568614804f32746cf8d9b0bfa0dd401383bd1b2a207c1db82a11f06369a0d5c4d70355160602d8580903f367c6c88d4f0ba636641b585cf1b4217446d286230b720edc02281651b363dc402b8d23041a063c3ca8857103e362c6d385f50d8616643168da29b17367c6a785d31b32009c1e68d8b1b39353e6cf8d9b0bfa0dd401383bd1a9e367408c8d959c9a35aa6a7c3b702ca01147c38da70bea06543ca8857103e009c1de8d9f1b3617f43148d951ee2016c6b581111a9e3d947a68da51b321b0c2e4836b1d793e1e01383bd1b3e366c2fe8f7d1ad63e0e6c58f869efb0dd402d84db0771362e6cf8d9b0bfa0dd47be8026876f367c6cd85fd06ea009c1de83b71b1520ee34985991076215c40f4f678a8a129a6cacd95193a366c7b38f709efb0ef437c4f719b36009c1de8ebb1b3d0ede02e83b69dcf155c7734d9b9b3632727b7c6b70c513af62cc86b70d763dba6cdcd9b004e0f0c6cc83c71b3a3af46cf8f4d1a9e36440888f7d1ad520d642b88349d7b366c0138ebd1ee120f6428883c9edb07842e2840b1ed93af664e8d911d7a367c01383c31b323d346a781111ad53dc67b88d9c9e9b174c7a64da39cce368a083c14d020d3dc61e38c9c9e9b12647b847b790d21edc17d44d18bfa1342013c027193a3d346c88f7d80a602bc6914f6f9b4618b46d04f6982ca3dba7a6cc9d1ad604446a78d9101623d327a3c6c50e1d1e4e25987928bdf17bc21d83a88f270db42fb87930fab0a647b94027804e3272256c49b0a1112a6254851d09591e960288f7c87430dcc1d047939dae0eaa34ec59d0d3917ce294852509b9131e185822a89171e943c9427d860208aa013cd9f1e8e009c2458d6b0b0209f2245cf69004d0f9e1b9803d0fa9009e6cd8d91016233c4013827d9b3a047c2454027816233c40578d23004e16e45fd84c71b2a06c46c585f31b4e0f9c6cc85c91b4a1b1413e8d4f022235ac0a684cf0576042213ec28509361bea138c27d04e20c427becf6b1dae3c5e0b28f169d7b02c467880af1d7a348a7b6c62d0cad009e0138f479eda33c2013c0271a4602bc6c845818bfa0dd47a344958b0212542844f4787c63d1a013cebd004d3dde0a680a29edb02c46c840279ad6009c6cd8f698bfa0dd408c8f771b39009e7b480271b153d8e1b682a105a23dcc76bcf630fbd009e0138da71b2217ce0b285f3008e02bc0588d2319e23b5c3ef880d0f2e3dcc0c982950542080c7608d6a9ed336440588cf1098e3df276bc36d05a235ac75ec14d1e351f56215839e885310a420e852e89a3174c7c141ab89a214ba013cd91015e348c0138d9b1dae36747b681191ad6136c15d84e4804f06ac0138d90898f0474245c1351a9d009e6c58045015e02c40da8d2319e2009c6ce848b0bee0db402281651f12080c0c987990f861f841d584b30f2235aa245c5f706da0a5415d8f731ad61e6425987c30fc20eaa013c0b119e202bc691806d0bee01140b285fb17f6009c1f38d990916131c0c9857d84060292263c0b119e20db43ca879910ae1f0c3ea87e1070e0eac25781351d7a3da2245c2bb1e9e35aa1f3c3730ba60f9c01e839f074210a420e848b0a5e131c2be85069daf0dd42fd83e31dad06ae6c880af0162348c0d58cf09f1f05540514f8d8332) (ReplayFast.packedGroup 6 0x3d421c2c5bf070942461ec908c9d1b3a34394508f9cfa1ca2846c4211d851f6e076874c8ea700dc7d587db0ea63c0a845c565029142262dd8614a10f38ec1ae50859ce63d023c9c3c70f25420e4c3809913793b1e76381b8846700fc11950818bf21a6283fc6b30c023a8283ec6031d4141ee02383aaa0f318cc786507782d605b40db507586e60dd41f850738bce185a838c5d907ca10841cf506f8d7619f2836c6a70c2541ae20583cf070920e641c87d9070941a629a90338ab240ca833c0451ad5419619d835c87bb0f740dc4f9b9f362012831c0f10289418632d86670b6d417e29a8e590e51417619b82a306ba1ecc3e4505b82de05b4115505988960e3c1fa505781f203fc0125055889619ac2a5846109fa0e2c81d84a30af23bd2829c4e309ce1184284505188c213f4252504f834206e2119c287046541360e78230a0970dcc1bb842ca09314cc80550478cca19642db464f8dd21bbc2db46478c9e191c7174e458386026472250458b4e166c37d4e4584720d1c3488e44a087025c0a490419d2a15da81fc577016e1db63b6881aa07b04fc3e78430a07718741d683eaa07317743e783a1206f022409f50358a5214942705033829207ae74a857283cb07ac17681e4a06337f466083c31c1540be0cc822ea05b067c1674e2f9c5e1852815c635080d3ba622e84ed09092186774852e8e5714ec430872aa04f0c5411b9026a053015c27342338bbe062a117c233060e08ba779c53310b63bca813c1c303cd409680e81b4a047066416750218332407e7a6822ca03b17540c542198d2208627e5c1c11f95406e0e182391045217e23480cc8ffb1ff442f50198692159439b47a384321e8c22150178a761ca20ebc1d704cd40563668d129d57024475547b18ede1ec41515013833208b2808c79f0431403e2ef85db0e611cae328853b0e55403629d8ef2a0170fe420950098a721c9a3fec7fd0909401e0d28f32a00b19a432e85b6a0070cf439a4fe98ac23fa2400c31b0dba1c9a25fc801097d40062b183491fd13ffe34487369ffb05ec0da4ffb849e0a327fcc52508653fde2ec83a09feb1c0407482ce9fe7067c1644ff19c6e1ca27f7c529086539be18d8e6f0e4d3fb63d987809fd717741cf4fe98d0e1cda0a5c5630136052a7f3c17b05153f9623084de9fc70fe42214fe180aa00927efc6891083210439b4fdd9d4e110a7edc3490e6a3f6671a81489faf1a4439b4fd58e0e2d32737ce6f04d53f4e39b87f508853f4618581f89f9f0d34118448d891a14ba7e6c7070e693f2e0c6822c8f471e8c3fb4801900221ba7e4c7ef10c53f1e203852e90c321843f684129f4b126c3414ebf81d21c041664ddd833208aa6c8c7690f0536261a78da5046935a62fb81929a871bec37a824f1b21344e061825a821f05340298ebf021d041e029810699a7350c6698ddd0162344c7d280531b1204446b44fa59a8601b40518fa51ad13f1602a81b89dfb015c77e4fc3829a043a2e4c47f0b913c7e25782951e3d3f062f083e5084513162f084c49f7f13341dd4fbd8d92096a7ddc03d07393ee62c28504806317040184fb78bc2010c1d14ee980e23ba27dac3df1d6118ee31d81d29f6716b42ce86fa898b010c1d044c1898a13042974fa599a604447d24fb1842a36827d6c3d9084535a609a8d689eef014c7bb47cf80821f3a211c03d084535ae2f88d6a9a873eb46a145cb84c2172a7d7c5d10c513eb666980af1bb9016e02d8eba9f5717341c245cb8b9605da7d4c4010c7d3e9e029857c8f87014c3e14fa5829a36227d1c14d00a63c6a308c611070900c601881dd1e053e8601a825f02ed3e7e026829903293e763fe87ba9f371e2c415861488f700dc2e6847b04be1f6c3a981769f3301442fb8d6a88f711ec1c34f6f8bf23dba73cc5cd1e0639e41c34f97860e07f27cac01b01cd3e4e2c58456886f1ec415244318862147c21b457d8bee0144350857d03253e4633786c09f170d441664d8b809e362a7c4c5730ee620427c3c2571e393e0e0e885b69eff39cc2c64f7d856e04227b9c4a107453dc603781d28c2339cc3084f6d8ada05827b2c4f116993d8e25180e6800b001409f4f5f8a7a12927a9c5e9075216fc7af40dd81ba03327a0c5bd0c2d17262e483869e3f065476b83aa9e2703cc1d54f0184a2033276dc5fb1e8d186e12a80cc8c330904716458d8c36163430c47cf89421f3a765c40300f139861a78e609d830c2c1694e4d800e1e5a2bdc57b0a5d368e038841d1dd1353e0248d4e9b4317ac0c948698b7e185242ecf1310a73b5c7a848518d8a368a3f0c7e11e2521162ec839e907f399c78048319cd2368a3f0c7e10f32064a413c60b0771127e728849e904b17ac6d043b78b760eda3c9c0510f25208e18e8f409043003478f481d80a63b0240cc0531d951e46029879088470dcc211481780b23932406c3c510ad202e3548f6c90130dcc7a9480780a23d8a168c36d05a11f5602887d4900b058c76d4143825e050a0a4c12f029105de0b1817687070dac1c1438986d60e223e8c2d71039052e097814a828f04bc0a34145825e05120cbc165032d063e0b2818e87570db41d5419382ca064a0c8c16503211e1e3e887868ef71f443bd476d8fa21db23a8c8190ea11fe640c88168fdf20643f7477990321de2003c80d000d1f7e40687de8fdb))) (q (q (ReplayFast.packedGroup 6 0x46141b087c51c66465c53d5177813202da870c17b0e4619b419481f922ea45dc87051aba26a2bca7e9c5611fa5469e1a090bea32f3f5c59e518f861609dc0fc518d8156328a89ac72305ca05ec8c6872d226a4654147518d86520b940bd90b303f243840fd41878652061c727516b8b5216bc34c51698e0203a48b5510f8d0a4062391c74506ca1c8c3a24941869215948b490188e470da44a0816d0e4607240bd8e57033625648cb4ffd878232e26cac349231d25063918e6d05ca05ec0db86b70e81232e12782c88e47463457983690e45222e1f884508efb38cc7e647238e8a2d5c1948ffd02f60564887824f033e3f9c14486d3233a04d4071813901b2395c0fd830f1e3219046ca88cb111639444a082cd012a154429c80e9028a1df4391510f82f60ca40df910f051204d48d381faa21f05ec0df85ff1d36015418590b31cae1aec0468135221e11546988d19023a32128d4c61f0b6d469e35d8740a34b0c442968078a34717ec38851a18abe0d247e680f522d1467e1a29190a33b0ca40c380df0511465e0439196854f1ecc153518f839208ac73680910d0a463c845519b801a042a8ccc1a70459465e1948135010244b41445195826a395a695ccfd194e02ac6955193877a185a8c8c689222a463e71a90189fe703f47f9518d86ae1d128c5c4f70259062633481889c9f021c0fb44ed89da393a8c4c0ef0549461e0469174a30b08ec53d518389ee2d12880c549220146062b28ef89c5f1c0c3828e2ea2ff0cdc16d835ca2fb025c2b190bea2f70c5c3935179831a0b3a8bbc66d216545d60bd81faa2b719bc0fd5027a04e0c543cd915aa2e7060414451718e5a07fa8b7c72d051d3f5e2b08fd6a2db024405b515fa2be04fa87ac33b220521c687a8870a1870c1418590c2a2d743448b4ce35028d3afe8688ebf028d459e28e8529086945960b8912c9d574064755908a9ff3146c7fc51638e3e073418851619f9a27228afc54d164d44562b29114a2bb0234894515b8f8e0d7a3b5c76b0f053f460bd86410da63f428acc3450291455e71f8728a2ab09447245133813e44ca7e4d00d1f9243fa8a9c0df206d3e462258f90a2a30e2c82850e1865207b48704861827a0234430514f89da2d128a6c6f5051940268048b44a297036406f8024a2930b6c56951479c76050a8a2ce3b06bd450e1c58430a2831b4c796c32b1e5943fe29d865121fd44fe194830b04ea07da34ec59b0d3944f63508190a2770e341fa513986160c047c15137833606ea89ac30b06020a2a899c09d004944c656680f1133d283e3258a0ea25f10d41f28432a25b0944012512b8652392472f82530b6d43a62a2838b21d2128a894c54d027d449e0cd809f045d449601e83f49f07397c7c18310a2472b1c04b899ea24308ec11f89dea2370ce488d42f3847e0bca88fcfed054d44760bd81b8a2370cdc521511984a60c4288bc37306ea0faa88ac0950291444e2cf859b0e291e3641b878ca2230c4472f81cd0b6d443e8878a69012e2622887c095013226fa886d0871df1442e01e83a2a213006c0855107871610b2882c07303a5440e04b8563029109be1378310a203038c09f4ecd84763b3287fc07f201543f623184a2a1f701fc05b50f9839a3ea287bc1350869396619b8e58a1eb1d741ae50f38c4e1b02411c32f011a07f2179c317201a208c43282f321e31d741af50ef86a20c42876c17b21660a22875c0f50abe051a874c5290859405e3249016a1cf060c0df50e5839238c2871c6d510a9438609a82889f17093c7c541898652062486fc1c903f1437634a86970b6d40f62a6903c85530f0415450898bd6422282fc31720bd410e2aa90429ea70f047a950398bba40e27ffc3471ffd436e2de90729c8b158472250638abe418a7edc5651fb53f9e1948fe69f6301147d84e79806e39e27b4c0491ed11d960988764817f04c405f445f86e2117a3b0c1310ec11d46099875080d704cc035476382661d8a1ffc36f07fd43462b290d09f9b0d0c7e64fab806e3eaa6b4c0511ad1200629c88009ef30f347bc45c9806a172237cc3750df10b4602782d0a157176c85550a784f2429a7b9c5dd1ee5209e02e88269e7b010c79e5001a0023b8c1b150d98a6615d286bcec307ce07da86ac19f0371434e070813ea1a30d2439a50cf83323cca7e6c55d1f99433618a823f06b1191e3268646a0730e6c2a69038a197159471c8e33028e0a7439a50c99ba204646b950c78aae15ca862d0c10b6e1c741298e48a18709447f050c1833a1a5c73650bf8292364405c50bd8abe03c40a350bb89e215da85cc5590aea3b9c40786851c723c8c0488148932f0d0c4cb50b78ae642d677187349bbb0d3c6ee451987f214dc28c50b386160bfc858c17b03f13f86116823100da3f827e8c3291fa20a2a248c04109223fda857c4b70ee542b60bd81be852f0a5c10b50ab807607d40c544278836109c29742a98bd216fc79f802f105620a474087dd070e13b483d42a785520bc415350a98ac63aa40a250a781863ef26d0c0451b413dce0208f72a14b03c407989a2a147132c3894f598bae3d62850c72d213f16143a0509d80123ac284dc4210cf11d4e2e687528fc301443f05099806e1734781509780aa3c6a78ac0191e291f862fb87e09f4317347d05095807606e2849c0d702ed3c4e35087dd1e26) (ReplayFast.packedGroup 6 0x5f40dc4eab9c7238cc7554e6f8dba14e406b8e6ea0b7092c16b905aa40705f404581faa403166c34d51ff81e63c82092c0ab024939361b68e4ca3f738e4719908b203202448fd51fd812e418a8fdc685046947e63628710a3ef17f42db51f5807606d28f9c0090149465e1a891968f5b1b1482287108ee31eb43b851ef83323982726c0511c9a35a280fc34f03320b8c8f7878510de434480c87010d0a407a8f7c2e3069215948458147012203a48f78ddca3e30d043d78e390546050c0c68091045547be18590cea3cf1194231825aa3c70cdc866463b844218ea7a6c1991e9a408c0a68ddca37b06341514f2186861c1c7908fcca33738e47198ebf06163aaa8c6c5d503f5450e2259142a2db0cdc1ae4eab86923aaa875c34121d545861a18fe8a293031c12d505b86b2394c1344fd98f5a1e0267bc37906e6128a0d4cad30e0e2d2a0a2c145065a1c6c8de91610a9e05841a98e5f0352093c1708ff3219e0c448b9815101ee073c72880248eb70cf47f4472399ee463469341a9835245843a44665a3ca466c04742738eb60d820d4c145065a1c6c8de916102c20d4c72f854f0e4606a48da87310cca1964359912720b609cc09f80df01b225647ec4273826a09ca82dc3530616094411891e30022479a139c3110522073c0c0808e835345840a29123237a0cb438d816106a6397c2a787230dd21bbc579905b12b20d8486e87cb0ed209cc09f827903523e0a139c145065a1c6c8de916102c20d4c72f86ef0dd24374378807b22da3e0c1398277229247b631381bea2db06748b6822ea3d7181434c516182b245845a989d101522cf2840d0810379452628491491b8547a60ce81b4a3cf05547289132a3cb004c004808ea34b15941a48146a3070cb437885470e61432e1a490caa1170d2484551618e7605128a4d183161d448e8a48af2a1cf0d7471d9180964b194459250c3875a0fca84bc1cf01063b2a0a2c1450e89416e11f8a2c828b0da40a249c981e603bc4e450098d0a02441174fed89fa1184747c38b1d1d3f660129133039e469256fcadf15c93d262eb867a95bf3f2456f4145828a1d12676c8710e6d06a66c680df01b244cc826822f035200920a2c1450e8246f41a6815919da1adc0cc81bc99db093c5fe8cec9b1b05bc0b6822c99db0664817822d039e028a5fec1a5200e014c117414596ae05143a0479d9b8a36340f18cf6853f3fb41514145a37a25640a2829f0f3a05c412990e68f3b0cac8de834d053e1adc4ac828b02d6439c88c821f03790a7e0ac832b12b21c8c51691bd069a1e740b8830b04a608c41168055033a3c6c73d9101053e2c9c2a69061086610d422586bf098a06fa14fc31d201a3f2442c8ac7053e26fa3cec32b12b21c8c51691bd069a3cb47bd828d0516037c06c813502d6060c8f181cf004a066c0de86bb0c4e1afc1d08431164e01fc3288d0a828b056419589590e4628b418e91bd069a1b4c0a286850d2e1a545fe879d22021bcc37590dd1e2a3c6c82d4bfd933e448c566d019069215947ec479d93a20a7c566414582b20cac3918a2d237a0d340a2830b04f208c4116900900aa3a643ce8ba322023d242eb8d0719c6044c6764ba38462425c116479d861608c4116805504a205c44ac86410ca22c9c2a691531f52430c3ce414582b20cac4ac8723145a46f41a68f7b22e6051407180d9027204d411981e922c22e8c2da85a30de92e8e1958f7b004a073c18891e30bae30945d181dd17f945864ac86410ca22c9c3ce801d22bf028c82d479d804a073c20191e30e4b177421a41e9833606d20a2c32b0e4628b4804828902e605ac8db91bd069a3dec369831d23c605140e087250f3a07a2804c07b00fe457a0a2d1bd069a0cac7bd91b7051205ac8f181cf22e61b4c3918159145a0c743208651164e153409f91e50b6e1bac0a28acd90b240220a2c6c70d8a05ac56680250146033411780e9035e1b0420c8eff0aa2274471c829f22460512566ce33033608bc048879100ae06f4313850909c62b348b0899e959b38e414f90631599479630f819d0379478e1959119045a06742db51e18bb619ea8efc19d045d477634287329ef71c7c7bd4f33843a3cca8edc349203238d4881510f88c213f42a2838b09450a7e719910f068204bc71c8e3321160a7c04887b7038208c28ecc0fd01ee00928ebc34122050a7e1a1856521a20a7c0a351d58c4a115a873c6b721ce437288cc71d22313b162a28ec48c7701cc31d51d3994a34a40558cfaa2a715341959152a3a318840db51cf88c212ac25384fd07cd4736234852ea2e70cac06f9172a3970a7409351c9862a0d7a8e3c0e9031a0b228e2c6f11e59470e3c087770251470636980cf1dd146fe07984bea37b1c8c53d8a2d1c8a2cf28ddc8590e4d3afe2b283491c7238cc75f51b78512177c146449f82a2127a7f9c3511fe543be12790eea24344848db8a4ea3731e043bb81248fdf1fbc20951b58a9646d28dbc23b047228028dac66b0e6146ce0c682caa3630cf41af51af8ad2055a8d6ce3706bd08661a38099043146ae2a2842ca32f15a40808156a30b181c38851358c121c4214bc77f0f061dbc3d08296a237441418850e18a56148425247238e460ca42a790e10e6219b488d50e182f61c8c19490e10e5a437a870d0e1223744d43a450e1a356438416a82e12236)) (q (ReplayFast.packedGroup 6 0x302462e8be185364be25eec30f061208b45f08bdd18220a7425c8a450d122b3a5f0c29b17c22fbc522820f17bd2f8614d84b915a124561878309045a0c341648c19180a2f846178c39054212e497a47a582d60c3418482c9037a17548d1871f0e3a4b9c2db81bd0f4a0dd4186830905924bf448a92ff26022e2c63083c318a54c0647d829b05422f8297fcb6f18120f0c60352fd8c4e23ce38d85890e811e96186830905921e945b98be1023230ca3d2c5270a560dd427387a517ba30246068c1509620a7447947a586ea4bec97e8bf317d21e945f252fd853223ea48ac5270a560dd4273830d06120b2447689150e0e30f460a829917e54bee97d8b8118ae0f0c62452fba5f62ddc1e38c40a5f70efc1e68b7aa3471c748d152f7a5ee318a976cc0518724bb46b552f9841e291297bc3cb18894bd61078a40a5e71c6c3a152f1889a1c5a975c71f25d54bbe40e8bb0a5db30bc0288c04a5d7180c35152e98c021a8a973c71f0e3a05ac1b985e10b6d4b9663a8c9d18994b8e1db8f4118ed4b862f485eb18111f8610787e0a5bf16fc2de8c50a5bb077c78152db8026101a679c1df19e54af632492bca5b316fc1e08f3ea5af17e430281b8a5ab17ac30b52d38a62431a968c6891dcd4b3e18e864b2579470e0778ef905b2470a788c02f0b8a0e1a0bcc5cd02f1122e028820f1ad6122c12348398bee3c42405c40b006620e4405526984c2380a438c87120052c762ab92692005147e294851f0945287e50f865116394b362b38fe4a16b155c85a4ee98a8a128a0bcc17907111d5629885530eaa3ba2965c0ef068209ea964c543027d390629e84fb1c81135e38f84d6a3ff092c8ff424184824722963c68706c61abc4218814a37f46fc7e652c5a4ae1f32961c5fd07653ea632f8fa8a58319c437687309fbb026c7ee47fd90021b743fe50a18d7a42827ebc3471fad482e12c920aa57f00b401350b9869242e27f0cd8d1fc14af629a8e8ca5770cac8a5916505213b962ab8ee50ae54ae62788a26a56f0a2c3e78288a56b0c743935033812a40ca959c33b2179456604a9158a563474c05780ad18fd49be9378574a4cf182c2db4d2ba4ce374266cc3491dcd32066958c81190e02c466c510b8856442a933d2671a6d4abe6fb928f996a4a3c6654c81815a02bc64052ad8a52147c25352ab865a1cc2934d26910dd42d685a8574a553155c80152a780fe1caa952c557067a3bb2951c01b001a023a949c16b25254a862a78730a53f3edc1f7529d867a3b9a94dce8903794406195910081bb119406e529980ce04aa94bc3cf1bf54a5633691829c2b155c2ba478d8f1a1952703c71109cd37de6fb8e0707863852949c16f03f14a466fb8cb5251f0f0465d4df787920f3c6fb51b1862e46c2685c1df03ba342a946c0b11a092e7e5cf80b117014a2e30f8e9aa51317442ea828a93030c5c18a8980a50f1c1c578528586960d34744518f8652463a941c3690e894a06196864f0e6142de2ab90b6a4ff152c216527d86564594146828b02d6452a93dc54d085949d60b59274a4f308fc11d88a081bb094406e52778b4616c43404b0d86760d7a249c4f109f22c32246c493091944461949110a4eb05b40da52739c12385c1e48cbea4e317641cd510b8bb2442a937ce95028d09ee2ac81eb028d09be13d826ea4db053406649738bba1bd24b6c96d12e52c2627a84f9161149ae0298055119526ee29a8533137544b61958e5f225a0c42934c7f90ae9499e0578cbe92e725cc11c8982a35b0c5c8d6917aa4cb13d44e3496d847e08ec4b652639bb633f667e81e31b2549862ba8e950291497e27a8aeea0670d14819525d9a6602bc655525ba4a6329c08e8d56a29b46dc8a652599aea329c0888d56a4af1fe42bb525589e213d45a152539b86328c08f8d52a4a313e403383d2a49f154c25d524d89e22bc2884c01322111cae328831d0e55492e2d985a10df5490e9218156a2d31b4c8b45131834206f24e4c9c9226146261a09188a493177c37b52478bbe1bf2922c5db0315490e06383109c9f05f472752418a921292063c2c1018d337e63f8d09023e337a8f9c00b23e548fe00580090145031e06391b38d9a096a790c561013246ca07ac0f51e414576197915ca3e303bc8f850d38a920cbc04390d2a47b016474c5115868e4452753cea71fc548ee2b48f54a3370d3c8cd51b98686159407791b9028d48e621584a884d70c4c135523786ae058291ac03f03ed48ce189831513d548c618b87289f2b1dfc0678f94a45f119c297522d840a0a8a365c6070d9548ae06b8ee8a3131e043d99188a45319bc411518984960b648c451b38d223f8a264c5a7099145a6067826a9f2b1eac1354e7180163e525aac087027d2ca61a7819906921594867916905952c967388633240128be3bf87830ede1e8412491b3042d283e5078b29145e19345aa4a0f964a19245074b25964a28aa8afc01d002e457a913c685241948961988310a44705fc0fd52218bba1bea8d4c6232351487e0fb86330bb619e2050c01d002e028290ec075080d486e00d80150149486616b8358a42f1514297841d0955485632081faa4271b2437b52118d9e11a412d50e78692439a907c199069e3652906c199069e39b2676c33d19d9482e23586d0a0bb092c82e520985ce06da82ec2d720b9481e1228e2ca40b) (ReplayFast.packedGroup 6 0x3104076cc05189d010e0218f3c817f31a462a8efd176d010e021830f06062f8205ec5bb0b7a31dc635909118bd01f66108d6b182101ae165871d0e361f0c02282cb1776139403e8d6b1a9e17ac0ca82951b42080c05e80bf00d631e45e092eb18be20747898bf0817f01141658bbb09ca01f405888291ad6353c6d08203189e2ecc5cc806d017e3d2c5f1805325d615f462040bf989e1c7c9748c5280d701141658bbb09ca01f405e882f016220ac740882d25be36841028d4f0bd6065419f816505aa0dac01783851f0217242398f57026208ec11c806b10aa093436186d50db202fc1fe874d01da1d8421b40bf8dfa0c7c17d406b85962eec272807d017a00bc4158e811eae011496f8f8108e611f42e4838506d602c44238da1040a35ac6a785eb032a059416a859307f618c437e86430f6a1b8c12582a51e9604a43ba806b017e1d32152cbbb1b420b2c272807d040a0b542f58045032a0cfc017824b06d602c44158d6b1a9e059415280ed1e261d343b187f308821c6c5a046fd8ef21d443ed81288c630fec3f78630817b4b7c96a407d8bd601140b28c1b0b7e183461486170b7e00bc1b5882b1d020e147c085c908de2f2c01f828101ce02f43a6807d026a2e52306c71d0e361f0a272cbbb05961c7c296871d0a4e148438d816b06e6178430684e50dfa1b2c61590db0f8630a237ec4e50bd630745dc86fd18512ee638d85bd101a185461086a50e82161460f46fd8bc21c7438d82830dfa128424b8bcb023e3082272d2e70bd601140ca829510521f745dc8c270c06180460e8c2b1e960b145ef8c2109ca2ebc0558c1f1f822e525dccfb1175e20a43ee85e106e617ac0228195052a3684101871f0a5a149c290816b103a2f7c7a580f3185641ec3658c1c919f015c052460d808a35ac3068c690c1a2eec97382cb0e3a1c6c30080b118da233c5f590db173e2ee48559249174d2ee638e871b249231da5cfc5e10e3e1c6c141817b18ee2e9c2158680919f2eec2f58045032a353c30692e70c02233c6d0820318da3d2c14a88290fba20e42578be7021e2eda467d2e70c0631523e1c283249118360228d6b1776353c9738da1040617ac306882901622efc3018601119e2ed46308b9b1e9601b43e18be4919f4b9c5dd85eb1a9e01146b5860d105202c45df86010fba065414a8839119e2e7c7e0870717512e7e6a78c73173e2ee47a5806d1f4e2fa2467c839095e17ac6c5811f058a2fcc5ed88cf17852efe3ee85e1177e2e947e08fad00da31bc62e857d1b16014c5f7460d808a35ac97385e100860dcc5dd82cb03661c7c296871d0a4e148438d816b17d6183430086cb18ea3174838842118de1a04406911d249231e2306cbeb008a35ac973860d0c062f72306d2e70c1a424463a4beb8d5a42225eed2e71b42080c30686b90d3d2eee16581b31706308c5ee80af17752f7616581b31706308c5ee80b11f462e825eec2cb03662e0c6118bdd01622e825eec2cb03662e0c5ee8bea9f870a0479e4ed786d21c5a602c71f061e0c243018efd04561a8a5f0cfc120e207f25eec11117af04d45eb44e58fba20e425784e4919f014c0608fc28fc311bc79747939d66041a165c1bd0f26149c184830d0a5605ac2ea8b5d0fc2187c2fd82cb119e1c6c3a0874302ba0422476c71b11e61d042c58c628fc305ac2ea8b5d17ba30143c9871f0e3a4b9c2db87e111da0ef48fb8c5491db1c74476870f099e30da476cc0906120c341658c61053623b40918c5707d231523f0ced7078641ac3f08be10c4e24825f0cbe10a4e14ac38388cf129d2f86186830917c1233e47984dc8fc30c3c1848c2b182a2484313916b045a31ec10787e10d0e233a835ced707861c743878711095e133c14a906b25df214c41c4ed78e3a301c2fb92ef18a61c3c38884af099e0a5497d8f511dae41ea977cc0706120c34380829b17c30b2c47d4bdda5de30143c9816b170617545f092e717b92f865b78b71061e0c2418685fb0bf20b2c5c5822d17c22e1a5eecb5d16f62dbc38f871d0b6e2f745c58f1f25f6133c3874f1f8bee014438e870f1e3e1c425eecb7b16e22dbc38f8309061a1c0414d82cb25ea23b497e862717b94bd61de8b7d23ef1afc3144b5d8e3e1c741ba91f6826304c40998b5d02ca001a976c3750d9541b608f8bc897ab048c08e8bd4a0d7048c6064c378246315a5e8c11d17a130163c98309061a2dcc60292f5185a4bb4617906b05964b9c3018c390bfa30d42f1804520da4b9c3018c390bfa30d42f18c3121221e9461b52eda5ea30b49738b73074a4bbc61a861f0bf617e460c8c3d25da1e5c3ef82c511e630ca97ac1bd16e64bd461783c3180a0c3c184816b0baa306497c861f0c4217e41168c39041e1f8452cc68714b14be660c8c050e3e0c3c38e83090b6e4bfc1168c39041e4be43f052ff8d6e45aa97ec30f06121a1410787e1045a4be645e86870c4e258297ac71f0e3a05ac1ba92ef186a17548fb52ef8c1e06f2836c8290d42064c7d8820325dd41ae38e84db0c0e1c3a789c5eb008a3c4c4144029805216ec8354bed822e2fb2608cc57189231bc30192e697bb1a645c34915822e2faa3d2c5bb20d91e4e18683090592149c29581bd23461e9430f85f90bfa139c48a8b8b187a30545f98c610f2623cc639491586120c34164891517ba0c3c184822d183a)))) (q (q (ReplayFast.packedGroup 6 0x2e2c257807c800300ac0d78047170606445bb85bf017a17a45b8836d0bb6177c0c28183170a2e24971882b1d0217245b58001075612bc0768b6d05a201f45c540ed9d0217245b5884701da03045c580e70d8611bc3708383070e190c0018854800317a402780010fc22db20c8c04716fa010e01581ad06060c341f28042817b00ac0d78047170606b4181830d077a0f041e28b7716fa2e04021c4c5092e12641468042808f011c01581af184606b461a80b1023a2f5c5d0404780561c7c38e85e90792011c1b985e11e1a02f438f871b1ec2163435281911dba31a484d8c7483231c7c38d8c252136307a05ec0bd0056011c9738609034606840ce871f0e3a17841b98f0d079217a441487dd20f612bc0c88c2b184e0b442f78bdf021e2eba0c8c3c90bd220a43ee907b095e048c08e8117016202bc0c8824d17d23f045f3424da212042c05280c1175506465c68ec9171d02f6015804725ce182438f871d0bc20dcc78683c9035a306461c8c3d0d56163441487dd058a30cc6188fc101622e5a023c3c90bd200ac0d680bd008e30646168c3b055206440c0817b026221a435288ec826300bc4158e81070a102405880af172e3ca45d84047817a0f242f48047026200bc15482c716ca047412642c783220a1c154802f079217a4023811d16b6093696c8f53105620a474087dd040a0e1483d853708ba12141fc855b1f39064638e871b249104c605e8c510246047408b8c49179e2f8c24d8eb481db1c7430482c70e3102f61e485e9008e00ac0d680bd1e8220a43ee907b075212bc616871f023a045c5e78be3102e01640608f310216041c7a681a117661a8c21d8c4e817b00ac0d680bd079206bc01782a9040a0e142e4847310ae20a41e485e9008e1f741d483f920f6156c257853708de16f41b6807d01da045c0c887bb0eae093427686c3026109366108fb9183d04c605880af026106465b18fb916c104c61fc87b90ee61fa440787f3082615c47f186410d5a1a14316874b12b6254c48d844f0d8103b65af8c3d0a320b443bd812880fb1c7403e40bd879217a4842407d8c121c3a015c2cb177600ac6018b6f01da301c1e7807d25c230241548c0d026220ac74080bc82631c6c4348c0b0d4a427a05ec02b17762dbc0768c07079e0b2c601860d017a304a03ec3cf026230343068c1300fa305486d882b1d0202f203ec71d00f904c61ba83cf0e3e14b4293852102d604c460a86cb0bb6177c6078c130d5a3dfc7bc4131879e16fc017871d0e36179c839820110562f247408281040a3d5c2379247182502f62e48bc9026a02f2076c02b18062dbc0768c0d01622e4c09a906c81db178460583e5084602f60588b9280d71c7c351402b977617ac03582cb16e202f441486a103220a543ee882b0c1a2e242de8131170200ac5bd824d077a0f2c5bb8b7d211a03b2126cb89052a0a945c586c306ea2e0474081650e3e1c74290871b0a5605ac12692e70b6e2ddc25185db06d611e45c288551692190c1c1424d852a0a945c58b71061e0c24301822d170e093410783ad14b50a9638e9184805701441e28f6b107200ac5c54131977601ac16585eb16e202f441486a11a9e2da40c8829502622e2c7a5879116d909365b8830f061208b45c3820f0e0e29da0c8c1911ea2080c1078b7b25d62e1a098c131052a0aec37f8b6c82631c748518e6516f63e645c340bf8e3e1c6c35286ad16fa426c5c240bd80d602f45bb85e1177617ac38f871b017e3d842c68b850d4a19e42108b7c817f01ac05e8b7705962dc45dd85eb077a02fc30985bd0c1a2e2205fc6ad16fa42345c240bd80d62dc45dd85eb0b7e4b6430b861316f60ef43558c05170d01f630384cb0e1d01ae165860d177601ac350882900fa0f2405e80bf17d602c42f5871f0e364b7c30a86a50262436c5d3824d18ed04c65dd806b0d4220a403e83c90bd618543528045059602f405f882517d61e5c05887df107212bc09882a50e26180417092e521562e92152c71f0e36334c5d4824d83ea4782098c71f0d323c7c63d40bfa5b2306a05ecbbb00fa0f2403586a1105217ac165860d017a2ee461440bd85962eec03586a1105201f41e4860d01622fac05e880d174e2e7c8558c76817b2eec1658f3f0b7a31c45cf804318d501f603586a110521e547408bbb0bd60b2c38e871b017e04c412687c325ce02f403e413182620936306824d183630847bc8c28849b4b7c2f592d50c260f441e786ab182108162df83cf1f0104c638e871b02621f0c05e41318e3a1c6c3e185eb040a03b409883d9183908168c9908c826303b41de83d917d6316a076c5e1061e0c0c290852b098a108c25381fd1f8502fe03586a110522eec2f582cb0c1a02fc97380bd00fa010c1f282e5040901f660f8c550c0601f463440bf8596183403586a110522eec96f80bf01da0f3c62240ed8bd618543528045183e31544128beb18d241f463340bf8596183403586a110521e547408bbb0bd61c7c38d80bf077a0f7c60e8c4101622fac01783851736316c20485db03ea1a0205fd2df017e0f3c7c0846f0b0e142205fd2df183631046028c4f00fb1aac309406b808a2eec165806b077a0f441e783c900fa04c417280bf183631046b580ec817f01141028c1f1a9e35ac05f42059d864bc497941318262306c0218c1e8263353c6b580bf0086) (q (ReplayFast.packedGroup 6 0x1f86497890b0a664a723efc3431dcd1f768b5837706e61f74359927a8fbb1ae48b546118b7e00dc30847db867609023cbc5af0b421e5c33e458d8b1a258c45a864d12611f0e19c835e8f77090c35747b5800207e23ccc001061e0c0c0fc47978a9619ea3c6c54919ed1dee08e8d4c8ef30c5c7754775a56638ec832477186723bba3b1c56d246d1d861ba83730ec240c41e083c9879232ca3b0c37506e637d42108e0a8ea315c43f6881483d713c40f592b284f713c4078827a8dfb0ef437e4415882a0d723a6c5350a6624c23a5c5550ab222123a3c0d723851c662a68e508dff0dcc1bc854509551bf628480288dc704b43bb87c906b91b8616e835c8b930ddc1b9866f0b911b563b882668d9719b486f46a786e60de49204655866604fa321c37306f21bc42a384aa8c63151c25246178e36153c7284615a1663f9a306c31722fd17be19e90b68b93153404684348b3303a40888157012202d22c9cee30add0ede2c983b70b1616a42cc85a106ea0dcc1f686288b330dcc1ba85930b160faa2c9c029124116362c689290ca222b22c6c6490c9622a22c1c349012e3f4a2bec56709bd156e6e78d8f03c633e228cc34d1e110b2e0f182ca89db006400f8f8e886f17c47cf440b83ba3442165c40b115100a61b98375005211f416586bf06e60dd4014843708f912666cf848288fb37dc1e383d1079a37e2014c2cb00521afc23e849889cb171401b81df0f1a4b7223ec37506e611f421cc3bf078a32da165c2cb087105e601b817889330dd41b9928e80530dcc1ba83bd0b52168401492910c52332a24bc47f04ca2382014c5a10b520ef41ba8029077e0f2c3148cbc80530ef41b98cb5059600a422b447d996211ce1e58cbc887332fc1ba83731bf60f0c70443838ab20d04937402987060dd41b9858b005110de1de83fd8b52168431442cb85960dd41b983fc88430f3c7fe43fd99660efc65c42cb879a0b2a1fdc09721150ede1ba8373089e0ea631383ea870b0cf41ae43838afe160c728431f8aaa24ea17dc4f1129d0b4627a894885970dd41b983c71be90b1e2259116858b342401381dd1ba10ac61588da4855318cc31b8230851b170430a424d863a192c29a8728840312947f584a6832f171c96e41918c66480433c4185806e0e1a0c1cc5d18f612c46374165983a30ac2588c208263162476b410f8ada1d02076c71b0e8102fe41b8654817b12c460a407d88721ee2035c71d0c120ae4388404f8e360da42c5874680971c6c84f40438d221a2457f403396fa0f1c631402f96fa0f2462a402b82ca3932014cc4518c60efc62a400382ca1b0c15085990f32065a000c02b00060ef474e8003000200ac0d78b7b18b20f441e78c5518ae010c620400380520004001802b183a02c45cd81ad185e04d45e8402982d600ac0198183030a177c2ed860b00d6013c00181ad035e1484295804b184630646148c25183e01f40148eb9094600ba03ec71f0d4a1a9c34c8c26809705ac0158033030606140bf85df0bb60174305806b009e000c0d681af0e3e012c05f80bd00f902fe01581af035a000c0b580330bb6177c027806b0c1601740c281830096245461a407d817e01f45f640bf8262163203ec029022e2fc2014c58d10563a042e48029022e2f1409a8b8e809701f46328c6b18ce012c3568bd30b1a39cc2e4407d8e3e14842958eb9094601f401780bd8d4a1ab4355869918e901f603e8c34805f00bc03e8c3b18663dfc7ab407d9e5e2f52035c04f0006000401581ad18823114616860b022e048c5f18eb91891013e0018001005606b40b585e1006630bc62a8043186d012e290852b01823efc7b140338e3e1c741ba92668007000401581ad035e1c7c38e816b17062dec1ba860b00ba4b9c2db85b90bb6177c0bf8185170a00cc0014047906a438c32940339f6a2df2001cb7317122dc4356858d10563a045bb836b0c162e0423c8f5716fa0e0c001803308122d9c0258b870bca011a025c71f0d721a62023c6850c5a21543618b8b008e366408d8b6c808f0c3c1848f290461000601581af0e3e1c74293852b074a011c5c18b710bd202f40008b81009620a43ee8d8b16da013c5bb83730bc24b9c786819d034218245c384dd00f9013e027802b008e00045c080bd035e2e0c2f48b71009620a43ee8d8b16da01641d285210a5605ac1bd820107e22dac01f806b0bb6177c5c28b89094611e405f8b0680d7011c01581af170617a40008b8104022dac01f8b7d074a0dec1f885bf009e02f45b8804b10521f746c58b6d00b220ac740836d0e3e1c740b5806b170a02fc48c89171e1a16dc5c381a10c1218b455c8e2f171502fe5c08b830bd22dc402588290fba362c5b6820116d603045be83a506f60fc42df86b9170e17bc4058b6916ce01b4490802480d71af438f871b23c219e40fa840916ce00cc1c2404f808e00ac0d78b8316e21c7c35286ab23d62e1a025cf3f25b216342dc80bf16ed000605e802b035e011c5c185e916e22df400087df105e0edc7a08b8521422e22000c16b0e3a1c7c000802b008e06bc5c180bd009e2db402580ed0b6e008c00f80591eee042c5b481990bde01ac5c340ed833a06843028b8700fb17bc0878b68809717a438f871d095e0eac0258b6900fa16dc0d0879080fb007c7bb404f817a00ac0d78047170617a402782d10756) (ReplayFast.packedGroup 6 0x13a400c878d05a1012e12286b080330044274801905a2038c3534019809600442d085b305f61bdc00c86170ad210bc47388991c720c4c3e29064876f15b43a240238ada1d22008c0110046242a1d4c75d0c190dde19e85570a6a1de2011c37712d61c6c1998023129214c4863880f103638cc3ae83a906260c5447388b3076e389c47d8e4b11a63f5c49d43b7848a08ec4b088d302f61b2a1d4c37712d6008c4a48531218e206c3ae871b067a155c775835d047608fc00c82db11a622cc72588fa86ef0cf42ab87dd0a6a0c5c8638eeb103608ec11f875d11a622cc306920d11f5008e19e80230032239c18992c506b9012e008890a8047038c321401f86261b8200cc01112160b74473401182b200443ee8019003e012c0ac802306ed0de61a490bd09e241021bbc9611132467c4694375847a0d1c7ef43738aae3ffa174c34725a1074e1a68e6c8097028c791402981de0e0a011c73b00460edc4ac81590e9615d44078e391c6600443ee8019003e028c7918029110a4454462402987f63f5c43c402380220edc4ac85c90e9900461d483b70e760de419283a90a9e004439882e9009616bc00f83730052008c0e943738752185c1db815906e900a62d085b30696350a011c3a90a9e00441bb8373086a185c1db87dd0032056478d902f06e9004601483a90c2e153c1db82e9064a012c3ee85af0046004400f8425027e056427680e706ca0dd41278311205e074a1bac95906ea13a42bb880f1c7210be49d83fb11310ea61db882f05d200a437e8921089624ec459892f1f9225aa1bcc45500510ba617483a9009615247288011003e023c0ac9101076e00a42d085b306e60de4228856b09fa1bdc251442d869242f21d4c2e900520edc39d845486eb16a42d9871106e90ba601483b70752115c17481590096152472883b706ee0dcc1bc856b09fa414425181350e5a39da174c3a902b215241db89590b5e16841bb83730cf610d409a86ff0d4e1b4c274842f20a215dc40788111c7238fc24b8535085a1c9c43a88ab05d2410a24bc89f127e47f44a8442f80520edc22b43a982b200a41db89590e76112c24b84e9085e0ea224bc73b0a9216842d9837306f2128c25280e30ded10be2bb88111c7e10b444f83c1127d10b62a4837706e60de429a831d256a1ca4369864121ee12aa1d4c875114e22ac1a484f920850dd61ba802300320414271856a863f0da40df42cb812a41a2014c8b305960c7c4b083a909d200a439d837706e649ec32083b712b220344b543fda11e15da1d4c37506e60ea21e0c34920850c7e014804b0e3200a4352831f00f615441b983770a3610b41e0813507fa009c2d785a10cf610bc24b872d0dfd125e925824306e6125c6e5442f8b5e168433d82e5051e190c7ad43fd8d4a16bc2d0867b0c820edc4ac801102e6062c32183fd10221e6c12181e487fb15c4298894887831a94014831f05960edc4ac84f506e60bec4a4813520a10b2e49082cb0b5216843148760863f0ddc1b9842f0f2e10c2165c02906ee0dcc93d82cb0d761d82165c3b712b200a439d837706e6229c49185570a6a0c7493d86411d190b1e29a8574805300a418f83751c1a0dcc6ff82cb19860f0c163431f863e16bc2d0906e863f16bc2d0831f0d021cec33e431f80520b2c1ba83731c1a37fc71083c1058f24344538011003e023c79a4029859600a4163873b0ec21482163c029058e1632014c2cb076e25641fe873b105200a4274831e87fb0b2c1fe4521914e24343268918863f25ac49788b3063e3bca165c2cb06e60dd41f641e383c607746e942cb89d2004400f808f076e25642bb880f1c7216bc2d082cb0cfa22cc290807f125d14863ee8d0d19f631fc057815921162242165c627058d0ac610e82b0858f1f742d785a10d821cec340404b8ca20b2c3ee83b712b219443f6804b00520c24290837306ee10b4163871b1222248c29a8641114e0c7439488591c663f5c45e830f0fde08c2163c627058d1fb6290871b0b5e168433d904b0fd9194602580290e360edc4ac86510fe620dc02590748fe7229c40b89228ca31fbc18783090fba08c441b804b00521c6c35e881d104a20e416387f310d2194472288d690d322a4451885787f2211e1a3869101323f4a328c6511c8a230241cc8a71222391445e48378d7e1c6c417c3b70e81205e2ab92cf1231012e40b804b0d7e0da4416c001037d20a648688a70ca2248a412c7dd061e0c241188c75177a309421d8213118920761ba8c5b06ea00045fc8bb50fba31741878309046230740ef82131145205e27485210e360edc4ac87dd06ea0ddc1b982cb085a19046348c550fde2edc21d893f115620362ab880c8fdf006400f87ee901b14d418e885b0e510b2e38d85af0b421a046338011003e023c0008373004e31141658b9c9017000401381df183d1fce49f89250ca222aa3f6c5af0e361684340858d18cd1ed618787b48fd331a421d8bb68fbb1f743f0c959076f16241db47dd8fba1fa43f0874c8fd31f7440586850aae4a7477385750fe623fc3f6880f0fd2465c74280911fc62402405c7dd22d61a1439d874d1dce0d240ac88988fc345ac39d87dd0d0a1f8224bcdd7092e35523f9d29d19b221f23f7c15901451fb619e834311d51fa6342880f102238cc74287370e660bd419e88ff120624041fc90af0879))) (q (q (ReplayFast.packedGroup 6 0x21e6225910690eb056444a915f126e0b4446841dd9b2e37140ee8d0690d319e49494865849639ba402c56506760b74189816d02de007c87388050f8a23f446a834f23f5212e19e884b1001216e033918a909721943ae801e90731c6c1998e5e905316ac00b8eb109c5205e1a7816d02de47ea319c34b064a397a308c34f039208c4197831104aa095c2128081010e00922f4c5fd19e1175e0cc8ed088f7474c9588c850162335a01cc817069a392401c90b28117022c64c8d7b023a352a045c08b1922045c6ad408b822604446544039905e0d3440b83211cbe00e40fa828f0bae022c32e85e881170d341908039105e07d4147872d039244642eb88170c2215b441b863322aa17ac04586f508de00f441481d50cf2169431a90ad1f5e0ef478d814d02aa1154246847b004e39e46b08111196511ee2b68455004e36146bd8d4b08f63602319c1f5051e175c39686330d66023433c48378462179c1154611905e00e4308883703ea45ba41bc34d102e42cc7244611869a205c72490b3105e0d340e48817007245540fa828f0bae20dc04586630bd64b5c3084837807220bc0fa828f0bae20dc1a688170392455433c8633010e17aa41bc73f028920be0e48e56905b19dc3a048299e4601540e940398392205c190834d007244fc1884039839200e40bd8e30904b10e46584039904a0d340e48039102e45542f586b31ccd20961a6881703920c8488c803922aa17ac0fa86330c22149c2fc81b6902f0c841868001051204d4190830d00020a2c38e871b102e440437a481d84623634309481786420c34944882c901b421c0a3480b8cee208a402c33b047645148ac47fd83a23ea23f9c4ef0aed1fbe11d91768fdb0fec74a83628fc313c42b947dd88d203e427047d38036005400847b58ab245623cbc3171fe20d7a3c6c3330a9e038481b47798aae14c442d88008ec30cf400f4425839208ac72e842503ed1d4e7ee8ef683e707bc0f983108d9b17ec366835a8e9b172c361878910961c2214cc29d053236ba14dcd77053635b23a5c40301491c66319860306b51bfe29885728dfb025c1fc90a88dc3159c6ce46ab807a442c1d185dd0e6101c631a8071080d0046008927c8d4f004495d469b8022444233dc0112501194600891648c9f004489646438022452a30bc01123b1184e00891328c230044895460580223e0a2ffc011227117ae0088fe08bd3004486245e7802241e22e4c0112009171e00890dc8b7b004482b45b78022411a2d9c01120a916be00890608b430044327458d80223a4a2b8c0111e31149e0088f0c87fb004477a435b802216da012c01100490c2675885a5080d0aee2f385bd0c250a3629a83fc808714e43fe402f805e010a0c2c01124ea46a2017c71b005e061431181918e86057c3a041858022000438f871d24ea16dc098c5ff036902f616d90e680d700040358bf51802098c5e3406b97b209841328bcc809f173c35d867a808720b4017c02f06d2162c38b4033800206e2018cf0706b500be60f804f0066000405e81310062009c632802f008620ac3c58805005a2df2021cc6718aa1ab42f4828c806304c4035871f0e3617641f3867b0d021acc632801100861a94000871d005e229450390610372178c0ce828d13b620ac348878b00622e92098c00102620f9c01381dd1739060e30282270d4502f601980bc8263202c63340bd80023a740dc406b80020c3c18181f707ce1ed2027c03318ca02f4000871f0e36009c62285cd00d631a42f286ab0262060c64e86111056102434085d7009e31aa0c1c183188904c60008027188a00dc0ea88050f1620ac0c18c9c80d7311400080270e3e1c6c3598b7d079e04c40ea867f164a3d24204820318d63eac3e98e810d4220ac6d0806a82630f3c3598001004e00dc38f871b0ea6201420487890f16064433c86a11056080c2eb8da118d601ae86d806a817b00cc000830f060607e405e8bf7189a077c5058c4b02624bda05ecc67030a02f42f385eb00d731b40358c0a830b00cc63240bd817a060e1e78b7c817b000401386ad0b8a00dc0ef8f9a809f06145894033836200ca021c001004d00ce38f830f061200cc05e8043009d02f62fe8efd0d6e08ac34d404f80020c3c18183090e3615c411681f9183e31a400080271816319c0ef820f0d522784450862316b900ce098871b00661adc75e40438d7e013a019c2bb0b1a1c6c293830f0ae2060c184822d0a56137416a80330e86010c2d482e305ca02f20c1c001061e0c0c0fc852b0a4e13746138b8718de060c2d083c7141116a62d486910d0e29d22d4ca670d122cda05ec165074e16a410780bd181916a651f91ff1469010e0218a5914ad00ce008852b0a4e137438f871d0d7e187c31180330b6e244c48788bb0d22060a2d0c00117fe077c63a458d8576302463085f500022fe438f871b16f6307401680450ae2316c2e381df1e061e2435081931ad6080c7ba8c5c8ae31aec75e42bb8a4e14ac8d18571057604c426f45718e3a17ec3874185806e3a043c581850dba05da290c2dd0ee913b623084fb094512ee7668e3b2229125e00881fd03f201b4756445d86160c04144442fa216488439844258022176c83c42fb801a27c2168cfd71c6a3bda03ec23f239100662ae845d0a6215bc4078e330ffe1cd439984bb05ea01f2008c7e10022) (ReplayFast.packedGroup 6 0x3c24b4613801e1a9a2e4c00f0cf5171e00786428b7b003c97645b7801e185a2d9c00f0c2516c600785c88b5f003c2e345a3801e16f22d0c00f0b6d163600785b287fb003c2d7435b801e168219ac00f0b1907fe007880882e3003c1fe416f801e0d6a012c00f004905ae3b885291d1d005e08a811f1929003e0b5816f001e0cbc0fb9293002e0cd42d186bb250641da00bc33502be241c0b88869001e056c19781ff252619042d880170caa38dc8d84655a46214ec49545b1913620144744171802e003c0b7817102d638c419486410caa0b5444882910da616c41b087c71c7e3c144b34891801e05bc8ca465582de003c72b81350ca921a600785a3112116c617289068b4716c42d1832f011a21a2448c00f02de05ac19781f6911b3be471d8e268f2f14ec3cb48898aae4b3a442ce2701de451a0ffc08d0cde07fa43fc53506c521de7198e390aca21dc0a3487d84961dba43cc6490a760cf43cb41ff82de05ac19781fe90ef3fd4868487588c213ec270483986a61b2a414c17f21bd205e18b80bc900f152c39842c385860af418847ef8e5a3d623eec25510bd1b8641586e08fa70ccc95047c98b0a0fa428347a59aba044465541e383c633ea3d1c1410ec51056189841484df08dc13747718a8a21e20f9c00103e51486189852088730f1c21c471585b247fa370c5e50f491b360b886cc8cf313ec37046658ad21f72319c00d0fa513b629e84ec8bff152c960441f8ba23ce2105c307041501c620f80708b6b198c87c4297867e0a5a20ac33720b50e0e884866484df0ce4813421386264172108c00104dd082e18785fe82db095c36840a1867601f2035c1c92451008619c850b0a1e110c3d187f705da43c200ec4150ae5005e007816f02e2007438a801706ca1b2a00bc323252619040b7816b03ee02343b8801711aa22dc45f831b0a761ca443187f902be38544644017802e18cc0b6815f02b204d4050806b00422552035c20b04222eb2010c5a30b6a1bdc2d8867900d6008446d406b82da084a010c2e300d5005e2d885a30cf205b400b802102be056408280a107061f2447888f5068e084a3e4c5b10b4619e40b6833f0f9221fc44482138a66084a3e4c0ef02da02544a0820f1a390e0e46a88bf11721f2446488770a760e0a3b8c16f02d60c8c0fb813506d2195238ac01d120e08ec46846cb8e364892109cee7041e084c35e8d24803b0cd400785b10b4605b40b7801702d60074197929303ee023433c86b3045e08b41a980a28b5714ec918455b8ab64192135c2d7049609aa1aac3310d950cd638d800f0662397c1b28355066a1d221aac00f066219b494943358e721dc441c835512ba0d4c1a785ab066a09141b087c51c7238cc38a89368f9321dc07788b886ab20e41aa8351066a1f244ae919111291f2643b88cd0152230a1aac77106ae20e40ad83548ee31cf448346b58d6a08ba38ad1030eb6223237ac7b5012a1daa32ac17102d60ca414443d580ce0f522ebc2e10bad16ae16d88f68ab71f1471c8e3302c9123e18b8e590e4d11362ac8ef8854314d48bd4165a116402480c4125842a084c6d6400fa4ea0b541508655102e003c06788af11ee08fc8f183370f8a1f243e68e390eee1fe409a812502b60592092c8f7002e0084082889501de3394092814282cb05140718557128a042e27a86fe801f205c93a865505420b5443a817102d6003c085832d05221bc445788f7128a08fc8f187c50f921f3471c87770ff205940ad92d30289059647b801700420584082889501de43ac6ba9299129613fc48e410b92ce49d416a82a10caa205c0b8816b115e23dc8f187c50f8e38e471f832b05221b4c8bd850b0a6a3be44aa815b1129003e40b92750caa0b5443a85a30b6a05c40b5800f0216113439c8164889b49d432a800f10ea0b541508817021616c42d5816d002e0074226871b065a397c34c815b014608bc1aa444d8b4616d40b8816b02cb1bd40b243b986564b22085c5a30b6a05c40b58161028a0cac14886f51072153c1a9813f24f201ec49b83610f961f343b487f906c61fbc29888c6801f13a440b865510ea003c0b8816b003a042c0b08145065615248808291011e1b4c37883b9092600bc2b48461085212921dcc4e9071643848288e5f2572259c19a823f04ff14d48d6410b8caa05c40b5810b02cb0cac148410b8a7a13a440b92750caa0a8416a85ab0b4605b40078017004216d40b5827f021606e431481650ace1184252839f089a00bc3888429105211ec0a6810482cb13a42d580170b6a1c5445783b9047e252c0b28e5f066a43343e6878502b642f444a410b8caa1bc429e84e9054216c4007801d0ee222bc0858529091e4404047844924f6013c1fa410b902e08fc15080210caa005c08585ab0b6a1c541de86f102da003c0b5801d094a3a3c1ee808f24ee156c495807f19ea33944038d008ee314f42d5816d0b6a05ac3b89050902f21d4483477187ba1c443704655854249d443a82e6854321d4483927505aa22bc18a823f05421c0432a8895067643343e28895067638e488189368cab05b40b7817106a2056c41c82d312aa259c0a681010a6a37744a5877111a10a8619e90cd0f8a38cc954895502b638e444a9115102e234214dc54f0ca90a6643e8299053635c214cc2a1053236aa43ecdc9053235da43ac36510e9)) (q (ReplayFast.packedGroup 6 0xb2c0e1884d06d2273488a80950f063f6c69387a10e0220648bc8216859728a495c82cb12f5213653b8239144d20d62d882fe8fff1dfc3c0876f0f6648b23e7c5630f9d1fde03d829a8f9f1a2c04d8ea71ded1e1e8c48ef88ea307249068ddd0d0a02447f147098d9216bc11846ff8d224a7233dc6872539195e16a8fd08b2f093c1708b288b2b07241a78e4b1b2a44643cc81a70b6116460e4880a8b1f036c74745038cf646c21b5c8d506d6255a24cc55d19d9120e2b485a302ad12060e681cb1f8d09ae729826a86db09043a887c486d70dac1b68498881b0ccc206903912020a6a1b8c083011200921b7c5d10b9e1f4a1b6c48112d20dac24184f9123e140c496853307ce155c2ba837106de203c40d87b90eba0bd4097836c8a07163449c895f0d0e239c47189090fee05643c383fb112d0e4e2a480ff0b460cd41c9449989ea251a240c48106d6120e278894c89030dac27484f50aae14d41b8836f0aea203c408881b0f7238fc3ae82f505de04bc39386d3128e152423084a701c60db644b88e502b2007c484436b8a0623d41b68535110e23e41b543e38a92118447d436b921214d41b885570ae6206c3ae836f1f120bbc14682f5216e3b942cb859106ee1834384884d109e20d441e86a90a6a15cc40d875d10221fac4078e8506d616442c785951d9a1ffc3498657118e02b477d43d38e7605821b6c503129a23d41b683d307c615dc4078e8502b21cec44788db11050f8e39d88cc87a70db40ac889d0692234a1b6c96911ea0f4c48483e306d60db4240846f07ce15dc4078815103638cc3f2875d0ec2237c3ad88c324a2163446c44818aee033c40887fb128e0dac1b885310905103602087cf1fee1f4a1f1c33d019e155c46a836b06e20db41b783e30a6615bc40788110f721fac20686410fa63dcc6238c3f1886126c1ef850887c712642bb892710360f9c3ae801f11b90f4e1e988d50e910f4e47a890907a60f8c24085331259120647a8557110e21ca1f1c33d0536153c38d855711aa0dac1b8836d06de21ec3558f891dca311c61f86850a1213041ef83e300e21b021e9c55709020a6c8ae890900f6153c8a888b1123e08fc1e9449986d60dc429884990dfd0f9e230854911fa1bc48c180e322020f9c2554901a2161f4a47fc29b0a9e473c3e948fd8a9e118437880e311f713f425348f982b2225a471c36d06de155421e488786e20dbc09785591f111fd623480f901b23c02223c7f5088d22062aa843e90f714c429989268fff14d41b8836f047e3e2417a8eea8ea3066443b448186660dac1b891b50da6251c29884810ae5140e28188f511f61d443ff8909128e03cc19e88f911562394962801e90e715cc40d875d06e20dbc7c482f505de238c1ae47ff8a0623d447d875111aa05823a8c0f301e203a42a9836b06de0c940ac888710f6152447f813f0ffe220429987510ae601fc40888fd10e61fac19a81cb081a19040fe47ff8a920c9447f813f06960dc41b68577101e23f43ff8335249e100c38082e3059a408c053830b00f123fe2a9807b0ea22204041808906960dc41b68577101e1ffc171924f0e020b341678255033e009247ec37106da203c3ff924f0e020b8c816475186d60dbc299875091f723d42a9836d06e212f43ab88130aed140e28188f48d570ccc2a786ab053601047b983a30bb21f4a47bc31301ae0b7437145038aba0dac29888f70a0623f45ba450391ee14c42ae846f095e235447d850311fa2dfa47dc8f70a6215741b688fb11fb15cc1b5837106da203c40887ff0ff612f4088848291f72de41ed8b7e91ef14c42ae837106de3e223a8c751081d23d64ab88d591aa242447a873f12bd23d60ae8897015224e2478c103059d21d62b3887491ab056c46a48ed805e14ba46ac89711aa24e2475c3b3076a166c004839e91d30e7c276474f8e9e3eec96448d3913a234c49e47e38c0e0a4a3b3c0670dc50f4e033836b06da02ec1e987e30ecd239e19e88e687270e4c82848e79fd21fd446d48e385b60b7444b88e5115623e2470c6d30e52190487448db8ac20db41b786870879235e32087d291ab0cec469c56306da0dbc04b8ea9220523462bc816e919b0d241b78939012e257c464c6871fa5231e1b6836f087d23160718e409187250c07188e29183046c08b8c92917f0c5c8324655848a195245ec6d3221d22ee2b48fe489130c847874487890e143424448b9826a48d407348b782fe188c0df402181320ce42aa80211dda0d8c1769011101d22d60f68210916716cc0ab48af82b22812456c15915f122ae88080e3049e0cac170917305120004877806f115216dc06e48a9849e0b848b98ff30049229e1708ffa80630cf40e1831500610bfe0e482ff04aa07e472e803b0049156e1a78199045a156c18582d5165122962a483350955228e15b82b920692286434850f108d218e29d8e148a270d3c810404389ea200402188630a261fe4085489f85b20b6c549489b8a821cc20f1cd0b03c522665548b450dba2d5a44ac34b219e408c0cc830b0e024774116489187b6139a434c3470d223b9a404c5331c29201612a85ea896b0c5495244b1896a12c46bc4797828a2a5238cc1cf00f11a9e0908c8c8cf71f343fc82c78aae0b1a32ac6490f2d190e6bc8d7f096235f230bc20d0092063a007c00f0e3118460078610892f) (ReplayFast.packedGroup 6 0x16a409a836b01861cb473a82330c6e030c1b585c5017e057c09a85a9069a0da43968ed91cea08cc1938463058a1b9c376871b214e47a430242c582d60b1433e8b4a88c709e47bd84628cfb289c2bb880f1c66273413a926288c7153c8f485c8818702fc1b485a9069a04d40af85c506d60c9c3e980c3220203842b5924508c618de0cc81b488c72d2c3e9910101c2491444b84e909261f4c2a7871b0c6e19c41c584a323ce118c302819d23a118de20b81cf0c6e0cd433e836f226d225e2bb880f1c7221a644e89cc84eb09d4513456b9cb6072420bcb4b01b3238c4078eab1399030e1b580bf06d216a41a6815f0b8a0c9c06c80c305320b160cc81bd036a0dbc01f818a853305ac2828b4b0aee289c4078e33139a09d46e190cb15a109d612188c721a1030e0e488b901861b2a06cc0bf02be05ac282836b06d216a41a681350b8a0c9c38d814501b2037c01c82c504ea0c440e780110336105c2bb880f0532059220bd26b19010a660848713144e090c14c8ad082cb38cc71c816513950b1605f803906d61f4c2e2854f064e1c6c145825308da15ac2978417058a289a20bc41708a920f62ab8869112e38e440788e28b5304d42e2883d014e16a434f8cdb1a5a02c46444869936a14cc43443758aae272c1ba89868b8b056405f416ba4aa2d2a05fc36b017e1ce40b5429780fe0a5a0b5cb4d15e20dac05f82450b8a22c419e88e502d602fc224836b0a82023433b8591086620f41fb88c91671239619e824502d60ccc72d808d0cee162c81e48b1969a02fc4588b1501523a1a458c0bf02b62ce431589cc909f0694730462b812e158c1fd86871d4d17160ad80bf817e2d2a0b5c8b1144d02fe3a48af1017e18ac2e2855706d619ac0858b430aee13a40b584928c571d2431580be8faf396c1aa85df03920d4c36590c10d9216bc2da816e8c5701ac42740bf817e2bc447185c5867a206c3ae85c5047e289a2e2d1c9144d02fe0b08af1067a155c3a4836b11c6203c71987370d0a20543b488110fd619b43e9833103aa1a9438d8721109e0d540e48e5d06a6061c01d85df103a01ec11890c1062208b412c8091035e2c8437d816f016a1b04299846f0c5618fc22883f7077a104c2078f110b8a02fc3eb484f909e29da471c809164123862d7920c8fef021c012458f866a1fda232c4650b1d079e03f864d03cd237e339866102dd1f263e481bc91bb0b840bd824f21de11747f9919d0396036401248db93962366121897a919b0d3c80948c79faa2b3a45fc8bf14ea090c4ee48bf847a08e4512488f930e08f44e5486b8fd643fa3f3c98f21962a0a153c2a710d5001e00387e6910b14d42ba8e7d2019213e4508b38907b213c841475f8ab21d7c3da4297812e0a5a2cac33b11090dae5a8859506d6223c463833d107a08fc458c8cd239120f618b88bf11621f1471c883c919b1f1471c89cd067627348818b38918714e491848b1867a46c400f823f13d2165c4bd483d916225ea349c693107a1ef245fc9f7017a25ea2cac189111e0dac45f85949093158467646e58dca21243e048bf862e01ac0ad833d11b20d7c3e28e391c66230c34288cd203222fa469c71d1da5230e906815b067a01ac18b88d906be1f147198e39067a233444e88bf8eb626f22cac88f118e0dac469833d03920cbc4e688db0f8a22fc00f88c30b2a2a9a46dce39113a0d3c75548d3867a0c5c46988d9848a272c05e88d5a41e2b52469c31706be1f143e38e391c7e233480b8b15220626d2466cb372206272a463c15b03110dae44788c70311000e1b58002808f0dac023464786d6191a3dec36b0f791f9e1b587e690ab0dac42a47c186d61f02003c36b000d231e0ad8a771d9a1f1471c91151399230e16d8ad091630fec50940b980ce02e244ed18107f62b1244bd1591df22902447c18902be2bc2427c095012e299a3b5d08b0a07364405a42978ed6422a0c4c189169505ae0b5813522850946337808d228506265a882970312140c29a887304a2289c29a81871c2a206c3ae833d109d221e12a85b2909f14d4306801f1506489c94e425184a208ec53b4251862e14d453b833904a23bb2281cb5103122d34122850284a3155459c4189909e2bc20c3c1c9065e0d4c0c49119030e16bc118881d01b24554128852b24d91a2e046915a80430914345802090e708fc25a48638716141c956484f82b20a5e14b8160909b0b6c886483b91c21c9a361c36b063a0d2429a85751dce203c4088e391c6638fc1fd90d1256a1ca436185ed0b86191441d42cb9c6643443808e39234a03a416781a51d7e09541b842c7811a39d214bcb4b052e218c16581c9069a213c4e68eab101e0b1a165c84d0a6a0b2c434c98705d2272a431c29710d207241a6806b10e62734755880f10c621fc58a487380d60d340e489cf16463aac407880890d321cc43482cb8596203c71c911514ed21a64398535130e21a44de4873939e29e41688b3a852f0a5c5a5484f939e2d3c0548b3a909b273c53c919f169d0a5e4278873052d0b2e43f8b38852f21344e683490596221c5a8831d025e29dc5689115012a070c14b488785aa0d2c5a8831d14ee220e1a4812f222a02540e18fdb0e0228ba165c2cb13b921ee0538d1e909f213c439c9cd203e2d4429a802915a1213e53b884d109e04241b48d71139a03bc568484f868e))))) (q (q (q (ReplayFast.packedGroup 6 0xd6c2f5489f820603ec042489d839a05ba44bc69f0b691f5e19490ec8de71bcc3eb48918a961722447ce2b1d9921de2aa83f9087d1f0e11d87c290d32704450898a90cb0254525483d95d2228452948398baa18a2402c1c910711b1e37d86c709b909e627a89c4810b09e404280248fef3b3c218474b8ab2498237ac6611f661f4a358c639243919d633a889f15691a8e337918682cb05944e3469b848a08ec53e4675913e19d233ec10301f6009233ac2dd1511198e1f481bc8c3b07ec0fe81ad1d81181616d8a448b4b2a4c57c86dd15dd0ec627384e320a614a48974309865e0c448b181c90d450c1e12782d2859719d4331816e84f31d2c012415380d6029a0a7c0e709fa22ea043c309010e02341db867722e9021e2b681610c0a053c18487f504f2021c0a983b7010200940bd82cb0dd205842b48157060e16941d8861c8b4b0584374919709c644d402f41538c0a15b40b083090fea09e40408087004a15a40a785a502a6015c02a84e309be14ac23383b70d560b2c377867d0e2217ec1f88451026a1a6c45a808a8d371c442fd81b88cfb093c386869a8c0b15b40b083090fea09e40408087004a15a40a785a50a120ebc3028157060e0edc16586e902f6017c0d1861d91be38c2302c3b7061215b416585a50d5605843fa82790102021c012805502a614241d7860507d24472302c3ef0dde1ba438d856d0e921cb430e918f0d35108681a863e84f309e414d83b684f316942b6867d0a12058418487f50c0a0edc0b081530e361aac165842104f23a9437486ef0d361ac422a866d03f51ac602b83ef0c3a1d2233ec56d02c2053c18487f50b4a18140a983b70ada1c6c165842104f23a9437486ef050a015c02a869b09c617ec0dd4605876e15b40b08569029e055c18383090fea169419782cb1d4a45c22f3c6bd03f9053e2b6816106121fd407f814f0bce0edc210c60505350f268188421079237d2302c0df059615c413c86ca8bcf020433e45a58ada0c241f387448ad714d42998b2c861315b437a856d06121d12231c3531165010e06b80428613179c2b6816108c615ac2a7871b0ad20cbc23090d309fa14bc165845109361b9c09f8081080e16940e68605004a0c2406682551c0d18162b681610ad20cbc30284e723f23cdc045460580ae465c173808a8ad7153c38d832f020203e407f814f09861ac4307800b080e16b412d916288c7153c2b68161065e118c09f82cb0ad6020404385a30a9e1c6c2b4832f08c248ec45d86ed0dce1fdc430860702de1c441a981c9100a458a231c54f0ada058419781350c0a0b2c3a484630ad61fde38d856908c248ec45d86e70a5e181c3888171232e101446746058ada18140b047e7861214ba358d0d30ae21ac436546f58dea1d123ebc3971dd11d2e2b88eca8deb4574046854d02c215a433b8e5b0dea030c3f387490fae1d2c3fb8509225e112c294889108611d2e8228fb30f5a07fc8cb874b1ced1fde2b4866509c23b3c8b347e7a2ba058437a8e5b0cee023407c8ea503f51bd672d871b22ba15342b4846121a6126c29784030802168c19a8171076222ea302c0f90202181486980ff0ae2053c197814d0b46020403c852d06221ac67de82ca8cfb021c2d1448983921222307c0e7004a020414d46058ada179c3a245eb88ce1b422f3c56d02c215ae1658fb30a9e1c6c2b4856b0b8b006c2348fc68ad70b2c3a4854f0ad219b42b58307039a072c2038eff0df616a4012836f0bbe3f1424145a9810e05f40fd456b865e07e40fe817f01021bec2d684071dfd12261978e4e88cb02043fb44638cda397222ec4f51665105e12a86ca86eb007c4c94327880e16b42d2871085971f4c3368748858b07240fb429995461bfc51e428f94fe22845a042759476097e4508aa083e329c40f4c8a11665059636e899281cb0b6443240d980ae0092037c36b00de1cec05f40c3802a0024073406f8b8a02fc1b5815f16960d94061829b01b21f4c03780e502ca00ec2ef818b011a07b4471880f1c7227343da81e882cb057c5a5832703e2059445f901f04ea21bc3fc85771eca090c95c4165864e05940f8c88f21be236a072c15f169603643e98365053601ec072803b0bbe062c04681ed139a1bd40f4c41714ed03960af8b4b06d20a6c03d89cd0dea039453b81f10aee238c27484930106022423281e9004907c64078e39036a066444e416582be2d2c1b48365064e02340fc90df11c60c2c41e8ebf101d03964e6850502d6370c6ab8d930aee097c53b880f203e1f9a037c36b017e1714061815f169603641b48365053601ec8c1850502d615dc40788151c7238cc3b480e5061601bc22e917303da023c16288bf11b60b2c13a40e58e36122443440d98e5a19041b4829b00f6057c0f8816501b242ac147880f1c66039445f88db203e09d2072c55706d20a644e681b503320392147c57711c613a491c40e5901e205471c88431df22b3c358860f063d03660af829b06d21cb40f8816506ca4714147863301ca176c06c88bf06e90366129830b01b217ac32f85e721010dd6320807b05330dd437a8a7682cb01ec282816b0aee203c40a876905320b1445f8199203e23640b241f18e5a19041b483650536057c193808d0ce619840f888e3101e15ac1ba883d11a605bc1a481a110ed0b1605d8d57023a370a061c0bf06d2) (q (ReplayFast.packedGroup 6 0x2141a681c906460da401c851b08b23c8c0e98ba301223acc3c880551cea07dc0f981af033a46cc251873b0d7a16a42da84e309fa248a2dac5b5074a179c2b587ec8bcf26ec1b1880f1d0a21dc4dc45b593820d243a585350a662c6a2d4d0d71d620f2427184e90aee203c71c908b1361128e042808706d200e428d84591e463acc1a681c9174639d419181f703e646cc7de81d3247e06740d780550f2202442b688db0e8211542a7860f094613f427183a50a3e16a405489a30686391a2d4cb2b13a614cc3f6451f9632270429990b88947435c75883c9094613a42bb880f1c7238cc28f8b01132e3fa228fcad5135e475c57f44598a3602140438369007215b422c851f1d66096c73486b30d6e39d42d3c9091e35147e2b68087010a116428d83690a3248f428f86b30d72239c73a451f8a32116491e803908aa39a4689808a8a37056404344cb8e5e19847e34459869a072436584590d2e1d0222cc34d03920c8c7bd83110d321acc3cc445786d211940d288f0884319bc41643e584ae069c41a42af855e231a1efc5330a622c7a1eac4610c610d962e7918c84eb21a48198274815b34c40568d02859b02bc69e42c988ce109a15fc1171b090a3e2cf8e6a84eb1fb453541fd9a6237040578ca883e315dc3b680b4839b1c3416741a389f20f520d0c4670e210216042808702b2029a098c1cb00f102160f8808706ca240c2b681310342068c33788b72406227c042870d059a208a0d1c7411cb619dc901889f010a1c3444b8170834304c404681310ada021c48181f10342073435c85b50d7e42b40de866f0f3209d445b873b06ca0c8c0fe830b0396120c15f84e90aee203c8ae83351c72126c0d18f151e3a1c04164828f0ab2262a164c7b510d10afe744808706ca0c8c28d8fe509c6154438085a7051f16a429a8a47147a1e1c4c641cd924204c20d0c46106ca0c8c046847b08ae13f4887838b1d1e429c8b1874102e20eb431083f0826307c4043836512060c8c2b68131039a1cec45b82c909fa189c18f81bd000205f40d0819f117e0a3c35e86b9059a234c15f842102dd0b26164845108f50b261ef82c9124e067c16784cb00bd0b2601788b70592068474e84e30e16227415f42c9916e232c16781bd036a245c1648f390d763b0c0f686cd0a3e18fa0e6c323039a1154494847a839b00bc22c847b0e820f7c0e682cf033e249a0e6c5470e161c3446f88390e620afc0e6817087bf040c493413183e2021c1b28903064615b409884fd07be0f9439d88b70c4e0c7c0de90ad00023a2428d84e311761c042d388cf0b5323244c545a790d202547ed451b9d1211846cc805909ba3a6c445851b0b4e3a5c37b84a687cb115423d87410d3e04d42a384fd08c2129c252872d07ca0fcc310817123f207342f9863e87cb3a241d8c4d1037904c62b68451120623d4043847b120604c413a88b7073e1cec01781f106ca0c8c2308549026a020425284ab098601c420387d72426458a13ac00902fa0c7c94581b4826307c4043836512060c8c2b68459026223d422c847b005e11843a08547026a02041f388ff0dda1b9c1cf84a50986101c8a49162826300240be891d02620c7a0f8c3b103e209d40438365120615b42d4844b0e821a7c33b92030b6a227c042870b0e1a05bc312877887bf00240be88f2876307c413a85a90896240c043856d011a179c1f283df07d242b43a08e5b0a9619dc73b87ad0a4a22c41d845e78ada021c0f8808d04ea16a422583650646320422e85e70cee480c0fe88a1039629f424180a924c9179e22587408b5307c42b6808d0a122c2464041f184ea021c481856d03e20d9419184550d7a1afc45b87990b5206f40d0819f117e249c2f382cd86160734166891b8e1605ba0b6c46702d9222e2b4891a83e3021c48f873b04ea1afc481856d063e06f48568fb71d12222c27481f0923f15b422a8274923703e42b8891e91e70c7c0da86211d3522c60ac88b1053509d64908274810b0b3c04282cc8ef305fc18f408584aa067c04243ed9d3a246a13ac3ed010e15b428488f30c4e09d449183af051f249c23d427587da15b428488f30c4e021c481929b124507c60f882750ef20a3a494c927033e040c1d7805e91e711ec48188e7010e0fb4479847a92474a7c18f48f391e604f426180810646043c0388407039a42c437a43ed92420fb248fd24311b613721f6c91f08f6248c1f683f3007a18941d1492388f60ebc491892788ca249609a87dd81f61f72491c3af010e11ec1b2890306463a240da800103da0c4447a808702b23a62490c08d08f5247e5848d2a923b3a6c41c491b907224662fe81bc82db1c2c0b64839837a20e40da4917837a06d42ea8f6e922b0d0c4cd4913879a39e2488c4e308ce3992487c01b001a486c241490d997e34240588dd09217016c26e490980aa06f2353d25b24a6048c3534907994e046c64a490386d2021a480ce891e4e138a47ecf7b0a4d23ee08f88f99aaa02bc68c48f588f6239e09a808a91cb359465f81111b09238e08e8d1a8bb707f42ed81f68597234c16548db8a56484418848d9804a119403c48cf8a6a14cc53148c98ab215d44078e391df21fb451f48c7a2c605ba45fc0fb0ae20b0a45ac099012a27021e5c3d1079632ca459c3a510ed22c60618e9690cb22c443289a89163025c04c89828bd7) (ReplayFast.packedGroup 6 0x6062b4815709ce024445941338c0a0e12095c533007621cc404881b0eba1d8406f80850ea201cc0d289ee81bf00ec2998873007614cc0398751010a0ea4299880910361d744398761232e02744f787f5115100ee01d875101a70564011403b8ea201cc01d82f902b214cc0428a050aae15d440d88110f561fac0ed82690fea497c03f87210d4a2bbc55a87df06861a1485a912701a60b5414e80df012202740a685b303e240fc57485c7030204748248efb0d1a13946a240df86a608c4826830b22e6120a069c159156a14cc1a190b50e061c143ef89050fea155c2ba88150ed201fc409877710221fac407856906a6034c482807f06a604a442d80e915b6055c231862701222ba406f8181207e41240ef86471aa1034e2ab85330b32034c095806115d20fe477d868d08ea0dfc09987b884d314cc2ab857510261ddc40887ab0cea0b9c549831915de2ad406b824b04ce216c0b991ed15b5076e299815900fe153c38d856908c20f9c297867505ce0fdc20986410fa61b4c55a8a9306860c64125826903be076c60b87be85f302144578557110a22b201dc7510aae22540398751034a14cc2ba88150ed220444078e850a9e1c6c0ac9197013a024408082950ad20d4c257889703320c1c8e6852f08c6116c230807f016a02dc03382f9151e2a341fc88810c4e1dcc97781b900762e4217ccadb05f2189c16a81bc85f30c643f587ab0a662ba457783f92092035c3b981df05f2099a183c6b1106a101a0d2c333232e027c04e81010ad20d4c3fa824f034a18442e3830708c63dec01d870d06b60a4244bc75102b20214502489582b20eda406c2e311290ea62ab8575103628cc1d489fa8fe31a5c8ef475190121d4440887eb0a661fc4406807f0c9a402c4e0480d810a1d444bf47f1901a274c3a8c56d02c220343a846af8d5e0244342902e8ea3203c0398847101e38e42ac8ef90ea214cc3f848699436192450b480d8a6638542b6816110d2204471f873b010a2032445c55712fe3bcc4ea48698ada21a40b04877869e3c3a434c73b00e6203c71c83fb1c72156477c808506d2466c565888513e9211e1b4919a90730b6c4d1483583a208b2416c0010399208e575804315c5069638d8333069e093c18881cf1ef6069c0d2835b0b8e229a40ec335027d20364ea900d12fd1fc68008ac88ea3203c71c87508faf40044fa408785be00e2039c073010e29823bcc5351659021e03980868edb05644ea475582b225fa2aac4f5144101ce3aa8073010a14cc2ab8575102238fc53f900d13c501ce3aa807302b202143b6855521b2203c71c8ef710d11db6299875f12ee406c4e147519df22b52107c4f9136104963a881251a52083c692463d8c7a101a3aac0730e761d540ac80728eab14cc7148575101e38e4719876d0eaa1de480c898a8ef314cc174463d8c7a0c423b6c9d3167e3bdc53e475585d21d548008a6a8eab1a1c4c247519baa36ec1068d3a8e5f15c446c41e7865e2372026c24303cd000e02680028c330c5430c42bd857a48f2396c08500dd1bfe0e48ddc8baf0d3c2eb40478b86011a275c33b101900662758018800717d400146f789e21d52366c353103907ae2af81ea8d3f0cc433687308cb30b6c55f437586ea431a32bc535062e00721c0c67b14690dfe1c0837f000d18c60b886158d661f4a1bac3171022206c71f875d24621c9c1ba865706b9183616a861480e701cc7b6460585b627ea287c60d15a901ce0398a61010f228458c407380e6143c2998873010e278a287c533010e01cc25ac2850aae15d440d875d029e2862142c5330dfd053e19c8237239101ce03980850a1d01ce0398a4915ba021c72289fc80e715b42998605010e153c38d856900e611841f3852f096a0d440809197121e47cc03a8f29014a101c14d80570cb2053c7f284ad0fa501ce2998605010e12d41a8919723e63ca414d8073121e039a039c35106661c6c8778073220a029432c926b050a1f4a302c0870ada1a7c22a86050d9a292a302c60514a21a1c3188dd48c0b1a443028dd48d9b0ba457345938b263f5a318c60514a2090c4ec4605847a08e4501450f8c0a2284287460595d61b3452544b5810a12d2287c63114a912d625a86f7107912d641e84b50a1e14cc58c884714c112d625a8363101e206c719875d06c23f5c30244b5896a286237bc23f0476278a318ca4b13b218c452446cd95ba406c4ff466188ba15da318c555110918462e3829a8bcf062c01f803b053516d6086801c839b07240e645a989fa3d522a8d175026a1f5a28fc465026a217a28dc36f0c51146666a80b11905130e59f869114f9128e2d8879888af13e452d42af8e161c3415741a18342138a212c8b514d6025c4c544218aaa3f8a1f2c62302dd0b066b081111b0107ce7709298839b06941f28310810b02140e4856d039a108441141cd810a07cc0cc8087010a07cc0e48323069a234c16081cd02b20da40e986b30d7239d409a8f1b0206022a160c34d06463c8c28c8425034a249a0e6c56d010e02140f981c906460d34469815906d200e43a0871b0d96153c12a8459247e0b0446f81a70e1a07340e980530d6241f430784c308c213742a8851f1b2a26e43a887f110110b06043856d03920d343a086cb04aa11541b48e7508ae04d4160808a88b314640d28610839b069c0e641f3810e))) (q (q (ReplayFast.packedGroup 6 0xd66957847d10490bfe18d887c85eb14d491842ef89e2155c1a1870706ea143485b41cd85de073401142ef82b2006401d82ef16420064278855705ea14341c0837513310bd60d2827505ea2662177c1cd06fe006459584f105de0dcc92b886e85df0064530901f003226e20e6c1cd07be0d641778159003200ec0e6806f09e20bfc389843d08ea440494a8383157e28440798707047e35da23aca9b0e2a2afa21ec50d0a162abc13991be85ff0bbc00c803b00de0bfc4558a9b07531d843e687f921750bbe1ac81cd0076006403783df0e762b841d481eb252a0bba1d4c9b90a422a6a1c0d1a1157d0dd67e680f307510d662b581cd839a0ccc00c835906ea0dfc27882750bde204440d87010e0e1fec3ae8abf03d62c7c2eb808714c2053c508437586b2006401d8b2104ea206c3ae876115350d6600c803b06b20bfe00c82fe86b301bc0d2873b134d07360e68019007601bc0d289b905ff056457042e9839e009214cc2dd06260d62144c5c7027d0a1607980f1132909ee1a8832f03920bfa13ac5530fc108d617088ca83d7093c17091c483cf033c07080db025203a4231403985ca00e20bfc1cf10ed04360cc8ddd045e1fc40e88630810f093c170817b051247047f3401980320d5c299803b010e02fc58e88730e0e04344fd803b0032021c0868533163a1c04439817f0bae278a0bfc533096904364048533253a1a141ab80bf163a1c1c0f5817f03ce043438d8a4513460d4c2448e9122aa16ca086c81b0eba155c56b8a451346061c08641e79012206c3ae853306ae02fc58e8707050a0ba411d8ecd15aa0d8416a8acb0cda15420bfc357017e14cc0f5817f039a1c6c72581e7131507361ab83b682ff202440d875d101e1e7c1ab8533163a1c0419e856d0f8608ec176836105aa0584127919d06560d447c58ed101ee03f40c68571042e43bc048852d0e5d043618b92bd0a1d021e00c8533101221cc40d875d0ec2021c08689ed0cf6279a086c0870032202440d875d0ec214cc01d8357017e2c74383810d150e19ec540410d8a664a74342920d0a66202440d875d0ec204341c08a38821b202440d875d0ec214cc14282e9153d021e00c880910361d743b0853310e6021c4f7880910361d743b0803b06ae02fc2998b1d0e0e2a24336880910361d743b0803b06ae02fc29981eb021a264c0e68a3a821b202440d875d0ec2097a043c0191012206c3ae87610a664a74342803b06ae02fc58e87070e0213c4439833d0aae021c08685b513ca1f0c16a851313ad021e00c880910361d743b08533253a1a1401d8357017e2c743838087062e2a2c0bf920d147905fe404881b0eba1d8429982030531021e00c880910361d743b0853300760d5c05f84f1067a155c00e87c305aa0d5c05f8b1d0e0e1c0427881eb067a2ab454483751e9a28ea00cc019010e008a00cc17f0076021c05f8809101e204471987eb1f9a09ec13a871b1eda08d421e8273140a01fc5748533201600643209183156110f619590ef039e093c17091730b6e433a11ac087007602fc2788557046909ee01d8087017e05fc2ab83b71eda09ec5498809101e38cc7e688110ff61fac2998ab506a6281403f819915d2402c32087d30da648ac57786ed0dce179c2d7902f045a0534185820b05a617ec82742ff839a234c33485b10b5e46620e6c1c906a20cbc72e879901020734188822b013e0bfa0bfc0870ada1d2401d8087017e20244078e331f9a155c13a8ab500760cbc7b680bf06a209ec0e4835511a605fc470427b89e208d6529823515d109d61db808782b210f4043803b00de20244078e331f9a14cc0d289a3007601bc29981a5101209d44c58815108613c44e9897f048601fc32686af207d021e21e803b010e01bc404880f1c663f3474288110a6606942ab8475134209ec4e044758e3601bc2ab834b08ea072422c86cb04aa041c4064475834a09d44c5443d8e76021a210c99d0827035c37b43a98e0e12fa043c1590a6600ec03781a509e2222c0ac8087021d09d617489d2810f00ec03785330aae13c42b9880f1c663f340d282751346021c1a688111c7e203c74283250a6627544c9831b0e52190473a8799010211640e6809103a61a1421089c084eb14cc03784f104e90dfe01d806e85eb1df4407427b87f21a1c7318fe9087a12dc17a877284e74a1c55a42358a66164a0edc6c10cda1d120d2c34904f504ce5298fd715d101ce1a2827a80770dfc01d8133034a19640ed8085157e284419b91e3062a155c3e287cd19da38cc3fc86852552042c3808b1f07ce2a6c12587af00762afc039835316320d8c2bb851109d21edc91d81c101d21e448de8234834b076c099803b00e60dfc8cb809f013a024404281a514222a6c439823f05ba0f7c2c7827286ff0214099803b165a284417cc53510e50bbe508831513722afc2ac826986762132099c13300762b820edc56d02c204ce0ac803b137200ec0998b2b030302a458c413382b200ec39d85570266203c71c80850d4a01cc10181db13723be40c041db901e00ec03988471371060656088ef0d8627ca099c7790ae904ae26b868081bf0d5c011403b825614cc01d88731012206c3ae880f163a1c0494e868501be153c38d808502660bbc7428557010a1d442b4807306a614cc50c83f90f72116c29781810f2208c482681d1080d) (ReplayFast.packedGroup 6 0x93c16f8f7b025a038c79691b70dd60612096c01104ba043c02382df049e454c0768535064203742b685570ae6204471f897f256a1b4c1458633061e073c01282a9200e2ff433e86b90a0a34aa023c04708de03b429a825d01ba155c2b988111c7e25fc44989a3063a4ad41a1828d13823b9485b85c30c8a1a3c17a404781da14d400884090d4a03742ab8573102220544098e3f0fca1ddc4e3897f1126268c18e92b506860a3477290b70c82191434285ed008e20ac10b89b100ce04b423f82bb07ad04b68e5812c842f112c87940ed80221cec07684f109ea05a403784ef169107462988b4881db004407681d104ba043c2bb82df2336203a0e8c73b03a22d24071837700de3fb40b48fed042e113471c8b13101e081a10bc3c115950746298873b0fda2d020b4c4f9162503b6008873b01ba275202fc56d01ba0582008c011039900b601681768023017c2b680dd04ba043c0b0834d06420da43a091010106454c07191830de217fc1f391c50cbe10ac254801104a605a4283858f1211017e06e856d02c215b4076805f0442037412e810f22a6164c75982a880bf15b43a080ed04ba043c1a680dd05ca454c02f819b033a09dc84b8599002207441ad405f844201bc92a805f012203742bb880f1c72418c10b405f81ba08842b6825d021e454c172874102120d3484b845f0872017c008422181ba0884932845d01521fb42988b468443097408780dd050e15b43a0822104ef0d341908ed5044e067488c87fd0a65088612e810f050e15b4076915301ba1d042a58eb305521e441728091069a06f40da8221045a1ff418581cf004a015c17487010aee203c7198fdb0aae09dc48a873485d3138c28485510bd6163a13bce630e6a0d0c56a4221869a0c8411085f906223a8413b42a9869a0c8416f926b05d221da143c25d021e15b484b915305ca1d041a68321050e201c00882a9033615aa143c56d0e82097408786ef0dd20a1c7e7822f033a082a143c56d0e821ba4377825d021e0b94076834d08e611f41434473843e066c32742878456171c18581b7050e217c239802488fb1ba4377825d021e0374172834d064210e415e88fc88731bbc12e810f0dd210e2239c19b0873171c0de428b849e21dc000828a86b34abc1ac847d087211ca2ebccd1193612e465d45c98a3a3fba2e3c22f045617e410540dd81ba07322dac1d1046103762e380d304ba043c2b69153220216d42d98fa301b9171e12e810f0bae0d4c04f809d22a615b40ac87170c9e0874069832b0ca23dec2d9814d0b8e0334235854d0bce1d1433591b50b920a0c30f81b88bcf454c32885c7065600448a6835b0c3e06f22ebc25d021e15b406985b586560d4c0ac8745236a1bbc37485af04621fc41054599a2a6193a02fc19b00bd164e2eb8199106208ba2c7c6210c4a05ba22fc81f08be08ba2b7c1590e9115ae840822e8aa3067431081bc8a672244338816e84ef09dc95541a18342137a22fc22b1cd2399c301820a870b073c76542ef8ef6326a087c10f04fe0084177424d934209344b842ef89e20ffc1a290412179085e17789a283df217410b401988120062087c06f08be07bc13f810f04fe0e1401d873b0ab2456471c880f0ebe14d410382d1160613be0718fec870b09fc39d8363870a13ba087c10f07ce13bc298919f06c513be81984ab8fda11720f6c03b09d249940f6820e88bf09fc01083ff914227021c2c2d106710d8e1688b30867314d42988b3485eb1c0c372427f947600840f7827f0e76262c53f853505ea1cec53f85350ab20ce4522824f05be0d8c407885902164ad48a08a7086c70d2c75f43398a6a00a217ac9e3034a1cb2150c5350a6229ca13fca7d131607c60548a6a83df00847b641ed8a8a0e2c230910f20761bcc37583fd11a107a60f781ed086100860ac81e90042294a05cc067017207840f8425b8d9e096a137c5290a8a218c255425f8122120a106c4ef0add07a6010815903132284574414f8f821ef422f83ff1f1100860108a3b004206240a789e3062a08fc53581cd240e4a9453e85310cd6460c5384189804229fc535887f1022206c71f875d05ea0a8432086d303120c5c3068384831329fc29a887313c5008612f80210312053e1ab856d0e9207343369186804307340c4802104de053c3e687f9041a14c40f4426f91422862106c3630cc1008619686f1230644048da864100f609bc50c802114610626450823b0ada08340c4827f04760ce44558ef106ef0bbc56b420d914208ec01d820d04ff11741bb8b40841b15a4450823b0672118407191011fda00bc90b86d304fe2d02103c4f90aed050e09780ef0ffe050c10682070f61052e1a2814a8a4f092c19f86d48a271a3434788548a1f0f2c65f450b8b3a3dc21e5c3cb06fd0f166609273078a32e2272c041073d12d625a8b4a802f496400b8d47023232320b5d14f02d5135e33986ed0fa506160b781852261131e31c8526897f05c48da41d786321eac0eb876e896f0fbc28344b589e62c3a253c49d086911d621884330732100c0124147828e38e43e28240887b0b7472a8298882f131c16943df8666153c80785e682d30c2c129883682cf059c0b487b687073edc1ee43818a7a129a16bc23705ae092c0184331866219cc2e8873086ff37f470b83cd19810dd6198867310510dce0e4834f082d)) (q (ReplayFast.packedGroup 6 0x6409783492086422c8d2901921a2059c04980eb0bda18b40a740ed807600740e6802300620c6c1468641058e155c29a8573102238fc4078e390e2a10b40ac824c807700c418d801d039a008c1468641058e010c2ab85350ae6203c19281cd003a00ec1a49043034a01bc0948b3280771d54967815913a500c601180ed007613c427c806f0e5a056401881e715aa092c16c81cd1462274c0e98b108387070c22641e7803a407c4e9403181da008c01d84f100de0564396803109f207340f3820f134625fc16c824b025a0c64433808a83cf07340548ac9143201cc58041d3889a0c640e1cfd9011502164e98343010900ee01181590076274c1a48085a0862cfa01dc0310aee203c719802302b206242bb880f1c7202a42268ac8806315b401d8741004602140088030825338cc71c854d2116469480c90d1012203a43428701212e213c19a87dd00bd00ee011815900de0de44ea801d00460734008803b00630f7c01840ed81da13d45a3802302b213d493280a9166503b601181590252274c09480ed0aee203c7198189825a268a076c0ed010a0622076c1290046073400e806f0e2a274c2bb880f1c6603b44bf8243038610844ce899b134a1b4c29888d7258d070e0118129003a07342bb880f1c6603b40c4c023002215b401883df0e8103b62c8803b01d904a61a49043004615dc4078e39089a007480f8ac8816f007480f89f481173fb48b4910e8047008c39083b680470edc05b801d039a008c008856d0e361e34094816103120b9c33a81c300de15a476285770806204c2d1877703ce0a6c20c808a83871c5455a4189804602dc0e6801d00d60ccc8da85ff0dce16bc3fe817100220f7c30f904e8253073427c924d0b1a2b6a05bc023016e2be40e683330cd646d4369925f0312204440987fb0eee2bbc008867505ce073406b885b090e04a456d837b01d2112c4738430816f15b43a2802315de155c0e6866b066646d400880b700de06247b69197012215a408088110ff6203c742925f0da615b429880d7090a145c22d8ae9088610fc34283a509ce137c38585090df6112c1b786c08313497c2bb40b78da602da093c06703e6098c0934073a21e3fb418c82d9049611343698f9480770d3c19781c911a645740468e75059607dc2ed81a7000220dc0e98eb7020e0b8c83f9022806300741718636804307241a788d30b5e07241a788d31cda069c41685b103f1007601d8159003a20f401d80210ec21f343fc8557006201cc2ba401d8aae007401181cd006200ec010872d017e085c3b087cd0ff2042c538858d08ae15da099c5130dc1007600e803b00420ea410b401d89e2008c0e6803100760084337915d011a033c099801d228620f418982dd067a097c3b38a5c803b00c401d802108be0a84189801c82670734046832f004619bc257854d006200ec010869f0da6104c5389143207a0f4c407881b1c661d743b08132806300ec0ac80231142073401d80210062062427484f109f201bc0e18ae906261d843e38e3f16822c0429a8220838716345804189807600840c48047a58a1d82018c8a108ba22842ab803b004200c419c80470ae500c601188a1039a155c01d802104ba1c6c19991b50da63ecc0e1806f0e5a07bc085857314322b8c28882d705ba2b0c0188351232e092488d41ef8076008445081c30e5a206c3ae8761042d070e2098b32808f203c40d8e330eba3f5c3b088228077011c01d898a808f0ffc01dc04700760d2453f8535007229aa039c53514fd00ee039872d00de1ed471c880f0efe38fc01d804704fe0b4410381c30a6a0aec95a88bd1601070e1688b4080e707c402387b523420b4471c880f0fe61e043ab87830f4202541a2855909e201cc078850d0a6a12f45198239038607ba0f8c4af0f6a025471c880f04fe07c42b681cd02a609441e984930a0e34da13fc04706c60a843f68a6504fe010c536436386c6011e02381f183e2262c1ff81f1887207c453e445f84fe29540218a4c83e307c421cc8a1233e2cfa205c32f08ca3972178c8df21bd097e29a85530626073416e84f104ea457404686571022033c17887ab1c7e099c3948173242902de2098aee810701ec044808304be02da1ebc2e3033237043e48dc28597072419182cb1ce90f4e22584930aed0f2e1fe844b0865083604b850323ad07ce27881f30aa608321e0c8d30b41007616e801c86ef0b44574435b9dfe482a0c2c70703090cde2a284748643158c3a9416ba4aa05aa17ac4e907950ba613f8a3684b7032c12d42df865e457409f85491f6e07da15ac5650d850abe38d84ca846f0ad41574031846e00c215dc7ed1431078e0f1802685534a2c0df42a7936622244d7428b851633f40f08cf2851736a42058dda803b155c00e426b84d60cdc90c428795422004599401d867a007213bc6850ab5037606e90f48443112c41d421795d2294c7228a0483db082c31f4185854e3f32096d1611381043e11c888281db26947e689ce81bb38ec050405f86e204fa01cc0970e95004606e856d02c2004412e8039021d004600881cc808f15b41e9401180be00440768535008e13c427c806f01ba04b425580e31fda1fb4580412d841e112c0f6404781da14d412e810f008e15642b9880f025a0b7c8cd412d81da011c29a92cb0fda2b22023c01104ba043c1a68321008e) (ReplayFast.packedGroup 6 0x772239c2e90476098a1bbc9ab06ee294a1e8cd7b195204646f343c5878a49cc1e883c71c1511be2588de488bf150419843d39f6e0a442ec83d283430684761445d8bba226a22dc68714d5006600c816e810f0ca40434457867a21c2226c46108d2039a193c4d5064e14ba039c0731445110e0ac80d2887f338c68381211a2110ee0b4852e85df10ec17781230242322a21dcc971afa047c6a440f381e203cc4d04217847a08e410b44398386215c0ee442183f20b640e6441382520b741ffc08304bd0f4e02083a28023004425a43b7802222621d4c0110f2d0e4e00889c886ff004450743798022448a1b6c01113bd0d8e008898886bf00444a9433980222d5a19bc011162d0c660088b268613004452142f980222a1217ac01115790bae0088ab685af004455942c780222c1215dc01115d90ad60088a6e854f00445a242a180222c2a14fc01113590a3600889b6850f00444cf427f8022264213cc01115e909d60088ad884df00444f5426b80222a62131c0111521097e0088aa884af00444fc424d802225f2118c011142908860088a00842f0044515420f80222872105c0111459081e0088b2e83f3004456341f380222b920f8c01114bd07be0088a6883cf004452741dd802229ea0e9c01116a5074600889be839b004454e41c380222cf20ddc01115f906a60088b0e834b004454a41898aca0cec16d80ef017a3be4175829e804348340108191065e06220d1c3f307de06862808fb6832300841a7920d032216bc860816904ae0c220c8c6692445008637f806d065e06440d088290041068633480208313072490f8e5c82e316bc105823082d31c7438f816e82cf0bf47cb416583ba077c0f08cee829f0cec1af87c50f8e38e471f90f5050e2d020a2c01114022b7c57a41338a1e0bd494b837e82530044579412780224482085cfa3045d03b6008923281d70cbc2b8846503ed037e0b289d481a700444e840b9862609aa05bc01115a5024e008897d136e3f244df4085867a0db2041c011028901ce50f864b0c92283201dc011035100e638389a28063153c34f827b214e201200ec105034100660b88f868023006400881cd003a00ec0358031007227bc17c8aac807301cc01d80190022073404184f109f200e4037408380760734018833d003a01ac00c801113de4b1403e4073806200740e6803b00d600640088aa513de14c443940318062056400c8011152500ee06980318022006401889928073163454b40318ada48dc00c8011007200c400c801115261cec55640398a6a1fb45504031803200444c9801900222aac011c0a9154100660e6801d00320b7401880390076155c19e87610f8a1f1c3e68e331c7e1fe48018701004614d432b917b04ea13a4369806f2476118407f83351ecd008e00c87610f9a1fe42ab87c51c66400c380801d039a00e401d803100460ea4037804302d215da018c01d00621a9400c831305ba080c2ab833d0ec233b43e287c70f9a38cc71f87f92006042c2f680730a6a417c8bd887f0c5a170c36b89330d2501ce00c80230aae1d843e687f902162d22011c01d039a00c4035801906260b741ab80110ada0f7c2ab876119da1f143428e330ffa400c38080230f1a00a4039806f0b1a00e41a9803b0ad2120c2d18047013e414c1738e9d1d7606ea039c3a90031011e1a985b7034e398444382d2804700642ab87610f8a38cc80187010f961da401881cd0cd60074035801100460d4c039804709d215545848665047e112c04187f70535011e023801880e700643b087cd0ff249542bb40238aae00643b087cd0ff2042c01189c6808715a41c985a88077027484b40398ec60062018c0df003100a619984be80471e8c00cc01d039a0064011804300de056401c803b006200a418d853500d6268c4bf889313820d0c16c824b10fe3b9c4088815216a1eac71f87690fca1c0c04587270e52083c4d886db026602e421d81a2808700ec01880230e2a05644d14039806200a40218039004500ee01880290636010c29a8023003a00640e685570072056417181990076270443f880f102238cc71f880d0e52040c07d864106e20cdc35f81bc807700a418d8535004601bc13a88111c7e1c9c36988130eee203c71984f1051a190400e81cd0032010c018803902b2155c2b6880d01d2049c4d88771228604d4137403982b2271a018c029003a00640e6806b0a6a1fb4352801d04060aec49a82b48053008c01480190e761db2014c02300321cec00e81cd00d600a4018806f007200ec0e68ad702d201cc519403b86921cec8218b408073008c80f801c80631cec00e8715203e2b5a014c01900460d2439d8b4103a200e200cc0230aae073401887210a6a010c18d801909e213e4037872d02b200a401d8575102238fc39386d3221e0a9c4ba403b84f24b3c4bc4029803213c439681cd00de13e4018831b0a6a155c3f68085007600a456a8aff05b2092c0e140298a6a4b3c01487d6807700c429a87ed00460064278872d00862cc429a802900750216011801909e21cb40e6806f006214d41928557003a02140948e7e810b0a5429a87ed00862cc401dc5350fda155c96780b6803300c418d80430a6a008c2ab81cd003a15cc146880f102219047198e3f058e1c9c36d86d7007603b40ac8019049a062404240198aae15cc4078e331c72)))) (q (q (q (ReplayFast.packedGroup 6 0xed41ac40198dda1b9c335871b00320eec200877100c2123424e80c90d7e0d6207cc333236a1bb4335805505a60c2c07c80191f52100435b86b92356202c79e90d481f3187c40583df21a900a619991b50e421a94018871b232e04042b484611d8a163407c8401095a00a414d87dd0e1a40a41b8413d86fa032206cc07501b104ee195828881f304048cb88bb0fc648ea072c33d003e1f1471982dd06ae159429090d109d603a43808875017d035e32687ba81932c040d480c9162202a406b40c98352035c0728adb01920b4406e8a5b00d6282a072c15f0351035e0ad89b08193032457d833b005e035c588865516260ccc8cf8a5b01ca483c50540e58aca091419d83150c9a1f6c0428e3d10821f1c04886850f3636240e0804c81af2bec0d480d70e722c4a06bc2f30976282c9078a5a819306a455d80c9048a2c4439c8817162503264468563160102ce26292b680f3223c7eb406987f20c82032c06503620adc02c82d5029e3a6c0d6806907ea035c186871b060614b4187871f02d217641c68391072a17743cc8079020a3acc064407981f2168c36685b300f21a1434c81350d4a056c0ac8291006202cc0728849039a212c10340d7856e01640ae8e9701ae06c403483f300ca134c26c83f5027610a41b483b905cd04ee0d8806907e601940ae82b700b204147598e9701ae13640a781ad1d3604ec00d85432592473417e8184827704f4951813b239a01c486f415d82b6035e15b81b100d20fcc03284d309b20fd402c814f1d36035c1c7842902ba03e42d185b30709057615b8059020a3acc23d40d7836201a41f98065056e01640a78e9b01ae0fcc26984d9029a057423d4185880e18e42da415da24a04f469185a281af0adc02c8e99020a3acc0b08367250a0c440e480c9a54611ea034c1b101ae3a7415b8059029e06b4032818d01d20b540348f45020a032400d870102ba057c17391f90c25057614f82eb0aca447c77c4069856e0634074815902b6020c034414f80ca06c415b80592186182c30483c5019215a426e846106d2056c0dd8275058e0ea44258313240e00c2064c105019213742b381a881af3a741e2406985d609d410981a480cb207c0d882b7031a03a416a806507e601a47be806503620fcc15b818d01d20b5455d815d030a02fa034c2a1030a0baa032c1b1078901862a2816902de0ff424e8578800f001c0af83b6800f169419d8023000e007c3e28e39029d001e2d2802305ba0cec189812f0dba1b6436f80d712ca15940f38ad7049646043a380ef23721e1c3bf878108e211dc3b2806100ca1c143b7877300d218bc00341e780461b742d281f314fe0b7419d81e71c721f148668191146507ce19d823b05321f1471c81e7a2062d020a7d1031665008e0f381f30046037c55685a5062e2a840a78563047e08ec13489ef14762a2437f81530041079e01180ff8e7e0eda011caab01fe079c01180de81ff16940f980df155a0c5c07f8aaa83e7056c1db41e782ba0eda07fc245029d03b62b2888c81670c5c18e8220813313bc1b1809903a1022e126823906c500c619c84e303a603fc018854f01161a7c1bc86d302c204a41b080830f960b9c3b483ff096a033c14d807b01660444693814d1ae1022e09483ff010603b40e9833d05321f2c3b480b70116076e10590fb063102e67d182ee8117092c19e82990f961da43e387ab0f8a1ebc16e8333236a1b4c05c80cf01ae0a6c03d80b300ce04443e8803b054e022c0d440318672138c0e98031025208fc105404384c608fc137403182c200c4021818704bd010e04184728063097417384130a9e1a7c38d803122ba0a6c04081e706aa0d4c402847d0bbe430412d86c91f4605548fc88610df639b40d781db08a2010c01d8d7f1abe044465741e78062457421c40318a9e1a7c36984130cda033c018813503f605cc23a82d703ce092c13687a91c663f5c0f940ff8672138c0e980ff082a058433687d3012211f423a82a888fb0d540e48353100a177c384441587fe058433687d30da6140c067915d08fa02dc20a817306aa10e223ec29b0102153c23e816101220b5c38a80bf05520d4c241450384ba0b9c33687d30da6104c25a82a90062354a25ac33d053202e418987c5087a38cc1248805096a07e207fc33909c603fa21cc439063101de03b8310855307cc04c81e681ff058407f8083055202bc209803b0e260b9c65742a9810600ec209871305ce372207fc1d30122140c04180ff0106049c20982e71ae20aa409a8d530222328a154c0910e4503fe1ef81d301fe0b9c15481b48a0715a438d83530fe246bc07f80f90106153c19983df05ce140c0df836f0c4e05c42d684670a5e101c33591b506e21afc81e450386661c6c0e7904d06223ef430a44f99f6e06e227ac159049913c603f8159051913be04a809703dd138e0e9873b067113563bf87810f660a8c7e5876e89970d0409787b7038247c2263c0531e6112fe0578d16897b0c2c799416582ca082a207c3f9081d12d67eb81dc8963073c82680790456399c73484c689573f5456a44a9a1a2274a249d00d041505960b2879c882f0d3c20b44859a0a339c08c8c7c85f30be447443e58be2366a17cc4ed0082390215dc61f07c9031e27d8679018e3f9213cc2db05ba0be2072c26304f20aec07282d688fb0cbc5aa44758476) (ReplayFast.packedGroup 6 0x22c0e6826b04fe025c2b191d70efe1e0c3f5875921fe3f8c13781d70d220ba2045c0f5056e056422786a500621ae4225831b04960b640e881ef01160d340a1828d09ea0fe4278872a828704bc07791d706821352045c08b23ae050c3bf81f110d60db20f7c2b70d72075c22782d904961a94018831b02b2034c0a181dc83af05641a681c917461af473a41d18896113c16c824b0d4a00c418d80f5056e0564041833703a20ad40f7853b069a132c8dd40f5889e03fc07a81c281ff113c05b40f5889e020c12f82b702b2113c35280310e4203fc1b580d305b2092c07a40ff889e1a9401886d70db61b4c15b815901061c8422580ff07c6033c069812f06be0b64125856106860ac434885131df21e9c3bf81d7048d0ade2278128849b118412642b583f20734210824b0636050a158c0d30632070c1fc8582855f0cbc86f40a580da0292154c1350171029605280a2854f10ac35d813285432ba404b89aa842f066410b42439c0a384c12e8cc881b314f42308fe501b214ba10bc1d3042e090c1b6429f994a03246e5427590a609d214dc6430536378c25c8df2853712cc23742919fae08c2103c2b51fae081a0ffcf5f070218040ff428b8c5a000a100c53d04010a261de838684eb0ef41d540c9879a0322136c3cf0191018e03180c884d313cc0644263878e032212ec3c3019109561df80c8829f3abc0a7424d861e1202117c34d0595031e2b380c682cb151c0b2404980920f920a1c33f0285059e0b3861c84570c4c21e42218cee0aba0fdc075060d07ce22285150881079e7aa8461121506ee27b80c883132bdc0c4881716b1062657b814103760cb42b291810f0a21bc0f38a31095222340c48fd50d3606341f385911b2a07240bd8e57060a04d414887ef1c61079e8c08e390f8a0b6c1a090cc83772bdc555831301790306060874883570724191834d062106a631e852e82d7162c030406780ce0322090d11d05cd046e2e48ff908661384200891a8227134c26c84268173044c0b5405d9d3a0f640d6805d0172046c7d181fc823702e474e83d907b606b41e840b980ba3a741ec83db017234ac0908123026a324205cc0b900bb3a741ec83db035a182c02e847b018a0eec08d8f250f2103160628dc0834f1a9c06281a70162337a0d3cc9102422432089c11305dd02e674e83db035a04d408980b8834b14a40d584d305a50616344845a82d70bbc3d281150232323a0b2c6e721f905764838123022e35d20abc1191226360208dc11b02460afa0aac8e502aa045408f8c9882ab35946a58119192104ce09983f50191044e08988c0823732fc08d8c9882a3211422e839e826314a423481310049053e40f8cf1045504361d380c882030d3c116822f039e3ddc25e40fd8cce0ff40b4922e81ef0b241fe40e1816e0b6412f40c5995202c468140c18d4a02b601887210e8902960ad815900221d1204fc0ad1b81027635d843080c30fcc1e280c8808f011c39086a5006201840cc86b508f5018619987210d4a00c41a8814d00c208740d383c0808f020c1ef833308261c8435280310e36011c8cb810100c20ac40b240478fa60a6c04183df0e421a940188ed904160a2c0b580e101b6011a030c061013a027c39086a500620d44041854f00220f7c14d830702aa0cd40528eff0df60dbc0dc40a58fa61aec0dc40618e421a940188351235e066420b822f20fe21443e940478b66043200ac7210d4a00540184019820e11ea00ac27b0871004639086a500620d44199854f010646d400890451f66006406180fd0536457400a8047085e07fc36488d305a6066c7b840478106030c33587210d4a00c438d927f0d7e1ae422585090192005c1ac8127076606ac02b91ee802b03f400480151f660d441998525083a10642318157220a015c46986fb06de00a61f783c9019100660418333236a004482287210d4a00c41a8871b003214a4292840300c23d1c014829b008e3adc060825502ae0b4c10e80a4805302241b885b700510186008801908061c84352803106a2020c8cb8101014a16441ef8061124a0dc2030c333236a3ecc39086a500621c6c14d804704aa3adc10e82d30d8a0aec0dc404785360ccc8da90450cd63b3c21886bf089603242848eb106b100663358333236a153c041871b003215a48e68eff06e21c9437d401981060ccc8da8fb3208a1c8435280311e8e0ccc8da83510a9e1c6c24f801902ae14bc77f846d018a032c14d915d06220b4c10e8f708033148c00c8371005304d430d40198cd6153c7fc843508961032008c66b066646d439086a50062153c38d878d0052004407e80f70b6e0dc46d384030d7e0544030401180520ccc8da86e70cd6104c38d80190e1e3b6c3038011008e1dc4064850706b2055424e4047805219ac19991b5008e04d4250849b228603e61ac80c8808f14a42a7829b083a106425b84a480230ccc8da86e700521c3c3038edb0dda19ac39086a500620d440ab85250ee20324008850700ce0d6465583c517f6108c14d4019805201bc33584090e421a940188351052a020c00c81570a4a1dc406480110a0e019c2eb83b3103e3d742fe8c87199a332c2f18ca1199e18b42dd8653042a44f44194019866646d4376878d0dce19ac1a8854f0e3603e40aa8019008e01d403684a6808f02942d7804680c31dc4246849d0192)) (q (ReplayFast.packedGroup 6 0x7040e4825f05fe0302047c565069203243bf801500ce020c021808f046209bc12b820d05b246e403d80cf064a44a2064d1031df207e2047c6a500620c741a48083025e023c3b7825f049602da047c01500ce070406481d9011e1daa064c01500ce0d242b28141217e024404c86b91f9d030618480b585a207e2008c159002101e60e1820b1c8a0772008c1290106097c19e8749016a077411d82990f8a3a140e1812900f23c8419c8011063102d6094808304be0c4c20981c30ac206641a8884908ae1a14380822d205e0c2c0a682d280c70054401405b80ee06a201ac03510563a043c590930511012618082fd037208440de40458a7e369a01bcd07016232b2001c5d30b9e188c31281cd00063a740868145022220fc01b86a90b12074a01bc0f51989000e2ea81cd004e018c2e985cf0ba2188c312859b000637ac6ff8e231b7200dc2e587890d4201141498d391cce0122022c1cd0b9e000c2e986250221000e3118e670baa073401380630ba61744312859b0b72011414992c300b602d42578003018203240248d311a7610dc69040c99b6236f464f8dbb1ade03246db86f91b7e17b414e874c809301246628ded1f0a032471286f91c3503066d98e01009234d2001c7950f1605dc09387950f1605dc0ba80c11bde36c46548ded1a6235ec064862d042a000c6f386f91be103061308fa11a1e04d46b340458baa018c2e985d10c4a01143ca878b0181011603185d30c4a052c02281248297075c64f4045828a055c65c8e0f008a3e142f8819504863e7c14a814b1b05055e0a280510faa3d4478b82950486444c2678c9904ba36020a5c4cf2225049e9348dde821b04346e540c1804e02d406085cb024b377c6f0825d195101ce78d8e7b0869018e031858b031a018e09281b10baa174c2e786230c4a009c05a80730222065c3c486a100c501ce0a581270ba6160403982c1196501ce039862500cd01ce0a581270baa009c09285cf0ba2330c6638c9103be099423f817900e60ffa0a5c5d50ba602d401381250362173c2e886230c4a167c2dc81570296063c6618cbf032e11e43c787d9071201cc0e9824506d204a20c7c157028a03246db8e19032e1e2435090671c363bf469b86171ed20a542fa8e651c3d055e0a28dfb1bfe32cc6d9819703be1e2435090671c023bf469a8f690bea06ec7028f4f02ad05160a28dfb1966098c6fa4145828a032412e8e08828b32e412a8cbe824f05142ea8027024a174c05a86250b9e04440cb87890d42049a088c1111bfd049e09281b10ba6188c3128063824e189431185d3024a06c403181d720ce03d434e82030326063c2fa829503a2090a0ebcdb304ba36d20e8c59f20ce399407ac0f51c01049e6598cb9193e049c6b482030d39051631284950ba6173c0a2813508610516312802f0c4a16742cd8144824b174c31281cd053e37446e585d11bae04342c08d730b72188c2e781b11ba6166c37c82931bb220fc09241cd8c4a188c7c9418d8c464752092cdad024a0a2c6ea414b998e032470e4073881206c42ea85cf0c461894229802700e607543cc836521321e24350845f0a86052c0c681270d3a20a4010832306520b9a0c6c59d0b364b0c758805b0026101c260813502a9052e2e9859d0b360a7c6e88ca504ba37340a2d2c31d624b6c2604127824e32e464f8f991989049e12e80f520ce36d2039c5d50812114c01385d30b9e17442cd812706de1024229813d028a01cc0ef810d994a09746e640738812114c434807309da01bc0868067197105161498eb123ca11ea093cdd31986044414980af1a710446706825d1985026e2cd809b00263ac2027c133009e10c2080cd6304ca384207fcddf195209b46f4404f9d0618d402740f584ba383a065c589026503067088cc704ba380a03bc0770a5d02d601392bf006e32ca04dc59d072e101a049c01500cd022e1a2809b0d223f5c436886f0f421e1410d91c7029502062248501071604ca034c2fd04f9010e22880158102113c06086b90102005431380430896113c0348083205e02440cc8413011605141b087cb0ed2076a045c3df03710206045844f08961ae4040408b889e112c02180150115023e04b81c281171a9401881590126082c0e182970631005600a80690d72075a034c44f089610e200ac44b00d2113c00a4069889e0582021c0690d72112c2278043010310e4023c2e303320402021c0690d72112c22781610c4e010c227812702c2113c2258015802a1d12021d12704f623340cc8301039e010c84a808e8087020c13d8043008e051419c823f1096083c2a4881c80d3113c034823b03ba113c225831900d203fc22783570d4a00c418b808304f21c8435c853b0116010c0e6832f0392122435e916d091e1e6472e87c50f8e1b4c03d80811c721fac20790f506f609fc1a991270d9a0c4406588a5076d022e07f824b089e01a43528031062e020c13c86bd22da1f1c3d5808b04ce05cc15782790d4a00c418b916d0f8e38fc249408b889e020c034827901fe1a94018831722da1f2c3b487c71c7e1af435c849306ae0cbc72e807b1d1639b4748818d0122084c08880b480d3113c35280310d72112c15b80f5011607e417a83f900d20c240eb92a704ad01a6227808b03f20adc0ac828708960bd4348806881170adc0ac844f01061a9401886b90896) (ReplayFast.packedGroup 6 0xdc17389190076003c01b859100be011c24483e105ce19d401f85e903f900fe008871b0a86159c1d7803f0dea1714307404780f2004201fc0110ace1c6c2a184d708c20594828852f02de101419a403b8022003c01b82e70cea164439c803f008e146c01d4047802200fc17386750e7217f401d403f80220cbc35590d302a1003e008804706e60d3c0e486cb0b220cbc469920d09121bfc1ba800f007e1bd4355860f0b1205bc02b85f900b100fe008837309121bfc9068591065e1ce438d81c9069e234c01f814f10620b3c0448083065e014a044c1b30bf20bc2029c01100a64352041c011065e03ac0d980538b16004401481a302a1003e008832f00a6041c24b860f001e031a03cc58b0195017e2c4801080b30fc407c40558b160042023c037004201ac3a1404382d6004201fc0110ace13ec06c403b88a603fa01bc15f002100c640f80288057000c314401983723a240304011807600fc0088043203e034a008c03f01a6070c1a491030f021ecc3c187590efe025c09780370d4a00c401d8043069a080c00880830032038412f831b016e082c12591b901de0bfc0a180d101aa0a8c0e28685005607ca021c079002300ec0218011006e015402c808d08f6011c0694059806e00ec021805508720d2c191920d0392116434b88d30945015601d80430022037c01b81530289010e02180370d4a00c4041803f04be0c6c070915d0d1601ac91480cf02e607740e080550a4e04bc0694055816a0a1a021c0b7007600dc3528083007e097c125801901c207541ab80d303860c641a4856501de460404b86fd0f020ac48d387b309160a8a01fc1590077058401b86a5002202b201bc0370ade034a01bc1410192058200cc04302b200dc0848369003202e409a803b007d00de00c82e3006e048c08e803b026a04a435380af1f46346a01dc11d024600ec00c8059027201540ae80b119d5016635380b119c100de0af82e30032010c03380df007e016409280c500aa206400a854d0272008433f837f006e1a9a02cc2e3007e00640218159026a1a9c05787931a66047c68b40558032010c1928159024a131c09f403f8076006474f82a90162121201dc01902be010c0ac80e9022e0e4c08c82e305524a346e1401982be010c06f836b02b2006407880d2803305640218055007600640af82e30106017c0448f3100b200fa044c15f00860c9409f85490a09017e01d815f05c600640218067064a056409a879300be02240fe811d11f102261f48015042e06f202fc08305c60bec274806700be022408e83d7013102261718d5517960fa418f81bd0316066428582c280bf349c08e8d1480ab00ec0af801900aa0b8c0338089042e198c02f40898076057c17181590032020c74f811d1a8e04d401f8ce5033202ac43d405585c6019c00a80888077057c0ac804300ce037c08483930e821c4c01d80151b0d00661b4815f0086141403380df003200543a0401982be020c021806701be056402a82510c4e06f405180c3023a038401080890032206447c40c383fa169c06240a3822e0e4c0fe80c50042067c795405580aa03a408b88e701890156021815900aa0424044405581be010c02a811d0112006447c915d0042206200cc0db026a0062044cd7300bf02c44738ce880ab057c06f81d3008607f4062808d0042077440c823d1ae1010e0af808300be0154021805f02be037c1db8683011214241f4801503a60c7c1b480a3015e02ac67f81350205028e6978d3f01621ab466e90ab1a8102261668dd68087017c021805589fa019a021c15f0106056402180a30a9a0c940ac915d027e022478d805506d2049a021c15f0106037c34183b702b2010c051ce710186028a021c15f06d2040c0588043021a343a081cdc7023a3562039c0571cf5017e0af808300ce044402f80df02b20b8c039814702063c2c01fc1b5037a00fc80e410385c6019c09486a7020602c40a48f2b1e5206648fa4149834e00541bf867f087d051e02f811100ce057c041807301be05640a2c021014d01ce171815900e602340538551045d01ce2a6832502b20b8c03987dd027e0dc40448055024f4094484407385c6049c01f8f3d203a49144848072824f0b8c78581b48223017c0af83690222049409a87dd0252040c1b88042824b3204091812680bf057c02f812482530da405c4125808604443c88155026a432448680b1023233a202fc15f01be1d040ac81251d66057c04183250252019c313854d00c204cc02b838b1d9e017a094c44b00cd04961b48125190204d435380af11c64972092c3690246049c09a8124824f1c8c0578518824b047c09184bf0d4d044623d8d2b026a23ea087c8fb1a55010e0218454821b3e8c47340f58912066c01240df8e7a1cec064c1d3088602a40e140c188d215f2049c1850985001e00380de811f161c014408b8676051a023c3ff008e1dfc1fd81c2808f1cec19c8e3f008e0c2c1a480c0808f0d24021922901260504047856501161ae4023809903ba42fc1048acc811704bc18d876f04920b8c1a5901f03ba022c087823081830054033808f0aca050406086b9008e02640ee8149217e1e1411c886f052103061878565028206ac0e5809902921e144378043011e0b8c35f880122ba081c0de819f0669023e04180430aca04bc3528031069203243bf808f2452))) (q (q (ReplayFast.packedGroup 6 0x219203dc52b00f5014602880e6802b006c00a405980b2430a057c6271f2102ae3139058813b0154360409981622cc2044c0b1167d01e603c80b880fb19bc044407b8a3a069202ec05d047e08ec0dd80230052019c47b807b0656013c03e86a314660c5c05e80ea80fb2cb418b8a61017a165c55f407b93de003c51d405d804600a4033917d0161008e0148067000600fc4e381bb00ba23dc4c9832b009e26e401f8003138e02644bf807d0f961da43e387fb047e26040dd8067013a0dec03d808d019e1b8c24382d51072008c12780b280f7019c03d409d807e000c4e3809912fe01f43e587690f8e38fc11f8067013a01ee03d80ba813b00fc02a84310c82230c4ea4099800600fc4e38055065e013c4dc868b245213140f4404f8006015420480ab009d017601f80371355013e02f80ca807b39140584029806e00fc1a4833d135500260cc832b046a0b84127817f22e619f2001c05f0006019c02a806f04d232fa001c05500a6000c02e8133013204d407c4003805211840018135007a02d2001c02900aa00240148053000603e4057402980620154015846111da00bc0338037009e02741cb8399085200a4880867505ce32a204ec05500ba04cc09a809c809f015402982a70cde106c02740f9806201e4880841f03cd03d64258521138d03260648b3e810714a404140f3805604ea077c2fb02a903ae4fd859713c500a60148da7086619f408d870d2069004e2d886690cba004a073c5f704e901de156807681cb04cc022806081c300a40b784010795037e0b4838d005d036e71c83fb0161036647c8c90805b170401640d580aa3702063c0a915d102c60298b4100762ba418b803f138202f456484bb14d6035459980b1018d035601d8ae9007e27040298b41097629ac18b80bd1592212c063c5971541020e23380c6801304cc0048060803b020c00e40d3826601840228065022613e201cc55d0072115a068c0290865031620d9270813718d4340402385ba008a02bc42d1355002606888eb005e118404180570a5e026c1cf84e500120312068cedf07360e742cd909d00c1032e09e81bb1bf502de48880b68193037451840c782de16bc0f640c580ae02d400587e6818742ac79e804e80bb11849204045837a01740df4011808a0042027c04f002103060ff801081734b3400840818102004205bc57d002102d610080108163039400840af85f20042056c8c5002102ae3a7801081470ee4008409989da0042047ce4100210236964801081133d0c00840838ace004203cc4fb0021016627f801080af14f400840538e72004201fc15b002100ee39f8010806315fc008402b8a860042014c53f00210056008867d0181004e2de835a801f00440078543091206640cd801300d600542b38029226a16b438e802b006213ec2e280e680630044007819b0332056c0098015005244d40158e9708ce06748fc84890afa00c407580e700ba13b2018c011001e06640098015005244d438e85ad0ace01ac2a185c48057004438e85ad0ace01ac1978543259217142324029802200542b3801300d6003c0cd819909120cbc0ad802900564b24232846909ba00c4008819d0b621e644308e9d089e43ca018c011065e4b2423285670a8616b438e85c4805700442b38e9700f100a6008801500261ce4007819b09120cbc27d802b0d06482c23280e725910056008801300d6003c0cc8037065e056c01482c5035e06b400a8587034200c200ac675007e030c00a88268053004400780131f1a056c0cc8109033600dc197846500520b9c154402980221ce4014802b833a16c486f81af105200442d785850d8100a623582590da23e9406640138022003c0cd8199091200dc19781c902b619d4173803b005214a4295831104461cbc2348012805300440ad8037001e06640ce819b091200a4389828f00a6428c27d84ff074200ac04740538022003c0cc815b006e066c0ce8029226a1c7438985670b5a150c02984df1d2e04148ae85c480a7003c0cc8713006e00ec173819b065e136c02c80550a3e0b140d78132805300441738675065e014c0848e97020a159c964915d0052137402c80570e85016602e84d1037d015e008871b22ba159c2a183d50dea1712014c01109f613fc26685871f7600ac01440538022004c2b384e109ce13fc1f6403b8022003c0cc803705ce19d40ce819b065e07240ad8543060a0c3412d82bd00763adc80a80f508ca22e4258887500ea207c2bd805280770044197815b2592457423282590e22004c2b384e110ea161c27f8057005603fa009c03b017d003e007803705ce06f402c8627006e004c3a14059801e00dc17381bd00260cbc0e48083122e08b472186bb00b1020e008800f00be00dc17380b9065e4b2448b810a80e700442b385430afa01cc2974079889a138202cc1351cb9015e8858fb721bd00fe33a805280771c4c084803b1afe3724142824501e500ee0848273095642941228d708027017c008803b001e00dc17386750b220cbc0ad854300a6159c01f8331091206d402b80590cf211842fd871123f20594410889b020a004c11040598022159c1978f2f259207d43e987ad0d8d015e0088567018202e47f280e680a702fc0848713053500fe00885670e36150c02c86ab0cf24b3419380131d4500ee008800f006e0b9c39c83b1001e) (ReplayFast.packedGroup 6 0x6000805f0006189c02a80e4800300fc0058005000e0c5c000806f05aa0b843ba8038801700140038317000201bc01d803f00160b7433a8993097603c451d82771281002e01f8005000e0c5c000806f067a000c313877509320d744c986850f8e03d471f800b010226e2005c007000a000c31385ab0c820272003c007000a00040378053155a148401f89d4800f0014000806f00a6000c313803f13aa036c8d087c515ae028417090ad146500160028007000201bc029803b0006189c57c800b15c214ec01f805713561dfc04a91a11c7e2b3455a8685013a1904394831b15260b84856400b800e00ec0018347000201bc2ae8005015e1a1439b886f0f0a00fc02b4005800a001e01d8a53000e014c01d8a050016064455a400b8076000403791a10e2a26ac0c38a92800f02c401f803b000e26ac01d81d5000201bc02f80530006189c02a809715f246845668fc9156a1a1457081990b2e027406181b8800f00ec5294005807600f45024001800200143c88031007e001c23080050002017c00180790b520a9403940078062002c000801f000a001c05287910076017c001862700aa01640308133008a02ac06f838d05ce03dc070809d002217242648253045218ec01282710199002e0038001003e001405280290f22017c01d80030c4e02bc03e8183016e04840224007800a00043c8801f00be000c3138055000e24040094007800200143c8805f0006189c02a8007044e003405b4007800a00043c8803b00be000c3138055013a001c1d68133008a002c2ec82e7043a088c0b4827102a900160008005007e029a009c007001b04cc005c3830005001e02f80030c4e010a002c001003e0664003807500160014012400b8062001c29483f703320d3c000809100be000c313800d002a03ec1d283ad09c202c40fd87010e160ff404e86850ac2111c39940078062066401580030c4e001c01991cc800f06641a78001003e017c001862700aa001401285b3039e08b434286b30d2e00642058133000201b402a8011052a024425780530006189c00b85dd1f6e0f740db82e11ce2078c013800b020201440038dbc80172b344b7400580be000c313805500163b1c09940018062017c01580030c4e01540008013000a0d3c0cc8ddd06160c3c297807b07e5001602f80030c4e015409980010fe2001435980130032000c1c6803100021fc400286b3002600642ee8003072a005c147801f00be00ec3138fb7003a006c234861309ba0b9c022401d80021fc400980050d6600640018395007e007c02f8055020a009438c8135021e34ac64c811501b10066018802b010610ea00bc0310056000c1c884610875004e0188001000a1a5401f801f00be00ac01d80030c4e14a4296801d0046006420385c50016041400984e1002e0e8c02280c101c60b9a011c0310a5a14a4000800500be00ac02980030c4e0154004834f03323774034830b00b60204341816d227616ba00ec0310a5a14a4000805f0006189c02a83eb0be6137c00e80090dfe3cf479d401d806214b400080050d2a1fc401f801f00be00ac00c85c50039007e02f80030c4e01541d780608033000c3138001212e01ac002805f00aa0064099803b0006189c6d1838f071a03cc0c592088033425c296803b00aa089410f859905ce19d400b8da3013d005e02f806300050016000805f0006189c02a809d026600c43f8802b0bb205a407b80050a5e118423383a3221605c402082fd011900160298071013620bc00740018162000c02a862700be04cc001862700aa016401880050d0a000c313809d0bb200fc2128017000200ac029805501ee0064297846108ce442c4b980a3000e34f200cc5d900e240ac04d81cb05bd005e001805502d21fa41d68bb4800300c40018627000a1a1404e85d90056015409a8041026e000400b80190746106c02c80fc803300c42ec802b00a6000c1c584610255005e01880030c4e02742ec802b015e07dc12683a28003000c31380050d0a0274011803100020104001862700aa08cc92280ad1f6e016407b401380be04141479034800b00c402f802b0006189c02a805900c204cc1d78045000a0cbc00b80230d1606e400c82b90556228c4938f5502ce004c00f808c804700c419780170006189c02f805500c204cc02283af007605f40d685e10242249c11b813109c1005e01880030c4e017c02a80610266011401d802b09a601940dc92050242000415980770cf9001601880030c4e017c02a80610266011401f802b002e134c03281b900023cf4011852f083a001200bc0030c4e017c02a80610266011416a8053002e21248ed8980802f017c02a802f002e04d423d402f807625b40598acc80470a0c140808f1f6d007e7b983d31d9d00160018627037a012414082e50009000e01d8047004600fc00189c7067600bc35d805301b61f14050801f004600fc00189c71692288455284bb02f6439453840478046000c577402f804600fc00189c7005e027434280230d4a2b3404b8098805f00c4001805f005e00fc02a8047018a3fdc24880ef00620154062849101a60552014c0550802196c068402380a601740118029006e2be429c804f140a0c74033803f006e02c4150910322fa1dac3bf81e122ad013e01f8037065e013c570806b06ed00d62e6803480130d3c00440b38282)) (q (ReplayFast.packedGroup 4 0x22c50c4003800e0d5c0064001800e002c12280010006001455f8595012e2c62002c00b00060004002862b159100160058003000e09140764003800e002c12280011346389c3e28e3302590006003800b048a00044dc800310f22752001c00113720014003871b067a000c4bf8e4b1316215c4e04001800e0cec00480030016195400280011466008453f87cf168100260c0800a800b001c00582450012001454d8313161a1f1471c90f5163100160028009001e002c8cf862b14d50026003800b048a264c1898e2d138100160038005137225fc19e8002800b001c0028a1101ba2c62002c0070676000c005862b1431000e0058007048a0c54120864d00fe1f1c3e5879b0fd61da442181e5009a104405d80d70096058c17b81c70b7e09b42f29193105600d4740878b10aa081401686d904550006000800b000e091417080d48003002c0038357000602fc19e871b048a0024000811722fa467c535400180022502001c71b01e2000c0f58005000e4acc3bf87fb001603c42af808b0b2e467c4f18a710a6e021a002c00b0b2e0012001c00b000e14842af808b233e27bc0018a3a80030004049400d80021d0a005c001000e0d5c4e9808901920b4453e818911a9001e0008007006e2bda003c037135600dc0634005a33e2982001ce4b001d) (ReplayFast.packedGroup 2 0x3f0002002c0038003000a27041228e2d0eb61864176886d12fe1e842c88219131500160018001001600248cf80a9000a1644535400981d2000c0008007001609148cf8565015229ac2c880ed14322b2418a80851c7a0b540488ced08ae1a1438091ee800b002c00385650152))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27109 : (runProg 6 (evenMask 217) (s27109,get4 s27109 0) p27109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  intro h8 h12 h40 h60 h63 h64 h68 h72 h76 h78 h80 h84 h88 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s27109 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1147 u88 88),Z5459,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1905 109),Z6392,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2612 113),(R Z7744 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u78 Z281 78),Z4219,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1347,(R Z5590 u103 103),Z1347,Z1347⟩,⟨Z2157,(R Z6724 u68 68),Z2157,Z2157⟩,Z2785⟩,⟨⟨Z557,(R Z4524 u103 103),Z557,Z557⟩,⟨(R u93 Z1486 93),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2279,(R Z6980 u88 88),Z2279,Z2279⟩,Z2999⟩,⟨⟨(R u84 Z923 84),Z5220,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1730,(R Z6004 u68 68),Z1730,Z1730⟩,⟨(R u80 Z2474 80),(R Z7354 u40 40),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3769,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1190,(R (R Z5491 u60 60) u124 124),Z1190,Z1190⟩,⟨Z1962,(R Z6468 u88 88),Z1962,Z1962⟩,⟨(R u84 Z2664 84),(R Z7803 u40 40),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z347 u72 72),Z4314,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1380,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1380,Z1380⟩,⟨Z2182,(R Z6811 u68 68),Z2182,Z2182⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨(R u12 Z581 12),(R (R Z4580 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1527 93),(R (R Z5804 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2316 109),(R Z7060 u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3158⟩,⟨⟨(R u84 Z971 84),Z5254,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1762,Z6080,Z1762,Z1762⟩,⟨(R u113 Z2509 113),(R Z7541 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1216,Z5526,Z1216,Z1216⟩,⟨(R Z2000 u40 40),Z6536,(R Z2000 u40 40),(R Z2000 u40 40)⟩,Z2734⟩,⟨⟨(R u65 Z434 65),Z4388,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,Z5678,Z1402,Z1402⟩,⟨Z2217,(R (R Z6857 u40 40) u68 68),Z2217,Z2217⟩,(R Z2889 u88 88)⟩,⟨⟨Z724,Z4656,Z724,Z724⟩,⟨(R u29 Z1565 29),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2358 109),Z7164,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨Z1042,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1042,Z1042⟩,⟨Z1821,Z6160,Z1821,Z1821⟩,⟨(R u49 Z2526 49),(R (R Z7635 u40 40) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3602⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3877,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1322,(R (R Z5556 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u109 Z2110 109),Z6596,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2769⟩,⟨⟨(R u78 Z503 78),Z4444,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u84 Z1441 84),(R (R Z5722 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2238,Z6910,Z2238,Z2238⟩,(R Z2967 u60 60)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4712 u60 60) u124 124),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5922 u40 40),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z7249 u40 40),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3361⟩,⟨⟨Z1111,Z5427,Z1111,Z1111⟩,⟨Z1850,Z6252,Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R Z7697 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1152,Z5467,Z1152,Z1152⟩,⟨Z1924,Z6416,Z1924,Z1924⟩,⟨(R u113 Z2616 113),(R Z7769 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z291 78),Z4234,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1354,(R (R Z5595 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2162,(R Z6744 u68 68),Z2162,Z2162⟩,(R u63 Z2796 63)⟩,⟨⟨(R Z561 u76 76),(R (R Z4543 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z7009 u40 40),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R Z3023 u60 60)⟩,⟨⟨Z927,Z5230,Z927,Z927⟩,⟨Z1737,(R Z6020 u68 68),Z1737,Z1737⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7390,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1194,Z5497,Z1194,Z1194⟩,⟨Z1968,(R Z6484 u88 88),Z1968,Z1968⟩,(R Z2675 u124 124)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4336,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1385,(R (R Z5644 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2186,(R (R Z6831 u40 40) u68 68),Z2186,Z2186⟩,Z2844⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4608,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1531 93),Z5809,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2322 109),(R (R Z7110 u40 40) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z981,(R Z5260 u103 103),Z981,Z981⟩,⟨Z1788,Z6096,Z1788,Z1788⟩,⟨(R u113 Z2513 113),Z7547,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3847,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1254,Z5533,Z1254,Z1254⟩,⟨Z2067,Z6544,Z2067,Z2067⟩,Z2748⟩,⟨⟨(R u65 Z447 65),Z4402,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1407,Z1407⟩,⟨Z2222,(R (R Z6861 u40 40) u68 68),Z2222,Z2222⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z748 u16 16),(R (R Z4664 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5850 u60 60) u124 124),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7177,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨(R u93 Z1070 93),Z5298,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,Z6184,Z1828,Z1828⟩,⟨(R u49 Z2530 49),(R Z7641 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3881,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1329,(R Z5561 u103 103),Z1329,Z1329⟩,⟨(R u109 Z2122 109),(R Z6616 u40 40),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2773⟩,⟨⟨Z512,Z4462,Z512,Z512⟩,⟨(R u29 Z1468 29),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2242,(R Z6924 u40 40),Z2242,Z2242⟩,Z2979⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4723 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5960 u68 68),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2421 109),Z7285,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3395⟩,⟨⟨Z1120,Z5437,Z1120,Z1120⟩,⟨Z1861,Z6268,Z1861,Z1861⟩,⟨(R u49 Z2578 49),(R Z7706 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1156,(R (R Z5478 u60 60) u124 124),Z1156,Z1156⟩,⟨(R Z1947 u40 40),Z6436,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2649 u60 60),(R Z7773 u40 40),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z300,Z4240,Z300,Z300⟩,⟨Z1358,Z5603,Z1358,Z1358⟩,⟨Z2171,(R (R Z6756 u40 40) u68 68),Z2171,Z2171⟩,(R u63 Z2807 63)⟩,⟨⟨(R u12 Z567 12),(R Z4560 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5783 u60 60) u124 124),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2301 45),Z7017,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z958 u20 20),Z5242,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1752,Z6049,Z1752,Z1752⟩,⟨(R u49 Z2497 49),(R (R Z7504 u40 40) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3808,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1198 u88 88),(R (R Z5503 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1973,(R Z6504 u40 40),Z1973,Z1973⟩,(R Z2705 u61 61)⟩,⟨⟨(R u8 Z365 8),(R (R Z4359 u60 60) u124 124),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1391,Z5656,Z1391,Z1391⟩,⟨Z2197,(R Z6839 u68 68),Z2197,Z2197⟩,(R (R Z2866 u40 40) u64 64)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4616,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1535 93),(R Z5819 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2330 45),(R Z7120 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3209⟩,⟨⟨(R u84 Z1024 84),(R (R Z5274 u60 60) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1811,Z6128,Z1811,Z1811⟩,⟨(R u113 Z2517 113),(R Z7580 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),Z5538,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6560,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2754⟩,⟨⟨(R u12 Z462 12),(R (R Z4410 u60 60) u124 124),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1411,(R (R Z5695 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2229,(R Z6867 u68 68),Z2229,Z2229⟩,Z2942⟩,⟨⟨(R u80 Z757 80),Z4688,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1591 93),(R (R Z5860 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2382,Z7209,Z2382,Z2382⟩,Z3325⟩,⟨⟨(R u93 Z1083 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,Z6200,Z1838,Z1838⟩,⟨(R u113 Z2550 113),(R (R Z7660 u40 40) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3886,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1336,(R (R Z5569 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2139,Z6644,Z2139,Z2139⟩,Z2777⟩,⟨⟨(R u12 Z519 12),Z4478,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1473 29),(R (R Z5740 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2249 12),(R Z6951 u40 40),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z2991⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5210,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5984 u68 68) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7332 u88 88),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3403⟩,⟨⟨Z1131,Z5441,Z1131,Z1131⟩,⟨(R Z1868 u68 68),Z6284,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u49 Z2588 49),(R Z7710 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1172,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1172,Z1172⟩,⟨Z1954,(R Z6452 u88 88),Z1954,Z1954⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z7798 u40 40),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4244 u60 60) u124 124),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1368,Z5620,Z1368,Z1368⟩,⟨Z2177,(R (R Z6771 u40 40) u68 68),Z2177,Z2177⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨(R u12 Z574 12),Z4576,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1505 29),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7045 u40 40),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u84 Z967 84),Z5249,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1756,Z6064,Z1756,Z1756⟩,⟨(R u49 Z2505 49),(R Z7523 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1204 8),Z5517,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1989,Z6520,Z1989,Z1989⟩,(R u113 Z2719 113)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z4374,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1395,Z5668,Z1395,Z1395⟩,⟨Z2209,(R (R Z6848 u40 40) u68 68),Z2209,Z2209⟩,(R u128 Z2874 128)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1555 29),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2335 45),(R Z7147 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3304 128)⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R Z5282 u60 60) u124 124),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z1815,Z6144,Z1815,Z1815⟩,⟨Z2522,(R Z7607 u40 40),Z2522,Z2522⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1299 93),Z5547,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2082 u72 72),Z6580,(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z2762⟩,⟨⟨(R u78 Z491 78),Z4431,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u12 Z1416 12),Z5712,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2233,Z6894,Z2233,Z2233⟩,Z2956⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4700 u60 60) u124 124),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R Z1627 u16 16),(R (R Z5869 u60 60) u124 124),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2386 45),(R Z7235 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3335⟩,⟨⟨Z1098,Z5420,Z1098,Z1098⟩,⟨Z1845,Z6224,Z1845,Z1845⟩,⟨(R u113 Z2554 113),(R (R Z7665 u40 40) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3639⟩⟩,⟨⟨⟨(R Z244 u77 77),Z4200,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1343,Z5575,Z1343,Z1343⟩,⟨Z2150,Z6692,Z2150,Z2150⟩,Z2781⟩,⟨⟨Z551,(R (R Z4503 u60 60) u124 124),Z551,Z551⟩,⟨(R u29 Z1478 29),(R (R Z5750 u60 60) u124 124),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u12 Z2260 12),(R Z6973 u88 88),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R Z2995 u124 124)⟩,⟨⟨Z908,Z5215,Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5993 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z7344,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3437⟩,⟨⟨(R Z1143 u88 88),Z5449,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1873 45),Z6368,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2602 113),Z7735,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1148,Z5460,Z1148,Z1148⟩,⟨(R u109 Z1906 109),(R Z6404 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2613 113),(R Z7745 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4223 u103 103),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1348,Z5592,Z1348,Z1348⟩,⟨Z2158,(R Z6737 u68 68),Z2158,Z2158⟩,Z2786⟩,⟨⟨Z558,Z4532,Z558,Z558⟩,⟨(R u93 Z1488 93),(R Z5766 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2290 u76 76),(R Z6984 u40 40),(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u63 Z3012 63)⟩,⟨⟨(R u84 Z924 84),Z5224,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1733,(R Z6008 u68 68),Z1733,Z1733⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z7362 u40 40),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3771,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1191,Z5492,Z1191,Z1191⟩,⟨Z1963,(R Z6472 u88 88),Z1963,Z1963⟩,⟨(R u84 Z2667 84),(R Z7809 u40 40),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4316,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1381,(R Z5630 u103 103),Z1381,Z1381⟩,⟨Z2183,(R (R Z6818 u68 68) u88 88),Z2183,Z2183⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R u12 Z585 12),Z4584,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1528 93),Z5805,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2318 109),(R Z7087 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u84 Z972 84),(R (R Z5255 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1763,Z6084,Z1763,Z1763⟩,⟨(R u113 Z2510 113),(R Z7542 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1217 8),Z5527,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2001 u40 40),(R Z6537 u40 40),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2742⟩,⟨⟨(R u65 Z440 65),(R Z4390 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1403,(R Z5680 u103 103),Z1403,Z1403⟩,⟨Z2219,(R (R Z6858 u40 40) u68 68),Z2219,Z2219⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z745 u16 16),Z4659,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5840 u60 60) u124 124),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7165,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨(R u29 Z1044 29),(R Z5290 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,Z6164,Z1822,Z1822⟩,⟨(R u49 Z2527 49),(R Z7636 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3878,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1323,Z5557,Z1323,Z1323⟩,⟨(R u109 Z2115 109),(R Z6604 u40 40),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2770⟩,⟨⟨(R u78 Z504 78),Z4455,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u84 Z1444 84),(R Z5725 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2239,Z6912,Z2239,Z2239⟩,(R Z2968 u60 60)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4716,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5926,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u45 Z2397 45),(R Z7257 u40 40),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3363⟩,⟨⟨Z1114,(R (R Z5428 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1852,Z6256,Z1852,Z1852⟩,⟨Z2575,Z7698,Z2575,Z2575⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1153,(R (R Z5470 u60 60) u124 124),Z1153,Z1153⟩,⟨Z1943,(R Z6420 u40 40),Z1943,Z1943⟩,⟨(R u113 Z2617 113),(R Z7770 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,Z4236,Z292,Z292⟩,⟨Z1355,Z5596,Z1355,Z1355⟩,⟨Z2164,(R Z6748 u68 68),Z2164,Z2164⟩,Z2797⟩,⟨⟨(R Z562 u76 76),(R (R Z4544 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1493 93),Z5774,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),(R Z7011 u40 40),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3041⟩,⟨⟨Z934,(R (R Z5232 u60 60) u124 124),Z934,Z934⟩,⟨Z1749,(R Z6024 u68 68),Z1749,Z1749⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z7493 u40 40),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1195 u88 88),Z5499,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1969,(R Z6488 u88 88),Z1969,Z1969⟩,Z2681⟩,⟨⟨(R u8 Z354 8),(R Z4340 u103 103),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1388,(R (R Z5647 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2187,(R Z6832 u68 68),Z2187,Z2187⟩,Z2847⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4610 u60 60) u124 124),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5811 u60 60) u124 124),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2323 109),(R Z7111 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3183 u61 61)⟩,⟨⟨Z988,(R (R Z5265 u60 60) u124 124),Z988,Z988⟩,⟨Z1789,Z6104,Z1789,Z1789⟩,⟨(R u113 Z2514 113),(R Z7567 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3850,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),(R Z5534 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2068,Z6548,Z2068,Z2068⟩,Z2749⟩,⟨⟨(R u65 Z452 65),Z4404,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1408,(R Z5685 u103 103),Z1408,Z1408⟩,⟨Z2223,(R Z6863 u68 68),Z2223,Z2223⟩,(R u113 Z2933 113)⟩,⟨⟨Z750,(R (R Z4682 u60 60) u124 124),Z750,Z750⟩,⟨(R u93 Z1580 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2363 109),(R Z7180 u40 40),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3318⟩,⟨⟨(R u93 Z1076 93),Z5299,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,(R Z6188 u88 88),Z1832,Z1832⟩,⟨(R u49 Z2531 49),(R (R Z7644 u40 40) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3617⟩⟩,⟨⟨⟨Z218,Z3883,Z218,Z218⟩,⟨Z1330,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1330,Z1330⟩,⟨(R u109 Z2128 109),(R Z6620 u40 40),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2774⟩,⟨⟨(R u12 Z513 12),Z4472,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1469 29),(R Z5730 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2243,Z6925,Z2243,Z2243⟩,Z2982⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4724 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5964 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z7312 u40 40),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3397⟩,⟨⟨Z1121,Z5438,Z1121,Z1121⟩,⟨Z1865,Z6272,Z1865,Z1865⟩,⟨(R u49 Z2579 49),(R Z7707 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1158,(R Z5482 u103 103),Z1158,Z1158⟩,⟨(R Z1948 u40 40),Z6440,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7774 u40 40),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4241 u60 60) u124 124),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1359,(R (R Z5605 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2174,(R Z6757 u68 68),Z2174,Z2174⟩,Z2810⟩,⟨⟨(R u12 Z568 12),Z4566,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1501 29),(R (R Z5786 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2302 45),Z7029,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R Z959 u20 20),(R (R Z5244 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1753,Z6052,Z1753,Z1753⟩,⟨(R u49 Z2499 49),(R Z7505 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1199 u88 88),(R (R Z5506 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1974,Z6508,Z1974,Z1974⟩,(R u113 Z2708 113)⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z4360 u60 60) u124 124),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1392,Z5658,Z1392,Z1392⟩,⟨Z2198,(R (R Z6840 u40 40) u68 68),Z2198,Z2198⟩,(R u128 Z2868 128)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4621 u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2331 45),Z7121,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u84 Z1030 84),Z5275,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1812 u103 103),Z6132,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2518 113),(R Z7589 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6564,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2755⟩,⟨⟨(R u12 Z463 12),(R (R Z4412 u60 60) u124 124),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1412,(R (R Z5699 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2230,(R Z6876 u68 68),Z2230,Z2230⟩,Z2946⟩,⟨⟨(R u80 Z758 80),(R (R Z4697 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1593 93),(R (R Z5863 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2383 45),(R Z7227 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3328⟩,⟨⟨Z1091,(R (R Z5307 u60 60) u124 124),Z1091,Z1091⟩,⟨(R Z1840 u40 40),(R Z6204 u40 40),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2551 113),(R (R Z7662 u40 40) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4195,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1337,Z5570,Z1337,Z1337⟩,⟨Z2144,Z6648,Z2144,Z2144⟩,Z2778⟩,⟨⟨(R u12 Z522 12),Z4492,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1474 29),(R (R Z5744 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2251 12),Z6952,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z2992⟩,⟨⟨Z883,Z5211,Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5988 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7335 u40 40) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3405⟩,⟨⟨Z1139,Z5445,Z1139,Z1139⟩,⟨(R Z1869 u68 68),Z6288,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u49 Z2589 49),Z7716,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1174,(R Z5486 u103 103),Z1174,Z1174⟩,⟨Z1956,(R Z6456 u88 88),Z1956,Z1956⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z7799 u40 40),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z320,Z4246,Z320,Z320⟩,⟨Z1369,(R (R Z5622 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2178,(R Z6772 u68 68),Z2178,Z2178⟩,(R Z2835 u127 127)⟩,⟨⟨(R u12 Z575 12),(R (R Z4577 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1507 29),(R Z5794 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2313 109),Z7046,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u84 Z968 84),(R Z5250 u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1759,Z6068,Z1759,Z1759⟩,⟨(R u113 Z2506 113),(R Z7531 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u8 Z1209 8),(R (R Z5518 u60 60) u124 124),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1996,Z6524,Z1996,Z1996⟩,(R u113 Z2720 113)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4382,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1396,(R (R Z5669 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2210,(R Z6849 u68 68),Z2210,Z2210⟩,(R u128 Z2877 128)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1556 29),(R Z5826 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2337 45),(R Z7148 u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),Z5283,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R Z1817 u103 103),Z6148,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2523 49),(R Z7608 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1304,(R (R Z5548 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2083,Z6584,Z2083,Z2083⟩,Z2763⟩,⟨⟨(R u78 Z492 78),Z4434,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u12 Z1419 12),(R (R Z5714 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2235,Z6897,Z2235,Z2235⟩,Z2964⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4709 u60 60) u124 124),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R Z1628 u64 64),Z5886,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2393 45),(R Z7240 u40 40),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3337⟩,⟨⟨Z1102,Z5421,Z1102,Z1102⟩,⟨Z1846,Z6228,Z1846,Z1846⟩,⟨(R u113 Z2555 113),(R Z7668 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3641⟩⟩,⟨⟨⟨Z247,Z4207,Z247,Z247⟩,⟨Z1344,(R (R Z5578 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2151,Z6696,Z2151,Z2151⟩,Z2782⟩,⟨⟨Z554,(R (R Z4504 u60 60) u124 124),Z554,Z554⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5758 u60 60) u124 124),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2269,(R (R Z6974 u40 40) u88 88),Z2269,Z2269⟩,(R Z2996 u124 124)⟩,⟨⟨(R u84 Z920 84),Z5216,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1712,(R Z5996 u68 68),Z1712,Z1712⟩,⟨(R u128 Z2467 128),(R Z7345 u40 40),(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3439⟩,⟨⟨(R Z1144 u88 88),(R (R Z5451 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1879 45),(R Z6372 u40 40),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2603 113),(R Z7741 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3733,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1149,(R (R Z5461 u60 60) u124 124),Z1149,Z1149⟩,⟨(R u109 Z1917 109),Z6408,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2614 113),(R Z7746 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z283,(R Z4224 u103 103),Z283,Z283⟩,⟨Z1349,Z5593,Z1349,Z1349⟩,⟨Z2159,(R (R Z6740 u40 40) u68 68),Z2159,Z2159⟩,Z2787⟩,⟨⟨(R Z559 u76 76),(R (R Z4541 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1489 93),Z5769,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6985,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u63 Z3017 63)⟩,⟨⟨(R u84 Z925 84),(R Z5227 u103 103),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1735,(R Z6012 u68 68),Z1735,Z1735⟩,⟨(R u128 Z2478 128),(R Z7370 u40 40),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1192,Z5495,Z1192,Z1192⟩,⟨Z1966,(R Z6476 u88 88),Z1966,Z1966⟩,⟨(R u84 Z2670 84),(R Z7813 u40 40),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4330,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1383,(R (R Z5635 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2184,(R (R (R Z6821 u40 40) u68 68) u88 88),Z2184,Z2184⟩,Z2840⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4592 u103 103),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5807,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2319 109),(R Z7099 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z979,Z5256,Z979,Z979⟩,⟨Z1765,Z6088,Z1765,Z1765⟩,⟨(R u113 Z2511 113),(R Z7543 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1221 8),(R (R Z5529 u60 60) u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2002 u40 40),(R Z6540 u40 40),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z2743⟩,⟨⟨(R u65 Z441 65),(R Z4392 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,(R Z5681 u103 103),Z1404,Z1404⟩,⟨Z2220,(R (R Z6859 u40 40) u68 68),Z2220,Z2220⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z746 u16 16),(R (R Z4662 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5844 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2360 109),Z7174,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R u29 Z1050 29),Z5294,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1826,Z6172,Z1826,Z1826⟩,⟨(R u49 Z2528 49),(R Z7638 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3879,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1327,(R Z5559 u103 103),Z1327,Z1327⟩,⟨(R u109 Z2116 109),(R Z6608 u40 40),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2771⟩,⟨⟨Z505,(R (R Z4459 u60 60) u124 124),Z505,Z505⟩,⟨(R u84 Z1450 84),(R Z5727 u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2240,(R Z6920 u88 88),Z2240,Z2240⟩,(R Z2970 u60 60)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4721 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5942,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7265 u40 40),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3368⟩,⟨⟨Z1118,Z5431,Z1118,Z1118⟩,⟨Z1855,Z6260,Z1855,Z1855⟩,⟨(R u49 Z2576 49),Z7703,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1154,Z5474,Z1154,Z1154⟩,⟨(R Z1945 u40 40),Z6424,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2626,(R Z7771 u40 40),Z2626,Z2626⟩⟩,⟨⟨(R u78 Z293 78),Z4238,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1356,Z5598,Z1356,Z1356⟩,⟨Z2165,(R (R Z6752 u68 68) u88 88),Z2165,Z2165⟩,(R u63 Z2801 63)⟩,⟨⟨(R Z563 u76 76),Z4556,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1495 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2298 45),(R Z7012 u40 40),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3045⟩,⟨⟨Z936,Z5233,Z936,Z936⟩,⟨Z1750,Z6036,Z1750,Z1750⟩,⟨(R u49 Z2490 49),(R Z7501 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3797,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1196 u88 88),(R (R Z5500 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1971,Z6496,Z1971,Z1971⟩,(R u49 Z2682 49)⟩,⟨⟨(R u8 Z356 8),Z4356,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1389,(R (R Z5650 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2188,(R Z6834 u68 68),Z2188,Z2188⟩,Z2853⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4611 u60 60) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z5814 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2325 109),(R Z7114 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u84 Z1017 84),Z5272,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1799,Z6120,Z1799,Z1799⟩,⟨(R u113 Z2515 113),(R (R Z7570 u40 40) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3852,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1267 29),Z5535,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2070,Z6552,Z2070,Z2070⟩,Z2750⟩,⟨⟨(R Z455 u77 77),Z4406,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1409,Z5693,Z1409,Z1409⟩,⟨Z2224,(R Z6864 u68 68),Z2224,Z2224⟩,(R u113 Z2934 113)⟩,⟨⟨(R u80 Z755 80),(R (R Z4683 u60 60) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1581 93),(R (R Z5857 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7181,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3319⟩,⟨⟨(R u93 Z1077 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,Z6192,Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R (R Z7652 u40 40) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1331,(R Z5564 u103 103),Z1331,Z1331⟩,⟨Z2133,(R Z6624 u40 40),Z2133,Z2133⟩,Z2775⟩,⟨⟨(R u12 Z515 12),Z4476,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1470 29),Z5733,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2246 12),Z6927,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z2989⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5208,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5968 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,(R Z7320 u88 88),Z2435,Z2435⟩,Z3399⟩,⟨⟨Z1127,Z5439,Z1127,Z1127⟩,⟨(R Z1866 u68 68),Z6276,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u49 Z2586 49),(R Z7708 u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1167,(R Z5483 u103 103),Z1167,Z1167⟩,⟨(R Z1950 u40 40),Z6444,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2651 u20 20),Z7776,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4242 u60 60) u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1360,Z5612,Z1360,Z1360⟩,⟨Z2175,(R (R Z6767 u68 68) u88 88),Z2175,Z2175⟩,Z2817⟩,⟨⟨(R u12 Z569 12),Z4568,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1502 29),(R Z5790 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2303 45),(R Z7041 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z960 u20 20),Z5247,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1754,(R Z6056 u88 88),Z1754,Z1754⟩,⟨(R u49 Z2500 49),(R Z7514 u40 40),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3811,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1200,(R Z5513 u103 103),Z1200,Z1200⟩,⟨Z1975,Z6512,Z1975,Z1975⟩,(R u113 Z2713 113)⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4364,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1393,(R (R Z5660 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2199,(R Z6841 u68 68),Z2199,Z2199⟩,Z2869⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R (R Z4637 u60 60) u103 103) u124 124),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1553,(R Z5821 u103 103),Z1553,Z1553⟩,⟨(R u45 Z2332 45),(R Z7129 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),Z5279,(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨(R Z1813 u103 103),Z6136,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2519 113),(R Z7597 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),Z5540,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6572 u40 40),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2756⟩,⟨⟨(R u12 Z473 12),Z4414,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1413,(R (R Z5702 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2231,Z6890,Z2231,Z2231⟩,Z2952⟩,⟨⟨(R u80 Z759 80),(R (R Z4698 u60 60) u124 124),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1604 u127 127),Z5864,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2384 45),(R (R Z7230 u40 40) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3331⟩,⟨⟨Z1095,(R (R Z5310 u60 60) u124 124),Z1095,Z1095⟩,⟨(R Z1843 u40 40),Z6208,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2552 113),(R (R Z7663 u40 40) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4196,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,Z5573,Z1341,Z1341⟩,⟨Z2145,Z6676,Z2145,Z2145⟩,Z2779⟩,⟨⟨Z531,Z4494,Z531,Z531⟩,⟨(R u29 Z1475 29),Z5745,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u12 Z2255 12),(R Z6959 u88 88),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z906 u20 20),Z5212,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5989 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7336 u88 88),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3432⟩,⟨⟨Z1140,(R Z5446 u103 103),Z1140,Z1140⟩,⟨(R Z1870 u68 68),Z6360,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u49 Z2590 49),(R Z7733 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3765,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1186,Z5489,Z1186,Z1186⟩,⟨Z1957,(R Z6460 u88 88),Z1957,Z1957⟩,⟨Z2660,(R Z7800 u40 40),Z2660,Z2660⟩⟩,⟨⟨Z340,Z4247,Z340,Z340⟩,⟨Z1370,(R Z5627 u103 103),Z1370,Z1370⟩,⟨Z2179,(R (R Z6798 u40 40) u68 68),Z2179,Z2179⟩,(R Z2836 u103 103)⟩,⟨⟨(R u12 Z579 12),(R (R Z4578 u60 60) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1509 29),Z5798,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2314 109),Z7055,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u84 Z969 84),Z5251,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1760,(R Z6072 u40 40),Z1760,Z1760⟩,⟨(R u113 Z2507 113),(R Z7539 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u8 Z1211 8),Z5519,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z1998 u40 40),Z6528,(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u113 Z2726 113)⟩,⟨⟨Z406,Z4384,Z406,Z406⟩,⟨Z1400,Z5675,Z1400,Z1400⟩,⟨Z2211,(R Z6850 u68 68),Z2211,Z2211⟩,(R u128 Z2880 128)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4643 u103 103),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2356 109),(R Z7149 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 Z3306 128)⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R Z5286 u103 103),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1818,Z6152,Z1818,Z1818⟩,⟨(R u49 Z2524 49),(R Z7609 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,Z5549,Z1307,Z1307⟩,⟨(R u45 Z2084 45),Z6588,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2764⟩,⟨⟨Z495,Z4435,Z495,Z495⟩,⟨(R u12 Z1425 12),(R Z5717 u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2236,Z6898,Z2236,Z2236⟩,Z2965⟩,⟨⟨(R u80 Z813 80),(R (R Z4710 u60 60) u124 124),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5902,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7241,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3339⟩,⟨⟨Z1107,Z5425,Z1107,Z1107⟩,⟨Z1847,Z6244,Z1847,Z1847⟩,⟨(R u113 Z2556 113),(R Z7680 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u8 Z251 8),Z4212,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1345,(R (R Z5581 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2153,(R Z6720 u68 68),Z2153,Z2153⟩,Z2783⟩,⟨⟨Z555,Z4506,Z555,Z555⟩,⟨(R u93 Z1484 93),(R Z5763 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2270,(R Z6975 u88 88),Z2270,Z2270⟩,Z2997⟩,⟨⟨(R u84 Z921 84),Z5217,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1723,(R (R Z6000 u40 40) u68 68),Z1723,Z1723⟩,⟨(R u80 Z2468 80),Z7346,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3460⟩,⟨⟨(R Z1145 u88 88),Z5455,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1880 45),Z6384,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2604 113),(R Z7742 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1151,(R Z5465 u103 103),Z1151,Z1151⟩,⟨(R Z1920 u103 103),Z6412,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2615 113),Z7748,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u78 Z290 78),Z4227,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1353,Z5594,Z1353,Z1353⟩,⟨Z2160,(R Z6741 u68 68),Z2160,Z2160⟩,(R u63 Z2795 63)⟩,⟨⟨(R Z560 u76 76),(R (R Z4542 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1490 93),Z5770,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6987,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u63 Z3018 63)⟩,⟨⟨Z926,Z5229,Z926,Z926⟩,⟨Z1736,(R Z6016 u68 68),Z1736,Z1736⟩,⟨(R u80 Z2479 80),(R Z7375 u40 40),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3467⟩⟩,⟨⟨⟨Z35,Z3774,Z35,Z35⟩,⟨Z1193,(R (R Z5496 u60 60) u124 124),Z1193,Z1193⟩,⟨Z1967,(R Z6480 u88 88),Z1967,Z1967⟩,(R u84 Z2673 84)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4332,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1384,(R (R Z5640 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2185,(R (R Z6822 u68 68) u88 88),Z2185,Z2185⟩,Z2841⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4595,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1530 93),(R (R Z5808 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2320 109),(R Z7107 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z980,Z5259,Z980,Z980⟩,⟨Z1770,Z6092,Z1770,Z1770⟩,⟨(R u113 Z2512 113),(R Z7544 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3843,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1223 u20 20),Z5530,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2003,Z6541,Z2003,Z2003⟩,Z2744⟩,⟨⟨(R u65 Z446 65),Z4394,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R Z5682 u103 103),Z1406,Z1406⟩,⟨Z2221,(R (R Z6860 u40 40) u68 68),Z2221,Z2221⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z747 u16 16),(R (R Z4663 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5847 u60 60) u124 124),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2361 109),(R Z7176 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨(R u29 Z1051 29),(R (R Z5295 u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1827,Z6180,Z1827,Z1827⟩,⟨(R u49 Z2529 49),(R Z7640 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3880,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1328,(R Z5560 u103 103),Z1328,Z1328⟩,⟨(R u109 Z2121 109),(R Z6612 u40 40),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2772⟩,⟨⟨(R Z509 u76 76),(R (R Z4460 u60 60) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5728 u103 103),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2241,Z6921,Z2241,Z2241⟩,Z2978⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4722 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1644 80),(R Z5956 u68 68),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2409 109),(R Z7269 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3394⟩,⟨⟨Z1119,(R Z5435 u103 103),Z1119,Z1119⟩,⟨Z1858,(R Z6264 u40 40),Z1858,Z1858⟩,⟨(R u49 Z2577 49),(R Z7705 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1155,Z5476,Z1155,Z1155⟩,⟨(R Z1946 u40 40),Z6432,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2628,(R Z7772 u40 40),Z2628,Z2628⟩⟩,⟨⟨(R Z296 u72 72),Z4239,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1357,(R Z5600 u103 103),Z1357,Z1357⟩,⟨Z2170,(R Z6753 u68 68),Z2170,Z2170⟩,(R u63 Z2804 63)⟩,⟨⟨Z564,(R Z4558 u103 103),Z564,Z564⟩,⟨(R u93 Z1497 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2299 45),(R Z7013 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R Z957 u20 20),Z5241,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1751,Z6040,Z1751,Z1751⟩,⟨(R u49 Z2493 49),(R Z7503 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1197 u88 88),Z5501,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1972,Z6500,Z1972,Z1972⟩,(R u49 Z2700 49)⟩,⟨⟨(R u8 Z359 8),(R (R Z4358 u60 60) u124 124),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1390,Z5654,Z1390,Z1390⟩,⟨Z2189,(R Z6837 u68 68),Z2189,Z2189⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4612 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5818 u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7115 u88 88),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u84 Z1019 84),Z5273,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1800,(R Z6124 u88 88),Z1800,Z1800⟩,⟨(R u113 Z2516 113),(R Z7576 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3853,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),Z5537,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2073,Z6556,Z2073,Z2073⟩,Z2753⟩,⟨⟨Z459,Z4408,Z459,Z459⟩,⟨Z1410,Z5694,Z1410,Z1410⟩,⟨Z2225,(R Z6865 u68 68),Z2225,Z2225⟩,(R u113 Z2939 113)⟩,⟨⟨(R u80 Z756 80),(R (R Z4684 u60 60) u124 124),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1590 93),Z5858,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7207 u40 40),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3320⟩,⟨⟨(R u93 Z1082 93),Z5301,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z6196,Z1834,Z1834⟩,⟨(R u113 Z2549 113),(R Z7655 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1335,Z5567,Z1335,Z1335⟩,⟨Z2136,Z6640,Z2136,Z2136⟩,Z2776⟩,⟨⟨(R u12 Z518 12),Z4477,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1471 29),(R (R Z5735 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2247,Z6948,Z2247,Z2247⟩,Z2990⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5209,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5980 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7324 u40 40),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3401⟩,⟨⟨Z1128,(R (R Z5440 u60 60) u124 124),Z1128,Z1128⟩,⟨(R Z1867 u68 68),Z6280,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2587 49),(R Z7709 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1169,(R Z5484 u103 103),Z1169,Z1169⟩,⟨Z1953,(R Z6449 u88 88),Z1953,Z1953⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7797 u40 40),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4243 u60 60) u124 124),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1362,(R (R Z5614 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2176,(R Z6768 u68 68),Z2176,Z2176⟩,Z2820⟩,⟨⟨(R u12 Z573 12),Z4573,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1504 29),(R Z5791 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2306 45),Z7042,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z962,Z5248,Z962,Z962⟩,⟨Z1755,Z6060,Z1755,Z1755⟩,⟨(R u49 Z2502 49),Z7517,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1203,Z5516,Z1203,Z1203⟩,⟨Z1976,Z6516,Z1976,Z1976⟩,(R u113 Z2714 113)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4370,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1394,Z5667,Z1394,Z1394⟩,⟨Z2203,(R Z6842 u68 68),Z2203,Z2203⟩,(R u128 Z2871 128)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1554 29),(R Z5824 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),(R Z7145 u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z5280,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1814 u103 103),(R Z6140 u40 40),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2521 113),(R Z7605 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1293 93),(R Z5543 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6576,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z2757⟩,⟨⟨(R u12 Z475 12),Z4416,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1414,(R (R Z5705 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2232,(R Z6893 u40 40),Z2232,Z2232⟩,Z2953⟩,⟨⟨(R Z776 u77 77),(R (R Z4699 u60 60) u124 124),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1606,(R (R Z5866 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7231 u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3333⟩,⟨⟨Z1096,Z5418,Z1096,Z1096⟩,⟨(R Z1844 u40 40),Z6212,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2553 113),(R (R Z7664 u40 40) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4198,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1342,(R (R Z5574 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2148,Z6680,Z2148,Z2148⟩,Z2780⟩,⟨⟨Z550,(R (R Z4502 u60 60) u124 124),Z550,Z550⟩,⟨(R u29 Z1477 29),(R (R Z5747 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2257 12),(R Z6971 u88 88),(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z907 u20 20),(R Z5214 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5992 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7341 u88 88),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3434⟩,⟨⟨(R Z1142 u88 88),Z5448,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1871,Z6364,Z1871,Z1871⟩,⟨(R u49 Z2591 49),Z7734,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3767,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1187,Z5490,Z1187,Z1187⟩,⟨Z1960,(R (R Z6464 u40 40) u88 88),Z1960,Z1960⟩,⟨(R u84 Z2661 84),(R Z7801 u40 40),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z343,Z4248,Z343,Z343⟩,⟨Z1376,(R Z5628 u103 103),Z1376,Z1376⟩,⟨Z2180,(R (R Z6810 u40 40) u68 68),Z2180,Z2180⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨(R u12 Z580 12),(R (R Z4579 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1526 u14 14),(R (R Z5799 u60 60) u124 124),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u109 Z2315 109),(R Z7056 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u84 Z970 84),Z5253,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1761,Z6076,Z1761,Z1761⟩,⟨(R u113 Z2508 113),(R Z7540 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u8 Z1215 8),(R Z5524 u103 103),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1999 u40 40),Z6533,(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z2731⟩,⟨⟨Z429,Z4386,Z429,Z429⟩,⟨Z1401,(R (R Z5677 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2212,(R (R Z6856 u40 40) u68 68),Z2212,Z2212⟩,(R u128 Z2883 128)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4644 u103 103),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1564 29),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2357 109),Z7160,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 Z3310 128)⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R Z5287 u103 103),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1820,Z6156,Z1820,Z1820⟩,⟨(R u49 Z2525 49),(R Z7610 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3596⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3876,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1321,Z5554,Z1321,Z1321⟩,⟨Z2107,Z6592,Z2107,Z2107⟩,Z2768⟩,⟨⟨(R u78 Z502 78),(R Z4439 u103 103),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1440,Z5720,Z1440,Z1440⟩,⟨Z2237,(R Z6909 u40 40),Z2237,Z2237⟩,Z2966⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4711 u60 60) u124 124),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5910,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2395 45),Z7246,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3341⟩,⟨⟨Z1108,Z5426,Z1108,Z1108⟩,⟨Z1849,(R Z6248 u88 88),Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R Z7689 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u8 Z263 8),Z4218,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1346,(R (R Z5584 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2156,(R (R Z6723 u40 40) u68 68),Z2156,Z2156⟩,Z2784⟩,⟨⟨Z556,Z4520,Z556,Z556⟩,⟨(R u93 Z1485 93),(R Z5764 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2273,(R Z6979 u88 88),Z2273,Z2273⟩,(R Z2998 u124 124)⟩,⟨⟨(R u84 Z922 84),(R (R Z5219 u60 60) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1729,(R Z6001 u68 68),Z1729,Z1729⟩,⟨(R u128 (R u80 Z2471 80) 128),Z7351,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3462⟩,⟨⟨Z1146,(R Z5456 u103 103),Z1146,Z1146⟩,⟨Z1894,Z6388,Z1894,Z1894⟩,⟨(R u113 Z2605 113),(R Z7743 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27109 ok27109)
