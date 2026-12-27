import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s30902 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 57349) (lf 57349)) (node (lf 127555698213000) (lf 8264916043329066860560) (lf 127555698213000) (lf 127555698213000)) (node (lf 4899528713) (lf 8855446061760190873654) (lf 4899528713) (lf 4899528713)) (node (lf 132506789404873) (lf 8707836055084459556872) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1188989884648439812) (lf 774708755769425936) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 62125695688721) (lf 1134986279256768528) (lf 62125695688721) (lf 62125695688721)) (node (lf 61028197556239) (lf 1135039055815114830) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856913457) (lf 828743699055116308) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 139277) (lf 1135002774548742190) (lf 139277) (lf 139277)) (node (lf 135802102669463) (lf 810743595673223214) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215052822) (lf 1130534358420930582) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852466233) (lf 9076680881059448520742) (lf 7852466233) (lf 7852466233))) (node (node (lf 499733) (lf 1080973872671359048) (lf 499733) (lf 499733)) (node (lf 4228309039) (lf 8265006135112823734324) (lf 4228309039) (lf 4228309039)) (node (lf 140752589652184) (lf 1130538760896692312) (lf 140752589652184) (lf 140752589652184)) (node (lf 3277079) (lf 1153056756886061112) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 7379508356586416799760) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 105558888267840) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930637) (lf 9002749775282748817420) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9597722763) (lf 954870333050617872) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 8264952087519248678956) (lf 12148170899) (lf 12148170899)) (node (lf 7584096333) (lf 137997836484616) (lf 7584096333) (lf 7584096333)) (node (lf 16577896691) (lf 1153012774138593302) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 900819985864613942) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 7527136368864564609070) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159866671304) (lf 1130504672680280102) (lf 123159866671304) (lf 123159866671304)) (node (lf 141304224653533) (lf 1071957873766367280) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 319523) (lf 1135019267223158860) (lf 319523) (lf 319523)) (node (lf 106115624304824) (lf 954862082686828596) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990851) (lf 140754334695542) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 9076843027138708570180) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763625100) (lf 9297978747454954586128) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7181279307) (lf 8855355999663247949896) (lf 7181279307) (lf 7181279307)) (node (lf 139104396091565) (lf 7969876222341210996748) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112709673787525) (lf 864785697394393132) (lf 112709673787525) (lf 112709673787525)) (node (lf 93091568025198314593337380) (lf 8855301941074556616748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 1130531059214909452) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 9076897045045469675542) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136283269) (lf 105558351282211) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564861) (lf 918829987267182638) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 138004682096688) (lf 8389402717) (lf 8389402717)) (node (lf 141304157569216) (lf 1099005860212703280) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 15369347237) (lf 116554004594755) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 7527136373262611120182) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 7231862342004387381256) (lf 15638241477) (lf 15638241477)) (node (lf 3391797) (lf 9003074066341757288518) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122137102) (lf 7822338300747308433424) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 112713566560397) (lf 954875276960628812) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960495) (lf 1153052355886694412) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745239183) (lf 864786796906020910) (lf 11745239183) (lf 11745239183)) (node (lf 9002857884217955877012) (lf 1008900880974069804) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771093) (lf 1130493676355878932) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986798679) (lf 8707755005684329529380) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416376981) (lf 1080971125838446656) (lf 12416376981) (lf 12416376981)) (node (lf 4094074925) (lf 8855446057362144362542) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 1130533261996294212) (lf 794719) (lf 794719)) (node (lf 3383707) (lf 1153029269094957112) (lf 3383707) (lf 3383707))) (node (node (lf 100617059360903) (lf 1080987068958376032) (lf 100617059360903) (lf 100617059360903)) (node (lf 47833655336967) (lf 918834385313693750) (lf 47833655336967) (lf 47833655336967)) (node (lf 7986798663) (lf 7305793433487435923464) (lf 7986798663) (lf 7986798663)) (node (lf 3408193) (lf 9076861061328427384936) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1138821) (lf 1138821)) (node (lf 3020251147) (lf 6715398548333900709904) (lf 3020251147) (lf 3020251147)) (node (lf 5973286981) (lf 7822320312737077985344) (lf 5973286981) (lf 5973286981)) (node (lf 15638241481) (lf 9003074032256896827400) (lf 15638241481) (lf 15638241481))) (node (node (lf 1122439) (lf 819744752043212816) (lf 1122439) (lf 1122439)) (node (lf 62126769446929) (lf 6641611587432091074604) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510207053) (lf 8855446078252865290324) (lf 6510207053) (lf 6510207053)) (node (lf 7584194609) (lf 7305739396888977145876) (lf 7584194609) (lf 7584194609))) (node (node (lf 3288473609) (lf 900827139937992756) (lf 3288473609) (lf 3288473609)) (node (lf 7010591510958326464662) (lf 8855247898978539700270) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 1130494776941264932) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693418338862694456) (lf 9076770953051996094502) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1279072875734794252) (lf 1135017070347386952) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12953575599) (lf 900818886755680308) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 1130537662458789992) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 8781541999571487998020) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3539291) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307651620) (lf 810727103535677456) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107668906181) (lf 954868679890862144) (lf 128107668906181) (lf 128107668906181)) (node (lf 59930162339885) (lf 972854491231944716) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 909820592747806859) (lf 1008895936393117712) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 16308920467) (lf 7379517379178834346028) (lf 16308920467) (lf 16308920467)) (node (lf 6510157841) (lf 1130522262853320712) (lf 6510157841) (lf 6510157841)) (node (lf 2007157) (lf 1098960780235505686) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 100061330038838) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 8265006131814288850990) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 1130531060959739942) (lf 1827037) (lf 1827037)) (node (lf 9445872513899808129212) (lf 1071964470836232240) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368227) (lf 116561319460942) (lf 1368227) (lf 1368227)) (node (lf 140750441922744) (lf 1135006070466002996) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315726437) (lf 8707493781512778776584) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 1153052359644790852) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3342701) (lf 13221666949) (lf 13221666949)) (node (lf 34637904994343) (lf 7822284257551779889168) (lf 34637904994343) (lf 34637904994343)) (node (lf 99740291179273090748661770) (lf 1135017065582280776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104127393965) (lf 8560181039900245147660) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918813498284261508) (lf 918841537910636588) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025331) (lf 900814489246040108) (lf 134702591025331) (lf 134702591025331)) (node (lf 48933972254741) (lf 1130538755796418572) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980596) (lf 882795691481890852) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47832446984199) (lf 954868685058244672) (lf 47832446984199) (lf 47832446984199)) (node (lf 1564851) (lf 954858784151945262) (lf 1564851) (lf 1564851)) (node (lf 761941) (lf 1130511270958104632) (lf 761941) (lf 761941)) (node (lf 1157563658807279808) (lf 1108015258624950320) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 8412526040113556504708) (lf 1080980466318344259) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 8265006136212335362102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 7231871349203642138632) (lf 15906676901) (lf 15906676901)) (node (lf 3408183) (lf 9076897071433748742214) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 9298077826646756917264) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 1080976068271849548) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192090799) (lf 1153012773601722382) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187857) (lf 900827139535339566) (lf 1187857) (lf 1187857)) (node (lf 31339772698647) (lf 8265096202707324796972) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406036) (lf 1130531059751780372) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577872054) (lf 9003074047650059616292) (lf 16577872054) (lf 16577872054))) (node (node (lf 14564139159) (lf 918844286085726280) (lf 14564139159) (lf 14564139159)) (node (lf 8389107757) (lf 7379517383576880857140) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 140754334285892) (lf 1843423) (lf 1843423)) (node (lf 3260681) (lf 9076689898154307928120) (lf 3260681) (lf 3260681))) (node (node (lf 11208532105) (lf 1135039058432458864) (lf 11208532105) (lf 11208532105)) (node (lf 126457260597442) (lf 954863182198456374) (lf 126457260597442) (lf 126457260597442)) (node (lf 16577798375) (lf 8781532959386884407304) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 9076870070726705397868) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 783705505234534416) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 9298059838636526469184) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976939) (lf 9076870015751124008968) (lf 7449976939) (lf 7449976939))) (node (node (lf 1122437) (lf 878307490117713936) (lf 1122437) (lf 1122437)) (node (lf 11216124835161333678096) (lf 783720898934194220) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7583948873) (lf 1135039055815114838) (lf 7583948873) (lf 7583948873)) (node (lf 141303419363561) (lf 8560172037099036901396) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9731948684) (lf 1008905283517022260) (lf 9731948684) (lf 9731948684)) (node (lf 9076653869361651826838) (lf 7527091332868290822190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 1130522264732368932) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056435) (lf 9076870032243798425638) (lf 2056435) (lf 2056435))) (node (node (lf 14899724438) (lf 954875284275494988) (lf 14899724438) (lf 14899724438)) (node (lf 1564847) (lf 8855337974269622157364) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 1130537662727225452) (lf 1876131) (lf 1876131)) (node (lf 3244321) (lf 8560262135479863541828) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 7084369458605781860368) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044953874296258756) (lf 1008911876090413120) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057873069) (lf 140746883989516) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5167521805) (lf 1080943082922860560) (lf 5167521805) (lf 5167521805)) (node (lf 31339638579221) (lf 819749695953223724) (lf 31339638579221) (lf 31339638579221)) (node (lf 12396716463577138528272) (lf 1130537656016338952) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 8389566549) (lf 9076680872263355498518) (lf 8389566549) (lf 8389566549))) (node (node (lf 5704425477) (lf 1008913531129298998) (lf 5704425477) (lf 5704425477)) (node (lf 1515701) (lf 900815588220796974) (lf 1515701) (lf 1515701)) (node (lf 1827027) (lf 1130538757541249062) (lf 1827027) (lf 1827027)) (node (lf 210014640521278) (lf 1044943972181000240) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 55528894341157) (lf 123151745400899) (lf 55528894341157) (lf 55528894341157)) (node (lf 581699) (lf 9298113875234985246772) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 6789068426640514777096) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 8707836089169320017990) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3375473) (lf 1006706695) (lf 1006706695)) (node (lf 25841409253391) (lf 9298023783451228373008) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 1080973869248593992) (lf 1679437) (lf 1679437)) (node (lf 9298240007368015970476) (lf 8560262104693537964044) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918828891648401540) (lf 1008900880973979692) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973625493) (lf 918828887218683948) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632852) (lf 1130494775464869902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041811574325428) (lf 1062939679261065252) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1237139) (lf 105558888177728) (lf 1237139) (lf 1237139)) (node (lf 2056371) (lf 1135002771931119662) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 1130533261190987832) (lf 15101305045) (lf 15101305045)) (node (lf 3219847) (lf 1108019656671526960) (lf 3219847) (lf 3219847))) (node (node (lf 10846928735012479320070) (lf 123158389325910) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747289221) (lf 900819986267308086) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041038983332) (lf 1044909887320358920) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277113) (lf 9076843038133824847960) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 1071952929991475342) (lf 1080943082922950672) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062962225558880396) (lf 116554004594766) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1080995317913796782) (lf 9002893891570336563214) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1140973577) (lf 95663283527726) (lf 1140973577) (lf 1140973577)) (node (lf 34638307581975) (lf 1080958476085805100) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587207) (lf 1130493676490096662) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986913385) (lf 1153056755543883812) (lf 7986913385) (lf 7986913385))) (node (node (lf 14564139145) (lf 109956397858883) (lf 14564139145) (lf 14564139145)) (node (lf 16980123837) (lf 8264961099116549947444) (lf 16980123837) (lf 16980123837)) (node (lf 794713) (lf 1130534361642156102) (lf 794713) (lf 794713)) (node (lf 3490059) (lf 9076770962947600744504) (lf 3490059) (lf 3490059))) (node (node (lf 15637733513) (lf 6641602564839673528336) (lf 15637733513) (lf 15637733513)) (node (lf 126457193447558) (lf 1135007169977630774) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911047) (lf 7969885227341442498568) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 1153056760375722092) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 8855220860888101011472) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047028745) (lf 8265060184905422045248) (lf 7047028745) (lf 7047028745)) (node (lf 9224444023324234301610) (lf 639588116121894924) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490069641) (lf 79170072240144) (lf 13490069641) (lf 13490069641)) (node (lf 3557187603) (lf 7527082324569524437036) (lf 3557187603) (lf 3557187603)) (node (lf 7583948817) (lf 1130484879457419272) (lf 7583948817) (lf 7583948817)) (node (lf 140753663541480) (lf 1153052356423565332) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1543675923) (lf 1135006073083625524) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 8264961095818015064110) (lf 3825655861) (lf 3825655861)) (node (lf 123709622493385) (lf 1130537657895387172) (lf 123709622493385) (lf 123709622493385)) (node (lf 1711436585662906428) (lf 1153056755678101542) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 794689) (lf 1008918479804039244) (lf 794689) (lf 794689)) (node (lf 4362575921) (lf 918833285802065972) (lf 4362575921) (lf 4362575921)) (node (lf 1892515) (lf 1130538762373087342) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 1153040265016705092) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 846771849111306380) (lf 7822239221555506102288) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044953874296258696) (lf 9298167925027583557696) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104396091621) (lf 9002839847275296391180) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95117487743115) (lf 1135014318145765392) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638464533) (lf 864785691690139692) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 1130494775330652172) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 9076843001849941131286) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295408787) (lf 900827140743299136) (lf 14295408787) (lf 14295408787)) (node (lf 516147) (lf 8855337970971087274030) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 138001997414448) (lf 2056403) (lf 2056403)) (node (lf 141304224686273) (lf 1062968266563715120) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10773348927598900822020) (lf 131954482479182) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630403) (lf 8855446060660679245876) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 8707529810309797806088) (lf 7852564517) (lf 7852564517)) (node (lf 3211569) (lf 8707908146763358076998) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1543626759) (lf 3375481) (lf 1543626759) (lf 1543626759)) (node (lf 91276186993368266130636814) (lf 8265042144118633463824) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5167947789) (lf 112155958034508) (lf 5167947789) (lf 5167947789)) (node (lf 7584211047) (lf 9076842996352382992396) (lf 7584211047) (lf 7584211047))) (node (node (lf 9961448974183116652550) (lf 1135001675037114412) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6936804533563976614036) (lf 8855355984270085161004) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307530389) (lf 1130512367651176462) (lf 119311307530389) (lf 119311307530389)) (node (lf 974951) (lf 140748494602276) (lf 974951) (lf 974951))) (node (node (lf 12282159239) (lf 1008911876090257472) (lf 12282159239) (lf 12282159239)) (node (lf 4362575925) (lf 9298113871936450363438) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 140754334187576) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 7969876246530466807864) (lf 3449251) (lf 3449251))) (node (node (lf 12282355879) (lf 138551552344150) (lf 12282355879) (lf 12282355879)) (node (lf 8412670170696942895236) (lf 8855337975369133785142) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 7231952413996934955016) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 1153055659521900632) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (node (lf 26941189365777) (lf 8855391997673941401616) (lf 26941189365777) (lf 26941189365777)) (node (lf 5302214727) (lf 131948912230478) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 9076861011850404134926) (lf 1974385) (lf 1974385))) (node (node (lf 1140957193) (lf 1008913530592428078) (lf 1140957193) (lf 1140957193)) (node (lf 93696104703966975552176150) (lf 6715425586424339398702) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 47834326425623) (lf 1130512368188047382) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986815033) (lf 9076626837863919976486) (lf 7986815033) (lf 7986815033))) (node (node (lf 972878684649324680) (lf 109956934729795) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564735) (lf 7527136372163099492404) (lf 1564735) (lf 1564735)) (node (lf 123709958095064) (lf 1130531064315183192) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490067) (lf 9076870042139403075640) (lf 3490067) (lf 3490067))) (node (node (lf 15637880969) (lf 7527046280379342618640) (lf 15637880969) (lf 15637880969)) (node (lf 57729259987013) (lf 9298113876334496874550) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 9002902895471056437256) (lf 15503777959) (lf 15503777959)) (lf 3260743))))) (node (node (node (node (node (lf 90117) (lf 3408207) (lf 90117) (lf 90117)) (node (lf 127555698196616) (lf 8855211853688846254096) (lf 127555698196616) (lf 127555698196616)) (node (lf 57730333745223) (lf 9298167919530025418806) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175145191) (lf 1153040260990173192) (lf 16175145191) (lf 16175145191))) (node (node (lf 1188989885118226438) (lf 878296495001272336) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 35737416605713) (lf 8855446040869469945872) (lf 35737416605713) (lf 35737416605713)) (node (lf 61028197523471) (lf 1008922871206690900) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584210993) (lf 891794094777827348) (lf 7584210993) (lf 7584210993))) (node (node (lf 3288473613) (lf 1135002771931029550) (lf 3288473613) (lf 3288473613)) (node (lf 100617327796375) (lf 7822230230848925761582) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038389123694614) (lf 1130537656955863062) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7047159865) (lf 7969885243834116915238) (lf 7047159865) (lf 7047159865))) (node (node (lf 761877) (lf 1080973869248479299) (lf 761877) (lf 761877)) (node (lf 516151) (lf 8855301945472603127860) (lf 516151) (lf 516151)) (node (lf 843877) (lf 140754334449752) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 7969885260326791331908) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 7527082309176361648144) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906183) (lf 1008911876090347584) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727060930605) (lf 828739301008605196) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476770955) (lf 89619862044688) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 8855247897879028072492) (lf 16308936883) (lf 16308936883)) (node (lf 6510190609) (lf 1130504670667014152) (lf 6510190609) (lf 6510190609)) (node (lf 16443662547) (lf 891795194289455126) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 900827140072210486) (lf 12013723795) (lf 12013723795)) (node (lf 12416639157) (lf 864786791201767470) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 1130511269750145062) (lf 761931) (lf 761931)) (node (lf 9445872513900345131228) (lf 1107986671322202160) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 352291) (lf 1135019264605519939) (lf 352291) (lf 352291)) (node (lf 1153027620231151800) (lf 98961818501172) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 630578717843881992) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 9003074065242245660740) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3391851) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 7379562399781945344016) (lf 1433647) (lf 1433647)) (node (lf 5167996939) (lf 109956934778952) (lf 5167996939) (lf 5167996939)) (node (lf 132507057627309) (lf 9002893890470824935436) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552868493) (lf 900814494413422636) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337364) (lf 7527172396562072010796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972369429) (lf 1130533258238197772) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664461493) (lf 1153056754604359702) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 954862087049461892) (lf 105564055650368) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548467) (lf 8265060175009817395246) (lf 1548467) (lf 1548467)) (node (lf 794717) (lf 138005084799024) (lf 794717) (lf 794717)) (node (lf 141304157438144) (lf 1108013059601662000) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 12148056197) (lf 116561319477332) (lf 12148056197) (lf 12148056197)) (node (lf 42336097181701) (lf 864791189248278582) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638241445) (lf 7305649318299359805448) (lf 15638241445) (lf 15638241445)) (node (lf 3424565) (lf 9076861042636729712710) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943849737030778894) (lf 918813494592765968) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886871693) (lf 8265096220299510841420) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449927727) (lf 1153055654421626892) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222795) (lf 864786790463569966) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424645268) (lf 1080958476085739564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 1130494775867523092) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 8707836070477622345764) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563860629) (lf 1135012670153392192) (lf 14563860629) (lf 14563860629)) (node (lf 499765) (lf 9298167915131978907694) (lf 499765) (lf 499765)) (node (lf 6376054863) (lf 1130534361507938372) (lf 6376054863) (lf 6376054863)) (node (lf 3178761) (lf 7969885253729721565240) (lf 3178761) (lf 3178761))) (node (node (lf 127005875364007) (lf 1135030262339436640) (lf 127005875364007) (lf 127005875364007)) (node (lf 98530627489893313900199942) (lf 8265060179407863906358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798631) (lf 7969876220142187741192) (lf 7986798631) (lf 7986798631)) (node (lf 3440961) (lf 1153052362060709992) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 3154468875) (lf 7084333429808762830864) (lf 3154468875) (lf 3154468875)) (node (lf 7047028805) (lf 900825484362317888) (lf 7047028805) (lf 7047028805)) (node (lf 16175145161) (lf 9076861008551869251592) (lf 16175145161) (lf 16175145161))) (node (node (lf 13490004103) (lf 878301992559493136) (lf 13490004103) (lf 13490004103)) (node (lf 11215908654132681342992) (lf 7084333445201925619756) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7583948877) (lf 9298167936022699835476) (lf 7583948877) (lf 7583948877)) (node (lf 7584161841) (lf 8560117993903508357140) (lf 7584161841) (lf 7584161841))) (node (node (lf 401425) (lf 918833290969448500) (lf 401425) (lf 401425)) (node (lf 9076653869361651925158) (lf 9297969756748374245422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401685) (lf 137999715532836) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338057388088) (lf 8707908129171172032550) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 12819030159) (lf 112155421147203) (lf 12819030159) (lf 12819030159)) (node (lf 1581247) (lf 7822320306140008218676) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 1130538761970434152) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 9002902928456405270596) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307651596) (lf 8264952072126085890064) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119310502109321) (lf 8265096213702441074752) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792233005) (lf 1062926485121531916) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1155085) (lf 1008885487811190800) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 7527091331768779194412) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7583899665) (lf 1130531058946473992) (lf 7583899665) (lf 7583899665)) (node (lf 7852679253) (lf 1107967979624464406) (lf 7852679253) (lf 7852679253))) (node (node (lf 3556941843) (lf 107214598225974) (lf 3556941843) (lf 3556941843)) (node (lf 1515703) (lf 8855301942174068244526) (lf 1515703) (lf 1515703)) (node (lf 1810643) (lf 1130533259983028262) (lf 1810643) (lf 1810643)) (node (lf 9335178535360133824700) (lf 1098986069003108400) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1400995) (lf 10939449422) (lf 1400995) (lf 1400995)) (node (lf 140750441906360) (lf 954862082821095476) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852597349) (lf 9076428662987640897544) (lf 7852597349) (lf 7852597349)) (node (lf 3375405) (lf 9076897070334237114436) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221798021) (lf 3162479) (lf 13221798021) (lf 13221798021)) (node (lf 26941189316623) (lf 864770299064221712) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772262603) (lf 8855392028460266979400) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368016167116) (lf 8707754992490189996044) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7527046280383705464964) (lf 94568939372588) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 99517816152213) (lf 8265042159511796252716) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 140754333827084) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513849524) (lf 891802890870849572) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1252030384766599174) (lf 954868679756505152) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1564843) (lf 95663283617838) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 1130512370469748792) (lf 8389369933) (lf 8389369933)) (node (lf 3162371) (lf 140753326932016) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 1135023665269669972) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 8855301946572114755638) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 7305658325498614562824) (lf 16443547845) (lf 16443547845)) (node (lf 3424567) (lf 1153056757825585222) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 3473789) (lf 13355786375) (lf 13355786375)) (node (lf 131404458745999) (lf 954842291477528592) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629901) (lf 1135019264605601868) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192058031) (lf 1107963581577953294) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9346855575561) (lf 95668451000366) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508519) (lf 8855392013067104190508) (lf 65424767508519) (lf 65424767508519)) (node (lf 9002984002601856041108) (lf 1130534358286712852) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135805928259766) (lf 9076861023945032040484) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12416360585) (lf 918844280247222339) (lf 12416360585) (lf 12416360585)) (node (lf 1024061) (lf 819754093462863924) (lf 1024061) (lf 1024061)) (node (lf 1843297) (lf 1130522267014070342) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 1153030368606601272) (lf 3293449) (lf 3293449))) (node (node (lf 15637733541) (lf 1135039055815114819) (lf 15637733541) (lf 15637733541)) (node (lf 109964519030918) (lf 100061330128950) (lf 109964519030918) (lf 109964519030918)) (node (lf 15638257863) (lf 9002893888271801679880) (lf 15638257863) (lf 15638257863)) (node (lf 3195205) (lf 1153052362329145452) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 7822203192758487072784) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 918839882334961728) (lf 57729259970569) (lf 57729259970569)) (node (lf 13355938164705535279146) (lf 1153052355618258952) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 13490004101) (lf 900827137522073616) (lf 13490004101) (lf 13490004101)) (node (lf 11216124835161333661712) (lf 8264925065921484406828) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5302198289) (lf 9298240000213807661152) (lf 5302198289) (lf 5302198289)) (node (lf 141303419347177) (lf 8707908119275567382548) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731948680) (lf 1008905279020490804) (lf 9731948680) (lf 9731948680)) (node (lf 9076653868811560468630) (lf 819750794927980590) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 1130531060825522212) (lf 6510288981) (lf 6510288981)) (node (lf 2056427) (lf 1153052357631524902) (lf 2056427) (lf 2056427))) (node (node (lf 14899724430) (lf 112155958018115) (lf 14899724430) (lf 14899724430)) (node (lf 1581121) (lf 9298059832039456702516) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1130538762238869612) (lf 1925351) (lf 1925351)) (node (lf 3277089) (lf 8707836088069808390212) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483200005) (lf 3228003) (lf 2483200005) (lf 2483200005)) (node (lf 103915460010125) (lf 7379517363785671557136) (lf 103915460010125) (lf 103915460010125)) (node (lf 972888033719779464) (lf 1080969471202082880) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104127639757) (lf 7305739392490930634764) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42334217707533) (lf 1080971122617221136) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864371) (lf 8264961094718503436332) (lf 64325255864371) (lf 64325255864371)) (node (lf 12396716473472877395984) (lf 1130538755527983112) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 8389566517) (lf 8560181045397803286550) (lf 8389566517) (lf 8389566517))) (node (node (lf 5704687637) (lf 1135007172595253302) (lf 5704687637) (lf 5704687637)) (node (lf 1581241) (lf 7822320302841473335342) (lf 1581241) (lf 1581241)) (node (lf 1827019) (lf 140754334040102) (lf 1827019) (lf 1827019)) (node (lf 210014103650366) (lf 1062958370958917680) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10773132750418740527108) (lf 123158389325902) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 614467) (lf 1008905279020646452) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 7231790284410349322248) (lf 7315693637) (lf 7315693637)) (node (lf 3408175) (lf 8781623065464292442182) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810471) (lf 7527172381168909221904) (lf 61026049810471) (lf 61026049810471)) (node (lf 5167996997) (lf 9298167929425630068808) (lf 5167996997) (lf 5167996997)) (node (lf 9298226494919463764140) (lf 8707836057283482812428) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171471) (lf 1008913530458210348) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 7822338316140471222316) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726246480931749908) (lf 137998239137806) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 1071946878650023972) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 107215269314624) (lf 12282159251) (lf 12282159251)) (node (lf 2056363) (lf 954858784286212142) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 1130534360702631992) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 140753863868464) (lf 3293443) (lf 3293443))) (node (node (lf 10847144912193109418018) (lf 131948912230467) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412670172896167502018) (lf 7822320307239519846454) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 1071931485487235080) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 9076861052532334362712) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260750) (lf 1134986279256702992) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062970472097464460) (lf 1080980466318344270) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131957436268718) (lf 8707754993589701623822) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 3288473615) (lf 1008901980485435427) (lf 3288473615) (lf 3288473615)) (node (lf 65424633159703) (lf 1135001672419557420) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 1130494776001740822) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913369) (lf 891803990382477350) (lf 7986913369) (lf 7986913369))) (node (node (lf 101165137297544) (lf 109964249645128) (lf 101165137297544) (lf 101165137297544)) (node (lf 12685058221) (lf 8855256909476329340980) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490649) (lf 1130537660177088582) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522827) (lf 9003056044246666379320) (lf 3522827) (lf 3522827))) (node (node (lf 12416491657) (lf 6715389541134645952528) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 954863182332723254) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 8560181037701221892104) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 9076897093423981297774) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335435) (lf 3490135) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 9297942718657935556624) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333745161) (lf 8855355995265201438784) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 666609713886167052) (lf 1941613) (lf 1941613))) (node (node (lf 1646729) (lf 107212048023568) (lf 1646729) (lf 1646729)) (node (lf 3691405331) (lf 810742496161595436) (lf 3691405331) (lf 3691405331)) (node (lf 6510190665) (lf 1130485978969063432) (lf 6510190665) (lf 6510190665)) (node (lf 140753663525096) (lf 9076897043945958047764) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10109185075051545919507) (lf 864791194952532022) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 4362543159) (lf 8855256906177794457646) (lf 4362543159) (lf 4362543159)) (node (lf 15101272277) (lf 1130538757407031332) (lf 15101272277) (lf 15101272277)) (node (lf 1711436585126035516) (lf 882806686598234160) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 6510092305) (lf 1080976071694614604) (lf 6510092305) (lf 6510092305)) (node (lf 4362543153) (lf 8265060178308352278580) (lf 4362543153) (lf 4362543153)) (node (lf 1990891) (lf 140754334629998) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 8707908145663846449220) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763674276) (lf 819734302790434832) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044953874296242312) (lf 918844280381472840) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507057823949) (lf 9076626823570268815372) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112709673787531) (lf 783720904101576748) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864357) (lf 7822284272944942678060) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 1130504670935449612) (lf 16309199059) (lf 16309199059)) (node (lf 64328208916533) (lf 1153049058022850582) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 12147925125) (lf 918839888039215168) (lf 12147925125) (lf 12147925125)) (node (lf 516139) (lf 9298059828740921819182) (lf 516139) (lf 516139)) (node (lf 2056395) (lf 138003205521456) (lf 2056395) (lf 2056395)) (node (lf 141304224555201) (lf 1108004263508508720) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 88255274414894044026257412) (lf 138549404860494) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 9298167918430513791028) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 8781316786604770230280) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 9003056051943247773766) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617368583) (lf 3424633) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122169894) (lf 8855337954478412857360) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7315496973) (lf 1008918473160114252) (lf 7315496973) (lf 7315496973)) (node (lf 7584211023) (lf 9003074034455920082956) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593089371192508422) (lf 1135014320024813612) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9002857885867424759972) (lf 9298077842039919706156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510599237781) (lf 1130531059349127182) (lf 121510599237781) (lf 121510599237781)) (node (lf 974935) (lf 8707691955289546227748) (lf 974935) (lf 974935))) (node (node (lf 12282159251) (lf 1008913531800387648) (lf 12282159251) (lf 12282159251)) (node (lf 4362575917) (lf 1008901980485763118) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 1130512371275055172) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 8560172056890246201400) (lf 3482023) (lf 3482023))) (node (node (lf 15503581351) (lf 1080987063388209187) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172895966150788) (lf 9298059833138968330294) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 7305739390291907379208) (lf 7047274535) (lf 7047274535)) (node (lf 3522875) (lf 1153056759033544792) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188959098322862084) (lf 3506559) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 62125695688749) (lf 9298113855443775946768) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449731143) (lf 138546787303502) (lf 7449731143) (lf 7449731143)) (node (lf 7584211053) (lf 1153052356020912142) (lf 7584211053) (lf 7584211053))) (node (node (lf 26939175837705) (lf 1080959579020197934) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 7084360467899201519662) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 1130522263792844822) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986683961) (lf 7305793449980110340134) (lf 7986683961) (lf 7986683961))) (node (node (lf 118759605059720) (lf 109964249710664) (lf 118759605059720) (lf 118759605059720)) (node (lf 4362592311) (lf 864790089736650804) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942040) (lf 1130533263338471512) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195157) (lf 1153052358839484472) (lf 3195157) (lf 3195157))) (node (node (lf 101166211170440) (lf 774698305979777040) (lf 101166211170440) (lf 101166211170440)) (node (lf 40136939708425) (lf 1008906378532274230) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 9076689871766028861448) (lf 1908841) (lf 1908841)) (lf 3293511))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 9297933711458680799248) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 7527172407557188288576) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257865) (lf 8707908112678497615880) (lf 15638257865) (lf 15638257865))) (node (node (lf 1188989885118226436) (lf 783715955024183312) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 62126769446957) (lf 9298167898639304491024) (lf 62126769446957) (lf 62126769446957)) (node (lf 100949364644899552838074382) (lf 1080980466318360660) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194665) (lf 1098959680723877908) (lf 7584194665) (lf 7584194665))) (node (node (lf 3288473609) (lf 819754099167117364) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 810743596210094126) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 1130538756467507222) (lf 1777753) (lf 1777753)) (node (lf 1693418338862825560) (lf 8707755006783841157158) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 499725) (lf 1080973874818842696) (lf 499725) (lf 499725)) (node (lf 516143) (lf 9298023803242437673012) (lf 516143) (lf 516143)) (node (lf 876645) (lf 1130533264412213352) (lf 876645) (lf 876645)) (node (lf 3391773) (lf 8560181070686570725444) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3440987) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 810727102998806544) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125705) (lf 1080969471202017344) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129722466349) (lf 882782497342357516) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476787339) (lf 79170609111056) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 9297969755648862617644) (lf 12282388627) (lf 12282388627)) (node (lf 7583932433) (lf 1130511267736879112) (lf 7583932433) (lf 7583932433)) (node (lf 16443662515) (lf 972859988790083606) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 100060793167926) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 7822284274044454305838) (lf 12416639157) (lf 12416639157)) (node (lf 680011) (lf 1130512369261789222) (lf 680011) (lf 680011)) (node (lf 9445872513900345131196) (lf 891820483057057840) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 417827) (lf 1135019269370642508) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 1008905279020580916) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 7305541231908302716936) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260711) (lf 9076861041537218084932) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3244397) (lf 13221601413) (lf 13221601413)) (node (lf 26941189349415) (lf 7527136352371890192400) (lf 26941189349415) (lf 26941189349415)) (node (lf 7181295691) (lf 1008916274136858696) (lf 7181295691) (lf 7181295691)) (node (lf 139104127590573) (lf 9076680866765797359628) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835717) (lf 900814488306475052) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568007182266614972436) (lf 900814488709169196) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 64327135158293) (lf 1130534357749841932) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664330421) (lf 747687701318516772) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1237015) (lf 105558351306816) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 8855355985369596788782) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 138005219033136) (lf 6241820749) (lf 6241820749)) (node (lf 1157563658807279808) (lf 1071986461069115440) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 99517413499013) (lf 1008922871206674499) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 7822284278442500816950) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443613413) (lf 8781388844198808289288) (lf 16443613413) (lf 16443613413)) (node (lf 3522869) (lf 1153051260267364422) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (node (lf 96218744414351) (lf 8265060158517142978576) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629957) (lf 9298113888429124780108) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449731119) (lf 1153056753933271052) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222791) (lf 878307492130979886) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 1135001672419491884) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 137998641790996) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577872102) (lf 8707908128071660404772) (lf 16577872102) (lf 16577872102))) (node (node (lf 12416376969) (lf 1135012667535679552) (lf 12416376969) (lf 12416376969)) (node (lf 8389107765) (lf 9298239972726016966702) (lf 8389107765) (lf 8389107765)) (node (lf 778327) (lf 1130537660042870852) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 8560181064089500958776) (lf 3211529) (lf 3211529))) (node (node (lf 8486322024707295297670) (lf 1135030259721961539) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 8855355989767643299894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 8560172030501967134728) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 9076897090125446414440) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 7379481334988652527632) (lf 11745468587) (lf 11745468587)) (node (lf 4899512329) (lf 8265042170506912530496) (lf 4899512329) (lf 4899512329)) (node (lf 1080992019110461640) (lf 1153051256106614792) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731907717) (lf 864780748316999696) (lf 9731907717) (lf 9731907717)) (node (lf 11216124835161333678124) (lf 7379481350381815316524) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5302231057) (lf 1080987063388209238) (lf 5302231057) (lf 5302231057)) (node (lf 13577312605488510992432) (lf 9002839851673342902292) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 79724190736521) (lf 954862087988478004) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925142) (lf 7084369475098456277038) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288983) (lf 1130511269615927332) (lf 6510288983) (lf 6510288983)) (node (lf 1693417238545760312) (lf 9076861025044543668262) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12751913102) (lf 112163272900684) (lf 12751913102) (lf 12751913102)) (node (lf 12819292335) (lf 900818887292551220) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 140754334580840) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 9076689904751377694788) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238057828838834188) (lf 8855247882485865283600) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595131529) (lf 8855392024062220468288) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016382146554406048989228) (lf 1098955282677366796) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3020005387) (lf 1008913528579162128) (lf 3020005387) (lf 3020005387)) (node (lf 1482805) (lf 819749695416352812) (lf 1482805) (lf 1482805)) (node (lf 7584096273) (lf 1130533257969762312) (lf 7584096273) (lf 7584096273)) (node (lf 68727329415221) (lf 140747555078166) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5704425491) (lf 1008906383028650038) (lf 5704425491) (lf 5704425491)) (node (lf 12953526453) (lf 9298023799943902789678) (lf 12953526453) (lf 12953526453)) (node (lf 1810635) (lf 1130534359494672422) (lf 1810635) (lf 1810635)) (node (lf 210014640652382) (lf 1107993268392067120) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1466531) (lf 5772001347) (lf 1466531) (lf 1466531)) (node (lf 1597507) (lf 8265096207105371308084) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 639585917098639368) (lf 7047258181) (lf 7047258181)) (node (lf 3391789) (lf 1153056757691367492) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026184060967) (lf 8265006115321614434320) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980235) (lf 9298113886230101524552) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007368016167084) (lf 9002902897670079692812) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 918828891648401546) (lf 107213927071788) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322573477) (lf 8855337969871575646252) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632900) (lf 1130485979371716622) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1103514964915290292) (lf 972867685371478052) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1252047976952643590) (lf 954870336271843392) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 2056383) (lf 1008901980485697582) (lf 2056383) (lf 2056383)) (node (lf 761933) (lf 1130522266074546232) (lf 761933) (lf 761933)) (node (lf 3187075) (lf 1108016358136594480) (lf 3187075) (lf 3187075))) (node (node (lf 30239724199943) (lf 1135023662652096579) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681115943859833552900) (lf 9298023804341949300790) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 882780298319101960) (lf 16443547813) (lf 16443547813)) (node (lf 3506487) (lf 8707908156658962727000) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (node (lf 855780147877691534) (lf 79170609201168) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097464516) (lf 8855446073854818779212) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131957436268774) (lf 140747018207246) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1140973577) (lf 95662746656814) (lf 1140973577) (lf 1140973577)) (node (lf 30239992635415) (lf 9298113870836938735660) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 1130538756333289492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577773750) (lf 1153051257985663012) (lf 16577773750) (lf 16577773750))) (node (node (lf 14563844233) (lf 918844288233209928) (lf 14563844233) (lf 14563844233)) (node (lf 12953559221) (lf 7822239241346715402292) (lf 12953559221) (lf 12953559221)) (node (lf 794719) (lf 1130531063107223622) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 8560262128882793775160) (lf 3326217) (lf 3326217))) (node (node (lf 12416508041) (lf 1135039060579942512) (lf 12416508041) (lf 12416508041)) (node (lf 1035937878814244998) (lf 1008906378532208694) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257831) (lf 9076680864566774104072) (lf 15638257831) (lf 15638257831)) (node (lf 3227973) (lf 9076897092324469669996) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 15772016811) (lf 783705505771405328) (lf 15772016811) (lf 15772016811)) (node (lf 7047159881) (lf 7822338327135587500096) (lf 7047159881) (lf 7047159881)) (node (lf 16040960235) (lf 1153055654153191432) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187977) (lf 918813493921603600) (lf 1187977) (lf 1187977)) (node (lf 1466419) (lf 8855220876281263800364) (lf 1466419) (lf 1466419)) (node (lf 7584096335) (lf 1130480481410842632) (lf 7584096335) (lf 7584096335)) (node (lf 132507124990184) (lf 9076843000750429503508) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9731932296) (lf 1008913530995081268) (lf 9731932296) (lf 9731932296)) (node (lf 1515577) (lf 7822239238048180518958) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 1130533259848810532) (lf 5973385289) (lf 5973385289)) (node (lf 2072701) (lf 9076897053841562697766) (lf 2072701) (lf 2072701))) (node (node (lf 532497) (lf 1008918477656555596) (lf 532497) (lf 532497)) (node (lf 4362592313) (lf 918833285265195060) (lf 4362592313) (lf 4362592313)) (node (lf 1990887) (lf 140754334613612) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 8781623064364780814404) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 7527091316375616405520) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 1135012667535835200) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639725) (lf 8560117989505461846028) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3020005381) (lf 1134996725959720976) (lf 3020005381) (lf 3020005381)) (node (lf 29140480991253) (lf 7379562415175108132908) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716473472743178256) (lf 140754333794312) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 7852564533) (lf 8560262110191096102934) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182981059645083369476) (lf 1135007169977540662) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 499763) (lf 900815588757667886) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 138001057775664) (lf 2056415) (lf 2056415)) (node (lf 1720439936224313406) (lf 1098987168514752560) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10773348927599370608674) (lf 131952334995534) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 680003) (lf 1080962874132316212) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 7305577260705321746440) (lf 7315693605) (lf 7315693605)) (node (lf 3457327) (lf 9076770970644182138950) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3424627) (lf 2617319431) (lf 2617319431)) (node (lf 34637770711055) (lf 900799095546380304) (lf 34637770711055) (lf 34637770711055)) (node (lf 5167996941) (lf 9298239987019668127816) (lf 5167996941) (lf 5167996941)) (node (lf 9298240007367613317292) (lf 9002983962463372509196) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 43433863553039) (lf 1080958479508570156) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702591025301) (lf 918828887755554860) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530437) (lf 1130504671069667342) (lf 119311307530437) (lf 119311307530437)) (node (lf 974963) (lf 1098968476816900132) (lf 974963) (lf 974963))) (node (node (lf 1237127) (lf 1008911876090232867) (lf 1237127) (lf 1237127)) (node (lf 1126004373065187498) (lf 8265096203806836424750) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16980386013) (lf 1130537659237564472) (lf 16980386013) (lf 16980386013)) (node (lf 3326211) (lf 140753998102576) (lf 3326211) (lf 3326211))) (node (node (lf 10847144907794593103878) (lf 138549404860502) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7822338331541218279556) (lf 900819986804178998) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 1107960283043069960) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 9076870059731589120088) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664227982) (lf 954842291611795472) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854107422429315212) (lf 1135023662652096590) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957436235950) (lf 9076689875064563744782) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 139279) (lf 1008901984982138926) (lf 139279) (lf 139279)) (node (lf 93696104730989123407855654) (lf 8855446056262632734764) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 1130504671606538262) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913337) (lf 140748628820006) (lf 7986913337) (lf 7986913337))) (node (node (lf 118757323341960) (lf 954873077803057219) (lf 118757323341960) (lf 118757323341960)) (node (lf 16980091061) (lf 9297978767246163886132) (lf 16980091061) (lf 16980091061)) (node (lf 141302345474265) (lf 1130538759688732742) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162383) (lf 9076843020541638803512) (lf 3162383) (lf 3162383))) (node (node (lf 15637880997) (lf 7084324422609508073488) (lf 15637880997) (lf 15637880997)) (node (lf 4899528773) (lf 8265096208204882935862) (lf 4899528773) (lf 4899528773)) (node (lf 16577781959) (lf 8707754990291166740488) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 1153056760509939822) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597579) (lf 3178841) (lf 1597579) (lf 1597579)) (node (lf 59926672416811) (lf 6715425569931664982032) (lf 59926672416811) (lf 59926672416811)) (node (lf 119310502125765) (lf 9298077853035035983936) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792478797) (lf 7305649320498383061004) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1138699) (lf 954852740864573456) (lf 1138699) (lf 1138699)) (node (lf 7717969971) (lf 7822230229749414133804) (lf 7717969971) (lf 7717969971)) (node (lf 7583932489) (lf 1130493675550572552) (lf 7583932489) (lf 7583932489)) (node (lf 7986913395) (lf 1153056754470141972) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659219) (lf 864791188510081078) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 9297978763947629002798) (lf 4362543157) (lf 4362543157)) (node (lf 14564368585) (lf 140754334023716) (lf 14564368585) (lf 14564368585)) (node (lf 14020088509751603462204) (lf 891813885987192880) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 158336117374992) (lf 1080976068271767619) (lf 158336117374992) (lf 158336117374992)) (node (lf 11806208975238779568176) (lf 8855355988668131672116) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 1130538762775740532) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 8781695121958818873412) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3228009) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 8264961079325340647440) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663051) (lf 7822338331533634011208) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 1153022669072302092) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112711552835723) (lf 810742501865848876) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864341) (lf 864785692227010604) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916691) (lf 1130511268005314572) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576213) (lf 9076861016248450646038) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295408773) (lf 918839882200670272) (lf 14295408773) (lf 14295408773)) (node (lf 417835) (lf 918829986730311726) (lf 417835) (lf 417835)) (node (lf 1126021967398977738) (lf 138004279394352) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 141303419248833) (lf 1062977062656868400) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 12148121765) (lf 138546787237955) (lf 12148121765) (lf 12148121765)) (node (lf 1728707) (lf 9298239976024551850036) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 9002677715489687502856) (lf 15906709733) (lf 15906709733)) (node (lf 3260721) (lf 9076843028238220197958) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4764852231) (lf 3449251) (lf 4764852231) (lf 4764852231)) (node (lf 91277957880799342247591950) (lf 9298059812248247402512) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827939107644646129676) (lf 1080976068271784012) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584210991) (lf 9076861010750892507148) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 810743601377476654) (lf 9731956875) (lf 9731956875)) (node (lf 9002857885867424759956) (lf 954857684640317484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771141) (lf 1130534357884059662) (lf 134704738771141) (lf 134704738771141)) (node (lf 974903) (lf 7305793448880598712356) (lf 974903) (lf 974903))) (node (node (lf 12282159239) (lf 1080969474624847936) (lf 12282159239) (lf 12282159239)) (node (lf 532541) (lf 1080959575597432878) (lf 532541) (lf 532541)) (node (lf 1826911) (lf 1130522266879852612) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 9002893914660080746552) (lf 3514795) (lf 3514795))) (node (node (lf 12282290311) (lf 1080987066810892384) (lf 12282290311) (lf 12282290311)) (node (lf 1630279) (lf 918834384776822838) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 8560117987306438590472) (lf 7449927751) (lf 7449927751)) (node (lf 3350935) (lf 8781713156148537688168) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3539327) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416622097) (lf 1008885487811346448) (lf 35737416622097) (lf 35737416622097)) (node (lf 5302181903) (lf 1080987063388209230) (lf 5302181903) (lf 5302181903)) (node (lf 62129856946225) (lf 1153056754067488782) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1140957193) (lf 1080959575597277230) (lf 1140957193) (lf 1140957193)) (node (lf 101717107859607) (lf 7379508373079091216430) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 1130531059885998102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852597337) (lf 7969876236634862157862) (lf 7852597337) (lf 7852597337))) (node (node (lf 118759605043336) (lf 1008916274136809539) (lf 118759605043336) (lf 118759605043336)) (node (lf 4362592303) (lf 7822284277342989189172) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 1130534362850115672) (lf 140752589668572) (lf 140752589668572)) (node (lf 3277077) (lf 9076897063737167347768) (lf 3277077) (lf 3277077))) (node (node (lf 127555698213028) (lf 7822194185559232315408) (lf 127555698213028) (lf 127555698213028)) (node (lf 5973286983) (lf 1080963973643943990) (lf 5973286983) (lf 5973286983)) (node (lf 7584161865) (lf 1153030365385375752) (lf 7584161865) (lf 7584161865)) (lf 3342663))))) (node (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (node (lf 3154485291) (lf 6641611572038928285712) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 900825483825446976) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175145189) (lf 9076842994153359736840) (lf 16175145189) (lf 16175145189))) (node (node (lf 9731907719) (lf 810737552788455440) (lf 9731907719) (lf 9731907719)) (node (lf 62125695672337) (lf 9298239956233342550032) (lf 62125695672337) (lf 62125695672337)) (node (lf 5302231113) (lf 1135023662652112980) (lf 5302231113) (lf 5302231113)) (node (lf 62129722695729) (lf 7231952420594004721684) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 139273) (lf 864790095440904244) (lf 139273) (lf 139273)) (node (lf 135801968320663) (lf 8264952088618760306734) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 140754333909014) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693418338862825528) (lf 1153030367398641702) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 761869) (lf 1135017065582231619) (lf 761869) (lf 761869)) (node (lf 12953575607) (lf 7527172400960118521908) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 1130534363923857512) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 8707755023276515573828) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 90671650296583557193433100) (lf 7822230214356251344912) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147913) (lf 1135012667535769664) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792429613) (lf 891789696731316236) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13624270987) (lf 107212048089104) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 7084369473998944649260) (lf 16308953267) (lf 16308953267)) (node (lf 7584096329) (lf 1130512367248523272) (lf 7584096329) (lf 7584096329)) (node (lf 16577880275) (lf 1071939182068629526) (lf 16577880275) (lf 16577880275))) (node (node (lf 945853788350218387) (lf 100066497577014) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953526455) (lf 864786791738638382) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154291384394) (lf 1130522264866586662) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 9445872513900345000124) (lf 972885277557686320) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351843) (lf 116553870327875) (lf 1351843) (lf 1351843)) (node (lf 140750441922748) (lf 1080962874132250676) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876069) (lf 7969624018563054534664) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 1153051260133146692) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3309933) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060971) (lf 864770298527350800) (lf 61026184060971) (lf 61026184060971)) (node (lf 5302214667) (lf 1080973869248528456) (lf 5302214667) (lf 5302214667)) (node (lf 130307497500845) (lf 7969885229540465754124) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 774698310208405636) (lf 918828892922937388) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93091568025198314593222676) (lf 7822320301741961707564) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610181) (lf 1130537656284774412) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041812513980628) (lf 828752495148138532) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 47832446984211) (lf 107215269249088) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056381) (lf 9298077843139431333934) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 17181925424) (lf 8389369941) (lf 8389369941)) (node (lf 141303352131776) (lf 1099008059235991600) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 125906229502117) (lf 1008922877850550356) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 864791189785149494) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676933) (lf 9076536749378697986056) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 9076870049835984470086) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 8855355968876922372112) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793800333) (lf 1008918473160179788) (lf 121509793800333) (lf 121509793800333)) (node (lf 110620845065368920025317422) (lf 738668407435853838) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 783705509597364358) (lf 900815593925050414) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339772796967) (lf 954857684774584364) (lf 31339772796967) (lf 31339772796967)) (node (lf 8117540287063797563540) (lf 1130511268542185492) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805928259766) (lf 9076843009546522525732) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14563860617) (lf 1135014321366990912) (lf 14563860617) (lf 14563860617)) (node (lf 499757) (lf 7084369478396991160372) (lf 499757) (lf 499757)) (node (lf 778319) (lf 1130538759554515012) (lf 778319) (lf 778319)) (node (lf 3227913) (lf 8707755016679445807160) (lf 3227913) (lf 3227913))) (node (node (lf 12416508069) (lf 1135030264486920288) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821732469624815622) (lf 9298077847537477845046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 8707745983091911983112) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 1153056760107286632) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 7527055287578597376016) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 8855337980866691924032) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925227) (lf 9003083039456151584776) (lf 1925227) (lf 1925227))) (node (node (lf 9731907717) (lf 864770297789153296) (lf 9731907717) (lf 9731907717)) (node (lf 11216124826914795126800) (lf 7822203208151649861676) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510207049) (lf 1135030259721961558) (lf 6510207049) (lf 6510207049)) (node (lf 141303419363565) (lf 7305793440084505690132) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 79724123619464) (lf 98966985949236) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076626847213796245654) (lf 7379517380278345973806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401673) (lf 1130512369127571492) (lf 5973401673) (lf 5973401673)) (node (lf 2072827) (lf 1153051258119880742) (lf 2072827) (lf 2072827))) (node (node (lf 14899396750) (lf 954875276826345539) (lf 14899396750) (lf 14899396750)) (node (lf 1564855) (lf 8265042163909842763828) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 1130534364192292972) (lf 1876163) (lf 1876163)) (node (lf 3211553) (lf 1153030369411907652) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 9297969740255699828752) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906121) (lf 9298113881832055013440) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057873101) (lf 1107962482066325516) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3020038157) (lf 1080953530431176720) (lf 3020038157) (lf 3020038157)) (node (lf 31339638579237) (lf 7822239236948668891180) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396716473472877428808) (lf 1130534357481406472) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 64329148440629) (lf 8560172038198548529174) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 3556941829) (lf 1008906378532118582) (lf 3556941829) (lf 3556941829)) (node (lf 12953526453) (lf 7527172397661583638574) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 1130537658029604902) (lf 2056413) (lf 2056413)) (node (lf 210014640652350) (lf 972886377069330480) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1351717) (lf 13086933070) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 8855392017465150701620) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 9076437670186895654920) (lf 7047258149) (lf 7047258149)) (node (lf 3457325) (lf 8560262136579375169606) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (node (lf 61026184060943) (lf 8855301925681393827856) (lf 61026184060943) (lf 61026184060943)) (node (lf 1053954476615417994) (lf 1008916274136924232) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8855504637150434525356) (lf 9076689873965052117004) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 918828891447050372) (lf 1008900885470511148) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573461) (lf 9298059827641410191404) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762089264516544363790356) (lf 1130493675953225742) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298262528114529304756) (lf 1044925280483147812) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10256777044238822162438) (lf 105564055715904) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466539) (lf 1080959575597367342) (lf 1466539) (lf 1466539)) (node (lf 1024093) (lf 1130531062167699512) (lf 1024093) (lf 1024093)) (node (lf 3195139) (lf 140753461166128) (lf 3195139) (lf 3195139))) (node (node (lf 56628540203047) (lf 123151745466435) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747322053) (lf 7527172402059630149686) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 891787497708060680) (lf 15369543845) (lf 15369543845)) (node (lf 3178809) (lf 9003056061838852423768) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 1008885487811280912) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 990904631520952460) (lf 9298167931624653324364) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080995317913796782) (lf 9076626824669780443150) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 26939175854089) (lf 954858784151855150) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424633258023) (lf 1008900880974135340) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834291348) (lf 140754333892628) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805928259766) (lf 1153052357497307172) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14564139157) (lf 109962102161480) (lf 14564139157) (lf 14564139157)) (node (lf 12953559213) (lf 819754093999734836) (lf 12953559213) (lf 12953559213)) (node (lf 794717) (lf 1130533262130511942) (lf 794717) (lf 794717)) (node (lf 3440907) (lf 9002983986652628320312) (lf 3440907) (lf 3440907))) (node (node (lf 15637880999) (lf 6420241635954756255760) (lf 15637880999) (lf 15637880999)) (node (lf 1035937878814244998) (lf 1080963973643878454) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 1153029265873731592) (lf 16577847527) (lf 16577847527)) (node (lf 3293509) (lf 1153055660864077932) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 8264925050528321617936) (lf 1417261) (lf 1417261)) (node (lf 5973286921) (lf 918839882871832640) (lf 5973286921) (lf 5973286921)) (node (lf 16040943787) (lf 1153056753664835592) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490069641) (lf 918841536031588368) (lf 13490069641) (lf 13490069641)) (node (lf 3691421747) (lf 7379508371979579588652) (lf 3691421747) (lf 3691421747)) (node (lf 6510206993) (lf 1130481580922486792) (lf 6510206993) (lf 6510206993)) (node (lf 140753663541484) (lf 9076861015148939018260) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1204243) (lf 1080962877555081268) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 819750795464851502) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438565960) (lf 1130534359360454692) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1711436585663037500) (lf 1153055656166457382) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 794641) (lf 1008918473160097859) (lf 794641) (lf 794641)) (node (lf 4362592305) (lf 7822338320538517733428) (lf 4362592305) (lf 4362592305)) (node (lf 1892547) (lf 1130537662861443182) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 9076770969544670511172) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884109) (lf 819734302253563920) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560262138234951729288) (lf 8855446067257749012544) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307900154029) (lf 8707691942095406694412) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5167751181) (lf 1134986279256612880) (lf 5167751181) (lf 5167751181)) (node (lf 64324987412501) (lf 7527136367765052981292) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 1130493675819008012) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 8707908120375079010326) (lf 7852433461) (lf 7852433461))) (node (node (lf 12147925139) (lf 900825483422752832) (lf 12147925139) (lf 12147925139)) (node (lf 499755) (lf 8265042160611307880494) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 138001863180336) (lf 1728715) (lf 1728715)) (node (lf 141304224686305) (lf 1107994367903711280) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10773348923200854310916) (lf 131948912164931) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1614019) (lf 1135006070466068532) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 8559955857719852957704) (lf 7852564549) (lf 7852564549)) (node (lf 3178801) (lf 1153040265150922822) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 7822320286348798918672) (lf 61026049777679) (lf 61026049777679)) (node (lf 7315497029) (lf 954875276826361932) (lf 7315497029) (lf 7315497029)) (node (lf 1957999) (lf 9076770938758344933388) (lf 1957999) (lf 1957999))) (node (node (lf 43433863536651) (lf 1080971124496269356) (lf 43433863536651) (lf 43433863536651)) (node (lf 134702322458773) (lf 8265060173910305767468) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771155) (lf 1130511268139532302) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986896951) (lf 1107975676205858852) (lf 7986896951) (lf 7986896951))) (node (node (lf 1499287) (lf 1008911880586788928) (lf 1499287) (lf 1499287)) (node (lf 1548349) (lf 8855392014166615818286) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 1130538758749208632) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 7305793459875714990136) (lf 3350935) (lf 3350935))) (node (node (lf 10847144912192639614982) (lf 138546787303491) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412634141899923931268) (lf 8265042165009354391606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 140746615554056) (lf 7986815079) (lf 7986815079)) (node (lf 3473723) (lf 9076897081329353392216) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622125) (lf 8265096187314162008080) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062970472097415308) (lf 123151745466446) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131407344877742) (lf 8707908115977032499214) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3288473615) (lf 1008901980485607470) (lf 3288473615) (lf 3288473615)) (node (lf 93696104730989123407855638) (lf 9298167914032467279916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 1130511268676403222) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986815065) (lf 7969822193439333613606) (lf 7986815065) (lf 7986815065))) (node (node (lf 118759605059732) (lf 954873085252239432) (lf 118759605059732) (lf 118759605059732)) (node (lf 16980091053) (lf 7379562419573154644020) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564942040) (lf 140754334302278) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244303) (lf 9076861034940148318264) (lf 3244303) (lf 3244303))) (node (node (lf 15637717129) (lf 7379472327789397770256) (lf 15637717129) (lf 15637717129)) (node (lf 48933166964805) (lf 8855392018564662329398) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 8781541966586139164680) (lf 16577781927) (lf 16577781927)) (lf 3227975)))) (node (node (node (node (lf 1335443) (lf 3277145) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 7084360451406527102992) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 954868679756595264) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792478765) (lf 7969732107153134878732) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9814001136676590682123) (lf 954842291477438480) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 12282405043) (lf 810742496698466348) (lf 12282405043) (lf 12282405043)) (node (lf 5167980561) (lf 1130494775062216712) (lf 5167980561) (lf 5167980561)) (node (lf 13651122103080490516530) (lf 738672805482364950) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 12013707411) (lf 878307492667850806) (lf 12013707411) (lf 12013707411)) (node (lf 1405158271937331252) (lf 7379562416274619760686) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15101272265) (lf 137999849750566) (lf 15101272265) (lf 15101272265)) (node (lf 141304224719085) (lf 1062950674377408560) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 303139) (lf 1080976073842098252) (lf 303139) (lf 303139)) (node (lf 141300197728441) (lf 9298077846437966217268) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925283) (lf 140754334679156) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 9003056050843736145988) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763674252) (lf 8855256889685120040976) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5302231115) (lf 8265060189303468556360) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091597) (lf 7305793435686459179020) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95117487743109) (lf 819749701120606252) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987297813) (lf 8265006130714777223212) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089987672217763986) (lf 1130512367516958732) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 139104664576181) (lf 1153052356557783062) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295670933) (lf 918841539252813888) (lf 14295670933) (lf 14295670933)) (node (lf 1414164371881738282) (lf 7822338317239982850094) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1810525) (lf 138004547862576) (lf 1810525) (lf 1810525)) (node (lf 141304157569248) (lf 1071984262045827120) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 11611185285) (lf 138551552344142) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 7379562420672666271798) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 738665108900970504) (lf 16443580645) (lf 16443580645)) (node (lf 3375413) (lf 1153049061244076102) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943850287122169870) (lf 918813494055895056) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871749) (lf 1135019264605536332) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856700463) (lf 1153051256375050252) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9731956871) (lf 878301994572759086) (lf 9731956871) (lf 9731956871)) (node (lf 9002839869819446395028) (lf 94563771990060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307415701) (lf 140754333843470) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986667575) (lf 7969885242734605287460) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659209) (lf 1080969471201927232) (lf 10134659209) (lf 10134659209)) (node (lf 8389140541) (lf 1135002771931185198) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 1130531062973005892) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 9076680890955053170744) (lf 3547567) (lf 3547567))) (node (node (lf 15503646887) (lf 1080987063388209219) (lf 15503646887) (lf 15503646887)) (node (lf 47834058006599) (lf 7822338321638029361206) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 9076626821371245559816) (lf 7449927719) (lf 7449927719)) (node (lf 3375425) (lf 9003074085033454960744) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205138888510980100) (lf 123158389325859) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446959) (lf 1080943082923016208) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731087) (lf 1135030259721961550) (lf 7449731087) (lf 7449731087)) (node (lf 7584211049) (lf 738671705970737172) (lf 7584211049) (lf 7584211049))) (node (node (lf 3288473613) (lf 1080971124630487086) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669479) (lf 7527082325669036064814) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 1130533258909286422) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852597305) (lf 9002893904764476096550) (lf 7852597305) (lf 7852597305))) (node (node (lf 172045) (lf 1008916280780783688) (lf 172045) (lf 172045)) (node (lf 532543) (lf 864790090273521716) (lf 532543) (lf 532543)) (node (lf 140752589668568) (lf 1130537661385048152) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162391) (lf 1153055657374416952) (lf 3162391) (lf 3162391))) (node (node (lf 127554490237064) (lf 774698306516647952) (lf 127554490237064) (lf 127554490237064)) (node (lf 7047028807) (lf 1135007169977696310) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960349040712) (lf 8560262102494514708488) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p30902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x452612581d4a28f0b9437551458762178427983e6a2430684174814b2242075a8a1c82b0f4d4506299846ca27f17bc377859b0ced44f626b8838a27709340ea51398b361b1a89bc3af0b6e131c1e5508d80ee423289ac6a10b961692899c4c9079544c62e584dd217940561db9014a25f0bcc892414d87620f9c0a687810ff144b62f084fb07cd1dae415876a87df17d4188c06b07dd0c3e1878349062144ae01c810d220542c60cf90b0a2531b1c1518654a24b0684892477790ae1dda893c1a103aa434c04051258bb6017c0eb512387720fa2890c7a50f0321343c042e380e20fb216fc2e306860b7a368c5510d9714642bc46558da2163436546518caa162c328511f8aaa447639b857c8167152c05987290c5608ac429c86b0f5f214c3d7511b8d661adc61751198e8215fa88bc20704bd44562e781c890cb097c43288670f65444e05080c6a2231a84364510f868244362b48192a21715543a040cb814243ec06541e5871e0e440f25109871a0c22883c5890b1619ba420c7dd1081441605080e6a20702840655101823a028401146ed8e1e1d0a374c6e90b2a1bb287fc6490e7d43f60d485f703c943ee2a990eca1f30e2c1d0458186de0e2c1d3457f8b0214a42bf50f790fa1f6e19f87e70fb543d617b90f390ee1f2e42e87caa06340c429e50f18b1219ba877c0a1019143b62b485789c3303d4080810b1c3143ae0d5820f0045431e02b90c6a1d3179c33650e785d6075a872c3890741438e00a85a4a1c317941f24fd78be619c21f2c3b107c93dc67eb86ff0dfa3dc27ebcf7d0e063f5a86fc5f10cd943761d8806307cd1bce37a86f31ed9436e16d816f05c143660d485f30b49435e0d082f300f643560eb90d38cea1d8a092c125097d42d60318401216942ee2f990baa1a3434451786b1144d434635986b714f5433e03f87978f2e433643087648f77215c3dd50cb8bfe0754862c67510711ede42f87b6a16b42d4862807ea193135c40350c787620f9403f87f38fe6431642f876290e321c4439880ca187350c3788d44a18310641ff8ca6a17f1334434881190ba204285ec3b7085600fc1ec50bb8d1e19b2353c5a50e221a9c29e50b5876206843d087f303ae1b7c1f342318b8a1a3c38f864b046211a485a864ca1730df41ce485b90d21c243acc75910b50f261d783c8a00f1e5426bc85f0fe506de0cf81b688c709b433842c98bce1832118c2310d1e171438f864d0c961c7c347873f0aea15cc3a0836f0b8a118c237853b0ce6415c8039047041a0b22231c5c508c642cc36386c909ae14f41a68ffca1671c4485942318d1e171438f864d0c961d0439f836f0aa642d42bc82310a6a19cc82b9007208e0b2636482c906a942de1d785ad08160f2285ac74106de19cc82b9007208e083436482d3047142ce351853ca1630ae42d7803303711f3e3d0885f0f9d42be362872681a306441c88672819b033400480d0a02f0e3c80b50ad8aae0f3c23750ab8d821af42d250a98db61cb2394c3690c561c6a1d5c55b0e510ea61d5834107511d4602483d48e9f00143a8874ea10301d484050a78b820f4a852c5af036d428e1839094a14317d435083010dd53be62ab84729def3bdc37b8ef8a13f1c0c37c8f088fa321343e8509d876e069c0258022a137107c3cf477b90c21dea425c85f109542662e7804b07ad1fbe41587eea12f21843cb50958d421baa3cfc5eb21251d5e3ab879e903f213440f43eb87720faa849c3b907d942361dc908ca12306fc011508f8c2a19b2846c5f907d9422e0d481e4a11304e409e8022a10f166c3645085841a09ca841c55709cd42062fa83f187720fc283fc3b920fb17e41f8507b835217e40f2507986e20e9a3bec84d0ef9211642b8844a0ef1a8436347c58aa611ba3afc75f0f8941d63878728902b21843f5480590e620523adc75b10091eb643387aca0e720544398862903720b440d50718eb22062837c7ef10561e72836c55b08e941ae3e1885d0f0d41a63f588611075419e38682eb0e094196144827f1419418e1bf8385163d418635983650e31417e43888730f7d4176106826ea0b717a43064647841a191c0e0823aa0b3162437350578b2a166c33650558b12162c33650098ace4022829c5ef0dcd1d8643183830ec221c4399505182820f44277502786ce409a80fc319203d413e2b2904d8e62412e8008862a093159c32d872ca08f0dbc1d0503986c640e2822c36f20870ccc1d05041835606b41aa503f841a08fa811d02314b60a0c566503d868a09ba81dc70f06ee192439550398a9e1acc38c503786f6407a3c2c8670f094086810839ca06b06f41b98238a06703940c95031824a06423e0c8670f8140be1dd83bd0a7940b628584b909a140ae25c84fea05301d41f650278a9e188c38d5025841a0dcc1aa5023850a0a244fb5021a0061f8280fc29705ed4076195817aa037153c38c5019827e05f280bc157032140562e583d88ceb217c3d046738ce6164c33a501390fa0e743f2c75f0fc9404632e86dd0e5d20be32d85670dba1cb23a6c74d105e161a807c733201b097c805c8790f6b214c3da50098cb61cca803c3890e811ec643987b0a00b0474011500390ce2192800c87310e13ffe1d0834306153ff6196836d07413fee1b9823a8f1721c443987de8ebb1d743c54ff9813605f27fbc44b08d9) (ReplayFast.packedGroup 6 0x425c1e481b708a2085c89551ef8e063f4a8f6c68b1e9143167d28e79218a3d228f5c7031eed43162ed90c4a3d31bf47f6447787e610747d2867f216911c6238852d08ed479e2f28063049a11ec81b51e58bca018c33a91e3a2ce07528d6c6430d2944b62ec83ff07ca1fdc26b880b107246b2854c2690be6422a26dd12d2151136626d84d8a3c304640a5519180c2464289ac329074120261c383a2900f00c422c88068ee71ebc3b9480789622024403881509ae44d28efc68b0cfe3b4a8eec2150b49476e0938022a39b47341f251d98db63082333c24f0ccd475e27183daa3ab164c32544b38ae212ca85bc457216d474e27a8a6c830f06140c391a2a3a317c41f8509f80b6427a862d0d70d1643128e7c55308d9473686484b0a15300c485451cb8d42467a2dbc5b70795472626f83d8a35b12c42ff84512359471e76684f71dad47162e083d6a38714cc2be51c1871606328d6c5a707ad465e348860ca31f289418e8a46a30714cc2bc47ed90161fb28bcc569031d45ce27190148153113405451659a1e14f28a1c459079144d61e4858307c944b683490b4a18b431485a5127a16a16b401a883b102a0f2a890c5d907c9435e02d918ea197176c0ea50b58b5a17fa857d143229942a622c90b6a06f40dc87050a58b8e0f5a772c68b0d123b9284fd1bf0bca092c81b42c9a0aa0b22828d057233d1ede12587b68f7b1cf41d447938f7a1e4c0ce50378ffa1ea40ea5033a05e465a77bc05321ad17862f090b4829b01840a648738bb64482433c055224d217e2ed90ca90bb16a48c1485780c645ca059c369016508c630a823090ab427c77b484d80a2463a421c055229120de1db9134906b018c8b24833876244b2416c06322f11bce37886f29057067c85248298e1e42ba413c565215120962ab9050836b067c0da41bb833e06ea0d9c19f036506e60cf81b8878b0ebc1e243c7875e0f1a1e6c3af0799208e18b903683a306840e843e787620f9a0eac1a103a9074e0d081d28fcf0e4481943e387620f8a3eec40f23591dc63f387708f1b1f9c3c647d5905a1f5208dc82d02351d2e416874a8eab1f743aa476d8fba1db2224c82b08911d4e41587528ff720ac3fd469f90ba1a7a3e1c85d0f85184e43386128ef3219c3bc476f90ce1dba400c86710011f5e43987d68f8f21cc3e34793909a1e4a405c85710151e4642b8790800b217c002469f90aa1a7a309c8430c25161e41b8586904320d42c347ff9066161a293c8290a4d1f6641285268faf208429347d5904e149a3bcc8230a4d11263ff8448867f1f6419f47738fae0cfa3b7c7d5067d046e3bc811a813f1dbc04f47718ee6027a3a5c771013d00163a580048ea71d4c00247558eaa00128dfc5e500c646f623e83e4a37717c4891448380ba120a8a6c06322992186202886085c70ee417141e58352079288ac1a7222904961de8124a1c3018c87043ab8e1e0eaa3a8c3b70ea1411e1c49046a14f0edc853444f8776113a0e4c1a703910f561db83d487b70edc1ed46198e261862393c70f0e4d1c9638787248e471c3c39142ab835a0aaa25fc3bd097d1cae387872aa0370dac80d43d7876e0f5a1e9c3b707a546e62fa9028a0f701dc83d5099876e426281dc55b207546de1348672a36b054401142418cf219b211ec23d068a09028d9c06b07e1468e293833f2346209a899c40f226546c621291af80d60faa8d6c035226546ae21291a980d6469e2f8909287df10941dc83eea2c7171c8b151a58f760a428d1c82d0fb11ea63ee87a8a3431134239519f8bde1b92865c1a1049a1a04865519da18a17fa053c0a701cd44f689e85fea3371dfc41c480f90ce203a899c3af0b5a44ca8c8c3b1232142562fb82ff2129466603a907ea32f42cc092853c87970ebc1e541d78342075a8b5c1a10bb645aa8cac0eb00fd43362e290cca32700a4040519189ea0f9a89dc1a122752066293881910ba20928c7c5db2291463603883f0a31716b42ea86810bfd45862e59160a31317dc3725187820a01fa83ec3b900ee41f2420c76d108217fa8c2c8410ed9460e34385fea303434c03d515380ea454a26cc4d90a7940a61dc902887d30ee41f4431187720c421f4c3f307d11dd642f8774a2ff1e8414747b783421eda427c6670f521f74427514b8b82452a8bec39b0521452e26f914a8fa721cc3e9833ea2f70684077824b0106434c0e846178c2e19c28a4c1a1229145ce27a91728907177424183e4a2e70ec42f2917322f30ba48a6517785ca1ba2277c2e521290fb61dc85eb084e0fb2275c4eb0a5613ba8a2c063228945d61b7823887b30edc1ec5173a2860f9a3dbc1d505221e863db87a0a2e317a48a8516f8b1a1b928b6c38706120d0c1d0477f90be1dfa8b5c2e903ad458e1db804522c545168a29143010b0684042462d8c2218b28b4c0412009459e12180e6a2cb0ec4179912d229a450e8a187faa2c711a41eb446788ce118429e486180ae4512418c8611062161a8b0c4e305aa1b328afc019019d439e0d08055010b178c873408381060004042515d875e00b41e5514b876e452a8add1390c954336350871f0d8d1fae86687eaa2b300b489b51578bd60fc28aac1a10bc60bcc0eb51538bd60ee421183eca2a31a84372514f87360c7a8a5c049229545360d085e503ad452e21483d8a1ab068417490d50105)) (q (ReplayFast.packedGroup 6 0x3f8489e8fe8a41f432c78651fb8d2a29c28bec6fd1fa545a62ff913d8d023d22405c07f020a3d221f6c4e307d912c60658e0b00ae3fa42418fe10baa19fc23d909b227a041c1f285a70b5a16ac01487f71f4a3fb474b880b09c612c422883daa27b032c7058fe909063f842ea847b020e431a84dc5d50cfe11ec89e44838196382c7a4810509063f0c3e78fe909063f0c7a4909b23ce3c3284dcfe909063f0c2ee80cb1c1607ac775802b23f51ea602491728907120c0658e0b22fa000402980551d7a3c348a98fd3082e020c3b2909b102a425c7d291d30196382c8a98fd3082e06a403883b922861ea472e8e97014245a28becfe91e92032c705917d1d2e00a403d87630cea44ec7868765212e120c84d8fa523a61ea62dd87a9241b07bc7bb509b80e2426a8bec48300e2032c70591f922fa00b4902d09b1f4947e60658e0b082e10348fc8fd2a2fb3d247f4848300e20ee40658e0b00fe1d943b18767102a19d43dd880b22763c340d492051cba0284020917d0046047475e52058f3e107c7d2914323a707ac775517d828a3fa47a4913b1e1a06a424180710bd60ee4050804122fa422c01182a503de0794186513b8bbe44ea8bec0411e923fa4241868304860a3c10b80a100e2033c22884b50f3e15c42118fd289073d247f480cb1c1639e42418f7723a619d48be81ef1e19474e2418f770966032c7058f4901de01443b1807a8967032c705802b03ea3baa241c0cb1c163d240778fe9096600b40148fa51d2e452c7e984830ec6105c04144838196382c33a84d722fa120c7868fc300ee426a259c0cb1c163d240778fe900a2482c3b184d7090612cc7e144838f9e120a8bec5df1085196615d920489673d247f4824f0196382c077805124161d8c3b387bb22fa12cc33a86592292474c78644b38196382c0288f4901de482c7f4920d0ece202c1f984231fa61a0c259520d88fe3fa2905c0cb00f6382a904c0750f3d481e2dd83c8a40b16e40dc51438b76450a901c5dd2403009c07e91fb88f6431a8fbc44b0c3147ce14f830ca3db454c0be51eb8bd60b8a8f4c5df00aa03c412b807f21a7434c0ea51e388223f4a8e9c0770f3d1f3e06584011c15032e06587cf02e23dda8d5c68b07fe17fa8d4c5c10a3642f28b3c3871ff91f3e06591a922ce3d240f8816d03ee3c340b38e9707363bac75e82b905d21e6c3e7831ea27b44f41f25069879241a42ff51a99fc246a477591ab03d23c328d5cf4901961bfc7f691311f4a459c205868b216a20e433a879b02ce3af28d4d1671e92032c37f8fed22623e94205868b216a20ec84b90b102da3a5a8b3c0cb22ce3f842ea85d91fd246ac7e15167819610bc0f88f0d0bca177c7e191a91fd100be017821f036d43168cb8ff08f5300d415c81b88f37017c17481d68efb424c2f8869489b70dcc81f44c9818611c21fbc3891ff90fb68f48fd28367425c41d85fe81970254065414d8a6215e2065cfd31e920fb47e184db1dd6032c012803f007600e47d28e971cba0fdc264821f2409032e7e983ed1f860ff47e9814d07da3f0c26d877d1fc23bac0338f490f52160c2dd85b91f4a3fb4216879b22e607c474b8f0d0066018c06581b30f2a19d48a48e7902fe47940508e5c81973f4c10b821f1cba427c08585711cf2032c52c47a98efa3f8477587a90efa3f847758f49055a057c0b28e9705be00cc2df81b90f2a1e7433a87ef1fe21f747d2842d03e2465c7868fe900c6179489d47dd89920f2a3d4c7dd1f4a00dc3d487f10eae06e40af81650f011f767a4842d0f36042c51047a9806e0f2c264815f1d2d1e6e0fc815f0f033ddc15c8e968efb05948f544db8f363f4a1f6c14d00ce3f4c7a483ed004a00fc01e803b00723e947758e971cba132410f84db043e1ea4207920489b70fcc90243ed829a3f4c3be8e790772019c7a487811e1a0fb41f98421084e3e947f085ad0bb61a2c2ff84db1076397440a80a123e21f747758e97034e40123d4c79f1fc11e0603385f9212607b47bb842723e51df60a68fd301a60fb42138fe10f521e021f6c1651eee47cc033879e829b1df47e1806b029a0fb47f047818f023c320a6c77d1f8601ac0a6907f235e1ea61f990c48efb05343be8fd28f0307b48f5477d9d7a474c73c414d8efa397475e8fd3029a1e0478681ed03e247da3c0c3f30f363bac3c08fc30842109c7d28fe123da176c8f8478180be028403284f50bca0f9c3fe87a923c505367e98ebd0efa39743cd8eeb00ca3d243c08f7703da07e40b58f0d1fc23a5c02f85db0b5e04648b38fc3080613d40a65167882a217c8fd478180ca00e40508ebd0e061c047f08fed1fe207c42df8f0d00be0ba48b387a50f4e1e043fd91971fd2177c900920321263f0a901c4f507fa0f9a900c5970b3217ac0118fc3022e13d40a751978bce465a8b3d16703a11df675e8fd301361df43cdc1f303ee47da3bed20301563d24775823d005e087c4fb84091f4a1df47bb816b24011df601f877d22e61c047f6477d862a3bac74b8119057227c40d982df0f36172c3be83d9098204d2902c5bb036e41bc1e5520381fe3d22900c17f1d2d47fe1a5823ea3fb43dc39744b381ea12ca862c421218947ee8d38fe8a3f3452c7d251f7a3d63f828fac06b07d941fe83f8f0ca3a703d423e91d2a3e71c0c7f051f1806e16bc2ff883b102a) (ReplayFast.packedGroup 6 0x32c705805100e63c3474b802922910c0e74b80cb1c1601cc78680291cf20144078807b0ec619d48628e790196382c02880731e1a3a5c01487971eee03c403d915f1d7a1d9440a85830bca176c7e18fe122a63f4c20b90b10605457e3b1877f05d24782858d0b11fc2032c7058e97005201cc78687971cf20144078807b0ec6135c8df8fc3083e47b47bb8f0d1d7a0c3c1748a32a163032c7058e97005201cc78687971eee39e402880f100f61d8c26b8765212e106485891bf1dd63f0c2e7804b0dfe1c0c7f68fd309ba10741ec514981e201ec3b18675218b45247a447979d2e1e5c7f090c51e9144f62718e789083173c42050c580e63c340658e0b005239e402880ef21ae1e9c3b5907f883201fa3cbc0cb1c1600a473c80510f2e03b403d479780e63c340658e0b03ea3bac0148e7900a21d943b188150cea3d24077914904ce160c2f28fed1f8616fc83f8fd3082e1e5a83fc477084643123cbc0cb1c1600a423b87dd1f4a16e620f90c489c7032c0768e0a86071f747d242678b720afc03d81b18f2e06e2039d07f1fc244f473c8f4908ee17cc0398ebd03623e940f78f7723a6032c70585c101de014401582670572482c15d8e970ec63fb48a584e30092135c7e983d907e6107c7e184f508fa0f8a0d8d07f1fc2032c7058e791e9203bc02881b11fda48340658e0b005a482c3b290970cb2474a0d8c0cb1c1600b473c80511e9203bc23b85f3227a41fc7f081b100fa1d9484b81eb1dd616ec0178e5d20fe3f8490080cb1c1600b473c80511e9203bc23b85f3227a41fc7f081b100fa1d9484b8815079211441814617a2be050a181d07f1fc2032c0f58eeb036e085c08980cc836316fc1f9860c8153032c705802d098213848f183ca80e741fc7f0913d0196382c73c8f4901de11dc2f9805100e607bc7bb80a9211607ac1218eeb005601ec3b28767102a425c3dd86591fda099c15682b91d2e058c08e8fd307360a2c0d8821f1cba0c0c7d28411079613048f743058d4a0aaa181c04109c6050a133c0cb1c1600ac077805100f61d9484b86591fda16fc3b184d70372160c2dd8fa50c1a032c705805104cd02a60658e0b1e9241fc7f0913d1cf203bc23b85f30152474c0658e0b00a200ac03d87650ec6425c26b81b90b06169c2dd8fa50c1a099e20f83f3237a3f0a054c303060a44f423b85f31b2602a41aa82670c2d02a60a980cb1c163d2483f8fe103de3ddc73c80ef00a247ec0548fa5005a01ec3b28815242e3a5c15c91d2a42f032c705802d02c63f4c20883cb240316ec8e940a9868a0ab483f8fe103de3ddc03981a9076e17040f58eeb05760ae47f68e970092138c05451fb868a0ab40a9907f1fc207bc7bb80730196382c73c8f4901de06a402884c123f63e941db85c103d63bac15c8e97009202a68f7802301520f6a8fdc4c1055a054c0658e0b03de3ddc016807b0eca425c0f58eeb057216ec74b802f1cba47be0208142a39b205c27e507fa0fe47ea8e4c04507a9465620e91c8a0ff032c70584070bb239e40288f4901de41fc90a513d8196382c73c8f4901de014433c913d240246547e1880b1dd6079c7bb91ef0196382c028880b1dd61764203921708a211f48e652178196382c90784df1d2e11f401490c6a42b032c0418e0aa42316bc017520f8b9e012c1ed52018cf2032c7058fa5082600b403f876b107e42d42ec91fba32a3f0a8ccc07707e1465623b807722d317cc1f8513d88ee3f847f8c6911fe141fe3b184d72379202e2ec8407005616bc4054fe988fa431a2c2c02d010112c633984768907166c2c586cc88ef3fa42418fe1096239742c284771dd63d242d785d50d0206cc017484b804e01448ca44779fd2120c7f0913d20fe3f4c425876b107e16142588e5d1fd2120c7f085d50196382c85a85ff1f4a169c2d5804b1fda480426e8fc308ee0f6283fc84b0ec619d47f480cb1c1641fc786805522763d2283fc48324223f82425c585096239740658e0b01f303e4041484180960f62405c84100fd16160658e0b090610647f044b189063f840658e0b0832120c7f085851dd616bc7f485d50962202c3b5883f22d112c62588fc30196382c02980551d7a4664786480ba3f6199e065880b1c1516168fd80cb1c1641fc73c80510b0a03b403f4585a0fe39e47f484831fc217543b1876b109620fc7a486810bfe161423f8666a0ff47ec2588fc309063f840658e0b014201c490a907f01021d8c33a920ea0ff032c705805520fd48562588fc300e23fa42418fe10baa032c70580e91e9219fc041876b107e42d47d2921700aa485290bcfe909063f8433f85d50196382c041876b107e42d47d287630cea44ec90acf0d0bf2424c20e8fd324231c0c0f38f76a41f01c407383f1048617e490751fb89063f847f4867f242248548fd80cb020e382a90ac0cb1c16485c0839214a42f032c70580291d2e00b47d2802b1dd612c47e185cf1fd211fc73c80a100e2427408f921101ce0e442418fe10cfe00942ea8d930bfe16ac7f684e305ae19540e48377045e0d5290ac0cb2426382a908cfe909063f840658e0b005a3e940158eeb0cfe00a474b80250baa03a49088fed0b5617fc909c83f0ed6020a908c5cf09c60b5c1ed80c3039112c60658e0b00ae3fa42418fe10baa12c401280451f4a16b490885ff107e1dac04052118906))) (q (q (ReplayFast.packedGroup 6 0x11dc06d8ff108ee000c00280eb1f86036c0768025009e179c0658e0b01021d8c33a811b0ce2162c306402588ee000c00280eb1f86036c0658e0b004a00ac0168029004e12cc7758fa51d2e39747bb81a703d60edc8a580a10f9e3c347e988571d7a04760369004800b00141f980cb1c163d2404fc1090105001606d8005083e3f0c3b18675013e046e027800308ee090c1348f0d022f17940ea409f81b6182c25840059e92032c7058fa5005a0ebc06d860b07e6013c23b85e70006034c12a8fc3000a01bc0368f0d1d7a06842f2811b0eca1d8c40a90970cea135c416914d03aa43841f38f77028e0bb4121824509f207d43a786711dd6111c30785bb1062450c1e581b90d5e1a7c04f40059f4a09547e180cb1c1600b406d860b07e6013c0018477000a3bac2dd81171d7a046c3b28763102a425c33a84d707920f2c0db81b90a8a0d8410c8453236e3c342f2914d21c20f9c17882970ac612e48d1411b87e6013c06591871c15045e0028eeb1f4a095406584330b76032c705802d07e6013c084807f0eca425c0dc816302d21e02002cfa504aa3f0c0658e0b005a036c30583f3009e11dc2f38003034e07ac0fa86671e1a3ddc3b185e50cea135c3cd81d507ce3af41218245049219c42ce80051cba010c05091b4800b036c0f58f0d03ea3ddc33a804f0bca075c173879b1d7a06840d380cb1c1600b41d7817f030a3a5c19f8047023a008c0b1809d1fa60014278811a809f11dc06d85e70196382c027805707e23f0a06dc4770196382c06d804f00aa015c78691691f85036e06d82551f85036e1f48eeb1fc2032c70583dd01b600940168029004e3e9474b8e5d0b9e045c0c383d902de10e20c3c4df07d9045e1f48eeb000611dc0658d93040201bc05085cf076e069c011811f026e04e40e4920f046608bc061835504d6039a06dc0cb1c163f8420383e91dd6199c3b187670cea1eec06d8145022e432c78681e71e923ddc37f8fed0b9a05cc02382d7020a0e6c0e48217051504d603790a8822f0fa477580cb1c163f8420386670ec6135c2ec80db23223f4c3b487d10efe000c23b81351e1a01bc85481e705ca3d247bb86ff07363fb418f82ad022d052e0508114822f47840a58e97022e011c2708142826b3f842ec80cb1c16101c333876309ae0f9c06d84f90cea0f942b187670f220ec400180d3034245341c082ed028e0014223820b1e9204140c384470ee21d2c293833f0ade0e640ce40db80063f840658e0b080e0fa477586670ec63af420d8f0d00da1d943bd876b107e132c7bb81611d2e3d240bf8e5d026a028484e81691f4a036c7e941358196382c33a90cb048a3af42ec840709ae0f9c8a680031eee058474b838103420f941d880d3022e001422387710e96204c3e682f70d1646ac14b90b50b5604d40c1850b09721332265c0cb062a080220dc00300da11dc0ab90a887d3000c06581af07d201bc0ff43e99fc209547e183e91cba032c7058057080e3d2401580fb219e48421f4c0cb1c1609547e18057035e3f84001847701423d240ff826901ce03a4345880a860717c48c64255800601c48e8847681db000c23b83f301d61f3c7e140eb80e2469a06dc02923261fac89940a980860452039c4cb0b6d000e05480db0196382c73c805100063e94016913d00fe1d8c33a80731e1a03ac77581f5108503ae0658e0b00063e9401680db1cf2014489e807f0eca2054054830302de3f4c89b80ed02c23af418a9097025201cc78681b703720d847a4821922f60bb417887d30f7e0b0a054cf7701b6032c7058e7900a2000c7d2802d227a01fc3b1867500e63c340548ebd105a43548b58fc30ba63f840bd8423224502a606d80cb1c1639e402880031f4a00b489e807f0eca2054181811d02c63f4c89b8fed01da03ac054830304aa050a075c0ed01b6032c7058e7900a2000c7d2802d227a01fc3b2909706060ab407542558196382c0018fa5005a036c73c8051227a01fc3b288150792425c181804700823bac72e80b7036d03b606d80cb1c1639e402880031f4a00b489e807f0ec619d40398f0d0b064312075c1b905ae3baa06dc4770196382c0018fa508263f842f383fb07d23f0a001c30300e63c340658e0b1cf2014407580ed1fa6452c7f080031dd600ac06d84e320fd036e2d7802b0bb601443b28763212e19d441581b9109a432c0eb829706c2094412a87d30f5608aa001c0731e1a0c0c02480ed1fa6452c7f085db09be032c7058e7900a2173c8ca83d91f860fcc8df847d01e21fdc86387770006036a076c3031cf2032c70580ed1fc203c48fc85b881db032c7058e79083603b42dcd21500e63c340658e0b1cf21d8c33a85b910873f844268f488b731d8c26b830300e63c3473c84770b8247e48df85b91f8503ae181804901d63f8442591731fda45f40758fe10606012442591731fda01cc78685db0196382c73c84df07b2173c7758fe90f46210a7f4c0cb1c16009c84b865902de3dda425c0731e1a032c70580eb1fc2176c73c83f310961d8c33a884390863d22075ce790196382c0758027060601cc786914b1fa642c47e185e5080a3fa2858c4770bce1e5e20f9122860701cc78680cb1c1639e40288e9700521e5c7bb830301d201ec3b2915f102a3af485885830bca176c7e18fe100ea454c7e99205005210443ee50b19cf2) (ReplayFast.packedGroup 6 0x48663109218a54304fc275527b8136185a0e3c373038e19ae106823a8cd319a433585a49fdb0e0c7f642678066099a403c3f5100d0bee1fc82fa9c170ffc95045238bb6382a229c52308a549c62029270a1370ffc84d51ab8bb246aa439c05f10e543861c290e0a057157c815526d84fa49ea92bc56724ad481e014926c9eef0dcc7bb47dd806a1f72224c3b3089111de1c18476a2b300dc903411780c6045a7b8c41122b101ce01a8072906701844194f6f87164432232cf710de21be437b8f6e859f1724232411f859e047a8ebc5cb23ad486e1b8921aa22b012c88a52b78ad2146c2bd52b586ea04fc36282dca567076488444778aca11da82ec1db0cd64172177d0010e5e0bbc3e952b184fe42e2957c73920f14ab62b4873d0af940ae283902a81970e340654527887e151429352ab82ae0e3c18452a9869e0d0c0de823a8ed30dcc3b482daa54f0d7c34f52a58c920eaa30bc1bd0405119602182350391117e22f84650a790ce62e2927285f700b42d685d901021d943b1881509ae0f2c285927485f30bec19c82f883cb07940c843058082185a08fc11f0609432e02a90caa3af01248eb515b8b8a456a951c2ad0ca94a86031909aa53f001c849519da33a075294ec33303f54a6e061864aa53305c40fe503780c640da94bc0370b7606da94ac3090dd14a4e2f59122a1c7005c87150c788f6431a81bc5e5206d4a46345880aa51f17642d691aaa51b16b41e4528b8af21cfa77bc5e31ded4a2602080c6a50f16ec01b90cfa19e06da942c51f22451fb63f683c89c1716a42ff47b98a9e382a147c7b9051d480e2009202a2ff09348bf913aa0df45dc8a6402589ea0092002c0370b76001483783c8a50710840755281866207ea93fc027230d49f611c8650a30301548c0913aa4f349e493d89f504f6293a93dc27704fe280a93cc9ef24f22862843d0870c9949e61428a0aa18f17748635249808e492203dc76500f5202e02b880aa4ef018c42f527580ae0f9a939c61521b10bfe17f86e6a4e3015c040526f8b26194a2c3c7570b0d49b6029807a8f73425c3dc47a1849a177c02a828f0f420752935c0990c1610d20d9c1b3105549a639a82ef04b520a62ac83751051499e0ec832b040118be317863b0b4949962e385c509c9498e2b085430ef1492616b9248a4c3084c139525f876e0eec236525d8d7e1b0c2d25257840e035492b525b8b2a162436651578876455c2195259871e055c0c6525784f249561c28665201d494e1c7815d031949461c58746a49f065c446524d87ea10346ed524b8d1e09ba115c35b04ee08aa924c5cd0391114e2928453099d09d62448c0684e309d41a582708457081c11552478c7e11b2922c4b90fad490e32d8ff4a4830764187523f8da60c2a91ec31d06362da291dc5c303913c3639885b9063a3c3291cc6db237d48de40b90030ccd48d636d84b9087e15142c58730a467199412f52318d661adc626521b8aaa486a917c665201a1cd2916c54120c102ce1038279016548ae24a8a54a4530dc483a522786e21cec1d3522586da0cbc1d252238a364062910c33321c946f68de8868a43f09bc828830aa43b1cfc1d451ed86ce0cfc35c878d10de47b290dc73b20e948662a5871aa42f1b7414b90f70e61485636d920d90b6406a905c7090b721cc2902c7d30f5608a2900d04b0d3d47ee15a8188a3f3076413751ef8e720ea28f6c62b0a961c728f1d00120111ca62a58728a3a70254198817ca37f12e428584fea37b204426841e183c244223a9c7531041469e1bf839c8c6318f431885a4a32b0dfc7e1c5651f85464e36d919186fe1cc289ac387226945f619683a8a2f70ccc3de5173846613fa8b5c1bd05420b628b4c56107d1457e36e870890e312e428586db09a221c43985149812a05ca7e9c3771fa5450e03a817aa27b154c2bc50d5817e4352899c1bd05b1438632e8732a1ab02e401150c58a6611ca858c3bf08dd42a62e383d89027408438c475f8ebe204a84ec1dd06111f0e35c87c2a0ff030c08a504d827e13a2802c48b18093fc60e582f48f870d943e14fd38aaa3f4a7f6c6dd0e6216e43834767835e1d9a7f4c4bd024d3f863c688129fa71cdc4214fc38db61cc27d2c86320c11f0e16187c310d21c627bbc1bd05b53d261b784e29e1b1adc3844eeb827e1aa416e4ebd812a044a74bc095022939e68c184729cbb152c3108e0b86d61c6a6c9c13f05b9213635886b31715212e12282f49087190483a481b8dba1fde30783e88fd7030c11f47cf8a8e41823c8c569202d15be37182970add0bc61c882f08f0317d489142c5852e0b123bdc6650e651dde43a900320c11dc61708769869e08ea3b3c0ab04791d2e05581888d3f151c35887188ccf1ac480d460f8e1216e63ac88768b6f12e439a858b8faa21ea2c1c811099915be87b873489c70e241d344cb8a1e3ed2259c3df0a0112c62b383df0dc6142425c84fc88ef1b8c398441ba0020fa21f6c56707d30e0c36e8730867f0d842a280b7063f04cc0c442f181c24432176c33307510a2e2b383830dba4134830426b81c209ca12ac095021d08ce40d887a841721a43ac870c830f113c29e418584720844325411b89d21394076c0492149036e270865481970764136404f80ea0faa017c38706520e92012c055080a179404087f307cd00162dd802e8007)) (q (ReplayFast.packedGroup 6 0x16442cf8652a4df1624937540b8332065c52154098132044aa03c1a903f550160678114a807171c1e952c98b8e4b22a00c13b0099476e0b5816523b54ffe0cb8a30a7fb057c0c853fb869e0d1417053f9a5524fde1988f768a2714342898c28a7eb424c2ca84bea7e701b4037932aa7e3283c13b89f8a7df09e459353ed80d6044a9f5c5950b121b1a9a1c06500de4a060de92809c5338a41128ecca5cf4d0c97353e98c16429a9f3c55f09f9404e1bf90131f854f962d0858f0d994f8e870904b24314f8614b9356a797173436453ada7964eb45dd53cb8d664f2a9efd1150392172423653dd87f625fa9edc19512ad4d260ca895a9b7b1ae40998dbc801300249a453d982ca06429ebc19517014f5615d82b91d094f4e19881c3012207ea18fc3630a920c7a9e8d001104d4ef62ac84e49f4b4ef47d25337873a4cdc3ef53cf832a30e225dc15309754d960ca9364a79b404c23b535585da4f340ca9354a79b0bb4805c195186d1e26805825c8ee71e243b98188a66f400499b534b87064d2a9e5c6b117594f2612b8ef485870d6416153c7828a208a9e2cba5062e2fb29e1cb07062e2c629e0c35f0e354efe22b8c40a77b0d949cd46a78bea1a9a970c53325c14d5e10383610edd4b6e96d8c6f15ee189464952dba6ae188496d5357a6ae2bd2952c37725494eae0df93aaa77714747fc53b986ee0d529dbc1d906564aaa9dac1c104790b9e30382e6a76714140ba53b18dbe142c38453af8032004c07344618aae14f423084eca75b1adc64553ab818a08e29bdd3ab26f62e029d5c31d06322f22160c29705814ea61c885990b3e19b49a753a78e220aa41aa53a58b32167c33653a38aca159c63b53a18cae1cb29cfc73f1e914afe1e7851d257d4d2e2b2934aa73b2fb49cdc297270d4e661b29218a72f06fc9cac09104051ab63568830a727069c0d481fca72319cc7a7536982664da29c7c1bf018a08f28fed1fd16c24e3632d8b4ca3fb19748fe538b80720322821c38b20854e2614b903910c64e1e36e82528e4718fc39153858c161a6a9c1c1330d6e0b0a9c0c5eb0b494dfe30583cf0a3a10ea130c6a904c14df625c84cea6f70c6c5b8477385720ac43b982268f130d843c4537987164aba9bbc2b5044d032e9bb80ca9c9b0f7c7265377869e4aca25dc2a525650aae25e84bb05554dd619383a88f131e0c3c487d30f5e0cf27ffc1d907163ffa19ec33d055e089a9b9c15722d91d561c186e321ea11da095c12b025e1d52843c5c5210d09860d782c084bb098419d825ca6e340e49b7d04b1f851f0e2a781330f854db62c486c8a6d716fc3645369a0d60b0a9b3c7530e8d4cb636e932ca6cb4d5461b536387124aba9b0c37f201108a61ad8228a6bf182c101530386624c0a9aec6e91f014d6e00e800f018d4c060e19300a6b30dd436285590e5543961b690e4a6af18ac63653558932308a2cdc59b0b261baa9a9c3cf21054d46611848d18314d3e0d581a904dd214e429822ca69b1724326534b8dc61cd2884c265221105760ae815b00454c0e14f93029cb34d2c71d86ff1cb14d2e37a86f11c69106e431856708354b4638892d0a693001c07350598d4241643635347846613f24cac9951332008a9a2c8630d3d4d0e16c85cd05b94c16246849f188942761c7909ca5770a7c95d52d5a5aa4c14594522f8ace48ba3a9c55b0ea54c1613e8279157d1d4e31f872a85df0e143d882ee839f04ec98241cd839e07343a9534190ea4042129c38120021f1c12987d2a67f17b4845533d808a444a919c38501aa48ca806c65d070a4034870425f870a197412f533b8716064a99cc55708d94c869908226a66f1dec63e53358ace308a963d2c7032118063008694a64306bc99041e182b20782999c34f059a08ea808c38120214cc62cb859d0cd90e961c583a4a65f1b747c0532d8db62fea8f1c38323c54cae14f8308a65306440368192a64f218c992d00108ed4c3e1c2930e85cf180c2d2425185ce0942991c87508ed4c8609482d8a63f17a4373531d80ca441298dc4bf0a794c661c28fc2a3fb199463e425187020bac12891fca62b4c5439a5317870a308c987c6650ace4c3c8058734a62b1994611531387163ff287ec20303fa01a487e509d82ba4272988c56521c140961c89024838f18f40e3530f8cca0354130530d86be1c62129c2530e5d4c2e09f82dea61306f411e53078c8608f2978d2f105b14c160e182dea6070764955530182760b6297fc63f07554bf6321823a8ef7159c3bd52fb808a139a97cc16903214bde09f82a125e5431629490c4a5eb190c87742ef85de096a8dac15523694bce0a88fe88ed3186c3548768a5e30a543e94253867a094c17a52efa0061c6a976c2a120494b7e07292dea5d7071409d82dea5d3064c05092caa5cf1b1c16e527b8c1649ea972c55725894b8e1e78470a5c3113496552df81c6008a96ec8cf11a616924f0c9dd13c2169296dc62315ad4b662ab83cf2572139296bc3cf027e147484151dda08247741aa52d584fa0a0c54940438086444a969c37d06f62c62968c2a306a94b3e1db83b908614b362c69058a59706440c9806d01cd4b2602283daa36710ec8d98430a58f051417b52c5879e11b2961c1c504794b061e7851d09d54afe04d843aa57b08448fb52bb871e0d523b8c373037a1dc295cc53708d9) (ReplayFast.packedGroup 6 0xd441a681f301ee0c243f484d70e2233cc120946f1a4a018441983e51a621bbc2f7883c81ef07a40f987e919ca437c41d881501ee174c2ed828d28dd03de0f481f30fd2339433a80f7052207540eb8243010a19d48bb81d6810b1fa433a913b09ae07cc0428d571aa642dc6a586e321b902163f486750a6a0d34042815f19da0254974817f19910a4607b81e90fd2135c1208d2507ca2154a41829090ab349441ec47b1a590a460f481f328d509060f481f31a421fa467290df107620541209468851b07a41dc87130e22069ca3d85a51a4617346978073250509061dc87130a7614d429781a70bea0fbc353947b1a4e17242e68d231a5616c469740f781ee420407b81e903e61fa467286750e260904031828d05220934a3e8d70852321541a3834d07420e6c8f3428d86a61c441a6824304de074c2f79146848307a40f9885501ee00043f48ce521be20f43dd883b102a1c4c1a9834d1a4a01746689463048609bc2f7947b1a464a34228839b04820a4414680ff042e44ac65c546390aa0d1c1a683a1073614d41a6809b012a290c07f92e91971479e04d8b1e81ef07a40f980f710aa479ca34528382be338a8f3c06319bb1be46ba48559a96018c69040f783d207cc07b91b119ba215285bc34d03e646c41dc81f70e261c441a385350a5e069c2f8866d0b4a172434d83a10ddb15e43764cdda36233748378d5699bb46c417587031b0103de1a8834d03d207cc18580010fd2339433a871306a642dc13680f723ce435c126948719b9479e3898cd1049e521c69640f783a62c3c668809901ee282285bc3b906a20d340f481f306161fa467290df1076205433a871306a61c440d391e703a6518c13785f12506169469185c9216e34aa8f3c1e903e61fa467287130486479c698824d1b32521e2f88676a3cf07cc8d8906f8df21bdc6a64ce58cea347c69a86f91a8a1c0c69d83ef20de34e23f4c1f303ee1c3c3f491e71a7a34d437f8d430b9a1be46a287031a7644c469b90770b5a13041e584e1006a3392a42c67f1a8151e633f8d390be235028f3c8390fd207cc0f481f721be353c69494791ada479c8a288351af2059c67e51e783ee07a40f9883921be1fa4a3c8d6d1b16479ca41c5ef2901479e69491e71b0d520638886e4a8ff1624372547d8bde19daa3dc7130e22069c1db85cf0b4916c62d8947aa8f307dc0f481f30e2614ec29a852f034e0ee4a308d5f28f2362c35383ef0b4e17242e68d791b0a3624a3dc4c708ae0f12a3cc1f703d207cc1dc8d4f0e261c441a68351034e1b4c18594710b4a173437a8d88a8eb090c33b54719a520bac1a9834d0be209bc6c3824d28c7026c5875461877234a46a7871306a614ec3888535069a14bc1a881a70b9e108435385a51b160c2c2f882eb04de361c1268b0ea1bf1c4c29d85350a5e069ca3083b921be173c3539462a1bf1c4ca388d211a92176c8c590b51aa619e486f547187721c4c29d87110a6a14bc0d394710d4e16942f8947528ef1be46b35475a3161be46cc54739b1e462c6b054718b921734a3685db0dfe34baa36c85d0dfe3642a30d46128da51bca3894731ab61a2c85a54738e224a3c37c919f1acd51c66a5928f1a9151be2ec85db1a4951b63898711034e0edc2e785a50bde518aa35cd2128d31be46985463a8c61c0c37b8d56a8c7518c6a68d572262519e3788d54a8c71bfca3194658df23602a31d1310df23672a30d4611a9635c48c586ff0e06356c6b991311ad55186a308d530dfe365c9478d6322621c0c6be54618bb21a048c585ff0b5651848f38d22a8c3479c6908d2f0e0644c46935037849a40da3f6c5ad0b56359225ac4570b661fb425a544586e25112a2fc221036d517602d824b2339387e1108e1ea8b7516c543862b14cd516e312862314d151662f385f303fd46762ed919ca8af15a4a2ac38b0321514e01685b307955146341917e9c07380c20b84011f6d380e70183fd1bf93e667cc8f8f08123eda7ccc3fd07ea3e62a27c02b00fd513602a807ea1bb179486e544b8aae1392a24c0c30479511e1b88724a88b1cec393521d865e48726c9c29f064a364aa21c85b26195106142839ca5ff0dc439c92fea87f0c5c1ce543d863a404a8fbc63323ed50ee3a392a4a873143438550f7840e43dc87051bd8f9e1ae48de54378db614029b9c32926e53ffe1938ffea60b128c98242fb80ae0bea938c02b24e112ee19584baa74715849d141cf8662073a979c13925e51dee1c2877aa56f154495b48718aca21c22b7c3830add485e1c192169e1b0dfc786543587062c32a19cde3081637fa3d4c2db0f520b62a18c3690e3150be1a0830ca8030714a0052ef86be4bbaa16c011000e033a999c5c1266550ae2e583da9b5f041c07a8daea853004400380c6a84f17e42d2542596b2141c5af52c988d24b22a11cdd907f2376a7adcf5b07f63d92a10c3750e55507e1a4834105b550660d39418a83b147421c541b8c824d62999c04507b14bae1b981c525d64ccc16c5419835608ea3a8d09907a61d442e582dea82f180c84551398b8a44e432954158b7e170c16d53f1a7e22912a09c5c107b14cce1b99332a8230dd492e872a9b47041c080810b1b454c6e2ad846c85430a841a882a326354eee198813f2775501e0d39406910b5044442827711015046141827d1175503e0608022a81b)))) (q (q (q (ReplayFast.packedGroup 6 0x27c41686a71a8a1bc4169482da8f60154388870f1a720b44169c8351a850b462d586f11a8a17bc84d8d40813f015401385db05d644ec04f868b021220b416982d11b2e33ac2d5802919db17fc8c2944c905b015489d85db03ae0b9441686e91b3120b602a913b0e221c3c378882c91ff173c389870f05a606f46c88cc708d2194a04fc02705d6176c02a81d728f617bc47f90cb0486027c2ed87110e1e1d8c3b584d7107e437433986790bfe1b7c2d588351b3923fea3d85ef0be21c443878d750de235cc41ac2d3279520b69e58d968a471a1c29143e5805a1812013c3e505d607d40428cab1a52015469e8109004e361c89d86830f4e45fc3b5821700fe00b40148d5f19d20b4488a402785d607d41f28d29105a0c0c0fa8d3d010a009ca3d948111fe362a013c1f51ada34f40428cab0212069c2cb85ef1b1620d467e88ff009617840368027005233048808ce891ff35b465581091abe00b42f0482d9a5234f43898353069a09b466d8677213e19f62f88d6c87cb0bac0fa808519560f942068d5e87cb0bac0fa808519560f942008d6c87cb51ec17581f51a5202146558d3d07ca17c488a8d8705a20414674802923011816082944c87cb085ca3d80551a7a17c46c383e5198208d46c285b18cfa04248bf43e5a8f617c46c3821700aa34f407d945085d70bac042820085d70f94416834d06a20bac30185e90c0a179c18585b103d223fc5ea89238db6368247fc6dd1b4120f691e8bbf06322dda2d8c351069a0c2c0d385c319ca10042d88d7485d7069c2e18ce507ca20b4389871128f616941758d5b005a103469c87110dca349402a8d7521ce1e9c3cdc76b230d0bae3cd802d07f6520441e8351069a0c2c17588ff0c161b7449148ff83d234ca175c2eb0fd31b6c3f4483d86a60d346a28d310bca20f4305933104de366412690370cb623fa41ec60d10ce368412686911b311fa685790dc8f371c443cd86e51acd1e6e69185e521ce1e9c3fd80570db610041f343e58fd220b404281a71956170c1f2947b0f3632921f2cc9f19420d4c1a683510bd2179c1858cb304de0f94657479b99ca1c4c38885a50f365204659479b9942327c389834d06a21b4c175830b19da248c41e860b0f3533b61fa8ca699cb1c4c38883b927011e962e787110e1e1e92668c6ff1961333637c8cb299731c3c378906f1aaa13749f5482d905a3524a3d87e91a9e180c42ac1e91ab120b60428201010a328c4168d4b07f634841a9834d034e170c69a88550c0618142f3826f1aa6093481b88df8cb62ce242acd351a421c4c1a98711069a169442a826f1aa6093481b88e90cb6182c47f4855a6621a446ac483d86a60d3432b824d04de1b7446f482d8e261c440d383b90fd2353c2e193808fd302142fd82008fa31bd437d8d891af21e9626e86c68f3719b46574585882616122d8c353069a09bc69c8d251ae20f96175824d05231b6c58b428d9ad20fec65a42418db624aa0f4c347069a1c3c0afc3a10e81045e388931e810b07a40f9811702be02120eac28d1a95057e1a8834d252903de27086c6810b03dc04281f30482057c14883e503aa1be46a541d587f207521f2cd7507f2359a148d1310522355c37f8d9c85231be4a33428d8dfe35ca120c08507e646ba0eacd670df235220e9cd590df2368208bc08507e6013c07b808503e6045a0e8c3ff0816356a0afc15f082a35aa0afc40328ca353208bc16707fe352c3818d6a81ef02140f981e903ee353c69480f7022e0b9417586e91b15045e69e8d4f0e220d1c1a6815f07420e6c08b90531b161b6c5e341179a7a34a41a9834d04de361c126811682bf34a41a9834d06a20c2ca4085ef04de361c69e824d1a9e0d1c1a683a107362c9c28781671af103de0fb81e91a5203dc6b681f31a9e0d341a8830919fa20b417487a50fa234f46a78711068e0d3438783a10736453c5e682ad0d664f2c6c440f783ee34f40f48d29010a0fcc0f980f702be09341258d8701d6336a0afcd291a9e33f41748351069a0c241f9835302be03ac137811682bf34a46a78cfd05d20d441a6830906a609b408bcd3d1a9e0d1c1a6811681ef03dc0fb81e91a5207cc6a7808507e646e46c582eb06a20d341858d3d06a60d1c85b826f022f0e841cd8b0c81ef07dc69e81e91a52093485b8d86810b07cc0f481f7069a0d443f4867501ee353c6948d3d02be33f40428d6d03a20fbc2128d8b061651c4814408581ee07dc3f4867503e6353c0f48d291a7a057c67e8063022e453489d824305ca021489f8d8683a307dc0f481f301ee34f4a3083b90fd219d46a78d290e260d4c29d8535069a14bc0d390b704de361c2ef824d03a6074417586a71b1507466c38d5f1af234f429785390b9217346c28d8909ca131c33e869516ad057e389805f0f360ba489d85d303a251d46c340f78fd219d40f981e90e260d341a88ce521be20ec40a80f70612057c2ed90d7048207543888cf5199a33ec032828d1a0a0a4467c80630dde44ec2f78d0085231c4c29d85350a5e069c1dc85f50d4e51ec2e485cd19ee33fc2d88d02851b33ec175914503a633e412691d11a01090686b85db048233d4666828d1a0a0bac8a681d319f2093421280eb1a010a361f78cf900c6045c89d8243227e3402120c5db0e26075602f879b225e075489d8d531aae090ca3e415f83d2) (ReplayFast.packedGroup 6 0x3172419c5510af120b61d483a106e21cfa3f6c5af2355185630a90f10c951f4601b83ca8f4b1554a2246ef9ab21c0c6c646a78a6a14bc37645f783a636322d8c5db02121a2c67645858cf618b2291c0eb03250f9602a919c878f1c4c87443018e260d4c1a6866d0ce617cc136405d80ba11f489042ff8e2217dc17f41d58a6a0d340c840fb9b1a1bc46cf40ef8cca1974623409f994e35c469c8d6f010b01542d840738d06093423d8b4e804f009c04f83f3211a027c039802703d6021465384191ad9027e039802703ce07ac0d380ef0b9a0bac6a58d6d013e356ca3d85f719b9027e0d3802701de1734175807301f635bc0f58d6d1a72027c08487130e1e075422884590ca608d465f41d58b5a00b41e487f10eda020a07dc02703d601cc0d380ef0b9a0bac6b68d390d160214389853b0e2214bc30d80fb08da10d46ad845712da310486c869481f7027c0138073034e03bc2e682eb1a7204240f58d6d28f6174c909885c81df009c83e80fb0c3603bc04f8073004e079c0f58d4b1ada0c0469c40fb81f603bc04f802703ce07542e48d511a7e0c06180946c83ab03ec039802703ce069c0ea82eb8e261c441dc942681f701cc01381eb0e261c440d38d6d1b0a0ee42fc85c90b4903be01381eb03ce01cc2e980fb0bae03bc29140fba33235b2077c6d905a6362c37f8d56813f01cc01381e703d602143898711034e32ac6518ca7077217e407d85a480e701cc04280ef194a027c01381eb195617640f38ca30e221c3c17586ff196232d49e586c705ae07a42608c990cf2449a175c02703d602140398cab03ce328c07dc5cd19a103e62f9871308fa19dc1348c9681df009c0f5808500e632ac0f38ca328f617dc666409f804e07ac042807319560f7486040738802009c0f581e700e6353c04f85cd01f1027e01381eb03ce01cc6a78057013e357c07780f99b121bd41698d8a81df00b401381eb0e261c4438793cb0d8e06f426080810eca2054a2983c71b0a1144329409f804e07ac0f38d4f0e221c3ca3d85f70fa2362a039c02700e651ec2fb809f0dfe1c0c37c8d810f4a367204fc02700e651ec2fb81e71972355a039c4070bb2015c01381e7013e03e469a8d491aaa0bac0e181bd01de01cc85a40ef805a20ec41f88150ed64a3403f845101d203ec0778cbb2206335207cc09f004e03e41f286f90a470b4c6ce43e580ae1c4438785cd0b0a1d9440a86c70982184a175c7110e1e4f2a07cc09f1aca34dc20385d900ae0bac3fe87fb0eda20fc04080f910ba00a465e8d6119ce0b5c16742eb804e101c1758cf728ee0bee38885f7060e1bba175c711106646246b3409f804e079c04f86ff1a91027e01381e7080e015c016809f107e1dac03f86ff020a34d2169c7112311027e2ec90b50dfe01ce33c8854804f0bac013809f1a3e0f9469185231a4a4a3c41d8815013e009c0428c9f07ca348c20982eb0a46349417d8d2705a634bc039816f19c5148e1698d2f08821bc469844418e2211021f2c09f05d6009c1f28d250a6a0edc0d385cf0a5e1c4c29d86a71a620b4c3788d2e87cb021404f8c9f05d6347c01382d31a5e16ac20391ab0603042490942d1859e045204fc2d1107219d404282eb013e009c1698cb10de232cc37482e50602449464d42d1810a0bac04f8ca1004e176c389853b0a6a14bc0d382d1194a0edc2e7868b05a632c42d586f10bfe32cc35390c085a30214175809f1942009c2ed82d119621c443788cb3196a0f941fc8ca7088317d437243e58e221c3c85a918b0cf232bc3a0832720a50b4616982ea813f0bac1698027013e19d441c83e5080e0bac22082d10a461e9c3b5805524fe176c389870f0fda17fc33c882d0de2331c41a8d90905b009c04f867510720f9420385db0bfe19e402a82eb08820b4442f85230f4e1dac93f882d11fe1ba42f7832328e60b3c66248ff8e261c3c0018cc9106b08d49a6482d8e2619b4a408d9885a301541698d430de20b44a408d448883009c1f2805505d651ec169844105a2350a220c2eb004e027c3d3876b0cea20e41f2840705a6015493f8523004e110401382eb11fe16ac8d54441a35616ac66382cf1b210f9604f867510721e9c3b580270bb60bac388870f07ca20b441a947b0b9e0edc389853b0a6a14bc0d384410b5635cc6bf86a70dee3672416c2d300aa16146b286fd1ab9184e2d6841322b90f9604f867510721e9c3b580270bb60bac16983e528f6184c22046ab8de2000a309c0550b5216ac6a18d731b22106493f841d22c6331a220c4190bfe1a2ca3c43e585d60b4c04f867510721e9c3b587a3102a009c3f684190bb617fc1f2868b1a6d0f962ed85ff00aa00b494684a500fd027e013841905d61c44387883505d6009c04f882d088220fc3b583e500aa0bac013809f105a20fc3b5927f107244ec86b90cb0486358c66b8cbd0142184c8978cf700da1aac6ad91e501d2058403f802919cd1aae38994868c27358c389947d1acd11063f680552276176c0eb82e52196090c29185ff0cf2184c37886ab005a0ebc8658281048a015489d85db03ae0684a2687650ed62054946844122b91aae3888d6720a6358a309c6731b2d110635588210882184c9a0482d8bb601540eb82e505a6350c37886e91a890b4e388870f1069027e01382eb0e2614ec38885350a5e1c3c0d383b70b9e)) (q (ReplayFast.packedGroup 6 0x168437386dd06660e841b8899887830e242c7800f064e07641d09047068a072413781fd0d2220b2190c321101104b64f08915066204b21d6c5970b421b9a096c3c10252234c4ad812d063624c40ab9148825b04a446991491a9a234c0c180e90a0a21fc2cb83b9075a16841db814502ce055c49886eb13a21b7c7b48ddf1ebe0fec02b802d00fa25fc3b2851d138e26cc09684b90ac61d3c27f8447103127861e081291a9a256c2828133138e0c741dd83b7077a2784668870f0ab214f4276855d0d52183c8c84413a846101c2098f5699ff0edc1de86c519ab156427649e193ce0ab42c785a1076e0ef436486b319a2510c29f854709da271a469c8ad26920f061e089e122ce0f044f389150d66163c2d086c90252278419488d3001e44d41b7935b039205fc71082b91c7127862cb85a112624c4c19986e70dba2662469c5970b420ccc04a817302ae24c437386dd262626621e0d379078222b49aa88d30e7d26664f3858f0b42245436486b306323df2469c371226a04a46a685a10b1e165c2ce89e111a624c44cc89c702664c4c48a4999876e0ef428e93590ab213b44bf89d1122a1aa42fe856506323fb2469c3c1115a4d541b88129076e0ef4390871f09da271c0998915065e0b741a4882c8783234c4cc85a10b1e165c2ce89e11a9a14140948cff138e04cc48a832f07ee23e4337865d0782025c66a89d102e6438425c86db028a45ca1e0c5a10b1e165c2ce89e1076e25fc30683c10bfa3e7267fc5a10b1e165c2ce89e11afe3532469cd6b13ce16842c785970b3a27846a68129077235cc46983671b02245409989c70a3a25fc30689d10bfa1b9436d8cff1f7936066b988d306e216842c785970b3a278419783f722fa23e41c2827b040e360430d871f05be0b740d78295240936061dd83b7263535ce1dd83b70c92030c8364d6b82521c546b98d81138e04cc48a832f06da1c542d08d6a9b03163c2d083b7077a155c276921d0d9135ce2d0858f0b2e16744f08d4d133235cc4e38d7f8a3a12744bf4d738e2a168409484c102662454197836d1ad73ff41a492e690270d7c4094d5d86ca40843e74d4d916625fc6ae878d115a04a42c785a1076e4d2419789150266271c2758d4d0d913576459897f02523fe26aac09702f935361db83bd0ab2139a0f2c1e50e1e0eec1db83bd0ab2136427241e58042003c4e3814306ea35344e38d5502c605bc38789310b2e0eec2d083bd13a21bac36f81e51aba26642ad853c83cb165c00b83b71ebe3ac417481e51e0135764e889310dbe16842cb86eb0e1e115c0018721205d355638789310b2e16841db89d10dd6142c36f8f97205e156c390899908ae000a6a9d2a91eed35366a689310b2e16844e886eb0a161b7c7ed4d4d9262165c2d0816f13a21bac36f8f8106360e944ad4d49876e0ef435889c7027e13b429490169a63279c31588d299e71b944914cd18db627424cfc099086d25de24489468f1b0ee41db8cd08a4f1e3429348e987760edc923489399e6224c305899e912743b4459855112ee15544c486b106d614fc679857f0e7a1c64449886312e60bc4800877b11d133d62aa870f07760ef46a44cf387720edc679809b086533ce679899f933e33d488c8d018aaa43b24cfccf5116615fc39b92cf1272262444990ed05e215444b988e912ee235e3bd904b254d224e4598893032a24e2464c8c9133e18ac46b48c98c42188c4644cf5916616742c783b90b420edc218857f0e761cf44c4898521da15442a989770d8e25b432586b10c423d1c3458fde8f870a5c3e14ca399463cba676cf331d96089471348b399ea22cc2048d00916733d420483b9076e34c46818cf519da0fcc0fc8f251aa635342b8810b1f12224445686830f7a22ca6a9c09519d935361db83b91e4a163c0858891232e0ea2698c3fd19e9340e67a83fd1a0534866908f249a070edc68183b919da33d46808f2503f234861cd8f569a07102467a4d0187720edc1fe84151f0933d667683b9076e34c468181f11a42353477e8cf51f3219e468186910d2634047c98d5188f618444274cf59a620edc67a8d029a9b0fd46984d4b84424a5a6a4c5690a79213e2ee884e9a6b24fc1e0894c9a6333b41dc83b71f0634d478181f11a6134d61dc83b71f0633b469a8f6303f234c269acd49077234d4797831507723b7c0e581fd02160ee41db8f830b7600dc7db86790d221a4c7d98fb1049a0884147945e9a930ee41db8f8307e6165c2c7840b0c1a3eba69ac3b9076e3e0c67681f71a63102c7d74d2187ea3c9a682c21f1ca5340e1ff83f51f2134061fa8f9499f70f7c4a34ced99da33ea67fc3df136533f61db83bd277933ee1dc83b719f6378c1fa8df099f70ee41db8401081a3e0a67cc391032533de2a9925e909f018c126884f227533d61f98cf38b2e163c3064ced882e0ee41db840907fa3782675c3732265068e0d181a50edd339e800877a99c70e440c84cdd8ef626ca66ac5671365334604b8432999b0ee41db926a999315d42b9902e9977125c4c649918d62264265cccb9131a12844dc4cb9891212544cf4cb3a1c6039a651cf3b09f63a92327c5890b26193a64dc0570056433a64cc5af0bfd325e2b4857a98771b146c94b4f86d2188c2a0871a91ff1e44374400588b2001242fc4a1092a30ea42ac5b528bd20d624d84a7091e) (ReplayFast.packedGroup 6 0x199c4df412d912604b41dc888b1992366423d8d7480430664007c00f0482254c4a386eb002e165c2d086e50db6008424a888b12c223a43a14241801e202400b89530db6165c2d086e5048204b41dc82f111ca251c1de86651f8d20260078939091e251a3b8c0e124b11bae28f88928483003c375801711261e4467a851b12a609044048967129a413c333426b872209aa34bc36b031116762b090e08b1f39b49e48f4e801f0e2c822800e88633fcc78a824d1ea10fee1b7922087770e2c41641e9864e20b20f2c38521ed003e0f281e9199a003c1dbc2ed09fe1cfa0f4c1e907f607941dc83b70c16026c21a41e583ca0eec4c2800f002e12544b943bb83ca003c00b848f094e26e20f2c4311166003c0f483bb076e079499c852083cb167421888b3001e005c0f492ff091e163c0f289be8b1f0eec1db846f0a5204540b3945483cb186c00780170f7221b43ae8431091e02ac00780170a8210c445981e925fe163c2d088cd06d20624094838b1ffa0794290459d8862003c00b859d091e226a2cec00f0952005a218c1e925fe262409685970b1e0ee42d0838b1ffa25cc4bd89090dca1b2436d86b31f9211ec7f941e9801e005c456800f002e10c40f4889b09462632218c00f002e32e4218859d085e209c08a459d825a16742c786990d2a1ce43294431876e0ee4218800f002e182c65c44378a6a0d340c941e98912125c44b400f9126003c2b985750e7a40bc1a692f903d100761a98436801f160444185550aa2163c2d086c7025a0ee42a9859d001e0edc00e8653019e1a5c3b88fc51cbe3fac7d38fef08f611644c889be91230ffc20c8de0911704b41dc8ff508f63f2a441c5690af9138e8258728825b04b400b933107760edc271855319ee11bc32188a726b5079636481e489c7222c2719331025a005c39e859d0b2e003c00e88831142224406748a1a66204b400b873d0b3a163c46985810ca5220e4458883112e007400780c9266204b400b873d11260ea40b88da291074cc4096801711161cf42ce8597112204b400b88c90aa2138c445859d0b1e003c00e80cf0ca6234c998812d002e1cf42c785a107521a6c0fc86c71b4622e444188a1016e18ac3588e5a91a74cc409680170e7a04541d481f90d352326998812d002e4ab444548919e9219da271d331025a005c445873d0b3a165c1b884e2911704b400b800f003a222c49f88a70192224405888930b2e16841db851b0a3e254c37288c90db63912445c88b114f04b400b859d0b2e0bc433b488b825a005c0ca8cf51126141445c851b0f22229c450888b0aca206e358831b1035232669a8938904f003c00e80ce825b04b42ce8597104e19dc45680e1281122b6456898d093625ca456c489091e25b2413c12d104e225c244889a904f04b42518cba81ef03dc16c480986fe0e0c48f432186da0c82271c4e30ced1e361b79042875b16b401b9068825b4cc41dd83b711d204b42369339075a14a42ce85970cee15b60708cf8875b0eb432b81971142199c4319001104e229a096d3310d1e186c47486570f1a1ee42b6819710c6400409686eb0e660ea41c18329111504b6998868f033216742cb867701c20e440c68113025a05941d4478d83320bb44b34771919227b446d862513491bae0cb81991121090636e8240886f009c11d4413804e0d4c1a3823a87f716742c783bb076e4d6c23784710ab619321e0c35f24310ef64a98cfb12710eb64df8497117107961db83bd0aae13b2096c947091e125c49c8ccd112100864bb893e802f005c1e0895a802f00844f3837f002e406c4319001133100861d68915133e0dfc00b812d13a215244384017875a24541c9812d0b2e168435483fb13ce0dd400b86e50e8e274439386db0a523a7480b81e4802f0fec4f383ad122a003c010801d002e23a44ca854d06ba04b42ce85970b1e16841bf89d11f8621d43c28189015602dc96e864126110fee375839b075a24541c9841307f61dc49a4878d11590fee354812d12fe10dc19882df03ee0ee41db8e871d120fec6d84437827e2022209c39b075a245409683b9076e10dc4bf88b311f2234c0b7841291a704b447c833107720edc46948f991660ee41db817102da3a1c74583f91d1110de1dc83b70ee2026c21b47718a3a2022375c6eb0d520eb448a83b7077a1ac44e38557027e13b2375c715001e008400e8017132a1bac698861b0d520eb448a86b1138e04fc3b846eb801e008400e8017132a152c1af86a9075a245438d886f0fca3524498837b06360e721d6c3ad13ce1acc1c99349115a0eb44f3901b10d21d6466888f8875b0e4c9a488ad025a165c1dc85a1076e0c741d6855d13a21b9436d919110ea21dc40787591366271c47c86a90dd633f40b6816f0a3a377c7af93dd1ed123e618e87090e0e14142fd88f89367152435b902c875b1c3c156812d0042003c80b902f075a15644e393e502861adc6688e9a8e4b0ddc320872490870ddc42148e98ab623a24cfc9c7027e33fa4cccfc313a11e36459878d12fd104e2098f5b1bb923e61dc83b71a06267c4bf48d388263a2a43fc2450fa5202635889c68ecb087c0c446eb876e0ef435486b30d6e279c66a89c687830f044f384ff86e2410a1e0d313122a153c1e088f920c2218c8008cdc87830f0417644478c8219aa1e0d31307824c4c49883890b2e))) (q (q (ReplayFast.packedGroup 6 0x1c44689822108ae1a245618ad9118e0fd434a867d0b4906ce007852f0a7611b40138353068e08ec38987110ba616940d98d130442115c46341b38816115c4b4403580d2027c297853b08da009c1a98347047606cc01a85d70bb6102c22b8ac30442346c17f8d088367009c1a98347047601a429a834d1a26088422b868915862b641fa86950a4635b201ac40b0d0e16cc08b8457004e1c3c2ff9069107600d440a8ce1078a0b542608654822f1a1c2d98037044206ca04fc0270e1e34546c2868b006e16ec205809f022e42d441d8815212e1f440dc84c12545045e2eb85db00060bfc695409f801e361401387130e2217446c8809f0ba6176c2d281a91a55027e0138d150b7600dc85a883b102a425c3e886b7037101a60f78068810b42346ad4073844632da034c0670e260d4c1a6806900e617ac075869108c501ce169802706a60d1c29a834d0a5e1c3c0fc809f04de08ec17d8073195e35f46c780f7082e1a244618117159901ce01380851a22349c65480731af502160138683010a327c64e8cad049a088454a88bb022d02160138417021202146958d15049a177c02a90d3289d0216341853b0a5e0c2c67285c10c0e11b49df80848617009c46188e70442093468442fb83f2009c69d8d1f1a1635046508417005647a48f58cd285a7454c0ea428d80563bda08bc60719c902160138d231ac232946868d6300e70884042406980ce003c03480270e260d4c3888347069a07e403986790d221a4c301860704de08ec2d28117080225bc46188e70cca03dc6a04117993e32846578d51195901ce0fc8069022e0d4c1a683c704de0a342008c9f194201cc657428d86a60d34137802701de345c6578d2d1b3200ac08385e081f703ec332865b16b903ee5a5865d18f103be07788df166103de0138d170442363a04fc693251501a669287130e1e07e46538d3900aa041c03485bd0d26465c3268d71042e5142034cd39004e343c3898d6f0442027c34890e880cf01a46bb80fb01ee363403381f9080232d208bc7110bed03ee07d81171a660b4c491411781ee363407d81171b36179c3888cf2822f003c32b81cb01ee36340348d770e260d4c388834d1a8e09bc126903711ce196c1738b3881f703dc6c680691aee019c0138d1d03de07e46998cb51a8e437401587fd0eda181207bc0fb1b0603dc03382ff1a6601a46bb828d1b3603ec6c18403004e34742d78116851b03ec6c1948301ed03ee0348d7707fe019c07d82ff1a66009c68e85af00d235dca4085ef1b36045e93b8d4681f701a46bb8117196a101c6d0828d1a6603ec17287e881f701a46bb8407004e347401585d90b5e0bec3f486df01f649d480381b681f7085c2fd80fb080e009c68e802b0bb216bc1d8819f0e1e1b7c36b92750fea1fec84b8831107e06e430f8c99055a365433c908685f71c3c36e8bda851b01a46bb8d47001e101c2ec80271a3a17ec388828d193203ec34086871b360ce46ca428d880e009c68e805700561e6c41f41179b4201a46bb85d91a8e0bec14681171ad10a362fd828c85f701a46bb85fb07f235a4146d13101f501a60348d8300ce074e29a834d25f1045e0138d1d0a6a0d3434580051996036e8f8819280d311046d0834d06a201a46b480db1a0e13dc8468d3306260bcc5ea840f082236348fa8cb481b711046d086f724123632034c44100d217ac06d40f78dee368206dc0db1b4101a62208da100d2036e37b8d8c80d31c4c38885c121c6424a033c0671ab201a408b8da10dea1bec6cf80f71b0501a66ac80270e220d1c38783511b1a1bbc37f81d31b06367c37390590b121382033c06900ce42346bb4067801e01a40d480671ab2009c68e871306a61c441a3835101b636342f685a50b7e17042de94151b3e0a346ca8d4704760aec1108a9681b701a4388834d06a2036c8c4830c81b701a418381d280d30b946ac80271a3a019c65a802b069a0d44699830b061246e46bb914d0f461e9c84b876b0cb249c46cf8d8301b606e48b885af1b19019e6ac8353069a0d446a382fb00ca01a4035806719be09b46998d771a0e0c2412582e9106a368427d8b1685f70e8c17d81f10e220d341a8830b0bef17a437240f7804e1c441a3870f06a203da17dc3a305f6009c1a387110e1e0d442fb80f78b7e03dc9b545f7822e36846ac86f51b3d0e8e6ac82fb01b60e8a270d11109c20b6206dc0271a3a1c3c15682bb0572367c06d8cee8747363417d85f707de35dc2ec80271a3a16bc6a3870f074644c46b4803707f206e43ce90970fde20ec3e883c90bfe217426084510cf2456c6ca43a39b1a356437f8d9e85f70e8c6998d8303aa356417d881a8747360c6ac83a31a0e209c6bb83fd10ad209e0e580270f3e07f21d1cd831ab20e8c8dc881a874735646a38d8303960d1c1a683a306a635dc41394831b3609bc12683fd07362c7a41ac0270e224c7c87e48279b06356440dc6fb1b412026918884d17251bae007823f0476028484845c9869e0d1416c45a1801e02eca0745979bb60ffc6ee43bd801e172493943b9906a217c620424188a2126c244885f188d04b61c78157064a47ca010c2852025005e36d8f0c801f008400b88930a0a146c007812d138626bc2b3879119ea24ac40d89d8825b008400b85970b421b94007837f1126146c36d8fc310ea400c09689a919ea) (ReplayFast.packedGroup 6 0x5720e8c00f236906de00792de8367003c8ee419f801e49ca0afc00f0c61045e00786688213003c84440f9801e18ba07bc00f24b9036e00790d4813f003c8754069801e42aa011c00f0b4900760078022800b1cfc9aa400180d200742fd80010009021625c80738a8e46f2035c03f07a9009e6738862803b0074034802680cf003ca0382e6804f1c3c0338001068e0d34013860702bd009e00780270e261c44a0385a50bda07ea034c067000207540b3834d068e0e84353405d8b7a00d6349864c803b00040028035003a003c674802706a20d1c16c93931a7a353c29a834d07420e6c0bf80950122330450f80f319b602848da8190803b00740024035804e344c6a78005057233a400ec535069a4ff2002c02704050006013800100ba00142d78d0a800b01ac0338001003a01a401a800500ba347c039883f0ed601540138d0b020e513a039c5db290a17fa035c06b00023282035c05d00ce01a4000801d006a009c68f8d0b1a8216bc70591af1a71017603480011a79001603480011a7a00040348004806b34f401a8005800a106420a840b194234ec69b84412262430a01acd3d004e342c68f85db0e2200d469c805d229a19d441c919f1932351434286f11a7e08c46a1405d8e220b9482986dd1a8900d629a834d0a45007600e8535069a064c29a834d026a0bf40c8401d800201a400e94851a79007603480011a7a350400e8d39004e342c2d781ed2136015c650401d804e342c0cf8d411a7a17542d7801d03521c3c17581ed1932328441d9097006a00ac0dc8d370b96171c6a18d3f0d2a184462a89830d5900d60138d0b193220ec84b88150b5e1c3c01b906908ae34fc30981b90b8a13049188d42803b4234002cd3d07fe34e2000c06700d200040f68005004e4a62002c5350a5e0ccc3764001800a00740348067004e01ac01a807300023b946898d15193a343c20c8acd0b5246ac34a883903fe135c02e8085199d0006013809f218216bc0ff80db107620e484b84d7105600040158ca72136448407c8cae81b71a2c3f68c990db20bfc6ba409f9b0a32ac6b681090b6a100464d4073806a0074389870f0b8e458c32686530d1e01cc6558cc11ada480c6c34073801e01cc33c80270e2243044618ac50c5e07fc2e981db19322a3441d8665212e48446624073804e027a01ac01d004e1c4c38780350b8e458c32686790d1e01cc04fcc9d1a1e32dc9018d1680e7087c6608c95197e04244054035804e01cc08480351a2a36149488d6e806b01cc0848035008a009c11086891a26343c2d48057213644b407b847d199e07fc042c7130be609a433b4073804e32741108cac80d701a4846809e806b009c01a80731a2900d6110821f198500760138353068e08e48b1801c800b01a401380051a26357c2dd8035042e01ac655840d02124a1c64d80551ada4234694406b804e085c68985bb006e06dc3ce87ef02e205ac6bc8ce908121f7201ac069000a357c01a8535069a02141fa840d1ada32ac035843701b640a40c840db8a7614bc387859924de06cc237408580d200146af80271a2616ec01b80350e261c44297870f0a72074c6bc80850ca611448ac87f10eae06e415686c91b12139426382ad0e221c3c3678c4d0d663622042c0691af2009c68985bb006e14bc38785390b8a49946c491370fe21d5c91881b8800b00d4033802706a614ec1a3852f0e1e1a2c042840b022e0014347898101b611bc93e40db81b60c040d9c00f00720d4429c80a123b5036e0328300800b102c00281b303a235f429a834d0a5e15e408581930ae2043452c4005800a1754205868b004e036c68c81d10dfa34420e8c535069a06d60b3819081b7009c388870f0b8a1b1c36484c105aa449c67040058baa102c34587130a6a0d343878005075a3264228883b212e4a5c10b86530b8a036c2d68037212e06e440a87d10d6e331a0d9c0271a2e0014662411780ce01a401a808508161a2c389809f022e06cc85d8cae8367009c64e80370b5a1c4c38785d523160eb441d8451102a425c3e892970372085c32985c50d6e32c208bc06700d200d4042809f08161a2c013853b0a6a14bc29c802d0212045c0d9868f1a2e462c863883f22ca1dac2fc807f00a640a467841b38816009c389853514b615b47eb80ef1a2d045e084806700d2027c205868b0e26202c08b8a5b03663f5c1348112836742346238d7108fe03bc0708cd8822f1a2c084880b08161a3c08b92132315045e8468d70813f009c0ff4085804e34342d7868b013e329420c8109005616c440580851a45027e29a834d27b100d60348067004e0d4c29d83470a5e1c3c11d846d006a34346af8d610d16067c2da8221013e2b3c56188c50c3a116c65e811703fe329417f802b1ace20ac2eb86d50b0d045e0f68116813f027c2c48d5f083207441888ca4813f357c0138d0d1ac208842da868b0e221c3c0d9841903a2027c6528d6500d61b2408582ad036a1e643dd829307261df43a041b3801e357c0138d0d1ac208842da868b0a5e14ec2368353068e08ec389871115862b34461845b0d2a1694a2c8cbd21b2045e8958d2328ba335a04fc1d108821bc46b340358a5e14ec2368069004e027c01a85d10366003c1698687004e1c4c38884570816310408b89690d2a34642d285ef0de2346a169c00f004e0d4c1a3823b0e26)) (q (ReplayFast.packedGroup 6 0x3a40cd924e888f0ddc223446d801a006c31785d108d919364ae865d11c118c62a4861d82660bea302c5550c0a1cdc44145f78bee1872317c1ab034e18742368377047118760d581a706e208e401a46058bee03a438781ab035a16c4302835503163862302c0e90ad2006c1a093a9259516ee38785ba8bef03a4006801b018e17462e880c88a5f14bc48345b591c209b4927452f846e176a257c0ab1d2d118e103865f10ca409a220d3a504dd0b6e2b48190846f1e4411b83150636132c2eb423786fe08dc7e1892707da26aa11bc875200608dc2da82db0863154430942db832a16442d186c70c0a406c22081a703561ee430d8ffb0ad2003400d82db0682064421890ed0aa6033c74b443182c64be416f42dba03611040d381ad05b6436c87d423786ba0dfc43e87e5073a15a443a9003032a168c2cc86e50726167c2c881a9035a069c2fb823703220d041c8852f0aa2154c36386050cee0b6c257861d08c610c230ec9d5095e26ec4e586650a163f5216dc00d035a069c00d87b92036110430d82e105b650640b594048a5f15a40c883410a5e184e28d90ec8a5f16442d181ad034e1b1c87685050c1e118e86d8462846f21d480182370a5e43b40b394068a5f15442658604846f06ac0c581ad0b461664372852f06aa21d4801859f02ca05a487685510c0a0bc433b911910ea400c2a886050aa621dc3ac800d0036045406782370d2a0dcc2fd84630e0d181645a8667113914be2978d5702d243b22fbc8770f9621d48019179221e44340a285f72832186c3dc8933095e0be4411824b12320cc473745f7a2f20ce4006801b110a044c088816721f6033a2f0c5470d62142ca2145db833224422ebc1951111163e467827711e914e6801922c84db06a40d5839104d91386103865d05dd11fe30681fe88db11b42708881050a22ba236c88d12ba0a1c460424f812a17da126c6570b1e093c1268e68806b0e2c01a43ad89aa119a1a3c36100bb081c90b40358b22168c01a870f0a5e0d1c29d8ffd0d9211fc23683a1074e1cfc00086790bae017423183ad0a724b144d08489137514e67fe80350e1e16442d186c908fe0d1c1d3846d0e7e19e402e846300020e8429d852f0a725034856846909da05bc27243ad806a3ff42c885a30e1e1b2423f8347074e11b439f867900ba1acc1d085d70a820da42b083ad0d660da43878463000214ec29785db0c564b1448545db8d661c6c431900107d20c9c48243ad835206ac30d868f0e3609bc43188dd20024c64487405d80020fcc387859f0352069c68c8d2f1a86087c1108cc71b22503402e845108d236246b285db0759175e2c885a30e1e1b242cc85df064e1b9c49686dd1b3911b601a8347074e11fc7fe85910b4600d438786c90a7614bc2cf873d000219342f086130bae27a423683cf0d12118c6a145e18b22168c38786c90a6a14bc6c886cb08c5175e2c885a30e1e1b240d386230bc234641108d4288ff3ff42c885a3006a1c3c364859f08fe350c6cf85d70e7a193446a86891b21175e7fe85910b4600d438786c908fe23646cf8001117a233c39f85410ac2182c830939310c60c9c80083e9117d16d636e8932806b16d419985f7006a186c2cc8591001a006c1d085d711b24e4c30e88d50c421814463461d86da22f446c9393035206ac0d683a90f7a1a44467903904de218c2b088bb20020e148b48731247e22fa2ebc5d70741184e30989e90c4a2682309c62b0c46266a2ebc5f7006a0db430986230b464e4c9b585d70b32164400681a70036178430682250132031a2ebc5a327264dac3de800d034e006c26580c7044a175c0cb85de8c274e4c30987bd13c6065c04a88b48c27186c2cc8591001a006c4f48625134218163068099085a031c23842258c0a08941118ed48c0b38841108e2c88c7118c220c6b3088100d601a85f68be7154c956426d81c209b201ad04106da17cc1ab8333001a006c1d48095018e22d43dc886d0eba153c44088870b3e16442d181a7272600d49b586130bae1812309cedb1e3e087c71b46059e8e3ba415c87648bef06a40d3929c8be7003400d80e9018e042c2f981011c5517ce006801b01d2031c2cf85910c9a0404074859f0b3216440d481ab0b46006c70c85f304de32ca2f9c68f1c61179e0d581ad06de0d522f0c9170d6627a22efc9110d66278a2ebc8b50d66221a2e8c64906ee50622ddc38b0b6b0dc482045b18ad2005400d917903220e4407345a5920e25749cc893a8b0f154c73c4523828a1d52270c28305122352265c095280d131e2638401081a3a3a263cdb507ea36ca257c391120111fe45e86b311b1118e48c86b713951106358890c886f055c3728312881f02440df81fa880f100c9158a5a880712a4253848f14e10f1e36e8a3c84e7516c4fc8a030c4228120cfc273033e09b21e2c273269e06da1dec011000e03221d1c38b244d0bae008800705d50d4e1ef84ca86a3151c3bc434d8ad2075219cc3912219085610a91f68617025c08a4301872203840c642ff86b250f217ec27721710bee35b887085d715a40e880df031d0b9e23c847b0ef221d439642d5841a09b481f83bd04710b4e1ba87268117024c045801c80830ffc25790c92241003e0508041001d08c603883ea83ab154c2be411d808a4b241ed85cb0e55003e007811c83a7003ca08415d801e) (q (ReplayFast.packedGroup 6 0x1b5c2bf913d0e7a16842b2856713a612944c546d78a0a1a062a783af076a199c35890be8c5f15a43689457028a153c317898f094a2724334c73d0cbd18be36883b1227a14144e083b90aca14bc40b45358bce25944a285670a6a123449e45358a9e15a42a985790da2141429a894a8bcf0e8c4a283a3086e12644af45df900a2032281c3b507621b6c28145db876a0ec437185028baf21d47e145d18a9e162a2dac5a1243227222d8c98f06d616822d1c5a30b62267424c88948b63123424588b08b47262c4db84a5113116861da83b30a8e1f5c9a245998b1640222c8c44d0211163e1d783b50d62151c85f92a68b0704a40ba44cb8ef2132a29ac3af076a0ecc35885830fb1132e40b84ca8a5f0ecc1da877889971b6c27e415d8ad205740c8447f86b65102236c5410eee45a2175c387256649040ec834f0da64e84137426d82ae49640b980dd01be0422077c30101dd003e20c862e801b00340074249801a0baa045c00d011508de00686ea83a700342d041d1801a074a0aec00d02b906de00681d0835b00340db415f801a057a08bc00d022d0426006810881f3003407c40f7801a03da06dc00d01b506a6006883680d300340344023801a008a00ec00d0039017e02f9154834f4b9429b9352833705fc71140c98ab61c8a01ac385201d006e1ef8fc8802b1d247a5400d802a00342e8801b006a2304446836709960cac198891b120e03244ab826d11c2081c2b092168193006c01a85d108fe2232006c0150192003419980150192003401a801f86de43e2006c6ed249e246c4ab819b0352069c0fd856912c616442d1843112921b1c358800d0a5e507c9fe82de801b003400f82ad063204cc0a18e8c8337493c4ab888d12c61644006801f0b460cc448386c90d66066c0fc84311292050c6de8133020a3a120d5c51b1065066e0d481a703fe05942d840c98352069c064803503560e2c2f3836f0b0214d4209866926761a4c34040c9802a258c1b5826d11c2132c19883150656241c9c4891a802b066c1c980c9035a08dc0cc89e304da132c198854f0492177c18a881304ee00520d6c1ad019209b400d846d08ff155421b847e88db06641ae892d11ea163c36e84cb062a0cc42ed90b9052e094c3ef40c9832a0e4c2cc85a3019211b40cc88a90f221cdc2aa85d7192e16c418d86e702d24cba0cdc5b5006a1b5c37786ed0db217440cd46ef8b6a00d407486d88ddb493c3c889568daf00d436b46d986fe22341c2826d11c116d62da8379208916d61bf85b50f221b5e1bf8383123516d64ab924f0b6a132c1c0832b123510de2b4911e835706ac0d39175006906b62cc81a90b4606b41c784368dab081c12f46cf852e1dba365d2a70d5b218c8009194833708dc0cd46a7863a204a0e0c1c10cd519c62ad872a8cdf080401e81fc80eb17ac03a83f0851f2154110828e89a3152409984d08c971504359885b20c118de19486e88c5f041c04145f7812e05ea1dcc565286d090612083b88b7715848c945a5826626ca253c4a710bd167e1ba8c3a8adf18dc95e425786ce1dca128c25704a107360d081cc888315942b7439982764baa19ec33506790a361c2922e849f0cc4980424d86ee19243f540158ce2005400dc5f70519005600a8671049a006c1b78373049209b429780c9033608dc2d88791129e051448d83190cdd03264468237033222a200dd4190c8606ac0d38239001a006c064824f04da092215ac73d0b01093ea0c81ab034e08e4006801b0c86093c064424d802a19c4126904327520922126c1a903560d041b78441049323840cc823711e9005633881a9034e1e343178015049a0e644ae828d0cd2258c1ab83730a9e14bc2cf823d0156030c49d85a50c42218c4368f0f1dda1d74122824903120ad43e9459f851a258c4ae859f0b22186c32587b910c640041a6859d12ad0e6613f85bb051a08da126c671002a18bc3c685910352168c12685f70d4e0e5c1cc819913c6132c198832b0a5e1b242ef892d20723c5c14b887f10c51a9e33881a7002a19dc3c6824d12ae24ec24489428bef0ddc2fb467781864c1a126c6711fa608dc2b586790ce2005407487930525005631782430b3e16640d480150036039c33b824c8c5f1e343178741051b06ac0d6828d0cf918be3c6862f06ee0dcc2978743046e258c4a18027207118be3c694190bee186c3a1823712c61ee443190010c5d1a0608681fe849b093473d824b1e2519f638793b88ce300d44608397073219c445d888509960cac19888bd035222fc14b859f0b32168c46586e70cee1b743bd86651e2221f412287da8ce300d4460826d032a2202337c2970ea919a62cf85910356069c11c929b2831193628f90ec8b7706644ee428d851a11b4928855508ff15a42bc85990b2206a40d380950a3e11fa146c28d08da1744136859f0b3219bc7a785a3071e1b9c7aa81a91dea069c76c80951bae00ac77b8ead03161932146c5d108da16ec2658095065609b4146465f8a3e15fa146c28d022519360d4824d0cd10a362cf85990ce2168c0c586e7051a1934334827f0cbd19a647d865b11d50a360d481a71dde3c4c7098ebf051a3fd22f3c5e70069197e33289b488db17442dd888d06ba11b40cc88a90f22228c44486538636404a317c77b1285181618b8297058517de32094188ba318142fb819ba7b6) (ReplayFast.packedGroup 6 0x29d4333886320020fb4536452f897e0ec4525879114760c6c36e83b50a9e29b42b383ed087e21d443d87d5200612dc98686670d52413453a43b58a0a146c1da920c8a1344f425f43b1897e0e8c54083b1262628a21d8c4bf2072218c3e394570f22051451d83830761140e8048a6c897f29f428184bf142a29f41c48ffd145213fc540846d147644d40ab832906864aca25fca7d097e140e0cc8a4a897f12fc53e44cb8d3e412c8b444bf8ac20e2c7fe8a2906c612fc53f84cb0f1a27fa265c65d040e09ec0f28035052e034c92c8a3a897f0e2c7fe8a29255e2a0481c886320021dec536400b801612fa1dac6b114e90ece2f58796875f0ebc0cb8543076a0ecc93184cb10ea45a445289290ee216d2265c3af0a86143426543af8a121b5c1d7832b0a12140c49743af8a12140c497852f1156025428483af12b2055c0bd86ef139d14be28483af032a2562281c509075e25641da83b306361b748c8887510ee21f43bc90710fca15344cb81951156025429788f70602273c0a285028a5f14241d78959032a22ac1bf835d073a09dc83f88d087631b7480f43af8a5e0ebc28489cf09961bb4282850f028a25f404b817b06521df21d7c509139e14bc1d789c50a9e15344f289970b1624bc1c183b10dd6175c282814512fa025c1e7838b031a037c8ab458b86e244d2297c50911561424297854f13ca15344cb92ff13be12644d8452f8a120ed41d987650fae1f54297878310c621ec3e68817139e0e2c4d8849913be1e6c4688367015e0624094858b244a244c9ba892f07061b8c9a582970bb61c4432b86652346051428288f7040a05dc13783151fe1162e28487390b161b9c4f2892f11ee40e419490e512251e6e284836f226a1df62c5892e8ecb142436b43af871614241d78ffd12250ebe2a485090d6e0ebc4068765139d134e0698484875f0ebc1da813309a512f604884bb0112007209ec531097a04f40d681928ee7081c01a46d78ace26c21d8c565076a0ec436b4681a5e616842e8c1b70319168606f85a08b47496429a85a181ba00722c7c391035a063229ac0df24a514262e885490b1e142439d85d10a6a1dcc2d189788b1f163c44185350afe14142e885550d02261a2c7c58f0afa15742bf8505099614242e883b5076626b4248848713a6264c3ec92ff102216844eb458f8ba215542c785a38b46275a2c7c57f0a0a132a284c5d10b1e14d41da83b1126e254428485650f22247436bc3830dc61b5a3b2c3b5076615943eb4711876a0ec438845d18b1e14d41da83b10ba2159436d877d126e1d94287854f09fa25948388877086e257c82489448f2717f4382477d8ba2159429a9457028a1bb4281853f0a9e41c443b83a3130e1df445b84ab255a27aa3bec2f12632240a2e8c5d1132627042a986128ba315342e887738eca1bb40a294568ecb163c29a893712a2143c26546ed876a0ecc2b288190a05174629a85d089970ed41d883b30aca132a2dac8f10dce26b22d1c5150d01163e2d185530eca1bb41bf85d713a610dc87685b50b1e275a2d1c6ed0b460dfc2eb89928ecb1bb41bf84910bae26b22c7c5150b1d1bb629a85a312d615a489e85050dda25e2396c73710511c8e084801d07a2139a38dd2ef10e91c4e02290148c5f448c1f58589000e0f5a2ebc50f0c5d168e2b485a30bae20ca2d1c5690bae168c38989c90af627342a58195113e0bc447789a70dcf0ed41d986e68af715542bd47138bae3404389858f0dda275a389c7130ad2168c29a8515130610dc4c39017254e2484431900107da25c2389c53512ea143c4e0457b8e6e15ea388c52f2399175e28285350dda17464bc8487135916d6282851b0dda27022d1c67908a2168c2a682f10ba20df42da8569202e24944d6858b876a0ecc2b2858b08ed16d61da83b30b6917461da83b311da0dfc2dac5670b3114d62eb85350b6a26b229ac5d10cf214d41c985d70e8215fc377c5050dd9175e2aa864c8ba3174429a85690bae1b444de89a70b1e142c4d646eb8aca3f0c11985028ba3175c2dac5b50ad215b429a83b107660dfc2b385d112061dec332887710f221f43e5875b0fca1214069910d22f20e3c0a289350dba0c6c17b82f9066a092c1ce45d18b6a15a4368856d0ace14d41bf83b507661bac2e88fc28dd723c446b89c08baf15542da85690ada43b421b88fd0a0a274c1c2862e8b6b147c2da85d70dd51bb61bf862e8dd7340445b462f876a0ec431746d98db61b5e9a38fc28c5f1b6c7e18565268d16d62da85d7832a14d22d8c7790bad14d631783a30a6a16c445b85b58ad21b4444f86810a1622922d8c5b10ace15944d645b18c5e0e8c2b486d70a0a44f42bf873d0b6a0dac2d846d78ad218bc368856d28ae05141d186d68b6b26f44d1848b13d516c636886d9076a0ecc3eb85b110c616d236bc6d9076a0ecc36b868111de269c373c77b0ace162a36bc3b507620ecc36b46d98a9e15244e6462f8a6a223c2b486d112960bc447183b5076615243178965086e257c4a885650b164c42317c5690da2252c2a483af076a1ac433388691022133428589508bcf1aa438d861b25b116862a783af076a1ac426645358bce14d42d094570ad2051436889cd0a9218bc2b483b507620ecc89e85050daf275c2b28819077118be2f385350b4219a44d184a513d516861b585690c5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x216a203c72f0d490a261c185b4850f0a1c07482888807100c20347cd8f9a2012440c37322d51b5613d86d482bb0e3c0ae446384f6118a173c56705cd0f161c883c490ff1004863487b81a600d2432c3770c821caa13ac2751826123c6024275893609d207bc37501ee1c9a42fc621278121761078211089d0bf61ad82fc90b7036c11f485994e21974508428790b22cac1438a8a90b30a0413c8ac090af197461246a58d4a2912144c28924da0a0c54a484d9076026c305907b283920ee04d860b0c69099e1c182668e4311947e74267870a282211cc05304cd027e04f82388047181c0114635866608020c3c7210c6a061a41cc64321fd20de2949140906b0d3c093809e8b9304d410044e78b9240d201dc03f0076139a418c20103f6170c8cb4237813e08da415c03f2855209e0378065040120962c491d4830b061411e4821892a291a40dc52b257120662478a108bd317d42f48438902f125451648159442123c5124403892e100c2568c46901700fc8524805900a12542448a66900b29c42508a5e8ff70cc493d47ed94e6122453447eb894229123f4cb0d06322bea3eed11b170a1ac45be47d194c2122453546198c32008a3e6c4ad092e128c62e479786fe0e14a1a4793a2d22f0a3c4d16917e11df68cd90b48ed30d2c994809e8e5f125c2518c128e1b45a436e83190c1d1a962448a468bcf1dec52345b58dba43d48b445918d521d4a2b7d40b091e291a284c6650f121dea129c0b309b60dc4145873b0a1216d491082528a131e3426d44eb822e09ba26dc0b30f9a15542b4911d05160654619849918410ebe28a86b70e19094e1298aee834f4b8c97281a72852164213ed03b088e173410683910cfa417435281170ade008a129cc7724ae2d6a123c7ad06b20df4103937726ad02ce14580b3048e094c1d78af3050e3244199819704f90ebe3c6825284fb1ef4647425389b6091e059828b04a6091c13e917b051602cc129824704fa0ebc1c4833324420d0c1a284eb03b2487a275c3af07120ccc7fe810509d602447b7850928ad13ae37485e7050e2ff428184eb1769179e3748ab10f3a2a7c275c3191bbd0ebe8bd83ae84fb09f40ca84ea876b1b745e3427d876a09f2123c78d048d140e36e8bfc848f1f4412387e904a513ae3fd85e6848f0a2c05982530f22153c1b580ff032a2c9c5e383810dba1f745bf8373066206f4123901b0ed21ee2123c86310da40043ae872f0312091c09492f0875f0ebc5ae828715210ebe140827915e109f6548827d157902ce1d7877d09d61cf4059850305160e2ca2b85f3256e48940668797190e2edc09987bd02c2386a3bec0b30516324424c8c7a8a071e34275c0b309b70a2c0ca8c34875f02cc2da8c8e81671fac12980b30be6136a059c7eb04a6515c0598f6f01c606dc3c8836b0a9e0a2c281877d075e2ff463c8af107da02bc43a87852006062433394310252321435484ea875f0a2c12985690a061ffc1d7477d8ad20e2482392f92279140e1458805019a19443f687970efa38aa059c2530fd602cc2f9825301661fac14585691ede1e4406988050a061ffc3c9851b22791e4e405886310d240043d88759102a2d4c3cd8b350d6214543c94815a0221b54558480b8cce409c57348058f1a1faa3ffc51f227902ce05984db84a61fac39e828b0716160495b9225019a1e5c3ec86551cc502ce3f5828b09b62d7463480b30f1a2bc226dc2530fd61e442b4828b262606ac3ec901b10c6400425284db16811fae14581950fd513ae28d83d109d51fae12987eb0fd31fa43fdc56907221e440c98191178e038c0db8c2107da21d4801901b2072199c3548b7f1852146c41247ed98d2123463c47eb851606541298b270ad21fa489e851b1852199c43190010ef630823f4c5e705151f7635983650ad21e445e386dd06320a5c9c3885910c61c2483085050a9644f460b47db86364ac2129c7cd0726094c1c485b518ee3ff45d993a32072218c80083ed17f6055c175c32905d51f6635986b117551f5630384bd24cd1f363e687d1832a0a2a3a6c7df200218b63bd8c768bb70df42ed45d78e9a18b2129c28b0f9a16d45ad85d707160dac2a78b5b06de44d41d08ffd17f60c545d986dd052e418412988628f9b0a2c0cb8c308893112438847a388da2c5a3cec6dd15611e6e36e82908f2f02c40578ad48efb18843118ad48ecb06f47fd474d908a1d323a7c77b18f10ebe25584991885002e00583d882570ebc09541cd875e07323a6c3af0ffd1c461d788208ddf0ebc3a646ed875e1d3a375c6dd17d51b9e069814522f1136e8088be0882717f438541c7887a11ca062c3910c860dcc10681c709b64b4420980c5022e4bb41e246d783ee1a6a353c3bf0999179e60b848d1841176e1bd8b168baf2bbc92b8c768b6b065c145450395e22d7492b8c78897f179c38c43b585064fba1d8c6b30d4d0a2e25f83b114960a2c5148359076a29fc2b4879114760dfc18b86dd0a0621dc43e87cb0fca208c958814519c62852145c28b0e1e0ec452584bf06ba15a43c88a3b06fe0c6c36e83b514fe140c43b887d0f961f9423f92b113fe28548128391052a4b1a1dac4bf086e0a2e54084bf0a9e1e4451d83b514520a2c536452f87220ce40c8850982a206b21daca810762292c25f85690f2228ec18d86dd076a1424531852f0aa2) (ReplayFast.packedGroup 6 0x2d32123c27f04ee2bd2033c61704221afc0334209841200cc00a8641058e091a130c7c104c21dba163c55910ca0ab49bd854d06b20ddc320826b8d52025413580ab017e02e40db932d2746464443a88770f0a1d641634247855a4dec12342ef8f7e1812123d2d306b24cb49d1919110ea21dc43e87850f821f2c3f28247073a2fd44258b54858f0624384812927650986102826084d708fc2da834f0696083c3404209802a0824019424782661adc18f8767058d089e36d860f2631082615681dd86ee405c0ee852910c907761c7815706560b540ee925b22a1067e1a782a3033d00ce09580328373038408941a58f921f2c3b78877040a1cd432b826a826f2fb45eb835317f504ae0708ebc806700540198a93026e04aa097ca9302572c642a680b702562c1c58c831b0dba0d6c33c8b5b0dd2159423b887510ee1e143e590710eb2025419881891bbe04a45a6817302fa051428282f90a021c24385805507be16ac8ce412b96b602dc4608297063615341ad88f30aca0bfc23b8755242e21d40a48209043a08643c287c110020b040c48b4d0d6a04bc095843f0fe2117424383ca826f04dc583859f16aa15141bf90170aba2d6c30a8b4c826f2a4c05b8b5b119e0b545aa4033802a04dc123803315422acc2a6837d06360cc4570843f0ace199455986dd15de1ba42d88f811ef22ba43479358806704dc123871b063609dc05b820706ba153417e87df0fc24e1c17787850f5a069414e86630cc2062411582270c5200cc377879503711d3613b835d20261d3417e471b96e20dd405b820704ee0d742a6837d0fb60c545f6877b10ea1e143d6871b0edd1f6e17e87df20021dec5f6471b852a229a123c137048e2acc18b829706b20df49c387df217222a45704247826e091a220c6650881091e1ac831d05fa1f7c800877b273904de1be854d048e04dc550859f15d2405c2ae8aef15c2185621f85b0826f081c13b861506ea0a7c04a824f064a04da30ac6150cca2e92242c0dd04af025409d8172848f0df4123901724b2157457780d315c2199412b82d515d1095e21f854d026612e445587790f06203443a8803063e1cd4242845909e6133a123c54d06fa09dc10380b704ae091c3f082fc848f09dc1ae8785048e062216ac095065609b200ac2d518da30642d1801511922d0c13f87451131005660c8c6d15ae194496d82850029168e16a8c1918da1c6c4648b4306ba168c5f18c5b0f164d822d1c8c9168619741ae827f202e0e3c92c86150aba034c62d820521c2142433e887d03960a943f285a321720c54207471b98da2b5c1ad82850e361dc4633865317c51c6e1bf8ad7050a0d6c5a182070cba18545f182ef0fbe231462d93610ace21e401a87b504a2096a30ad01724b2157443d42d585aa185461b8c3906d648644319001266a4f8c5948771186211dc5e4461585aa1d1430a87db1926152c3b888c9191a300496d871b08ed1f6e464865125b61f6c2a5885f10c640049b08f4b050a2b823edc48b18fd185630a88de8c430e6c7bd461585aa1d143ed854b0c42217c431900126c22d3413f88d70c2a3d2a3edc8db16c50b5616a88cd186d1e2e3c587da90470dfc9e642d591ba0b5446e88230e8e0c043b88c8d0dd24cb40a28c0106363e043aa8331052e2ee2411c8dd0e8e0c043b886e92746051499691911eaa21dc142839b0f962acc7c0882306622a8246ec8dd11bf2d843398c7d0cca159c1bf87470ef63d3c43b839b0f963dec19583311802212c5dc48dd8e8e236c2458b4c91b719cc46b48d986fe2364600831b266d236680b925918fa15740699254826f055c2d1813702e5235e32e827f1e9d23561b1938291a70d8c18f86b726d1234661888cf863e3f842d248cd8916308a465c3311ff1232618080e102a2055406d8254904f209c11b48c7810e0072462c47f073a09fc54948c386362c6216ac301072203840a8815505a92306302906b063d09861bb82608c0b04cc30248bf863a11fa03dc6ed00f504ee09b813b0039181635b860489cf06f419884e6917b02dc55f48bb86323e9245cc5650db646fc45bd0730d3d16de21f86650b6d22d62b286db246e46fa2dbc5450db616da459c5a51fc20cfa292c5550e7615f2269c4e31f850ee61ef8665077213f40a2852509a645e2458c20704ee4952013c0270e5122be055830a8dcf4c9c394433586d615949f1425f8636404443e87e510f21ed443b87cb0dba4ac419b833504be1b9c17b48ad901e1692455c56324891d2e094874a9153159c3bd90f31095149e19f84b90a4d229e990818890971b7418c889d052e212a452c3270f79228e2a884e884e309c489148a1a806429c34d45b1897216c244fd39b0fbd22761b192168c8b0ddc32285bf0e5517c684982e327d909c611885f1211a09c244dc43b0bd610ca44cc6730cba3d3a367c3650d9d225e2fd8616912b1b7c325489396421dec609488fa6f231aa444c7830f0e22243eb4287850e49e2191c3232655098611d82610e55223624484a118f1222e19e93569113204422948878d321a54320874285ab421406d837720ae0b52442c3bf0865220e0e1820290b7171c2e594468417082c83048058e7e160224dc49b0912128c52a472f893612246244711870a4f82352c7ef0e2116d6047811483bb0c34187834f054a0a9c0ef81dd02be)) (q (ReplayFast.packedGroup 6 0xf3c97185370e9613b2262c31b098916ae2448a988b471b6c28141c581860dcc32181c489c3037406f813b1d2e074c086815102e5131636f85e089871aa411344b38a1a136a242c039222511761ba86c526ce20a2221c74326b911063718477079708cc8154395892a29ca184c47714710b1630885d6845b0d840c482b904590b062a78361016e0b04394886310da1f4c3ae91fa8587155c39142c18c5602dc42987288337066c74042b3a86609ae2048415082e3792128d3ad1efd00ce05f92c2802b0054019812f81863a5a033c34b069e0cac1844033825e4de400a812f00ce00ca0eec189025205dc0b980970a41071611e823f038a0d2c10781b70322063429880df027620d2033c6410eca025419880671aa500ce00a88c9006504de1ac86dd0582417c8c84033802a04bc32081dd0f2e4dec0198559026e308c5948b8117921dec104c363052e094209bc12f002a00cc2ac886503ba4dec3208377026e2e6c2a6835d04d504de09780150ab22194354864106ee0d641048be316864e6c13582970f7e060c1614033826e02ac0ee937b00660acc5cd8b0716e22e945d6854d06ba1dec2b3843f10ea21dc3c287790eb2062426184c522bd0ace1048be31182318a128c26110e904de0ee937b0f2e025400a812f0c820ddc11e823f035e06fc1a7834b041e0c2c0878681036e037c0c886e927460fac290932d0a5205d409b886502521aa439888750f820b1412841dd802a0774097415982b2054c06d42af83e60452097c12f0f1a0052097c0152876168a019cbc918564dec1598b80802b04bc00a837500661d4c354863f26b24bfc1578abf15d20dfc2a480d715dd0abe097801506ea00cc3a986bf0d861aa431f935925fe0e54615854904aa11043cb82ae872b0054019812f06ea1d4c36186bf088209541bf8015025e0dd401987530d5218fc9ac83950795110607083910602045c0899261011a06da1e5cb55033a2d6a1cac35b025e0054019863f26b209dc1ca8bf50ca6320a1cac12f0066005431f837f06ea1d4c354854901ae2fec18d874c855f035c618419d8a92035e2b2850b09723f0c2d88875087a203c353931a8067035c56b812f002a06740198abe81af005406b812f033b1ce48be40d781ae04bc12a8bc90dba0e0c99a8c190a9a0d9c45e80e90e6221d43c28189033a1e3c1ca876f055e30c21cac20702562ca2157c955052a0a6c0988c2b06624ad2098c6dd07061cc443b90710a9a48e42d881310292110c376429986623e0206bc12f0066095414c831b01ae04ac5a140d786fe0d6c103827705fa1f7c06b8c5a84ab49640ab8535064a12120d2c361040e1102097c01526f204bc5508015157e069412a837f15d21adc2a4813310e22bba0d2cabf00662b5a097c01526f20abc097801504aa2e040198b9a825f00549bc839526f604bc5e4829706c20e0c99a86dd07962ca41808145034a0bda1e5c6dd266a0e0c1e5412f872a4dec1578015025e095631f80951d7a3a5c06e80df0182042412a81b725e605d40b9834306924be43a984dd106d04be14c8033052e095c09783010a46319a1e5c71110ea4c521cac2d5055d09562ac8254819f50b4067810925f50cf63788ed685f30a9409c8fe8858f3da42008dde855f00549bc82ae85670a5c46942af855e0acc163812b160d0b1e5c08b7106f60d6c9bd820704ee0bf43ef80d717490ace157937b056630ac5e482970a0230c2159c2af26f60b1c17c829705662d54180852319050be60958b18858f0abc9bd82570fb50ace25788c0855f0abc5c0877124b22c1c5d293a301a622c2157c2af0ee22ca45aa8b5b06fe18c2157c01524b2055c80b82af0c7e431441b810d222a0cac115820308521482157c2b318560abc60c42b3806609dc17f8c66855f22f4468412f802a2ca40978b4285332f240198be284af0d8444f82fc84ab18fc0f2c1d30795005600a81e509fe30da0f2c4ff03c909465d28bb306a62e3a0d8c2070361091e388887483cb04ac0f2422b812a4072114c50f0965079600a8c230ce62ca455f827b0cb61d1c7a741b18ace227203dc65d2719005617c801518da016c03d40d78ace199480087b124d21f4a03dc01515ea2d84103824706b6236200ac2f9002a2b5c02d801506ba2a4c1be807b15662b843c5900880f70054549824706fa0d74570900910fa1f948d38315071e49640ab80d315de14240e5932b05fe2a82010c44b113601a200ac393002a008402dc0e1060205540a881d304a90086010835d0ce60b1c02d88c306ea0ab4339865d04ae1eac4288207072600542ad82850e8e41d404a861b1c2608ac114868d001e02d42d781b080b70dfc1ae80e92786025412b87ab00b6159c9e2405b8cba081c142835d21c200d443c87b504b6068402d807b04a22dc203dc285040e197401a835d062e2fb406b81e505320abc159833d056202d403d85aa858f0a148d387df20020b1c12bd001050a13849b08bec80430d7492c853502ae0374010832504ad008680b855d24b2034c01083950c1e11748708b5a8c1f21e443e87b50fca22fc36a8b0688bb0c7422e4021850a469c3ef87b100421b545ad45ab9c1e37149248dba8b3f14741e791568a0316943af88d48827143c209445da6222c1a1e5c47108e60f44226801c80fb0fcc03e42f98726114400a42c7a6c2) (ReplayFast.packedGroup 6 0x98c14a8c33184a30b40e582150625044601381dd03c221d443c87850f6a078c18f80ab0222034c1d583c59582125455c43ab8e221b545e541e395761c445e241e18ac218a4870874e807b150c01e41d1981e301c4178bbe807b0ab4013812b007901360cc8ab4807b0ab4013930307ee15ac01e874309b61b6c37483311f023d54026839b08ee21dc838810b0bc1067e0c884b7097d03de0cc8406809b06649ff403d87ee0ab4013839109b600f419886db03a2033402692f70d8a4d6495a81cf0c7206b40cf404d855a009c0e8856b0b3a05140aa815101ee0cc407181ad0276070c048858127d2013207bc2ad004e074426d8e19080e1f441e585ba807b0ab401380f7202e0a7c92c812d064a07840ab853101c64144955813b03c60994093817322a20f1401e82de82c714347ed40f781ee058c9dd840282c712b430740f787ee1ba426d856b0e8e090c1ba8829096616743e686db1fb614840b1816707e63a7470b80290ab60eac31980f70ba6076c4338f188b3b0cc41c8818d01c6039409d859d02ed0fde15683f7004d12b638a80b3095a195c2af819714e228fc2e48a788caf1c540598b4f10c640040cb849508ee28da256c197095a280a318c19713f912b6256849513f5183e0cb8395872a2a1a2e4c6dd08ee08cc30a45b58ad616ae39f82ec89c7138c1f4459d8a42026c0b9458183864e522a0c09b02f5035e07180e501ad117697f845c872b12b41ca45119fee19b2270c4011f5d12fe0c681912226431225bd0c5008a20da219cfe71f7e13ec75d43a5811e220a1b3c42b08dd0856369861483a30dd431f87530ab61b0c35f8117042a1a5430181d0855f182c21c4229811a231a006c00d02f50716046801c8263141c2888b3481af04ec0be40778a1a2c9a013c199004e01dc06b8b01026204bc2448afe8263009c0cc807701ae2bec0988b0916020e2c2448aff091e2bf404b8113022a037406081b7032214a429993df038a2be4194935e838b009c0cc807701ae2bec580813116122c149bc8b0b1512122457f848f15fa0da42a08477099621d458190030a3a12fa098c199004e01dc06b84951601035e98980d702622cac0e282ae81af0954586856b15160d9c36e8b270dd2143406b8b2d0e86132c7ed8b250a3a08a206bc2550a862c9c0ee87970ad6035c157cb2109122c8a06bc37508ba035c59242299646123c58f41dd965604c624a8b2280ef009c0cc8077032e281a03bd313032e282a01ac59526d9009e0138131006a01dc24a8489173901de5d384a1172900d603b8035071615ac114858106de030c0ee83a0845304c40138077045219cc24a877b10ee41c43328561071615ac5da850d091e1b6c4168b910c2a18dc5d7851d1fa908a65d38a9b0b3a21d4801902709fe2ea20eec839055e5122013c03502620664013812f0f1a08a2013c035026201dc0ee9379010e009c2d58a9a804f0e142b0820706ce009c1d2877b10ea21dc3b79071052a1b6c247861509122e5c5c392f3012e1474089811522ae01142d043a5972a134c5d4402797462edc0138b9883bb01dc01a808726f204c42a183a50ef621d43c2900303ba2a941b587b90e321a7c247861b0d522a742768a9683bb04c401a9379010e0e943bd88750f0a150c1c2856b040e0d9c3b7829507160ccc75e8e9701ba02ac0608681036e07721d2c38515362e8c5d4820706ce4c6443a90030ede1ee434f82950c362e842ab92f303c9021e04380df022501de01a8131033201dc114cb7909122dea03bc543070a15841148b7b0e6621dc8388759091e2ddc04b8b7f0a1a1b6c30a8b7d0bae0f3c28e84b722ae10cc21d944b0a6a01dc2fd86a90dd22d9c8338f0884f3074c2da42298cca2dea01ac131032e066450f878d02620e940cb8a2d04f2066450f828b0abe27c410384e10cba21dc01a907101a649648e08a1d028a1b8c8158673144a1ba451382290a1a3f5428e8a20874b065c0988199143e0a2c4f883850db64c6443a87852006172451792ff0e720dc451180cd074a02dc31b8e648b9327c41b385430516134c34f87b92036288c513861b0d5213b41da45af8b12422a13cc27904f627c213cc28104f22a8a270c59d145912a6094908288ab4c748e0445380de494a1dac8150952125c5c441318332183c989856b02621d1c12a86730dd205260c08ff5028f199442b413184aa04c40a381490662138475e41818db60ed20a3c77b10ee41c42b08489028e305c60a86db0c29051e24785610ef621e43da887720e221d48018665070a07140a386db0c2a302455d8097040e0cc430585af1d79051e6148c0b0cce025c61a863f0662182c2e48ebc8263095437483850ad62f0c61087930a1a1b6c43a88770f0a203c80190710eb204c40a38149a77609d20a3d2f7027e11742ab8743184e3f6c3dc851d0c36301c0f2808702aa05cc70b831508321c2a098c5431842143436d89410ac215ac60f84b90b62199c8df93e7184e05140a3814906ea035c13a8c1307e6114c22a8181026207743fa831522421c2a06bc63f0ea61aa406b462b83a60452314c59d08ee2f2a30ac5430972141c2eb460f83324c4c0cb854309b61b6c98c887720e217862868561148e101c2478a430bae12dc25c92d71491175e17384fc8b5f16bc10045c98b921a522d7c0d30396098a276c55725ca))) (q (q (ReplayFast.packedGroup 6 0x6c41c583190a1a1d548af81450d5247040c880df01ba14c4294810909d2147412084a726f201dc39783088363009c17281b109120854591404d86320a5c14440218062016c01382d5004201343d1846d048e2faa026c03105aa008402d8027009a021e1159318809b06642368b13161a12542478b1b109a2c3a010c03100b6009c010804d010e158418940878062016c010804d004e1ba403b8bf1091e2f6c0438149812e167a03bc3850abe0a5c371847710ea21dc9ab87cb15ca212c247850d1e761474567404d804e2c745a883190dba45a443b8759091e2cec04b83cf0a3a10ec2fd943916bd008602d802700ee05249bc8561004206645e383471579008601881490ac218fc9bc805b004e06641c281810e6221d43c2804d1786150c1b1848f177e025c97283cf0a3a0084276404d8f0a150c1b187111572143418c848f044e0cfc026414980b615ac339819909fe1ba43a3814880ef00f4018805b004e0a949bc863f03322a2c59187e9161a01dc59386db22d20d842a1887510ee1e143ac848f0e122c7c19fc6a909d90c161a192f2854b016c0cc82a509fe2c9a152c05b033215ac27f86e90ce61d1c5918b2b0db6490a0a1c3590285091e3bd822b8a7221d20d2c8590cca196c50c4085955a1224555402f86e200ba018c031034a02140cb87d0834b00c40428197045603dc14584b9034a009c0998073048e162c3f64247832e0a2c01382470912071c51b4247838e28d20d2c031032e021407b822b007a0f240428031054a03da0d1c50d075500c60428031034631842448c7083470664018808503460694095802709122b745a48385040e12841608c7326f231d20d2c489183d068e60a8c5715a600f45cb812b167e123c0d28c3d17be025c194815702e60c1408a4143862e208a018c0850a8606640a18031048e068a17dd1e310c5091e09582470912223456f937923da31ea123cb4118b21dec43a8495200631a43e7888e834700f45cc8489174500c62b085070972091c0998073025600c424481a311662b920d1c48909424de44598ae2806304cc0188b3d070a0bea018c1330972141c0398363091e125418483850ef621d443b8785101e498c0d19071063e134426784450bae1abc35d8031077d0c265a393791689099e5f3937917c9091e09580268287050c0f141b198262f0455b81b11641078e60b84891841050e123803d028604cc25c85070abe099c0f18c131572222419f41e3807a078c0a14215842a2ae2133cb211516149c5914247807a050c2af83010ee205142208bc11786149c55341438abe009c3b88b7b0b922d9a042c543032e02140a1850d051508ae0cb85070515050e0cc8197010a00f4133822b0c62289c52492ff051629ec1ca8a13048e405c92c832902ae14a429993af001229ac8898143091e05dc0b9836714ad091e51c824706110e56145803d144e11b4359921514720c540ab81d922d908ae1338197010a00f4115839507930a2c25c855f07160f241948157226a0d0c1ab830d0da60f2c099807314e618542ef85a48797157c5178a25116e18521e4c4b90abe0f24099807314e6172452043c98abe28742e48a24872b06640cb803d143e294409983c900e508ae0cc8197007a156c97f863f143e0e5450585e704560f2625c84da872b15841c8828b148e17249ff8157033d099e0cb808504ce29e424a8a6a84cf0214133803d032e0664088828b09720e2c1ca84ad02ae067c30d87b910d220441e286b909a10f1640b8a24877f0f2437086a484cf02140ee8371226a02140cb81dd0516156c15280270972099c1158fc2854b0dc491041dd8332065c088c821149d0216088808500b6009c01e856b09fe16d40ee82a5077e321c2368bf2877f0efc2368be90eee1dea1dfcaed18ea06945fc43ab86322252152c5610756141c15243ab870a0c4c3e7886320021dec375873086272ffc1a38af2854b04cc25c807303c62b945f882470f1108ae09988750f0a203c931831f099e10f405590b083c71dec4568874810b016c013803d0ad613fc0428b591692078c5ab81dd08da2c520f1cb53151e04c632d902727a2218a042c4ff0ac2016c0138363007a15ac04281dd03c6141c09841e396be132c58b4131826612e40f1807316a102160138133010a0ca40ab822b0a0a17dc098422b854a08ac5a542a5804e12e40398b65092a2d42042c561010a141ca128b1701f61d843e7408582660a945a8808516950a960f1822b892a2d720f1c133097217240398b1c83bb405c19481570a5214cc04a822b1d2e1484060860b27be080a088c05b0222009c0cc81e3007a077455d8c1f185e1dec43a90030fba50c20eec199026607746138263184107763bd88750f0a0772131c5070109078e0138b2d164a1f3c436875d03bb12bc18f411180b6066408841c7852e0c642804111804e0d8c2b081110c7e071c80b853502ae14c486288370156074c1df82a5024e04a428981890f061e1c800881103ba0e143bd91d90e610776592937d164d071e088863f0ac2009c2ad81dd038e2a9c55c8abd0b922aea0e3c2150ef621d43c28711178e078c18f84b90156071c9314215978630840f0c711264507762b08b0d164a2c8c2e48b2682231584013811124b2055c1c780d303ba0e140a3873310ea21dc43c90710f6a0f1410393570daa) (ReplayFast.packedGroup 6 0xaac54e84b90a1613f454d83df0c9a2a5a144c27500420054155879105e20a2415242ab804200542aa8612854b0dfc5788ab103462a42144c56505fe005c575827f151d09d60108437002909b631f80c9106e1c4c862426b84d61c842328f730df63f92135c6a90de611947e887011ee9099e804887d0fca11fa131c02126a1097e159826b083210347c84251804219541284247848e095e01092d4848f00845268a0104ee285a120c02114560c74526422d8dd208ae3a18e17020a3d52113cba9173e48d45d842158ad214ba109c021010e322c601850b0aca1fda0f2c35f0d96404c18d8b6c834709fc12f4199a64e1c620cbc3192735028e010936481030fcc040408780424cb2039c4b90a1601ca042c7ad11150136103828c804f308c010c1990042009c1fd8027009a008404380a3010a031420340a3809a009c0438021032e0a2c0f280a30346292492c803d080e06b4088c643271d021e01081e50e2a15ac013939f032e0134088402780421e340cb804d05160794013808714150796010821303ca009a109c021042607961fd8021032e013452881e504fa101a109c0210f1a065c0268a51004201340cb8a0b03ca19041bb828b26321b6c286887510ee203c3ac85a51492156443286a9044e1c34382831527fe17ec92c803d0012209a0f2c197009a293c010856b0e8e4a943f541a38332068c9ff41e38bda0c3a0f0c343285d01c61f5804f00e206320eec4f10ef105de32484c882b30e149b840978186190c33b86d70229006600c81dc809b00844648213004205dc01081e5012e04540618021017202fc055819903ca025c0ac81b7009a1e0c800889309121e4a0acc0ab0332025c0108159009a1e0c80088930912078a026c3630a860c7c0c481e102520132109c78d00410796010878d004204bc0cc827483c72c8c98c8c2083c3307c2448c1483bb0cc409d8880802f142c00b41c58aae07920d9c31d04ad022e1ac808a8363159491c41a7804e2c1a0c3c70f030d05de4648026823f047ca04405d86c22d6402e8bf882c731d48308ba082a74bfc39c885b07a504f609e8e290446387a09ecee31a0a3ce2006c00d02f9047e04b800d1aa903de1b487290d3e2e5a051c13304c5022e1bd943e809b14740ba403d82a60be2018c0b713e5008601e8021071600c41299079016500f6010803109b500ee14b83170ea900c601d8031007a128c24b8ad0807b00844fc848913f500c60cb8021007603340268031007a028c04580b7023e055c19480f70935047e374850d0936147436d8e568117288c04581570652297c2478a5301ef14742a0408b811628d49b181a314d1028e010803b01ed00be39c802e811728d40f08a0e810b065c0cc8a1e8077065c026855f004200f42a1803b13e2021497f8a05034641844f9886302ae400498c82eb13dd0216010819913e900ee01085430062155c026803d010a0e2c97f803b0146143436d81a320c21acc325886310d221ac43690010eb21ebc3ae8fc326321c1419d85fb0116055c80b82f9033e14cc30d822d015611bc85683d10b1e2064506408ba57e022a051c021006200f4013850d0db60ed41e7851d00ee04f431d86c9222216547ed8693236500ee1c58557145e028c0ab9017065214c42998a73091e00ec52e40a38a1a028c5208477063229cc43b848f0eb229748af86a90279028e52081e1143500ee28e90ad02f600ec22a408b946e123c5194085810a00f40188021009a15ac2b88199143e2944523848f0e86502c36d86b30a3a01dc7ed8fd90c764442042c04d0062008431f8077033215ba03bc51d034d013603b80210f9900ee0bd803b009901de042838b0ad607a40cb8077004228dc24a8a3e810b00840ee40778a860b940188557004200f40cc819702220e2c20183cf0a3a0f141b1808b25c201dc08f80a3010a421c23a80ab25d2062429884a881474bcc1c592e10aae1c3c1b883a706aa1c7c23a942925d2028c29882c280ef0e2c018851d079e155c2b592c109ca14c403b8190811700f401082e5032e00c4201851d079e0664088838b0ad604f408f816301161cfa0b1c2e50dd21b8c0b1408b80624bcc01084030a3a06640cb811107161c3c1b886bd0d8206cc1aa82130116226a08fc2ab023e420a09ec51d079e155c960813d09c904e618c86df08250216992878280ef0584416404d8b1e04e40bb40218062008403b804d010a06640d8802703c62f8455887a3070a07120d8c77117c212245f54085809a01dc01080310256066410a808524b214d40ab81b101ba0be4084801d011a05d428e8274810b0214394886320024c642448b12842b00c40108077009a04ac01382d5010e2c42026c077009a11b4013404d842a01dc010803d0ada0c042ae81450456013454f422b809a138c5cc421580ee04ac0d18026838b081c1604077804200c403b81c5033208540f1c1b103c508565ff8be1178e4de42508bfc838b01dc0108031033204ac16a80270a860714286821509122fc49bc84a117dd08561b18797154e2c347e180b7040e21d43b7878503120adc1588226838b2f04133849517b906c692c853502ae0ca406e82f9038a09b203bc02100ee158409580270362227410a848915bd08561038489169506c656a8347168101de172802100621ba40cc847710ee1d640958027052e)) (q (ReplayFast.packedGroup 6 0x180c03480fa838300840d6837726f603a411f87690a52074c26d41ad84261b74107874301ee08ac35992cd222208247a9416b81d24eba0afc227037e043c3c6820d0722038c0d6905d0dd2021c0db81910a62093c0b593a702be07020b5c34306ee049c0b5822a838308349d3866b0382045c0f3826e849f00841c881bf021e038c0db81910a661e3411380870dd203a426d905d035a0834067937b1e4603fc07d8e3b25e643bc1a182a90c86191c08b8618844f06fc0878227097606b2113c15706561e3411392ab061e0a9c372919f0c06221a113c0e90f1a136c067820f0396042c01086db05fe4c5c59441bf821e03a40df832b081e07640044213804206545e4420f80424f5a0dfc091021e1e340df4209820a38520dfc021037e03a499686e90456111c004410fa4b2043c04886e903cb021c6d7410f821e1e3492c80cf004203a426d937b0dd2021c0b1864106ee08fc05580fb0ab2074e0ca818380422f245c08383041211da07dc021032a30ac4678b80819f00843c680e926ca03ec06792590dd24cb408787650c82058e3a18f5501e639f2087c34b041e1742067c0fb019e083410793af2686007207dc37306624e5c1cc824f0c060a8c0af40f780424f3a06cc0212015033e3b292f5206902760108051186200840678bc9002a2e041c1809c819f008400a8b810ee22ca41c2809d80424dc461c409785e22cf203fd311201211dc58940518042025c028807f002a2ecc647831d2072218c43787c70fca0bf45ad877106022fec04393c680ff01443c882f1012e01fc21b809d063a155432685db019e141428d8309117e0adc3f185fd0eb20ebc38586dd17e5033e3c882f1013a0c7432685db049219cc07d83eb0566099c160409d8bb60d1a03fc2f10f2201fc218831d0bb60d6c1b3827705fa1f7c0cb8bff1aba2fca03fc2f10f22176c2b48b6f160a2edc18d82770a9e204c0d587d880a3008402e8015012e0d6c10b80e90e8603dc18e816304861dc418080e10ada025404386e902a2055473e810f0a6214a470b8f8103a601440b481611fb63a74287850b005201fc3b1877501b202740c180cf275a084c0cc8bf482c7008418e801502c60b54195825082c7008496980870dd23d5413b937116c503de010801517760dfc7e186cb09a621f45d68b9b0fca0b5402d937b05fa069a02ec09701ee017414282fe80bb1e4421882ff06fe09dc1788565002e4dc45ab843700b903de3c886e905e2092404b81630cf2079407b85550c9a0fac17c40f785e203dc3a0834c83cb025c0b187910dd20bc4124851b0aa219341f5833a82c70bc43c8835b0862058c21b822703ca1b2c13b8b0282c70d6c5b98163161103de1bf835b01ee089e5858b7502c709dc32940f7a6de03da097c6ad2071025e1448097025e00841bf8163044e323c3c882f117fe068c5af42278042058c18e86790e820dfc81c854f10c60ec4800827f26c231dc3c882f1256e0d9a0b1c021063a0d6433c837f0db60bfc7e1827f10ea21dc801875902c6089c57b88c916c5089e2b280170e820bc495b8b5882c71acc38b86870e0d04be0108289012e19e43a0812f1542232446d81a6825f0a2404b837f025e1e44178833e825f19e43a0837f0aca04bc1a692b7044d04be1bf8fc310ea400c3658e5d069a4adc5cb4097851204bc3a180970042058c6478aef2072218c80088c90c5a2d6a0b1c02106fe159417f8fc3002e21dc3e5937119162bdc4648b6310960b54601409780420dfc5d98bb917762a847e1887520061ee430d8097174a2e6c2439385171d04be14482ab025e0d745db856905e206ac5828ba3175648043bd412f8ad206ac0978aa50d962a72097c35d0ad206ac1bf8fc310ea400c3c28565025e089c2a786cb02c62e5c2438e97012a2e2c05580bf0172147c0c481b70b050aae14482ab063a0d7c579854f0f2215a41788ab103563e941b3435f86fe159417f8fc3002e21dc3e587910ad20bc40d58a8f10962aba155c12f0f2223242b482ab06c243b4419853f063a0d9c1af8c7b1f4a2faa1b3cb5316be1f0c58b43618a0a146c18e836118f62d2c5f5854f1f490d862b3835f16a61e6c786435f8ace0c741ac837f0ef621d443b887d20061f2c3f29039073a212c5ff42ab8f220c741bf856505fe3f0c00b887510ee400c3e582ab0a7e15448308bf910962d62155c5650db6193487685050a36482c40486b318ea121c632428984ea0a2401082ab002a15541af851b06c20dfc1248791119219341f586e906760cfe19f8b6e86770dfc36d8fc310ee21f43ac87e506760d4c41e8afd06ba4ac21b0c021002a15541af851b176a1b6c5d38bb504921e4432683eb0dd20d4c5c8435f804200542aa837f04921e44464864d07d61ba417c834796de2ed419fc1a316090be6339837f0db63f0c43b90710eb20be419d865b1f8e0f7c5b481a315f90cee5c48b6b06270c6c20942f9974e2ebc5c884b116e50aae01080150aaa1e44464864d05560be418482b706121244160430986b22ff45ae8c85032e0bba17cc31d06fe1b6c2b282ff1f86005c43b87cb0eb20be45ab884b17ed0be6209827f16650bae2b4883285830dfc5f581a316950ade1bf8bd503462cd2159c6e90a063144158cfd51f8e1014152c0951c210a261448a9f004200542aa837f0db615947e1887720e2) (ReplayFast.packedGroup 6 0x56c603900502620e3c88685a10a6a09e2077c131051a0344605807f0cba051417886790ce6013c60386e9012e302428d90fb03a1034618982b1026215a40c780d303220e3c1bc807f0346122c9b0856710fa40343f28337073a034418d8bce81a304c403f856903220de41c7831303460ac40c7834b0cf203bc068828d069a09343a041a383462f42126c0d326c2159c284887d116240343f28337073a3a9c12682e915510c4e15881310ad2063c0698191069619e4077828d00fe301c2b3848b0ee630141898ab4856304c42b4819106960a3403f867904fe0ac4603848b180a0c4e1a6824d0e810b9e2bf910b0af104c617381d3026223240e04131802a089c1e8813104210bee10882fb204d0b9e00a82270cf20b9c108877b10ea400c813880503810b9e1dc827f002a19e43a2865d04864e420eec37d0345074660581d1180e30142b186db10ea153421f8fc703ba3f52158c27f04f62ad2153c6891e990a3617886790ce601fc1c2865d0f220e2c7fe8f6f01a60e8c374828d0f1a0b9c1588f4d04f6124415342e7870a1b6c36e879d0522118c5ff42b1870a0ac43bd88790f6a1b545648acf26e22a5a158cc4918864dc45c442a795be2b949b88a9a85231b6c375428d9ede037406f945702a206dc114851f22ae08ce0228114827315a436840978db606c4119904880ff0bc433c8673027209243c8856900fe1ffc1f5809716262cc45a584770dc621d443b90030eb2199c2098b5106360e8c59140978dd2196c04b84b909222c3c371854905ce3f1a04bc491166901fe03f82f1012e2d0432d82f10f222c4409c934b10ea21dc801907109622cbc32685550cce2d1a03fc1390f220bc42a2807f1626159c21f8b1709720a343cb8598851b1e4458b94570746051445a8b1c80ff0bc42458b4b05e2122c09c828d16460e0c3c886e300fe21d443b90030eb20f045a885550c9a0c4c598428da8ae0e8c0a28b4b116a2d4209cc2f1054e0e3409c8b4909220e3209cc2490f220bc428d83eb0dd204e45898b1705220d4a09cc6790ce60ac45a586dd012a0a342098139062a406458042b18dba196c158438d854e0bc42b481ab16650a9e17885690ffe1b4459f848b16910a7e58f84c5161d0a362dc847684e71ac42a39442848308cc0d8422b9e0e3a8427d8f1883bf423c28840cf84e6486c23f83610c4a126a065c36f25f9021604280cb0636084c25640cb810a032c0ca82408197021406580ce833b0a7c096901724b24aac981855d01a6077c25482f9116245447bb8360819f0a7c18a839b24b24aac98180d3039612a428482f881970654042c085095e111c24780cf067e1b7405186e9015e032c1e2811786ea123c067833f079e02bc36e8383022e033422e863f0ea6101c354819c822f042c71740cb8e2a1d0c1158163090a3992042c48f01460c540428067871a07640ab93b70196019c15380e323f21f5408b4085891e0a341ca80a3002209bc1c2848f067e095c0578207010a1ecc9198026851b033c92c812d26060cfc06986d304de095c103828d004d12d605f9400885b153c45d43818d121a0c3458fdc83eb07d434a41bf885a00fc1ec41af881a12d20d6c381035a2ef40d783a3170506be1c98051035d06b60d68a2d097606fa0d6c1ad09770e042b49457176a05140d588b5175d008601091fc80f7008403d401580420052002c021000901060108040878f00841e344b5804212d225bc021275912ce01092da895f00849bd44ad804228f2254c021142d129e0108a92894700845b144a18042276a24dc0211505125e0108c92892b0084637448f80422932244c02118b511fe0108a6488eb008428b446d80422c62232c02117c511560108bd6888f00845e444458042300a220c02114ed103e0108c62880f0084615440380422d521fdc02119150fde0108c7687a3008462743cf804230c21e5c02119190f260108c8e878b008461c43bf804230621dcc02118190ed60108c368763008455043af80422e6a1d5c02114550e660108bb2872b00845c0438180422ee21b3c02117750d860108a0086bf008457b435b80422b821a3c02115ad0cfe0108abe8677008457a431d804231fa184c02117d90be60108a6e856f008454242b380422d0a155c02116b50a8e0108b60851300845a6426f80422ca2133c02118d9093e0108c88847f0084600422f80422e92113c02118a508460108c448413008461f41f3804229620f3c021171d074e0108b368383008456541bf832a2e0a0d7c195145906b60288b8283074b3482d416b8a32483a0afc63d276904de050810d2715043e61a802118720bc4596810f0a0a04dc60885650db64c6443b8879184e41c43ad83b8821f008461a8c390ad244f40878c1c826f008461c864d004230e42a98c1d186a043e0108c390ad206ac6178791179a0bc459683810aca16dc61340fb868247fa034c021032a2ca2008c0210f1a033c10782270426057c008861b0c8203dc1b1854f0d661c74431900107da065c5a6401180421e34067810f037e057c0b5822704264dec36e80690022028411b823d06ee1d0c0d686e903e63e02034c0210f1a06fc08780cf02be05ac113821326f6083c074801d011201bc0d68377038243bc81d855b0d5201a411d81af09b64e8c09b818280d302ac067878d01d208bc10881ff09b6)))) (q (q (q (ReplayFast.packedGroup 6 0x1f2c3da831d01a6128c332884b222d016e989836700b62324251405b86c60c6414b86dd07060c742b386650e6a21d443b876f0f960bd40e5824506660254176883b10623c82021c01f26f20054256801f091e0dec0428043078e0d74010919110ee21f43e587e5073a016c1b0824707221ba405683ab06ea0cc405b800326b2088c2208e3b0192164406640b7802a1a4c38f863f1efa033405b8e58815b0a5c44e82f5040a08740e5924b0005016e00a848f095a0f1c1ae808506f600848c888750f82190402d83ab052e181413085590881016e3208015091e12b41e3808506f64fe400a941b08820084354920b0a2a1fec0f94043802a007c02188430e4a14fc2ac84410d5202b2021c015091e0d7404284ad06c2016c220882907560f1c12880210722227426d86e9202600ec10c821b028a3bc473280430319016e00f805b0d520054064c549015b123c0e8828a80b700541b0848f095a032406680b711820eac00a8085066238f2010c56705f1007e00f81470042028a00fc257047e007c0d68297015a016a00fc331003d02d61c98050815b007c18a8257047e0f2c3aa81450601016e151801f00b60cc40d6405b8346095c216823e80430ccc00fc01f028e0eec06c401f8042068c00a83cb04ae08fc23b88752006007c15190470f72016c259401f804202b400f833a815b095c11f83cb08ee21e43da887520061e1401081a30aca0e0c250820706d21b9c2a787b920361dbc38886270c3e1aa414a829d053606b41b682dd025204fc0c4824f015a088c05a84b9039a0d4412c825b0902198c2244021825600543a283b50ce600843108f4e84af0b0c0f4825685870cac161838710590b0e12a80510769095e06c814681ab0d3c884407380e6098c247407380e60f142a783cf072a0d9404286b301aa066422340d5879e405c92c803d0a62038c07282c30a0a4852039c3cf072a0f140398406809b009c13780d500220cfc12b804c860b0c4c18283371be102a604780a8854f000c33d82a68467023c11943278b1a51fa185c1d91ffe0e2419383a10f7a0c2a01ac03522a10c2e1a2905123f1047e28f811f06150df61d88729075d07669ba832703b200547ff916707120e84823834523f217bc1bc81fd0cde45bc0e443798d221cfa1a6cf3d0cf63cfa19cc555002902de05780b708fd008e3018022866b079c35982268523040472a4251891e12a4256836103660eaa070c74304a1030e1b18207015e1f4c3c1831e817719e405140978672038404b80150cf21d1401086730175025e07080970672030c148805104de0efc19a83ce85230ce433c80e10521030e061830b00f50526713817f1d05025e19c8015078a19e43a4809711b6128a04bc01506020c7403d83c9028a025c1fd81550292122c24a4339802a19e42d541e9871607a2070c0e1281201ea19bc31307fe37fa189c305082a0ff46f943058832105c270414d8a5605320eac74103a90b4e27984f51d710ac6158840b11210b066d9840b1b6d05ae0b5909880e704cc03942b1856210341fa8df2856337942008f84854b01746284291802a1d2412a86e9004219cc0438ff484f742a41ea90150ce1099e29691c2849b14b48c141b9849a306c1338c6903720172126c24d262606b2133c147032a306a126c24d07260ab4028824d032a051a126c267183609343c88be4849b31a414b831904ce148ca2b41b98862099a02ec1b90f2209345fb86df06360d741788b5706fe15a41c9805d04f63f0c8098c4b10ee09dc2878759012a0cc457588970e1509ee28f82e6849b06e41bf839300ba09340a2824184823f0a126c56904920b6c0c783490682037409d824c84f3142c25c86d8849b15240e886a906620b720e8c37f1f8621dc83881b10a16159425c86db09fa01843ac8875101e21c490584cd0e0a0c6c8f085d907f21df20dcc015049e1b2c24b41a3802a125a0a3c28b0aca126c0a38a870746293c1bf81a314f215542b4854906ba005c28581b920261b6c7e185b1035a482c43b843d0d5241c415091bf028a06441c893f7050d068e24d81a305d506e624d831b0f2228fa0d1c51b0935035e10a83390122035a0a3c1b9028e293c24d81d114f24a9c43190010f22068c51f41d1a56e126a0dcc1470e2a1d020d1c3ed14e1051e1c581471ffa06b20a3c49b0f2228fc145813186d6153c359819881df155416940bb9e9e02ec25388d7067d02ee13d828504dd01ee33c807b025619ca03dc0bb2626025403d40bb812a03bc05d809c80f703bc09881b900f504c60778679002a1d140688e13026210347d4413181de19e400a87451c26034409884191fc504c60778679002a1d147a7814722963a64098817f1cc104c68b186891fd502ee07780d1026219e40778147002a045406080bb036e47042d0838b0e7e148418283a6828f19e40778147002a16aa0a3c0ef013a19e407780150e8a0cc406880951c06013c0bd41318922127424440ef8f2219e406880ef00fe1ba412482f10ce60fac32e849105821b6c7e38401054903be1248791051a01fc17880d10cf2051c33983eb012a1ba424882911f8e100470840d1834604c403f80ef06fa09fc0688145051a01440e88bd51f861b6c2b2835d10ee404c8388315237e02549118bd283a304c407781dd00fd068e3c8813081df0344098828d01de) (ReplayFast.packedGroup 6 0x58c069879f00dd058e02d871502c6411c098415d8ad2154c0ae857c82c704ac00b933d1b45057607980e507e619e4095806f0f3e034c0ae801700b6368c38a8743208e4cf20aec0f300de0fcc072879f0e6e04ac05986e90db60b1a037c3f3072201c4037415b8e2a016a037c06f0b2d056604386e90e863f2c1ef8195004d03ce1c8910d01e504c6043844281e704ac0798679002e016c38a80870dd2058a079c3f304e219e409583911ede005c97f8ffd00b602cc04386e901aa0f7c73a80f31e6d03561848131045d034e9268dd908023d5a05dc439060a0032033c32b00cd029621a82b10019022e1ba870f01160c941c792bb24b2055c05293f301aa039a045c71500b64c4c05d801680df10642008f6480674a24230400d801a01bc1dc843100de00340198c1106d6302c6048549077203443c8808a806701bc00683b90aaa43b4037800d0066303c6058c090a920ee43c8808b01a6304407bc36b01a1034e037800d086e0ee2019c50500de00346058565077215a460485490066290c3c8808b070611dc0e385b110ea21dc43c8b77087a400c83887b50cce06c460881450aaa06448bc833105420e440698b1f0cba0a0436a825d156a0ba42618f76806701bc00683b90ad200cc0d58c08806701bc00683b901d2067421b8c110a9e0dac6058033011603463588198806703a4006806f077215a4178819d071e14d40c9819120c6447c60580dd028a056c0ae806f001a30447e188b526e221d46048b7720061ee430d8033038a2ad42698c0480df0bb407b80d10e2a1cec02d8015002e01bc252820880df03dc04580d10e760f4423b887502b20dc403781e70e2248840e9406f81a21cec1c5832f00dd034607b80d10e7a19e402d854f06d6022c1e8819926260cd2068c0f7011603440cb82270ad2515c0a2847710ee41c40d881ab1899065e06880f70116065c2b49457028a0e0c45a81a30f1a06ac56340d18166034462841a39f8622d443a9003204e06ac625419781ee022c00f82fb02b31e340e040f78f220564104878d0382162c11383d10e52218c800873f2632065c0e981d901ed05663c883d106520e1c03782270e7e065c07b830b2626074c0ac81e6832f08443c681c10652495c03381d280df4bfc416400d80de1e440458195032e003436e831b06fe0d741c984db0dd23f0c809887d0fca068c0a3902320ca08341bb821514aa4eac2458a52834701bc2b4857b1fa61cdc4fb8f8105fa4be41c88a0c832f01bc3c8808b0ad20e4c006911f0346014428d813f23a501be0cb839300de022c12a805080df0054006c00d00de065e0ca81f280df00342b4835d032a297403781ab14ad01be34f886320020742006c37f00de0bc400681970a9e4dc445d8b34832f0d641788b3b0862065c1778c4c80df02d41c987430dba0c6c17286e9053100360068b9308622e2c3658b8c801b0bc421881a30dba0c6c17283930dd2073474b809506623af40068f2300de141413b8acf04e62b1a0e8c3ed14a9073659d8b33053e2cd20d1c0d10549067660780d114850636160840d08323a42084c8410f51022e045845505e22c3c084877b17a104260848bbf031a2f6c22a887520064a9c2188bd2831b022c22a80d1086e2f62084c45522f6022c0688bd8811711540458bbf0ad2515c0a28bd507462f6c1b58109227a146c45c8bd2821328cc0848bd9094a2f3a084c08b177e11541d18bdb07161cf415a85f3244a4adc5548bcf16d247b45e9408b832a28ca034c695003d010e7b583f51ec10016002903910c64004021846d10d2204415582d50b4a100a021c3ed0511001625486b3055a40e4431886920022044034878d094e0aac05785a508060aac38a84a9000a0a241f6846d071e055c1949373226a4964229907d06861234882830d056602b401a8e4d03a500f60438021820e042c6ea401781ee123c042835d0042010c0458361031a0e5c00b819d0755005e247828b1f8621d480b855d0a5249641ae9371002e0adc2208377007a0424254800904fe051c3208261046e0a5484e410982ae496407180e5021212f40b9408b81ee123c1ae808b003e0a140c6c085091e404c145408b842e010c01080f7091e0d74042828b2026019c1234043804203dc04283c70116010c33c874726b9022e1e380850e2a110a010c32b095a03dc24783c70042464443a887d0662400c3f283ab2072022c15b805b050a19e41b08747254a0be4245847e81ef0ccc98983ab076e06342a7906110c6400401083e9095a03dc03384a8831b0ccc1db91ef056d045e199882c81ef1dec17c40d98d8a4fea05bc195080d016e02d804301d2007c05b92ff010a036413e81890662084c36e86e91e46045c14180f68313065497f80d904fa03dc0748085088e009c1ca8297015e234c20380ad09260ee207bc195067d036697f804d84261b740ca804c816f016c05b8042819306541df40b7832a13fc131405b8086016c07b40ad81364dfa02dc01f066611141c5878d05da0f247fe835f0dbe15941b3889d08ee1ba41c18319040e21dc79184a30f9602b2021c04300b61d0c021805b016e0f14222833106360f2436f935c80df0cc4940861700de505a05bc04300b60f1402882b680b7010c15b8445003e016c1af931306ce0f2418c82970eaa0e0c2b28fc3028a21dc43c91c10602)) (q (ReplayFast.packedGroup 6 0x164765819d0a3e041c76c80591d9606742148ec9005a21fc00b8ed3002a0de2046c00707b101668a98e9f084647d405c81ef1d8a023476b82f30bc601648f58e66817342340fd408d88461e0202cd1531d3e016421181d70f4e1dac0fc8dbf01e207149038ec9229639fa03dd1af0462044a009c0b9086202e43c88195002628d453092a710c640041f68a5e802702e400c824906e606f41988013023e1d44046807a8173006410880c908ca086424480b90412103a05cc195002e4bdc10d80bf017216841148112843704fc2734219832a02d400b40c98726032400b809d0192095400b40c987260322108c019092a01441024019803206544fc4019868e00640dc827508622b6c56986cb15a90066108834710fa1f9400c831b0f222aaa00cc35d25620062108d36115a107b60f681ef0175081e1039232841b025c02d413d827a064c037420988364a9a102c195002d07ce03f8e2e83cf0fcc2ff41e587e611d20edc3f307cd020e1f9808283b30fcc1f1400d882200320e9c49f00190746248800c839f121c00641cd895600320e2c40d00190706205800c837f0f0c00641b5882e00320d7c50f0019068e202800c833b1004006419787fe00320c9c3fd001906361fc800c83170fd4006418987c200320c3c4190019040e20a800c81e7040c07940d18a8e0342067c61b019d05de1bf827881af0cc406b40ff885203fa0b1c02d035d023604684b482bb0dfc120407f821a121200cc07f012d004e0098018821f043c528415b8e5a022a0acc5c1037d0506146809681df03bc04540c5818a5082099d1af2526038a098c4090019049e42080a4824706b46a98ac08243094c26d9229016504763a387430cf2056a082cca309ea13cc755410385a63ad427d8fd081ff146c85340f99d46328c27b8f3681e73acc7d784f71f790396249800c81b74c4c0ca826281ab044c00b40d387020d3433f86851e89014604a8050813f17f4006407b81b6027a028c0e500a2044a036c0d3001901460798177002a3f4c19c870f00a2146411880a50c8a18342c9807b00da15a406e818b022a113c81880da80f70ce407980a50c8a005402885191fa618342c981770e1e037c2b480dd03220454227834901b613647f4405181e605dc00a8fd306720ddc38783a30ad2037406f81150afa036c07c80ff0692062c081872b046a061c09082e10a3e014403d80d5035a04cc616410386720ddc38f823b0b9a040c85981bd0d99040e29b844f024e0b5c24140ff802a19f409182da81f30d2c42e903081e703cc072833906ee1cac393903b002a15cc08a80b9023a13540c340f386720ddc07284dd20fe047408a40e5802a0ce487640e384be10ec00640d982820362070c49d001901760c0805d0a050356006818d0f3e131a045c0150115031619c85550115024e2e390bc810b0f7c0064005800a128a03bc6db0515006e095867900b61c5405980170046006c006839100ee1e347fe8da31c321ba4043809301c606dc0c8819f0a5214cc31d846f215a108485e84b70caa0a447e484f51d8101de011867900b61c5409580170dd21d0c04381011cc9008e09580230c7e190c03b80850ad2005c3a180870dd2041c07a8e17090a39f2042c02308d60214876808500ee008c234801b001a19e41c887e722ae4f64062408580ee006c00686790722147c97c80c480ef006c2f9800d01361ba4043812b0042005a011c0230036003433c824320fa1ba406a8569106e016c0438421083e1c540018077010a1d0c70b8f191fce16a41f240778cf2016c38a807681ab008c00d800d0fce474430083f081971b6c01040c580b61c5406240858256005c1c8878d004205940cf4077810e1ba4095801b001a0314872878d00ee0212062c12b0085021600b8655096e042c7a84043810a04c2011c01b0046003430586950dd204ac04d80bb0402147c13481e5002d008e00d800d0c161a6c095809b06660cc405d851f002e06243a1401b8722006c0118553008501be676806f1c3a0884725406f843e088c77040438ad24be4876402387e609c4011867900b61c5409580170086021c1164043804619e402d812b00360cb438a8017010e18dc05980d507be3cdc0828dfa80470fcc13886e90cf2016c38a801b0256008c00b81590165008e196871502e2021c059835301a9006e07986790256010c037801b002e016c042871521ca1e3405986e9010e03541ef8f37020a03fc6fd84851c9d006e1c8812b008601bc2b48553255a43b447f851b09b606442be81670e6e008c0628655231e1b6c868801a80470fcc2a985690afa000439b90ed072206440b3812b00864ab426d851b11fe085403780f327a6073c0e182650d5240cc101844b00464b441ab80c50db6032c1cd8a511462153c0cc40cb9baa100479b40c5804202460ca818080df0fcc138404387e609c40958163002e01bc07983f300860244062810b02b9031607280e3003a031413481db0d2a42a407c82a925e503161c881fd1082173c0c992f2812300fc01c810302b9010e03781f10cf2058c02d871501e6038c07283f302560e4404881f70c0e00740c992f307b2010c24280c5041a032c0704193869e0aa4275404388e21a4c0214103820638d41ff8e3282c7154c2b4806f072206d4876415d9e3a0fd478d406f81e603941f9867902ba) (ReplayFast.packedGroup 6 0x67476e8f83057e05bc74740c79b8237346ec80c58736088415d8123018a06b2031c1d31f463cac0168f8b08b607e40f88e431eba3bfc086839b0bca018c3db8e70806718242c48607002a00640dc81d30be2051a00cc0330b7a17043038015003e154c41b85c30b7e031c2bc800d003207e47958f1b02da0aec16f81ac8033170401980c7002a181c00c8147020e3732063c0150c0e006408581468067181c00a8019028e042c304818b038a04c430380150032051c07285c30b7e162406380330019031e0e2831105c603d46d640339e6a373c79781f903e2059c78e8ef31d460aec17481ad17de507c19140198c0e005422885c30c12162407480190be200cc0c5809502c6169c6e78dc3044200dc6a5828f0f32090c42291070b0a37da019c6090c0e17042e1801508a216f40749449003216242f885a7012a00cc0ce8f251dba0884015828f10aa090c3cc9107108a16147c44033803e154c2c48dcd1b8237841108ae308f6077c6f440198b7a170430485890be202540bc40158c1200042e185c10b7a16fc00a87150066006441b881b08e2512405580c70a9e04843dc886d0eba1a5c094846101b60cc416f40db896e025406d8fa282430744311835a818f181c2de85c1002a006406388370e2a075200cc0330c1217042de8019012a044c8f581788033031c01980150c12074407085bd0b7e188c00c8c1327f202d200cc019156d031e0a080338c12074407081cd14be18240e681d10b7a170400b8553106e00542df8032818b507c7fe4033802e15e438a85890b1a06ac9428a6b01661b9435886db1f92062c7d540158c1207440e685bf002a00cc00b87a514e500ce0a080158c1207440e68033002e005418e40338c12074407081cd000217042de85bf0b12069c5238121106e206c8e78471089a29cc81d80c5018e50a40198a250072424c53586b7005904862de85bf14d2155432280c513f2288c14282ff0241069e2e085bd0c0e18242c490550be202540d1c1790d1219ec79481c51ba505e60bc818b033a379a0bccf87038a37d20b0c699060602920a7ce01033a3ec2093c32720b504768e98331228604ea08dc11b031606746f7411b9bfa07147c740db838a382206ac1c51c09032638f811a805b00b47c5819d1bd500b60e2802c817317ac2f840a1a39201ac08a4099813e06bc3854083802a005a040c0a3002d01f6074878d019a01e498280e5091101e604d8da280eb036c00b40238142008c0734069875a504a02cd2cd04d5015e82a83d880ab1b6c12940539bda062c6fd402d831637e2014c201040642340934025a3760292007c3ef0191001600281a6801b003c76680591b7e06d400680591b7e003c766805300aa015c74f8ec51d96009476381ef1d9e1bdc034402580b236fc02a8ec500ae3b2c2fc80531d3e003c76687010df63b548518ed6801b00a47678ed9005a01640068ecb0bd6094c8c68112801b003c766800d1dae016406a8dbe801b01646df800d004a3b2a006c0291d9e01646df800f1d9a107c0068ec88053003c76686fd1daa1bdc76b87031d8e01d48508e9f0bea1a842fd802d00b236fc07191611cfe00a408c80810ec61dfc277814e80eb003c2fd8059017501a68408ed680b30164016809904a63b6202cc00f1d9a01640c98eca80b30c440078ecd0bd617d476786f71dad00b60078ecd035e00b404d8058805b003c76681af00ea01a474f84f51d96109c016406980d2026c6df4075801e3b3476b91c709e63a7c03a8eca805b00b46df4059801e3b3476786f70dfa1c0c76b8ed51d8e42540ff402d804a3b2c01683b31d9100b60348e9f00a6003c766800d801a00b48b88ed5020e01647b84069804a42047654025801e3b3401281a280b31fc43b6807c804b003c76680251d3e13d4034805707ba01e400780bb0afe041c0ec87f3010500960078ecd004a05847638107010602e43808ed4804b075c02b8e7f005202043b18675004a016437440259cfe00a41ee8079001e3b3474f8179004a079a05cc1d7001e01e42f480b91d9206a43b186750b360166172830700b101a60eb80b91d92015c03c811d1d8e3b641ee800f1d9a02ec2e081d90ff2207c0f28701098201a476a41d983b607642ee85e508fa3b4c7628e670d2246da08eced903ae02e4764805704123b540f68211002a12dc192832f02390846083801683db0f7400781ed1d9908261ee800f1d9a172c03481ed8982079440e84d703b617940f3c1ed1d8901a6350806920ed075e76b800f1d9a035627988610ffa1db476c825301d2020a05cc3dd00f2003c442406981161b3202cd14d1d89003e05c851f0172075c76584251b7e01647678069107e1dac007406981aa075c76580591d9e01a476485ad01720c0c8ef8ed30baa079a06ac0b903ae3b2c2128dbf1cce03c406a41d780d201641ee80a5013602e2034c0b9085636fc20e8ecb00ae016476785d90a3a01a40b78e7f020e00a400b807d022a1dac964883f1da216a434281e680d33b3c76386f90dfe3b6476b8ed5239643348ef80688193423418740b98172016476781871b7d02e602c8ecf0382065c7648ecb22620fbc19e8ed480b3016476580b91b7e10bc064818b23523b22064c0b91b7e07e405c8dbf085e0164765818b1d9244c476a914b1cfe3b1c16f82bd073202fe042822e8173))) (q (q (ReplayFast.packedGroup 6 0x744072814682d741f4100407d82d6064c03e419b832604c4792417380a217c20b5cf6303163d620b1cf2f03163c9a0b0c1611f06065c7c84161831607047d74005a2f600120aec669000903fe07f800482b7473c002411f823e00120abc267000905360a68004829709340024139827200120a4c2e70009050e32f8004827743ec002412f8a4a0012096c7ff000904ae89e8004825310c400241238b0e0012090c64d0009045e4198004821b23fc0024105a8ae001207ccf6f000903d695b800481df4a1400240e19fa6001206fd119000903763c8800481b345e400240d78f7a0012067d0ed0009032e3e28004818715cc00240bf8a36001205bc551000902c628f8004815f1cdc00240ad8ad20012055c73d0009028e39d8004813b15fc00240998afa001204bc5790009022e2bb8004810f15d400240838aaa0012040c553000901f60988f5680a3193c028882480e701cc0e281c11c0d01ce7d081871bd9019e11980a480c701dc067403d9d5e3e8427d8f84805f018c0338012803f0b440ff40178d361a6408981150606058405d92c90a3a458a006c14b2811001601e8017001a007c002809c803f3af406f80dd012a04ac198813b02e606dc9e9933f0749001601e80171d2e02ac75e80df012a0034106812b01060e2c7fe904506660014017812902e60544315801e80b7115c22d8e44808708cca09403d8086003401e404380861e34085800d020203d404386e903e639aa021c0e900b60cc4045800d0085016e0ca839501d201f433c800d00b6111c38a854f00e622ec002407d814601f408b403d8dd200f203ec38b0145011e0fd8201008e48ea03ac6e90195019e0708063028d01861958015024e078c3064059836a064c0988de080833db40cb8f62807700fc13d4031807600d40a380170e7a004c03b86e900820ad406680311cc901061458565002e138c15a8026807700d40a388a5002d00d6009848b06d648644319001002e515c145847702ae28da009c017002629141d18a690a9e0dac3c88a35051600d4511832f00b203440cc8a610d52146c9504035802e1e4451a8013148a0e0c14583a326e229a2009c0170ad20e4c0098a2309b600d45348791146a0c5c14b80610eaa010450740358726136c0098a2306fe005c2b48791146a0c5c14b86e308ee00ec0a1887510ee051436787cb03220bd41c88245141d004e14580170f2228d400986dd0636465443b8759006a298428d815b027e051c4658098806b005c009919510ee1d643c88a35063615a40ae93b1028a1aa40c880ef07221cdc01a8a0e802729a400b835d0f2228d41c9831b0026085c05986cb202629849f8851b01ad018600b81dd0366051c7e989f8809b08f4013403583ba051a013c28b0037006c4fa838b004e3ff44f8401b8036281400b86cb086227f200dc035003627ca01ac03513e20dd4387801705ca0dec18d86df0ad21ba48ca88770f9641c40268391042a06440a282f703620a544fe835503860362026c393002e0d7480982870e6e0a6201ac035140a009c4fa8017003627cc0e389fd0a3615a42bd814703ba00ec4f78041828a338a01ac027025e27d2013c017004e0d8c01a8a050a9e06643c889f2806b0e8c00b4027802e1aa435987a51409006e3c88016802302c40578ad0801b0e3c0088329105a010400b801124b20ca4085878d02ae006c1c79167255e01f489a9373016607840e5845320fa1b4c193803500ce00240029105015a0724006802702524c3c1ad831d015e00ba013c14903364f5405f4011809a009c020801701460184137925700220cfa030c041002e019c051404d840a010616a801a805f153c34b8783200200ba00fc54f005e21d4801801e805f0e149d1877b0e621b6c1fb401fa0c20df200dc02f0036007c04b8080805f07a400dc02f04aa4c4c00d402f805e153c0ab87150cf20e3c026878d202e0ca49b9855d075241f432a84b72036218c436875d00ea005c059810b00fa3cd4754845109f201843eb819f0d2611e40208f4080eb00bc2a78157012a05cc0bd81290a4222bc34b404d813a006a017c04d01d2006c03a802f0f1a0d7a017c0e9005e006a03ac0af01d2006c8b3838f255e0f241fd88cf06cd013600b827502560fec25183850a9201348b383c90c3a0d9a026c2550139006e00d8017016e005c0ca820f0cf2004419f80af063e1e0c3d8804d00b6084c38a8383052e01cc061826e809b0654008833f0216019c013820704dd006e00b819502160cc400d838f025a4c0c0ab932b0da609bc01381cb261d006e03a801b009a005a06dc015232d033e06786510005016600b80590a3e146c3a8405981b603e408291d700920f6c2e0916700b1041616f882b02f903e6175801681b7005c907816b01b60b2c166814d1145036e1b680db2776483a06dd0990f51031e08280f8818b031409881931f0d03167c9818b1f6102d600a860c80c707340e981b880671acc1054019866202d200ac5c30b8216f42df86070c12162400a80190372074c0a3803308ae062c22c81bf0be23ccc77081791f82392c0fc81f1021a3d9c7828e730736196412591a50f3100ce00a86070c1200640dc81d3028e170c2e085bd0b7e00cc031809502f2036c063819d1dba3c940628f5681b70cc40d680db1b82378415f81931b6605bc6f140db836a) (ReplayFast.packedGroup 6 0x3962001c01300ee000c06c813700b500ae8d8801702e2035c26d8167016202fc33c810d015a036404c80810352039409b86db1cca3f2c7d681010312201a010c017016202fc04180af013209b40728050803702cc36d8027003604340104027816203bc016401b816600ac05880bf010202b406e80990dd2014c01b884128261a4c022805f047a009c00d8085044a29ac3588a72805702fc02b86550662005c05880570002035c05f93eb22a2448c26d86db00a6210438990150b961b1c08886a3015a117c010801b004e0674015405d9f96067470b4057816202fc04080af04da0262028c05100ae0bb4609814303a5015e52384ff006101460ca80ad01ba03d451b809d013229ac36e831b0a0a020c1398a72806300c45394035805e02c40568149005e02c406780830a7e02b408b80dd020a0514059805700a200d464088b518e5015e00981b90932317c62b80f717b900d6252803514e50146245848d028d010e1e983270db600de0d38e07033a3ef2016d2930f0201ca015cdab1b8e087c6ea4029815a026200cce250316389a00bc095002e00a406b80b1003202e405f804301ba01bc036839b03021ba402940298162006405c80bf0086037400b8183016a0254037806d00a60e6c37a802d02364fac061812f0301006604a80b1017e00a400bc0bf016205c40b480190142005c0158061030900ae05f80b1003202840b88185002e0ccc05f80b1003202840b880b9030602d4029805100ae017200bc0bf016200640508171002e02e4198802a802f044c052801701d6019c34a402b806e00ac08d4019866605c408a80bf0162006442080a906620b3a00cc171022a05a4058806922c603040c2811522c602e4030818300320232060c069016205c408a9163018202e4349811a818305c4058818480d305c408a80c102de044c0b480bf016202a4a09871307b201a419592cd03fe04d484686950b4603a40d38eb91d2a3f9470382391dcd02a60b880b1017e056c0ab807b014a0cc4015408d8302014a01bc067023500ae058811323d602c402180db00be015c037802b031606746f4861108f6036c6f4884f1b9217b40f780b51bb202bc055839b0caa1f74016402b808601bc06d805f01d200dc7c48de100563b7405481eb24763bec10b814c805703a4015822110aa1e843cc8efb0f760a4c0f78d20806f010c03780db00be16cc0e284571bee023405780ab0caa00b43ee839b1bb607d406a8dc30b0a00dc42388490fde1d5c1e686b703750236021811500be049c05a81b900a6174c2f6925b099203046e5802d2476068434e80d5058901be037818b038a373a037cdcd033a3c92034c05f0d0a1a240698dd1033a46ec79840578162025403480d3022603ac05280b100d2034c33c823300ad01a605880950cf20b2405a85eb0086068a02fc0f100be05e403790a70102504c02290c500d2023404c406980d2017c0da814e811b03c402f817900de429c0409413008a11cc29d884100d202340ce8e4b01fa009a037c06900be06d405f814e804f08f40378026811b030c02181150466135423391c480d3017c0bc80f11bea064c0a7914b195a05fc70680c3011a0114034417f80be05e40788df5032603fc0a740f180be03c46fa81971c0903c60c3819d1f71023e5398031148d02366d4817f1b71017e949808f036206dc0de9293037e1e04001908d1e16013c75b805f0f4e1dac046823109be39dc74980f1240d06fe0da8fcc837b06c49498f9a836f06c49498e048363061c6f381b1020638020d8c08d09ba38243c086aa811b0fac046912281df02fc07783eb011b162404641a9885601aa0d3c197030e37ea029c053038a06747c640d59b9e37d41108dc2816f035409d81a7016e033a0c7c6db1f6905ce055809c829b1a0c3d040ed819e02dc04091c881bf39040c58e4681ab037c04a80b900b103262f580b4811f070406a4067819203b402a8067214a053402881a92052059c052406780aa03b4047814d00a206a48148066829b0154017408f80aa023c01740558d2603b406480bf02ce500c05291b900e608c4089805481db032406180ed01561a4c0578173017e0534129818f02e205b40db81bd03621b6c0c880dd06920d0437482dd037e042c86841bd817e05c40b681b7211a0c441f781fd24de0c3c0de809121a2042c36d81bf9e5a07047a1409181223eac0e08fe4836f1714894865519d644e20c7c0ed019205cc0c741b3877a0faa0c7c69301860294118818e829b01ec07681730d2605320d8c1b10382062c7dd41b19f16065c7cf418580f602920b9c0c9017e500a076c02f035203b40d8814d812a0292076c1730f02094c31791af25261b6c03940c981da032405a88250106033a064c0c902660582076c0c90d2605640b040df80f60582064d0990b8e458c40580ed03660324051839f030a1942064c80b0366500c05b80df029a03220d9c693036503b6076880b02f906ce0ac80ba836308cc85241ab9c8e065c72841a98d26014405a41a7a14e0f4c03583d50b124a7c05d40e581ca073c00940c5820200bc0b0801308b603140cdc693013905860d3816082c7066c0b1408b810211c423786930a66022a02cc0590352378c0c58df082b318bc0994049a8260564024817c8123024403b41a9833a07147c141a78206064c0988f84833f)) (q (ReplayFast.packedGroup 5 0x289419092250dd20e2433981a51fe9004600886db01ba28dc37483191f0100461978329144a28dc0e380f514d5001e17686db000e459c1b6832f1ffa1ba408f8349016e01ec05f8109012a014a003c0a30006001c0a081ac800f001c06e800302822fba003c00307064dc40a08c80800b02c408f80ad071604ac1d0836f019a01e405180ab00c5000e00180dd000e001404d8074801b04040838daa800f000c0ae800709b500160028007800602c404a800d2812182c003811d06061a5483e801e800b000c002800f81020482002c0130022152c00c80030c1602c404d80e3241e00740ae800707ba0374101800f062a001200cc1390005004600383dd000600740ae810f0aca05dc09c8a7a800f000c058809b055d000e008800302e6006404e80070036016405d86930246368c84c8028803702dc26d832b02ca07e4374801a800f4a4c8d7908d00060064071815902460fac02785c70c86001c0ba90a9027e07240ff401181ae004494991af02d50046001813b0021006e07981970206063a008c0230006006c05d803f004a02dc26d8019213201ac1eb85cb02be4c2c0d7804101ca00448c7401b80460084025801a8043008400180190056368c014402b8006066a014c0b7027a0132012c00300320094014802183ee07c401040298356064c0818e48804b00940da81931b490096723819d1b4d008601181fb004207f2011c003003204cc01180df032604c471f4023800600640b0808b016e0312010c03f0037000c0a5809d003201248e286931df100660018019003603b40b0401b803600e40949413004202040cd8837012d008600d80390252504c00c80b7019a03840fc807d02c603941cd810b011d006e00c8059008a02ec09494128033006405b942907d5006600c91bb252646b200cc0b70365003e1988202800b43442b2800502ee29ec51c835d03310016524810f0a164852001c003002e001402b801a800b000c00b80b1017e001400784db0032010c052401989b61b6c013400f800a000c05880ab001e009434c4005800a006200ec083015e00a200cc01709b61b6c058929301fe000c08680b100a5003e0018017016202fc0a9801b1141000e8d8800f017e00fc04980170056000c061808702ce037467180d9275e019400c91a10039003e00b802b000604340b880d702ce02c4007869308e207c418780d900330194011400f89b61b6c0074003821a02c4015801700aa00840b880d70005003e0078197031600f2007cf8d03823ef2001c0bf016205c40b3800f017e06a40b380b101b2000c09b810b02020062007c1a90622003c8fa93eb0122000c08080d9026e) (q (ReplayFast.packedGroup 4 0x340a382a700ba030c22f4009821a001400b84db0162001c36d8012800f059c04a80d900ca02b40c8834119c6001c0028003002204b4004807f001e02fc3a0803b014e032a007c0ad19c600140018009050e004426d812d01ba46bc37480c68013000c00880ad01b201940c88ce3000a001c07380bd01f619243a04007800e02b46714007812a02748d8809d02e205b405f80890136001426d80ad01ba064437486db06920d0474e8f811d863f2c08c8007086606344398fad045616bc85e40079f023a740fb81f11eaa0b647788f1907360ae41748b66800b003c0038005016202fc001810501f20e2c0aa815102ce0bb40438001005e02b4970853d024a4fd42c68595016a00241ec80a48027009c01b4007801e004c1c480050162000c0cf80dd0dd2001c0e6810500e2168c0b3803680270e2400280b1000602d416485ed207a4882007c0170009001e00780070515003e007828a800b04ec00280950023000c01a4005800a18d4002907d01750016199817d002202740018005016a17b4989878d008d0016199800480231ba4194913502fa05ec1b7830722ce011a007c0a30062003c0518a7306d6153c0088a25065e0db48b38ffd146e0d2406881991dd629aa008c003028e027c0d7854f00660c6406e8a36800f000c00386db0022) (ReplayFast.packedGroup 1 0x1000a000c05681488003001400b84db0db602c40018009016a16540648015024e0b240008007017e014c07f93330016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30902 : (runProg 6 (evenMask 217) (s30902,get4 s30902 0) p30902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h40 h60 h63 h64 h76 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s30902 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4808,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u40 Z1825 40),Z5698,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2660,Z6864,Z2660,Z2660⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3990,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1211,(R Z4892 u107 107),Z1211,Z1211⟩,⟨Z1993,(R Z5833 u103 103),Z1993,Z1993⟩,⟨Z2847,(R Z7227 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),Z4414,(R u40 (R u16 Z368 16) 40),(R u40 (R u16 Z368 16) 40)⟩,⟨Z1396,(R Z5513 u103 103),Z1396,Z1396⟩,⟨Z2214,Z6280,Z2214,Z2214⟩,⟨(R u60 Z3068 60),Z7595,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z4574,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u29 Z1564 29),Z5603,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6648,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3427,(R Z7732 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,Z4828,Z1108,Z1108⟩,⟨Z1848,(R (R Z5726 u103 103) u107 107),Z1848,Z1848⟩,⟨Z2748,Z6956,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z221 65),Z4024,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z5438,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z2044 40),(R Z5984 u88 88),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u113 Z2921 113),(R Z7331 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4475,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1440,Z5533,Z1440,Z1440⟩,⟨(R (R Z2289 u107 107) u124 124),Z6408,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨Z3198,(R Z7639 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4614,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5625 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R Z6712 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3498,Z7757,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1147 u88 88),Z4847,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z1879 45),Z5757,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2775,Z6994,Z2775,Z2775⟩⟩,⟨⟨Z286,Z4326,Z286,Z286⟩,⟨Z1329,Z5460,Z1329,Z1329⟩,⟨Z2136,Z6080,Z2136,Z2136⟩,⟨Z2989,Z7395,Z2989,Z2989⟩⟩,⟨⟨Z505,(R Z4521 u103 103),Z505,Z505⟩,⟨(R u93 Z1484 93),(R Z5553 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),(R Z6480 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7675 u88 88),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4651 u107 107),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1723,Z5654,Z1723,Z1723⟩,⟨(R u113 Z2551 113),Z6796,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3564,Z7788,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1173,Z4869,Z1173,Z1173⟩,⟨Z1957,(R Z5796 u107 107),Z1957,Z1957⟩,⟨(R u63 Z2802 63),(R Z7033 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4378,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1358,(R Z5483 u103 103),Z1358,Z1358⟩,⟨Z2178,Z6180,Z2178,Z2178⟩,⟨(R u63 Z3016 63),Z7534,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4540,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1505 29),Z5577,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6552,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3341,(R Z7696 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z979,Z4696,Z979,Z979⟩,⟨Z1774,(R Z5674 u107 107),Z1774,Z1774⟩,⟨(R u49 Z2589 49),Z6839,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3615,Z7835,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1050 29),Z4814,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u40 Z1829 40),Z5710,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u84 Z2670 84),Z6875,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z4002,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1221,Z5418,Z1221,Z1221⟩,⟨(R u40 Z2032 40),Z5843,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u40 Z2856 40),Z7239,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u40 Z372 40),Z4432,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1407,Z5517,Z1407,Z1407⟩,⟨Z2244,Z6352,Z2244,Z2244⟩,⟨(R (R u60 Z3075 60) u64 64),Z7616,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4584,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1581 93),(R Z5609 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z6664,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3455,Z7737,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1117,(R Z4832 u107 107),Z1117,Z1117⟩,⟨Z1858,(R Z5732 u107 107),Z1858,Z1858⟩,⟨Z2753,(R Z6975 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R Z244 u77 77),Z4030,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1299 93),Z5444,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u40 Z2048 40),Z6004,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2946,(R Z7340 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z459,(R Z4491 u107 107),Z459,Z459⟩,⟨(R u76 Z1445 76),Z5537,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2313 109),Z6428,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3208,(R Z7648 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4624 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5630 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),Z6726,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3506,(R Z7765 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1153,Z4852,Z1153,Z1153⟩,⟨Z1894,(R Z5766 u103 103),Z1894,Z1894⟩,⟨Z2780,Z7003,Z2780,Z2780⟩⟩,⟨⟨(R Z295 u78 78),Z4336,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1337,(R Z5467 u107 107),Z1337,Z1337⟩,⟨Z2151,Z6096,Z2151,Z2151⟩,⟨(R Z2994 u124 124),(R Z7502 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z532,Z4526,Z532,Z532⟩,⟨(R u93 Z1489 93),(R Z5559 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6496,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3316 u124 124),(R Z7680 u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z934,Z4659,Z934,Z934⟩,⟨Z1735,Z5658,Z1735,Z1735⟩,⟨(R u113 Z2555 113),Z6808,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3574,Z7794,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,Z4874,Z1193,Z1193⟩,⟨Z1969,(R Z5803 u107 107),Z1969,Z1969⟩,⟨Z2817,(R Z7106 u64 64),Z2817,Z2817⟩⟩,⟨⟨Z353,Z4384,Z353,Z353⟩,⟨Z1368,Z5489,Z1368,Z1368⟩,⟨Z2185,Z6212,Z2185,Z2185⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),Z7558,(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z601 76),Z4554,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1509 29),Z5588,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6568 u64 64),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3355,Z7703,Z3355,Z3355⟩⟩,⟨⟨(R u84 Z1018 84),Z4714,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1812 u103 103) u107 107),(R Z5680 u103 103),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u113 Z2603 113),Z6844,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3632,Z7844,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R Z4818 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,Z5715,Z1833,Z1833⟩,⟨(R u49 Z2682 49),Z6879,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4008,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z1226 u20 20),(R Z5425 u107 107),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u40 Z2036 40),(R Z5858 u107 107),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2871,Z7251,Z2871,Z2871⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4450,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1411,Z5523,Z1411,Z1411⟩,⟨Z2253,Z6376,Z2253,Z2253⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7628,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4596,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5613,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2510 113),Z6680,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3471,Z7748,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1131,Z4838,Z1131,Z1131⟩,⟨(R Z1865 u104 104),(R Z5738 u107 107),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2764,(R (R Z6981 u64 64) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u14 Z262 14),Z4035,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1310,(R Z5448 u107 107),Z1310,Z1310⟩,⟨(R u40 Z2053 40),Z6020,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u60 Z2958 60),Z7360,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u14 Z477 14),Z4496,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R Z5543 u103 103),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2318 109),Z6444,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7654 u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z901,(R Z4631 u103 103),Z901,Z901⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5636,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),Z6753,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3536,Z7777,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3826,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1160,Z4857,Z1160,Z1160⟩,⟨Z1924,(R Z5775 u107 107),Z1924,Z1924⟩,⟨Z2784,Z7016,Z2784,Z2784⟩⟩,⟨⟨(R Z299 u78 78),Z4351,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1347,(R Z5473 u103 103),Z1347,Z1347⟩,⟨Z2159,Z6120,Z2159,Z2159⟩,⟨(R Z2998 u124 124),(R Z7507 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4531 u107 107),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u93 Z1495 93),(R Z5564 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z6516,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3320,(R Z7685 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z957 u20 20),(R Z4676 u107 107),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1756,(R Z5664 u103 103),Z1756,Z1756⟩,⟨Z2574,(R Z6823 u88 88),Z2574,Z2574⟩,⟨Z3585,Z7821,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1197 u88 88),(R Z4879 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1973 u104 104),(R (R Z5817 u103 103) u107 107),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2836 u103 103),Z7134,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4399 u107 107),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1377,(R Z5495 u107 107),Z1377,Z1377⟩,⟨Z2191,Z6240,Z2191,Z2191⟩,⟨(R u60 Z3054 60),(R Z7566 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4559 u103 103),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1530 93),Z5593,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6588,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3368,Z7716,Z3368,Z3368⟩⟩,⟨⟨(R u84 Z1025 84),Z4800,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5685 u103 103),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u113 Z2613 113),Z6849,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3641,(R Z7848 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1096,Z4822,Z1096,Z1096⟩,⟨(R u40 Z1837 40),Z5720,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2731,(R Z6889 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u84 Z186 84),(R Z4019 u103 103),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u29 Z1260 29),Z5434,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u40 Z2040 40),Z5964,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7289 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z408 1),Z4462,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1417 60),Z5527,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2279,Z6392,Z2279,Z2279⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7632 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4604,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u16 Z1620 16),(R Z5619 u107 107),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2514 113),Z6696,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3491,(R Z7753 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1142 u88 88),Z4842,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1869 u104 104),Z5745,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2771,Z6989,Z2771,Z2771⟩⟩,⟨⟨Z276,Z4044,Z276,Z276⟩,⟨Z1321,(R Z5456 u103 103),Z1321,Z1321⟩,⟨(R u45 Z2084 45),Z6052,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2965,Z7386,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z489 76),Z4516,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1473 29),Z5547,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),(R Z6460 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3305,(R Z7668 u88 88),Z3305,Z3305⟩⟩,⟨⟨(R Z907 u20 20),(R Z4636 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5643,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),Z6759,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3546,Z7782,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3858,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1169,Z4863,Z1169,Z1169⟩,⟨(R u40 Z1937 40),(R (R Z5790 u103 103) u107 107),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u63 Z2792 63),Z7025,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R Z321 u15 15),Z4362,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1354,Z5477,Z1354,Z1354⟩,⟨Z2166,Z6136,Z2166,Z2166⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7511 u64 64) u88 88),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u76 Z546 76),Z4535,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1501 29),Z5570,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),(R Z6532 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3333,Z7690,Z3333,Z3333⟩⟩,⟨⟨(R u84 Z967 84),(R Z4688 u107 107),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1762,Z5668,Z1762,Z1762⟩,⟨(R u49 Z2578 49),Z6829,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3595,(R Z7831 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,⟨Z1204,Z4885,Z1204,Z1204⟩,⟨(R u40 Z1978 40),(R (R Z5824 u103 103) u107 107),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2840,Z7165,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z364 16),Z4404,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1384,Z5509,Z1384,Z1384⟩,⟨Z2204,Z6260,Z2204,Z2204⟩,⟨(R u60 Z3061 60),Z7586,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4567 u107 107),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1553,Z5599,Z1553,Z1553⟩,⟨(R (R Z2483 u80 80) u104 104),Z6632,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3408,Z7728,Z3408,Z3408⟩⟩,⟨⟨(R u84 Z1035 84),Z4804,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1821,Z5691,Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z6853,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4809,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1826,Z5700,Z1826,Z1826⟩,⟨(R u84 Z2661 84),(R Z6868 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3992,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1215,Z4894,Z1215,Z1215⟩,⟨Z1996,(R Z5838 u107 107),Z1996,Z1996⟩,⟨(R u40 Z2850 40),(R Z7229 u88 88),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u40 Z369 40),Z4415,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1400,Z5514,Z1400,Z1400⟩,⟨Z2215,Z6284,Z2215,Z2215⟩,⟨(R u60 Z3072 60),Z7598,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z4575,(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5604,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2490 49),(R Z6652 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3451,Z7734,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1111,Z4829,Z1111,Z1111⟩,⟨Z1852,(R Z5727 u103 103),Z1852,Z1852⟩,⟨Z2749,(R Z6971 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z226 65),(R Z4026 u107 107),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),Z5439,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 Z2045 40),Z5988,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u113 Z2927 113),(R Z7334 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4476,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1441 84),(R Z5534 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2299 45),Z6412,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3205,(R Z7641 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4615,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1654 u88 88),(R (R Z5626 u103 103) u107 107),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2519 113),(R Z6719 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3500,Z7760,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3803,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,Z4849,Z1148,Z1148⟩,⟨(R u45 Z1880 45),(R (R Z5762 u103 103) u107 107),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2776,Z6998,Z2776,Z2776⟩⟩,⟨⟨Z289,Z4330,Z289,Z289⟩,⟨Z1330,Z5464,Z1330,Z1330⟩,⟨Z2140,Z6084,Z2140,Z2140⟩,⟨Z2990,(R Z7397 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R Z510 u78 78),(R Z4522 u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1485 93),Z5554,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6484 u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7676 u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4652 u107 107),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1725,(R Z5655 u103 103),Z1725,Z1725⟩,⟨(R u113 Z2552 113),Z6797,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3566,Z7789,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1174,(R Z4870 u107 107),Z1174,Z1174⟩,⟨Z1960,Z5797,Z1960,Z1960⟩,⟨(R u63 Z2805 63),(R Z7035 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4379,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1359,(R Z5484 u103 103),Z1359,Z1359⟩,⟨Z2182,Z6184,Z2182,Z2182⟩,⟨(R u63 Z3018 63),Z7547,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u76 Z595 76),Z4546,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5579,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2393 45),Z6556,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3351,Z7698,Z3351,Z3351⟩⟩,⟨⟨Z980,Z4702,Z980,Z980⟩,⟨Z1787,Z5675,Z1787,Z1787⟩,⟨(R u49 Z2590 49),Z6841,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3616,(R Z7839 u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1056 29),Z4815,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u40 Z1830 40),(R Z5711 u107 107),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u84 Z2673 84),Z6876,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u76 Z176 76),Z4004,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1222 u20 20),Z5420,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u40 Z2033 40),Z5845,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u40 Z2859 40),Z7242,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),Z4434,(R u40 (R u16 Z373 16) 40),(R u40 (R u16 Z373 16) 40)⟩,⟨Z1408,Z5519,Z1408,Z1408⟩,⟨(R u60 Z2245 60),(R Z6356 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7618,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u79 Z767 79),(R Z4591 u103 103),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5610,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2507 113),Z6668,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3456,Z7738,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1119,Z4833,Z1119,Z1119⟩,⟨Z1859,Z5733,Z1859,Z1859⟩,⟨Z2754,(R Z6977 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z247,Z4031,Z247,Z247⟩,⟨Z1304,Z5445,Z1304,Z1304⟩,⟨(R u40 Z2049 40),Z6008,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u60 Z2949 60),(R Z7341 u88 88),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4492 u107 107),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5538,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 Z2314 109),Z6432,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3209,(R Z7649 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4626 u103 103) u107 107),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5632 u107 107),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),Z6729,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3527,Z7766,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1154,(R Z4853 u107 107),Z1154,Z1154⟩,⟨(R u109 Z1905 109),Z5770,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2781,Z7004,Z2781,Z2781⟩⟩,⟨⟨Z296,(R Z4338 u103 103),Z296,Z296⟩,⟨Z1341,Z5468,Z1341,Z1341⟩,⟨Z2156,(R Z6100 u64 64),Z2156,Z2156⟩,⟨(R Z2995 u124 124),(R Z7503 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4527,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u93 Z1490 93),(R (R Z5560 u103 103) u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z6500,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3317,(R (R Z7681 u64 64) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z936,Z4666,Z936,Z936⟩,⟨Z1736,Z5659,Z1736,Z1736⟩,⟨(R u113 Z2556 113),Z6809,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3575,(R Z7796 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1194,(R Z4876 u103 103),Z1194,Z1194⟩,⟨Z1970,(R Z5805 u107 107),Z1970,Z1970⟩,⟨Z2820,(R Z7116 u88 88),Z2820,Z2820⟩⟩,⟨⟨Z354,(R Z4390 u103 103),Z354,Z354⟩,⟨Z1369,Z5490,Z1369,Z1369⟩,⟨Z2186,Z6220,Z2186,Z2186⟩,⟨(R (R Z3049 u107 107) u124 124),Z7559,(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨(R u76 Z605 76),Z4555,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5590 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2435,Z6576,Z2435,Z2435⟩,⟨Z3357,(R Z7704 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u84 Z1019 84),Z4715,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z5681 u103 103) u107 107),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u113 Z2604 113),Z6845,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3633,(R Z7845 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),Z4819,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,(R Z5717 u103 103),Z1834,Z1834⟩,⟨(R Z2705 u61 61),(R Z6880 u64 64),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u76 Z182 76),Z4012,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1227 u20 20),Z5426,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u40 Z2037 40),Z5864,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2877,Z7278,Z2877,Z2877⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4451,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1412,(R Z5524 u103 103),Z1412,Z1412⟩,⟨(R u60 Z2254 60),Z6380,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7629 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R Z4599 u107 107),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨Z1606,Z5615,Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z6684,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3472,Z7749,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3769,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1138,Z4839,Z1138,Z1138⟩,⟨(R Z1866 u104 104),(R Z5739 u107 107),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2768,Z6983,Z2768,Z2768⟩⟩,⟨⟨Z263,Z4036,Z263,Z263⟩,⟨Z1311,Z5449,Z1311,Z1311⟩,⟨(R u40 Z2055 40),Z6024,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u60 Z2959 60),Z7364,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u14 Z478 14),Z4506,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5544,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u109 Z2319 109),(R Z6448 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7655 u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4632 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5638 u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),Z6754,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3538,Z7778,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1161,Z4859,Z1161,Z1161⟩,⟨(R u40 Z1925 40),Z5781,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2785,Z7017,Z2785,Z2785⟩⟩,⟨⟨Z300,Z4352,Z300,Z300⟩,⟨Z1348,Z5474,Z1348,Z1348⟩,⟨Z2161,(R Z6124 u88 88),Z2161,Z2161⟩,⟨Z2999,(R Z7508 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z541 76),(R Z4532 u107 107),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1497 93),(R Z5566 u107 107),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),Z6520,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3325,(R (R Z7686 u64 64) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z958 u20 20),(R Z4679 u107 107),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1759,Z5665,Z1759,Z1759⟩,⟨Z2575,(R Z6825 u88 88),Z2575,Z2575⟩,⟨Z3589,Z7825,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1198 u88 88),(R Z4881 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1974 u104 104),(R Z5819 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7140,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u16 Z361 16),Z4401,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1380,(R Z5497 u107 107),Z1380,Z1380⟩,⟨Z2197,Z6244,Z2197,Z2197⟩,⟨(R u60 Z3055 60),(R Z7569 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4560 u103 103),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1531 93),Z5594,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2467,Z6592,Z2467,Z2467⟩,⟨Z3370,Z7720,Z3370,Z3370⟩⟩,⟨⟨(R u84 Z1029 84),Z4801,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1818,(R Z5687 u107 107),Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z6850,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3642,Z7849,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1098,Z4824,Z1098,Z1098⟩,⟨Z1838,Z5721,Z1838,Z1838⟩,⟨Z2734,(R Z6905 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4020 u103 103),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u29 Z1266 29),(R Z5435 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u40 Z2041 40),Z5968,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7290,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z429 u13 13),Z4470,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u60 Z1420 60),Z5528,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u76 Z2281 76),Z6396,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7633 u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z797 16),Z4606,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u16 Z1623 16),Z5620,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2515 113),(R Z6700 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3493,Z7754,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1143 u88 88),(R Z4843 u107 107),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1870 u104 104),(R Z5753 u103 103),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2772,Z6990,Z2772,Z2772⟩⟩,⟨⟨Z277,Z4314,Z277,Z277⟩,⟨Z1322,Z5457,Z1322,Z1322⟩,⟨(R u109 Z2115 109),Z6060,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2966,(R Z7387 u64 64),Z2966,Z2966⟩⟩,⟨⟨(R u76 Z499 76),Z4518,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1474 29),Z5549,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2325 109),(R Z6468 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3306,(R Z7671 u88 88),Z3306,Z3306⟩⟩,⟨⟨Z908,(R Z4642 u103 103),Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5645,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z6760,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3547,Z7784,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3860,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1170,Z4864,Z1170,Z1170⟩,⟨(R u40 Z1940 40),(R Z5791 u103 103),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u63 Z2795 63),Z7028,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z322 u15 15),Z4364,(R Z322 u15 15),(R Z322 u15 15)⟩,⟨Z1355,Z5479,Z1355,Z1355⟩,⟨Z2175,Z6148,Z2175,Z2175⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7517,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4536,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1502 29),(R Z5572 u107 107),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),Z6536,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3335,Z7691,Z3335,Z3335⟩⟩,⟨⟨(R u84 Z969 84),Z4693,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1763,Z5670,Z1763,Z1763⟩,⟨(R u49 Z2579 49),Z6830,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3596,(R Z7832 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3885,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1205,Z4887,Z1205,Z1205⟩,⟨(R u40 Z1983 40),(R (R Z5826 u103 103) u107 107),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u40 Z2843 40),(R Z7169 u64 64),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z365,Z4406,Z365,Z365⟩,⟨Z1385,Z5510,Z1385,Z1385⟩,⟨Z2209,Z6268,Z2209,Z2209⟩,⟨(R u60 Z3062 60),Z7588,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4568 u107 107),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1554 29),(R Z5600 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2484 u80 80),Z6636,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3413,(R Z7729 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R Z4805 u103 103),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1822,(R Z5693 u107 107),Z1822,Z1822⟩,⟨Z2628,Z6854,Z2628,Z2628⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1042,Z4811,Z1042,Z1042⟩,⟨Z1827,Z5708,Z1827,Z1827⟩,⟨(R u84 Z2664 84),Z6869,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3994,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1216,Z4896,Z1216,Z1216⟩,⟨Z2003,(R Z5839 u107 107),Z2003,Z2003⟩,⟨(R u40 Z2852 40),(R Z7235 u88 88),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u16 Z370 16),Z4422,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1403,(R Z5515 u107 107),Z1403,Z1403⟩,⟨Z2242,Z6288,Z2242,Z2242⟩,⟨(R (R u60 Z3073 60) u64 64),Z7600,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4576,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5606,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2491 49),Z6656,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3452,Z7735,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3737,Z35,Z35⟩,⟨Z1114,(R Z4830 u103 103),Z1114,Z1114⟩,⟨Z1853,(R Z5728 u103 103),Z1853,Z1853⟩,⟨Z2750,(R Z6972 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),(R Z4027 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),Z5441,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 Z2046 40),Z5992,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u113 Z2928 113),(R Z7336 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4483 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1442 76),Z5535,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2306 45),Z6416,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3206,(R Z7643 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4616,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1655 u80 80),(R Z5627 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2521 113),Z6722,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3503,Z7761,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1149,Z4850,Z1149,Z1149⟩,⟨(R u45 Z1885 45),(R Z5763 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2778,Z6999,Z2778,Z2778⟩⟩,⟨⟨Z292,Z4331,Z292,Z292⟩,⟨Z1331,(R Z5465 u103 103),Z1331,Z1331⟩,⟨Z2146,Z6088,Z2146,Z2146⟩,⟨Z2991,(R Z7489 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z512,(R Z4523 u103 103),Z512,Z512⟩,⟨(R u93 Z1486 93),Z5555,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),(R Z6488 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3314 u127 127),(R Z7678 u88 88),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z926,Z4655,Z926,Z926⟩,⟨Z1733,Z5656,Z1733,Z1733⟩,⟨(R u113 Z2553 113),Z6802,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3570,(R Z7790 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1186,Z4871,Z1186,Z1186⟩,⟨Z1967,Z5800,Z1967,Z1967⟩,⟨(R u63 Z2807 63),(R Z7036 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4380,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1360,(R Z5486 u103 103),Z1360,Z1360⟩,⟨Z2183,(R Z6188 u88 88),Z2183,Z2183⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z7552,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4547,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1507 29),Z5582,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6560,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3352,Z7699,Z3352,Z3352⟩⟩,⟨⟨Z988,Z4703,Z988,Z988⟩,⟨Z1788,Z5676,Z1788,Z1788⟩,⟨(R u49 Z2591 49),Z6842,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3619,Z7840,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),Z4816,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1831 40),Z5712,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2675 u124 124),(R Z6877 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u76 Z178 76),Z4006,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1223 u20 20),Z5421,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u40 Z2034 40),(R Z5853 u107 107),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R Z2862 u64 64),Z7245,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z380,Z4442,Z380,Z380⟩,⟨Z1409,Z5521,Z1409,Z1409⟩,⟨(R u60 Z2248 60),Z6364,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7625,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4592 u103 103),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1590 93),(R Z5611 u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),(R Z6672 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3458,Z7739,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1120,Z4834,Z1120,Z1120⟩,⟨Z1860,Z5734,Z1860,Z1860⟩,⟨Z2757,(R Z6979 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u14 Z255 14),Z4032,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1307,(R Z5446 u103 103),Z1307,Z1307⟩,⟨(R u40 Z2050 40),Z6012,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2953,(R (R Z7342 u64 64) u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u14 Z466 14),Z4494,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u84 Z1450 84),Z5540,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2315 109),Z6436,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7650 u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4627 u103 103) u107 107),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1659,Z5633,Z1659,Z1659⟩,⟨(R u49 Z2525 49),(R Z6736 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3528,(R Z7768 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,⟨Z1155,Z4854,Z1155,Z1155⟩,⟨(R u109 Z1906 109),Z5772,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2782,Z7006,Z2782,Z2782⟩⟩,⟨⟨(R Z297 u78 78),(R Z4340 u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1342,Z5469,Z1342,Z1342⟩,⟨Z2157,Z6108,Z2157,Z2157⟩,⟨(R Z2996 u124 124),(R Z7505 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4528,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u93 Z1492 93),(R Z5561 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6508,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3318,(R Z7683 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z953,Z4667,Z953,Z953⟩,⟨Z1737,Z5661,Z1737,Z1737⟩,⟨(R u113 Z2557 113),(R Z6819 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3578,Z7818,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1195 u88 88),(R (R Z4877 u103 103) u107 107),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1971 u104 104),Z5807,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7117 u64 64) u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4391 u103 103),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1374,Z5492,Z1374,Z1374⟩,⟨Z2187,Z6228,Z2187,Z2187⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R Z7560 u64 64),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4556,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1527 93),Z5591,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u40 (R u16 Z2444 16) 40),Z6580,(R u40 (R u16 Z2444 16) 40),(R u40 (R u16 Z2444 16) 40)⟩,⟨Z3359,Z7712,Z3359,Z3359⟩⟩,⟨⟨(R u84 Z1023 84),Z4716,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1814 u103 103),(R Z5682 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2605 113),Z6846,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3635,Z7846,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),(R Z4820 u107 107),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1835 40),Z5718,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2708 113),(R Z6882 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4015,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1254,Z5427,Z1254,Z1254⟩,⟨(R u40 Z2038 40),Z5956,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7281,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4452,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1413,Z5525,Z1413,Z1413⟩,⟨(R u60 Z2256 60),Z6384,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3158,Z7630,Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4602,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u16 Z1612 16),(R Z5617 u103 103),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2512 113),(R Z6688 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3488,Z7750,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,Z4840,Z1140,Z1140⟩,⟨(R Z1867 u104 104),(R Z5741 u107 107),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2769,Z6986,Z2769,Z2769⟩⟩,⟨⟨(R u14 Z264 14),Z4042,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1315,Z5454,Z1315,Z1315⟩,⟨(R u40 Z2056 40),(R Z6028 u64 64),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u60 Z2961 60),Z7377,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z483 u12 12),Z4507,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1469 29),(R Z5545 u107 107),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),(R Z6452 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7657 u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4634 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5639 u107 107),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),Z6755,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3540,Z7780,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3837,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1165,(R Z4860 u103 103),Z1165,Z1165⟩,⟨(R u40 Z1928 40),Z5784,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2786,Z7019,Z2786,Z2786⟩⟩,⟨⟨Z310,Z4354,Z310,Z310⟩,⟨Z1349,(R Z5475 u107 107),Z1349,Z1349⟩,⟨Z2164,Z6128,Z2164,Z2164⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7509 u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4533,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5567,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2358 109),Z6524,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3327,(R (R Z7687 u64 64) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R Z959 u20 20),(R Z4686 u107 107),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1760,(R Z5666 u107 107),Z1760,Z1760⟩,⟨(R u49 Z2576 49),(R Z6827 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3591,Z7828,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1199 u88 88),(R Z4883 u107 107),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1975,(R Z5821 u103 103),Z1975,Z1975⟩,⟨(R (R Z2838 u103 103) u127 127),Z7143,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),Z4402,(R u40 (R u16 Z362 16) 40),(R u40 (R u16 Z362 16) 40)⟩,⟨Z1382,Z5499,Z1382,Z1382⟩,⟨Z2198,Z6252,Z2198,Z2198⟩,⟨(R u60 Z3056 60),(R (R Z7577 u64 64) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4563,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1533 93),Z5596,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2473,Z6596,Z2473,Z2473⟩,⟨Z3382,Z7721,Z3382,Z3382⟩⟩,⟨⟨(R u84 Z1030 84),Z4802,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u40 Z1819 40),Z5688,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2615 113),Z6851,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3644,(R Z7851 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3725,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1099,Z4826,Z1099,Z1099⟩,⟨Z1846,Z5723,Z1846,Z1846⟩,⟨Z2742,Z6950,Z2742,Z2742⟩⟩,⟨⟨Z194,Z4022,Z194,Z194⟩,⟨(R u29 Z1267 29),Z5436,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u40 Z2042 40),Z5976,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u49 Z2895 49),(R Z7292 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4471,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1426 60),Z5530,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u76 Z2283 76),(R Z6400 u64 64),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R Z3183 u61 61),(R Z7634 u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u16 (R (R Z802 u12 12) u15 15) 16),Z4607,(R u16 (R (R Z802 u12 12) u15 15) 16),(R u16 (R (R Z802 u12 12) u15 15) 16)⟩,⟨(R Z1628 u64 64),Z5621,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2516 113),Z6704,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3495,Z7755,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1144 u88 88),Z4844,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1871,Z5754,Z1871,Z1871⟩,⟨Z2773,(R Z6991 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z283,Z4318,Z283,Z283⟩,⟨Z1323,(R Z5458 u107 107),Z1323,Z1323⟩,⟨(R u109 Z2116 109),Z6064,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2978,Z7390,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z500 76),Z4519,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1477 29),(R Z5551 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6472 u88 88),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3310,(R Z7673 u88 88),Z3310,Z3310⟩⟩,⟨⟨(R u84 Z920 84),(R Z4643 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5648,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z6761,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3548,Z7785,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1171,Z4866,Z1171,Z1171⟩,⟨Z1949,(R Z5792 u103 103),Z1949,Z1949⟩,⟨(R u63 Z2796 63),Z7029,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4370,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1356,(R Z5481 u103 103),Z1356,Z1356⟩,⟨Z2176,Z6156,Z2176,Z2176⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7522,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4538,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5573 u107 107),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2382,Z6544,Z2382,Z2382⟩,⟨Z3337,Z7694,Z3337,Z3337⟩⟩,⟨⟨(R u84 Z970 84),Z4694,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1765,(R Z5672 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z6833,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3613,Z7833,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3886,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1209,(R Z4889 u107 107),Z1209,Z1209⟩,⟨(R u40 Z1984 40),(R Z5828 u103 103),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2844,(R Z7172 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u40 Z366 40),Z4407,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1394,Z5511,Z1394,Z1394⟩,⟨Z2210,Z6272,Z2210,Z2210⟩,⟨(R u60 Z3066 60),Z7590,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4571,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1555 29),Z5601,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6640,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3417,Z7730,Z3417,Z3417⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4806,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u40 Z1823 40),(R Z5694 u107 107),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u60 Z2645 60),(R Z6855 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),Z4813,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,(R Z5709 u103 103),Z1828,Z1828⟩,⟨(R u84 Z2667 84),Z6872,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u76 Z172 76),Z3998,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1217,Z4899,Z1217,Z1217⟩,⟨(R u40 Z2031 40),(R Z5841 u107 107),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2853,Z7238,Z2853,Z2853⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),Z4426,(R u40 (R u16 Z371 16) 40),(R u40 (R u16 Z371 16) 40)⟩,⟨Z1406,Z5516,Z1406,Z1406⟩,⟨Z2243,(R Z6292 u64 64),Z2243,Z2243⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7604 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z4583,(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R u93 Z1580 93),Z5608,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),Z6660,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3454,Z7736,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1116,Z4831,Z1116,Z1116⟩,⟨Z1854,(R Z5730 u103 103),Z1854,Z1854⟩,⟨Z2752,(R Z6973 u88 88),Z2752,Z2752⟩⟩,⟨⟨(R u65 Z233 65),(R Z4028 u107 107),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),Z5443,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 Z2047 40),Z5996,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u113 Z2933 113),(R Z7339 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4490 u107 107),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u84 Z1444 84),(R Z5536 u107 107),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6424,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3207,(R Z7645 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4623 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5628 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2522,Z6724,Z2522,Z2522⟩,⟨Z3505,(R Z7762 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1152,(R Z4851 u103 103),Z1152,Z1152⟩,⟨(R u45 Z1886 45),(R Z5764 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2779,Z7002,Z2779,Z2779⟩⟩,⟨⟨(R Z294 u78 78),Z4334,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1333,Z5466,Z1333,Z1333⟩,⟨Z2150,Z6092,Z2150,Z2150⟩,⟨(R Z2993 u124 124),(R Z7501 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z528,(R Z4524 u103 103),Z528,Z528⟩,⟨(R u93 Z1488 93),Z5557,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),(R (R Z6492 u64 64) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7679 u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z927,Z4656,Z927,Z927⟩,⟨Z1734,(R Z5657 u107 107),Z1734,Z1734⟩,⟨(R u113 Z2554 113),Z6804,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3572,Z7792,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1187,Z4872,Z1187,Z1187⟩,⟨Z1968,(R Z5802 u107 107),Z1968,Z1968⟩,⟨Z2810,(R Z7083 u88 88),Z2810,Z2810⟩⟩,⟨⟨(R Z349 u103 103),Z4382,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1362,(R Z5488 u107 107),Z1362,Z1362⟩,⟨Z2184,Z6196,Z2184,Z2184⟩,⟨(R (R Z3047 u124 124) u127 127),Z7555,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4548,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5587,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6564,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3353,Z7700,Z3353,Z3353⟩⟩,⟨⟨(R u84 Z1017 84),Z4704,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1789,Z5678,Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z6843,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3620,(R Z7842 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),Z4817,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,Z5713,Z1832,Z1832⟩,⟨Z2681,Z6878,Z2681,Z2681⟩⟩,⟨⟨(R u84 Z179 84),Z4007,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1224 u20 20),Z5424,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u40 Z2035 40),(R Z5855 u107 107),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2868,Z7248,Z2868,Z2868⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4446 u107 107),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1410,Z5522,Z1410,Z1410⟩,⟨(R u60 Z2250 60),Z6368,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7626 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4595,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5612,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2509 113),Z6676,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3470,(R Z7740 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,Z4836,Z1127,Z1127⟩,⟨Z1864,Z5736,Z1864,Z1864⟩,⟨Z2763,(R Z6980 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u14 Z261 14),Z4034,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1309,Z5447,Z1309,Z1309⟩,⟨(R u40 Z2051 40),Z6016,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2956,Z7356,Z2956,Z2956⟩⟩,⟨⟨(R u14 Z476 14),Z4495,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u76 Z1451 76),Z5542,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2316 109),Z6440,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7653 u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z883,(R (R Z4628 u103 103) u107 107),Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5634,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),Z6746,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3531,Z7776,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,⟨Z1158,Z4855,Z1158,Z1158⟩,⟨(R Z1920 u103 103),(R Z5774 u107 107),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2783,Z7007,Z2783,Z2783⟩⟩,⟨⟨(R Z298 u78 78),Z4350,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1343,Z5471,Z1343,Z1343⟩,⟨Z2158,Z6116,Z2158,Z2158⟩,⟨Z2997,(R Z7506 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z536 u12 12),(R Z4530 u107 107),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1493 93),(R Z5562 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6512,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3319,(R (R Z7684 u64 64) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z954,(R Z4675 u107 107),Z954,Z954⟩,⟨Z1749,Z5663,Z1749,Z1749⟩,⟨(R u113 Z2558 113),(R Z6820 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3581,Z7820,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1196 u88 88),(R Z4878 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1972 u104 104),Z5809,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2835 u127 127),Z7126,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z359,Z4395,Z359,Z359⟩,⟨Z1375,(R Z5494 u107 107),Z1375,Z1375⟩,⟨Z2188,(R Z6232 u64 64),Z2188,Z2188⟩,⟨(R (R Z3051 u107 107) u127 127),(R Z7563 u64 64),(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4558 u103 103),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1528 93),(R Z5592 u107 107),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u40 (R u16 Z2450 16) 40),Z6584,(R u40 (R u16 Z2450 16) 40),(R u40 (R u16 Z2450 16) 40)⟩,⟨Z3365,Z7715,Z3365,Z3365⟩⟩,⟨⟨(R u84 Z1024 84),Z4799,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1815 u107 107),(R Z5683 u103 103),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u113 Z2612 113),(R Z6847 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3639,(R Z7847 u64 64),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,Z4821,Z1095,Z1095⟩,⟨(R u40 Z1836 40),(R Z5719 u107 107),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2720 113),(R Z6883 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z185 76),Z4016,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u29 Z1255 29),Z5433,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z2039 40),Z5960,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R (R Z2890 u88 88) u104 104),Z7285,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z406,Z4454,Z406,Z406⟩,⟨Z1414,(R Z5526 u107 107),Z1414,Z1414⟩,⟨(R Z2264 u12 12),Z6388,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7631 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4603,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u16 Z1614 16),Z5618,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u113 Z2513 113),Z6692,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3489,Z7752,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1141,(R Z4841 u103 103),Z1141,Z1141⟩,⟨Z1868,Z5743,Z1868,Z1868⟩,⟨Z2770,Z6987,Z2770,Z2770⟩⟩,⟨⟨(R u14 Z267 14),Z4043,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1317,Z5455,Z1317,Z1317⟩,⟨Z2083,Z6048,Z2083,Z2083⟩,⟨(R u60 Z2962 60),Z7383,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u76 Z488 76),Z4515,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1470 29),Z5546,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),(R Z6456 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3304,(R Z7658 u88 88),Z3304,Z3304⟩⟩,⟨⟨(R Z906 u20 20),(R Z4635 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5641 u107 107),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),Z6758,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3545,(R Z7781 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,Z4861,Z1167,Z1167⟩,⟨(R u40 Z1936 40),(R Z5789 u103 103),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2787,Z7020,Z2787,Z2787⟩⟩,⟨⟨Z316,Z4356,Z316,Z316⟩,⟨Z1353,Z5476,Z1353,Z1353⟩,⟨Z2165,Z6132,Z2165,Z2165⟩,⟨(R u60 Z3003 60),(R Z7510 u88 88),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4534,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1500,Z5568,Z1500,Z1500⟩,⟨(R u109 Z2360 109),Z6528,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3328,Z7688,Z3328,Z3328⟩⟩,⟨⟨(R Z960 u20 20),(R Z4687 u107 107),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1761,Z5667,Z1761,Z1761⟩,⟨(R u49 Z2577 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3594,Z7830,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1203,Z4884,Z1203,Z1203⟩,⟨(R Z1976 u104 104),(R (R Z5823 u103 103) u107 107),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7158,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u40 Z363 40),Z4403,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1383,Z5501,Z1383,Z1383⟩,⟨Z2199,Z6256,Z2199,Z2199⟩,⟨(R u60 Z3060 60),Z7581,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4564,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1535 93),Z5598,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2482 u104 104),(R Z6600 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3385,Z7725,Z3385,Z3385⟩⟩,⟨⟨(R u84 Z1031 84),Z4803,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1820,Z5689,Z1820,Z1820⟩,⟨(R u113 Z2616 113),Z6852,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3729,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z4827,Z1107,Z1107⟩,⟨Z1847,(R Z5725 u103 103),Z1847,Z1847⟩,⟨Z2743,Z6952,Z2743,Z2743⟩⟩,⟨⟨(R Z218 u13 13),Z4023,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u93 Z1281 93),(R Z5437 u107 107),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 Z2043 40),Z5980,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R Z2916 u61 61),(R Z7308 u88 88),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u65 Z440 65),Z4472,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5532,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u76 Z2286 76),(R Z6404 u88 88),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3195,(R Z7638 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4608,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1645,Z5623,Z1645,Z1645⟩,⟨(R u113 Z2517 113),(R Z6708 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3496,Z7756,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1145 u88 88),Z4845,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1873 45),Z5756,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2774,Z6992,Z2774,Z2774⟩⟩,⟨⟨Z285,Z4322,Z285,Z285⟩,⟨Z1327,Z5459,Z1327,Z1327⟩,⟨(R Z2133 u107 107),Z6068,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2979,(R Z7394 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z501 76),Z4520,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5552,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2329,(R Z6476 u88 88),Z2329,Z2329⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7674 u88 88),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z921 84),(R Z4644 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1712,Z5653,Z1712,Z1712⟩,⟨(R u113 Z2550 113),(R Z6794 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3563,(R Z7786 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1172,(R Z4868 u103 103),Z1172,Z1172⟩,⟨Z1956,(R Z5794 u103 103),Z1956,Z1956⟩,⟨Z2797,(R Z7030 u64 64),Z2797,Z2797⟩⟩,⟨⟨(R u79 Z331 79),Z4376,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1357,(R (R Z5482 u103 103) u107 107),Z1357,Z1357⟩,⟨Z2177,(R Z6168 u64 64),Z2177,Z2177⟩,⟨(R u60 Z3009 60),Z7532,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u76 Z593 76),Z4539,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1504 29),(R Z5575 u107 107),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),Z6548,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,Z7695,Z3339,Z3339⟩⟩,⟨⟨(R u84 Z971 84),Z4695,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1770,Z5673,Z1770,Z1770⟩,⟨(R u49 Z2588 49),Z6837,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3614,Z7834,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3954,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1210,(R Z4890 u107 107),Z1210,Z1210⟩,⟨(R u40 Z1987 40),(R Z5830 u103 103),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u40 Z2846 40),(R Z7203 u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u16 Z367 16),Z4408,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1395,Z5512,Z1395,Z1395⟩,⟨Z2212,Z6276,Z2212,Z2212⟩,⟨(R u60 Z3067 60),Z7594,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4572,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5602 u107 107),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6644,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3422,(R Z7731 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R Z4807 u107 107),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u40 Z1824 40),(R Z5696 u107 107),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2651 u20 20),Z6863,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30902 ok30902)
