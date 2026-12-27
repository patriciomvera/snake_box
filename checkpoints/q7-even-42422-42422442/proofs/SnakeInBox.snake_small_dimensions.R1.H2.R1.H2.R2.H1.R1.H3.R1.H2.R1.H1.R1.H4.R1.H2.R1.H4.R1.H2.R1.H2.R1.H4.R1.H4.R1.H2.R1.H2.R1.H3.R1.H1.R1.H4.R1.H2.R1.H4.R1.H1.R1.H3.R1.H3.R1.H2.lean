import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s20244 : Store4 := (node (node (node (node (node (node (lf 9518673074317735018500) (lf 8265105211006091182126) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 1098981675319459988) (lf 666607514862911496) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 23623114840) (lf 3359035)) (node (node (lf 11610988677) (lf 963886881375436884) (lf 11610988677) (lf 11610988677)) (node (lf 5704884297) (lf 8707836057283482812428) (lf 5704884297) (lf 5704884297)) (lf 128108541542600) (lf 107214598799388)) (node (node (lf 5972860937) (lf 747682759690207244) (lf 5972860937) (lf 5972860937)) (node (lf 990906280989769868) (lf 972859988790083606) (lf 990906280989769868) (lf 990906280989769868)) (lf 1675407238955417700) (lf 1135019269370642508)) (node (node (lf 303113) (lf 1130531060959739942) (lf 303113) (lf 303113)) (node (lf 119311441649815) (lf 1153049059096592422) (lf 119311441649815) (lf 119311441649815)) (lf 1711436586065756220) (lf 954862088592457772))) (node (node (node (lf 73733) (lf 123158188687456) (lf 73733) (lf 73733)) (node (lf 1007679) (lf 8560027915313891016712) (lf 1007679) (lf 1007679)) (lf 827427) (lf 3342675)) (node (node (lf 95667109314694) (lf 9298113888429124780108) (lf 95667109314694) (lf 95667109314694)) (node (lf 1646665) (lf 747675606690611214) (lf 1646665) (lf 1646665)) (lf 139104127590605) (lf 954870334929666092)) (node (node (lf 19193643030) (lf 1130494775464869902) (lf 19193643030) (lf 19193643030)) (node (lf 663629) (lf 1153051257046138902) (lf 663629) (lf 663629)) (lf 139104664330421) (lf 7527046286976412385308)) (node (node (lf 33538393350157) (lf 134150821412912) (lf 33538393350157) (lf 33538393350157)) (node (lf 53332287332425) (lf 1062968266563715120) (lf 53332287332425) (lf 53332287332425)) (lf 9445881521099733975230) (lf 1144019870012129324))) (node (node (node (lf 2617434119) (lf 1144052855897833596) (lf 2617434119) (lf 2617434119)) (node (lf 2056363) (lf 7969885227341442498568) (lf 2056363) (lf 2056363)) (lf 1876069) (lf 3162467)) (node (node (lf 14161207443) (lf 1130481580922486792) (lf 14161207443) (lf 14161207443)) (node (lf 119311039013063) (lf 1153052356020912142) (lf 119311039013063) (lf 119311039013063)) (lf 8523735147) (lf 116561320247380)) (node (node (lf 3020201989) (lf 972858891627593748) (lf 3020201989) (lf 3020201989)) (node (lf 5839151123) (lf 8560181053094384680996) (lf 5839151123) (lf 5839151123)) (lf 16577781975) (lf 1135006072613863452)) (node (node (lf 61026184060943) (lf 972891879123910736) (lf 61026184060943) (lf 61026184060943)) (node (lf 190223699558474) (lf 1153040265150922822) (lf 190223699558474) (lf 190223699558474)) (lf 3318163) (lf 9371909854331165917228))) (node (node (node (lf 13490004101) (lf 1144030865799495764) (lf 13490004101) (lf 13490004101)) (node (lf 516143) (lf 1153049057083326472) (lf 516143) (lf 516143)) (lf 7986798663) (lf 3219847)) (node (node (lf 188435) (lf 1044920334828765192) (lf 188435) (lf 188435)) (node (lf 1663051) (lf 8560226080294565445652) (lf 1663051) (lf 1663051)) (lf 7315726385) (lf 123158187999267)) (node (node (lf 1035927981531652258) (lf 891802894427799588) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 990910679573217428) (lf 1153055656032239652) (lf 990910679573217428) (lf 990910679573217428)) (lf 17248985305) (lf 9298077833243826683932)) (node (node (lf 401453) (lf 140751985139800) (lf 401453) (lf 401453)) (node (lf 15101305045) (lf 1153051260938453072) (lf 15101305045) (lf 15101305045)) (lf 3359007) (lf 1008906383766847534)))) (node (node (node (node (lf 1335429) (lf 9371954891426951331886) (lf 1335429) (lf 1335429)) (node (lf 135802505322663) (lf 1153002877594271752) (lf 135802505322663) (lf 135802505322663)) (lf 15101321425) (lf 3195205)) (node (node (lf 13758734477) (lf 1135024766727454806) (lf 13758734477) (lf 13758734477)) (node (lf 1459221260487196676) (lf 1153002877996924942) (lf 1459221260487196676) (lf 1459221260487196676)) (lf 15906726091) (lf 954870333855924252)) (node (node (lf 1286299) (lf 891797947766325260) (lf 1286299) (lf 1286299)) (node (lf 5436432399) (lf 1153030366324899862) (lf 5436432399) (lf 5436432399)) (lf 16443662549) (lf 1135023667417153620)) (node (node (lf 860209) (lf 108862053597232) (lf 860209) (lf 860209)) (node (lf 8191327264458147414166) (lf 936857579513495600) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445872513900345131228) (lf 1144013272942362668))) (node (node (node (lf 303109) (lf 1008916279774150728) (lf 303109) (lf 303109)) (node (lf 1548467) (lf 7674593206973476683784) (lf 1548467) (lf 1548467)) (lf 1925349) (lf 3211609)) (node (node (lf 14026924169) (lf 9298167931624653324364) (lf 14026924169) (lf 14026924169)) (node (lf 4899528713) (lf 1062927584633159694) (lf 4899528713) (lf 4899528713)) (lf 1135037413930598604) (lf 1135014320024813612)) (node (node (lf 1843357) (lf 1130512367651176462) (lf 1843357) (lf 1843357)) (node (lf 5436448841) (lf 8560036937906308562980) (lf 5436448841) (lf 5436448841)) (lf 69826975260759) (lf 810743600907665436)) (node (node (lf 90673421238059478307651596) (lf 17181925424) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12691792317210438565960) (lf 1071986461069115440) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 141304359002337) (lf 8265042159511796252716))) (node (node (node (lf 11208302727) (lf 123158188703840) (lf 11208302727) (lf 11208302727)) (node (lf 8389107757) (lf 1153030365385375752) (lf 8389107757) (lf 8389107757)) (lf 15906709733) (lf 3285391)) (node (node (lf 5704491029) (lf 738675560167014408) (lf 5704491029) (lf 5704491029)) (node (lf 119310502125705) (lf 1153003977911222292) (lf 119310502125705) (lf 119310502125705)) (lf 1144045712696983726) (lf 139651064430718)) (node (node (lf 125906229436549) (lf 1130534358286712852) (lf 125906229436549) (lf 125906229436549)) (node (lf 16309215443) (lf 1153030367264423972) (lf 16309215443) (lf 16309215443)) (lf 140204310421687) (lf 1135007172125491228)) (node (node (lf 91277957943850287122169870) (lf 1062963871671484496) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 2056413) (lf 1153052359779008582) (lf 2056413) (lf 2056413)) (lf 3482023) (lf 100067639148590))) (node (node (node (lf 13624254603) (lf 1135030263614505056) (lf 13624254603) (lf 13624254603)) (node (lf 12953575599) (lf 738667307924226060) (lf 12953575599) (lf 12953575599)) (lf 15638257863) (lf 3473789)) (node (node (lf 100065692762246) (lf 1071941932593037320) (lf 100065692762246) (lf 100065692762246)) (node (lf 15772246155) (lf 1153049057888632852) (lf 15772246155) (lf 15772246155)) (lf 1657385143260479536) (lf 139651064529022)) (node (node (lf 319525) (lf 1062939682415673380) (lf 319525) (lf 319525)) (node (lf 1098999269854716052) (lf 1044926379994775590) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 140753999134936) (lf 9371909845535072895004)) (node (node (lf 16308936883) (lf 1071984265065775208) (lf 16308936883) (lf 16308936883)) (node (lf 14832804045) (lf 8781695132953935151192) (lf 14832804045) (lf 14832804045)) (lf 3490079) (lf 954868685796442158)))) (node (node (node (node (lf 1335431) (lf 117659959459926) (lf 1335431) (lf 1335431)) (node (lf 1107989974220161174) (lf 7969669054559328321544) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 17248821469) (lf 3162439)) (node (node (lf 7527046286980775231620) (lf 1144052856703139964) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 127008023060679) (lf 8781325797102559870990) (lf 127008023060679) (lf 127008023060679)) (lf 1941613) (lf 783720904101576748)) (node (node (lf 1279055281468375052) (lf 1130531059214909452) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 5033746447) (lf 9076734915458884042774) (lf 5033746447) (lf 5033746447)) (lf 16980549861) (lf 1144031966183538774)) (node (node (lf 11745468587) (lf 118757658394672) (lf 11745468587) (lf 11745468587)) (node (lf 9076798001593970114710) (lf 140750776483888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9335178535360133824700) (lf 1135007173199233068))) (node (node (node (lf 10000375941) (lf 1008918478797406284) (lf 10000375941) (lf 10000375941)) (node (lf 1564851) (lf 891787497708060680) (lf 1564851) (lf 1564851)) (lf 1990887) (lf 3490139)) (node (node (lf 1712269) (lf 9372081013107238862932) (lf 1712269) (lf 1712269)) (node (lf 48933166964745) (lf 7969930266636251168782) (lf 48933166964745) (lf 48933166964745)) (lf 9298226494919463764140) (lf 918841538044854318)) (node (node (lf 319523) (lf 1062934733740933134) (lf 319523) (lf 319523)) (node (lf 14027432137) (lf 936838887815643172) (lf 14027432137) (lf 14027432137)) (lf 1684411689229664342) (lf 7527055294175667142684)) (node (node (lf 846771849111306380) (lf 1130522267014070342) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709622509769) (lf 7969930297422576746566) (lf 123709622509769) (lf 123709622509769)) (lf 17249050849) (lf 8265060173910305767468))) (node (node (node (lf 13355835527) (lf 1008916279908368456) (lf 13355835527) (lf 13355835527)) (node (lf 16980123837) (lf 1153035862943596552) (lf 16980123837) (lf 16980123837)) (lf 15906676901) (lf 3277173)) (node (node (lf 117110136348821) (lf 85221278351368) (lf 117110136348821) (lf 117110136348821)) (node (lf 128107132035209) (lf 7674593213570546450452) (lf 128107132035209) (lf 128107132035209)) (lf 1144045712696983726) (lf 138550680248444)) (node (node (lf 1026919682161262724) (lf 85222217875478) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1744981) (lf 9076734923155465437220) (lf 1744981) (lf 1744981)) (lf 9372058511608756486326) (lf 954868684588482588)) (node (node (lf 855780147877691534) (lf 1130534362313244752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2056415) (lf 8781623070961850581072) (lf 2056415) (lf 2056415)) (lf 3195149) (lf 963869287981432878))) (node (node (node (lf 42334217805837) (lf 1008916280579457096) (lf 42334217805837) (lf 42334217805837)) (node (lf 17114325167) (lf 891789696731316236) (lf 17114325167) (lf 17114325167)) (lf 16040911015) (lf 3383707)) (node (node (lf 117659959222406) (lf 1107970729612066824) (lf 117659959222406) (lf 117659959222406)) (node (lf 7315497035) (lf 7969732112650693017622) (lf 7315497035) (lf 7315497035)) (lf 7986913395) (lf 1008916280780783688)) (node (node (lf 3288653833) (lf 91269867372582) (lf 3288653833) (lf 3288653833)) (node (lf 48934106488855) (lf 140748628820006) (lf 48934106488855) (lf 48934106488855)) (lf 1024123) (lf 810743601981407276)) (node (node (lf 99517816152213) (lf 1130537662727225452) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832738461) (lf 1153052360986968152) (lf 14832738461) (lf 14832738461)) (lf 3211559) (lf 1144019870146347054)))) (node (node (node (node (lf 1335443) (lf 109964049154120) (lf 1335443) (lf 1335443)) (node (lf 516157) (lf 6125057697579801018376) (lf 516157) (lf 516157)) (lf 17248821457) (lf 3539277)) (node (node (lf 122887) (lf 9298167929425630068808) (lf 122887) (lf 122887)) (node (lf 963880284776317062) (lf 7674584203072756809742) (lf 963880284776317062) (lf 963880284776317062)) (lf 68726792233005) (lf 900827139401121836)) (node (node (lf 10537312397) (lf 1098963530625744908) (lf 10537312397) (lf 10537312397)) (node (lf 1504246260973486094) (lf 8781623039076013375510) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 16443547829) (lf 6420241642551826022428)) (node (node (lf 15772016811) (lf 129752774836272) (lf 15772016811) (lf 15772016811)) (node (lf 5973401685) (lf 1071971067906097200) (lf 5973401685) (lf 5973401685)) (lf 1720444884832075838) (lf 954868685662224428))) (node (node (node (lf 4764803079) (lf 1008923976355545174) (lf 4764803079) (lf 4764803079)) (node (lf 1466539) (lf 1062924286098276360) (lf 1466539) (lf 1466539)) (lf 1925315) (lf 3440993)) (node (node (lf 1543675923) (lf 9372081019704308629600) (lf 1543675923) (lf 1543675923)) (node (lf 5436416009) (lf 8707836058382994440206) (lf 5436416009) (lf 5436416009)) (lf 909415) (lf 12215287971)) (node (node (lf 1368227) (lf 85222083657748) (lf 1368227) (lf 1368227)) (node (lf 1728595) (lf 1071946878650023972) (lf 1728595) (lf 1728595)) (lf 16577880247) (lf 9371729701549977747484)) (node (node (lf 1062952877763625100) (lf 1130533262130511942) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101272277) (lf 1153035867104346182) (lf 15101272277) (lf 15101272277)) (lf 3187075) (lf 9298113870836938735660))) (node (node (node (lf 7305658333200028598407) (lf 1144026467752984652) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12684992669) (lf 9002983960264349253640) (lf 12684992669) (lf 12684992669)) (lf 7047274535) (lf 3277175)) (node (node (lf 954862087519248530) (lf 936833943771676680) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1044949476249747592) (lf 7674737328758622568468) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7449944145) (lf 109964048269347)) (node (node (lf 127005875364007) (lf 1130494776941264932) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973385237) (lf 8781695104366632828964) (lf 5973385237) (lf 5973385237)) (lf 17249001705) (lf 1144019868938387484)) (node (node (lf 1071961176664227982) (lf 1130531064315183192) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728667) (lf 8781695128555888640080) (lf 1728667) (lf 1728667)) (lf 3391773) (lf 105565331505198))) (node (node (node (lf 11610988683) (lf 963882483328925772) (lf 11610988683) (lf 11610988683)) (node (lf 140750441922748) (lf 8707754992490189996044) (lf 140750441922748) (lf 140750441922748)) (lf 1908841) (lf 139651063988259)) (node (node (lf 188425) (lf 698136016963354636) (lf 188425) (lf 188425)) (node (lf 59928820162573) (lf 7674593214670058078230) (lf 59928820162573) (lf 59928820162573)) (lf 16577880275) (lf 954875284275494988)) (node (node (lf 7046750217) (lf 936839992360697894) (lf 7046750217) (lf 7046750217)) (node (lf 65426780905495) (lf 7969930279830390702118) (lf 65426780905495) (lf 65426780905495)) (lf 2056435) (lf 8264925065921484406828)) (node (node (lf 1098981675319574692) (lf 140754334679156) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 17114587351) (lf 1153052362329145452) (lf 17114587351) (lf 17114587351)) (lf 3457325) (lf 7896125293534955274286))))) (node (node (node (node (node (lf 1106053) (lf 9298122879135705120814) (lf 1106053) (lf 1106053)) (node (lf 100617327796375) (lf 7305577260705321746440) (lf 100617327796375) (lf 100617327796375)) (lf 23623114832) (lf 3350935)) (node (node (lf 13758472325) (lf 1135023667215827028) (lf 13758472325) (lf 13758472325)) (node (lf 1459212463857270788) (lf 1153051256375050252) (lf 1459212463857270788) (lf 1459212463857270788)) (lf 1925227) (lf 107215269888028)) (node (node (lf 729109) (lf 1130494775330652172) (lf 729109) (lf 729109)) (node (lf 1062963875027697804) (lf 1071939182068629526) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1675407238955417684) (lf 1144026468625399884)) (node (node (lf 860197) (lf 1062940781927301158) (lf 860197) (lf 860197)) (node (lf 135804250415255) (lf 1153051258119880742) (lf 135804250415255) (lf 135804250415255)) (lf 1711436586065690684) (lf 963869287847215148))) (node (node (node (lf 1409392645) (lf 138551351476348) (lf 1409392645) (lf 1409392645)) (node (lf 417835) (lf 8707601867903835865096) (lf 417835) (lf 417835)) (lf 942183) (lf 3359063)) (node (node (lf 9597722761) (lf 9371900864724097204300) (lf 9597722761) (lf 9597722761)) (node (lf 5436416071) (lf 7674593210272011567118) (lf 5436416071) (lf 5436416071)) (lf 139104127590573) (lf 1008900880973791267)) (node (node (lf 19193643022) (lf 85221681004558) (lf 19193643022) (lf 19193643022)) (node (lf 6510223433) (lf 747687701318516772) (lf 6510223433) (lf 6510223433)) (lf 134705544077493) (lf 7895981168451274506268)) (node (node (lf 59926672416781) (lf 138005084799024) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510288981) (lf 1071975465952673840) (lf 6510288981) (lf 6510288981)) (lf 9445881521099197104318) (lf 7527172396562072010796))) (node (node (node (lf 4765048839) (lf 109964049170504) (lf 4765048839) (lf 4765048839)) (node (lf 2056347) (lf 8560181037701221892104) (lf 2056347) (lf 2056347)) (lf 860261) (lf 3195235)) (node (node (lf 7748434236364146507923) (lf 698139315229851656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 128107132035271) (lf 675621311187435540) (lf 128107132035271) (lf 128107132035271)) (lf 140203773485231) (lf 123157382692899)) (node (node (lf 10773348923200854310916) (lf 1044920335634071572) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12470512451469814947858) (lf 8707755005684329529380) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 16577781943) (lf 1144013271868620828)) (node (node (lf 61026049777679) (lf 1130522267685158992) (lf 61026049777679) (lf 61026049777679)) (node (lf 1827037) (lf 1153049061244076102) (lf 1827037) (lf 1827037)) (lf 3326211) (lf 9298167914032467279916))) (node (node (node (lf 109960357789828) (lf 1008923976489762902) (lf 109960357789828) (lf 109960357789828)) (node (lf 8523341871) (lf 9076861008551869251592) (lf 8523341871) (lf 8523341871)) (lf 6912794663) (lf 3375485)) (node (node (lf 712727) (lf 1130531058946473992) (lf 712727) (lf 712727)) (node (lf 630859) (lf 8707800032884510294036) (lf 630859) (lf 630859)) (lf 7315529777) (lf 123158390112352)) (node (node (lf 1035923583015338118) (lf 1130512369127571492) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9003002018649834406036) (lf 891803990382477350) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443580633) (lf 9371864809538799108124)) (node (node (lf 1466419) (lf 140754334449752) (lf 1466419) (lf 1466419)) (node (lf 15101305037) (lf 1153052360450097232) (lf 15101305037) (lf 15101305037)) (lf 3408159) (lf 1135007173333450798)))) (node (node (node (node (lf 1597573) (lf 9372080992216517935150) (lf 1597573) (lf 1597573)) (node (lf 135801968320663) (lf 6051207670890045292552) (lf 135801968320663) (lf 135801968320663)) (lf 17248821471) (lf 3227973)) (node (node (lf 95118293049477) (lf 1144031965982212182) (lf 95118293049477) (lf 95118293049477)) (node (lf 1630279) (lf 6051207674188580175886) (lf 1630279) (lf 1630279)) (lf 15906726059) (lf 1008913529384468508)) (node (node (lf 1269907) (lf 1130512367516958732) (lf 1269907) (lf 1269907)) (node (lf 7449747527) (lf 7969930271034297679894) (lf 7449747527) (lf 7449747527)) (lf 16443662517) (lf 1144030866671910996)) (node (node (lf 7046832137) (lf 138001997414448) (lf 7046832137) (lf 7046832137)) (node (lf 9076798002144061571222) (lf 972886377069330480) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445872513900345131196) (lf 105565331488812))) (node (node (node (lf 9463472261) (lf 1135017069340753992) (lf 9463472261) (lf 9463472261)) (node (lf 1548459) (lf 7969741112153366380552) (lf 1548459) (lf 1548459)) (lf 1876163) (lf 3359067)) (node (node (lf 1712271) (lf 9372081008709192351820) (lf 1712271) (lf 1712271)) (node (lf 48933703852103) (lf 140747018207246) (lf 48933703852103) (lf 48933703852103)) (lf 1135037413930598572) (lf 1144021519279570988)) (node (node (lf 1843393) (lf 1130517865209397262) (lf 1843393) (lf 1843393)) (node (lf 6510223437) (lf 8707610890496253411364) (lf 6510223437) (lf 6510223437)) (lf 13798732086116386390102) (lf 819750800162406428)) (node (node (lf 95119232770189) (lf 936857584546742342) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709622509781) (lf 1108015258624950320) (lf 123709622509781) (lf 123709622509781)) (lf 141304359002305) (lf 9371846803936382615596))) (node (node (node (lf 13355786375) (lf 138551351492732) (lf 13355786375) (lf 13355786375)) (node (lf 8389107741) (lf 7969930263337716285448) (lf 8389107741) (lf 8389107741)) (lf 16443580645) (lf 3408241)) (node (node (lf 99516339626131) (lf 1130493675550572552) (lf 99516339626131) (lf 99516339626131)) (node (lf 128106595147913) (lf 7305649324896429572116) (lf 128106595147913) (lf 128106595147913)) (lf 131407344877742) (lf 12886392995)) (node (node (lf 810742502000967812) (lf 140747891441684) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14430134419) (lf 7969930278730879074340) (lf 14430134419) (lf 14430134419)) (lf 140204310323415) (lf 1144014371380248604)) (node (node (lf 91277957943850287122137102) (lf 1062963869524000848) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1810587) (lf 1153055658313941062) (lf 1810587) (lf 1810587)) (lf 3514795) (lf 105565197287470))) (node (node (node (lf 7453250302387237781643) (lf 1144037462869262432) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 17114341567) (lf 7305649320498383061004) (lf 17114341567) (lf 17114341567)) (lf 15638257831) (lf 3506557)) (node (node (lf 117657878806662) (lf 1130534357481406472) (lf 117657878806662) (lf 117657878806662)) (node (lf 1053954476615417994) (lf 1153052356423565332) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1657385143260282928) (lf 918844288233209928)) (node (node (lf 2617548809) (lf 1130533259848810532) (lf 2617548809) (lf 2617548809)) (node (lf 1761367) (lf 1062940778772693030) (lf 1761367) (lf 1761367)) (lf 135256306680024) (lf 9298167905236374257692)) (node (node (lf 12282388627) (lf 1130534363923857512) (lf 12282388627) (lf 12282388627)) (node (lf 16980353237) (lf 1153049062452035672) (lf 16980353237) (lf 16980353237)) (lf 3522847) (lf 963875885051199534)))) (node (node (node (node (lf 1597575) (lf 123157517598816) (lf 1597575) (lf 1597575)) (node (lf 1107986125593821334) (lf 8707538817509052563464) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 141302345441489) (lf 3211591)) (node (node (lf 1171471) (lf 7822338331533634011208) (lf 1171471) (lf 1171471)) (node (lf 118210990497927) (lf 1153003977508569102) (lf 118210990497927) (lf 118210990497927)) (lf 8389501005) (lf 878297596391964716)) (node (node (lf 156132597465100) (lf 1062934733606715404) (lf 156132597465100) (lf 156132597465100)) (node (lf 7449698319) (lf 1153035863883120662) (lf 7449698319) (lf 7449698319)) (lf 16980549845) (lf 1135030264486920288)) (node (node (lf 11611234443) (lf 138003205521456) (lf 11611234443) (lf 11611234443)) (node (lf 1777753) (lf 972891874627551280) (lf 1777753) (lf 1777753)) (lf 2089087) (lf 1144014372453990444))) (node (node (node (lf 11074117765) (lf 1135019268364009548) (lf 11074117765) (lf 11074117765)) (node (lf 1564843) (lf 936823494652854280) (lf 1564843) (lf 1564843)) (lf 1892547) (lf 3318163)) (node (node (lf 1712265) (lf 9298167937122211463254) (lf 1712265) (lf 1712265)) (node (lf 57729259986953) (lf 8560226076996030562318) (lf 57729259986953) (lf 57729259986953)) (lf 1135037413527748780) (lf 1008913530592428078)) (node (node (lf 352291) (lf 1130533258372415502) (lf 352291) (lf 352291)) (node (lf 15101206733) (lf 972867685371478052) (lf 15101206733) (lf 15101206733)) (lf 1684415537855905878) (lf 7822203199355556839452)) (node (node (lf 1062952877763674276) (lf 1044943975603830854) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15101272279) (lf 8560226107782356140102) (lf 15101272279) (lf 15101272279)) (lf 17249050817) (lf 9371864818334892130348))) (node (node (node (lf 11208417415) (lf 1144024268729729096) (lf 11208417415) (lf 11208417415)) (node (lf 12685058221) (lf 8560262102494514708488) (lf 12685058221) (lf 12685058221)) (lf 16443547813) (lf 3309941)) (node (node (lf 117110136283269) (lf 137997836484616) (lf 117110136283269) (lf 117110136283269)) (node (lf 128107668906121) (lf 936830091722620948) (lf 128107668906121) (lf 128107668906121)) (lf 7449976937) (lf 138551552819324)) (node (node (lf 1368103) (lf 1130531059885998102) (lf 1368103) (lf 1368103)) (node (lf 5973385299) (lf 1153035864822644772) (lf 5973385299) (lf 5973385299)) (lf 17249001717) (lf 963875883843239964)) (node (node (lf 1071961176664260774) (lf 140751448268880) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1826971) (lf 9076770976141740277840) (lf 1826971) (lf 1826971)) (lf 3244301) (lf 1008905284255219758))) (node (node (node (lf 9887652997285959254020) (lf 1135017070146060360) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1144019871287656622) (lf 936825693676109836) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 16577781959) (lf 3408255)) (node (node (lf 1543675913) (lf 1130538755527983112) (lf 1543675913) (lf 1543675913)) (node (lf 5167996941) (lf 8560027923010472411158) (lf 5167996941) (lf 5167996941)) (lf 7986896979) (lf 1135017070347386952)) (node (node (lf 7046832167) (lf 137999849750566) (lf 7046832167) (lf 7046832167)) (node (lf 65426915254295) (lf 7674737338654227218470) (lf 65426915254295) (lf 65426915254295)) (lf 1040507) (lf 819750801236148268)) (node (node (lf 103915996881045) (lf 1130537662861443182) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980353181) (lf 9076861061328427384936) (lf 16980353181) (lf 16980353181)) (lf 3326247) (lf 7896107279136445759534)))) (node (node (node (node (lf 1597587) (lf 112163072409676) (lf 1597587) (lf 1597587)) (node (lf 499755) (lf 738665108900970504) (lf 499755) (lf 499755)) (lf 9445746397716005191888) (lf 3359055)) (node (node (lf 385039) (lf 9371954905720602493000) (lf 385039) (lf 385039)) (node (lf 1035937878814244998) (lf 7969732108252646506510) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 139104127639757) (lf 918828887084204067)) (node (node (lf 12684861589) (lf 140747891376140) (lf 12684861589) (lf 12684861589)) (node (lf 1504262754050588686) (lf 1153040261929697302) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 16443416757) (lf 810742501396021276)) (node (node (lf 1417261) (lf 138004547862576) (lf 1417261) (lf 1417261)) (node (lf 53332287348809) (lf 1098992666072973360) (lf 53332287348809) (lf 53332287348809)) (lf 141304358953199) (lf 963875884916981804))) (node (node (node (lf 1543626759) (lf 1135024765922148438) (lf 1543626759) (lf 1543626759)) (node (lf 1466523) (lf 1098953083654111240) (lf 1466523) (lf 1466523)) (lf 1925283) (lf 3473761)) (node (node (lf 10134659219) (lf 85221278965768) (lf 10134659219) (lf 10134659219)) (node (lf 7047159881) (lf 8781623034677966864398) (lf 7047159881) (lf 7047159881)) (lf 1040495) (lf 12886376611)) (node (node (lf 1400995) (lf 891797948303196180) (lf 1400995) (lf 1400995)) (node (lf 5839167571) (lf 140748494602276) (lf 5839167571) (lf 5839167571)) (lf 17114783975) (lf 105565197139996)) (node (node (lf 1433647) (lf 1130534361642156102) (lf 1433647) (lf 1433647)) (node (lf 14564368585) (lf 8560262136579375169606) (lf 14564368585) (lf 14564368585)) (lf 3195139) (lf 9371900847131911159852))) (node (node (node (lf 1122313) (lf 963886880704348244) (lf 1122313) (lf 1122313)) (node (lf 16980091053) (lf 9076770936559321677832) (lf 16980091053) (lf 16980091053)) (lf 7986864231) (lf 3309943)) (node (node (lf 954862087049461892) (lf 1130517864806744072) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1044953874296258696) (lf 8560181044298291658772) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7449944113) (lf 109964250579016)) (node (node (lf 127005338427527) (lf 90170355744804) (lf 127005338427527) (lf 127005338427527)) (node (lf 7852433429) (lf 1153049058962374692) (lf 7852433429) (lf 7852433429)) (lf 17249001689) (lf 8265042150715703230492)) (node (node (lf 8781505959233624260750) (lf 1130533263338471512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2056395) (lf 1153049061915164752) (lf 2056395) (lf 2056395)) (lf 3473693) (lf 900819992709759022))) (node (node (node (lf 13758472331) (lf 1008918479602712652) (lf 13758472331) (lf 13758472331)) (node (lf 1630403) (lf 7969930265536739541004) (lf 1630403) (lf 1630403)) (lf 860233) (lf 774708756574732316)) (node (node (lf 5972877321) (lf 698139315498287116) (lf 5972877321) (lf 5972877321)) (node (lf 7315496973) (lf 8781397859094644441110) (lf 7315496973) (lf 7315496973)) (lf 9224480056519836713138) (lf 963882483530252364)) (node (node (lf 401445) (lf 1130517866820010022) (lf 401445) (lf 401445)) (node (lf 12617969311018801217558) (lf 8560226090190170095654) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 2056427) (lf 9371729710346070769708)) (node (node (lf 1098981675319574676) (lf 140754334695542) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1843297) (lf 3359023) (lf 9371864819434403758126))))) (node (node (node (node (node (lf 1138821) (lf 9371909855430677545006) (lf 1138821) (lf 1138821)) (node (lf 135801968418983) (lf 7674512142180183867400) (lf 135801968418983) (lf 135801968418983)) (lf 193520556769360) (lf 3547567)) (node (node (lf 11611119757) (lf 1144030866470584404) (lf 11611119757) (lf 11611119757)) (node (lf 1459221259950292996) (lf 6051198666989325418510) (lf 1459221259950292996) (lf 1459221259950292996)) (lf 7449976939) (lf 900827138327379996)) (node (node (lf 729097) (lf 85221546786828) (lf 729097) (lf 729097)) (node (lf 1062970472097464460) (lf 140747555078166) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1675407238955302996) (lf 963886881576763476)) (node (node (lf 7046733833) (lf 1071947981182058534) (lf 7046733833) (lf 7046733833)) (node (lf 135804116066455) (lf 1153052357631524902) (lf 135804116066455) (lf 135804116066455)) (lf 141304224719085) (lf 1008905284121002028))) (node (node (node (lf 106501) (lf 139650863104126) (lf 106501) (lf 106501)) (node (lf 11585104751533025017898) (lf 1153011673687425032) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 13060808272824844976162) (lf 3424599)) (node (node (lf 1171597) (lf 9298122895628379537484) (lf 1171597) (lf 1171597)) (node (lf 5973286983) (lf 1153012773601722382) (lf 5973286983) (lf 5973286983)) (lf 130307497500845) (lf 1008900885470511148)) (node (node (lf 157234323701774) (lf 137998239137806) (lf 157234323701774) (lf 157234323701774)) (node (lf 663625) (lf 7305658340891777351716) (lf 663625) (lf 663625)) (lf 9298262528114529304756) (lf 8264916049926136627228)) (node (node (lf 59926403915789) (lf 135250333057072) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973385289) (lf 140751984590896) (lf 5973385289) (lf 5973385289)) (lf 9408965512754617893054) (lf 7822320301741961707564))) (node (node (node (lf 9597689991) (lf 112163072426060) (lf 9597689991) (lf 9597689991)) (node (lf 9224227824150015983770) (lf 8707754990291166740488) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 893029) (lf 3309923)) (node (node (lf 1220629) (lf 1130484879457419272) (lf 1220629) (lf 1220629)) (node (lf 114912455614601) (lf 7674521155976508391444) (lf 114912455614601) (lf 114912455614601)) (lf 140203773452463) (lf 123158390014048)) (node (node (lf 99517413499013) (lf 1062934734143586324) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430150867) (lf 8781541981979301953572) (lf 14430150867) (lf 14430150867)) (lf 16577650871) (lf 963870386285101084)) (node (node (lf 91277957943850287122169894) (lf 1044949473161969744) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1810643) (lf 9076861042636729712710) (lf 1810643) (lf 1810643)) (lf 3416479) (lf 9371954890327439704108))) (node (node (node (lf 1006739467) (lf 1135024766056366166) (lf 1006739467) (lf 1006739467)) (node (lf 1040447) (lf 1153051256106614792) (lf 1040447) (lf 1040447)) (lf 16040927463) (lf 3391869)) (node (node (lf 118209782145171) (lf 1062934733338279944) (lf 118209782145171) (lf 118209782145171)) (node (lf 15772262603) (lf 1153035863748902932) (lf 15772262603) (lf 15772262603)) (lf 7047094321) (lf 138551351017507)) (node (node (lf 1035927981061849222) (lf 1044925283906158628) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1098997070630109332) (lf 936839987327270950) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 17248887001) (lf 8265105201110486532124)) (node (node (lf 12282405043) (lf 1062977065811017832) (lf 12282405043) (lf 12282405043)) (node (lf 16980386013) (lf 1153055658985029712) (lf 16980386013) (lf 16980386013)) (lf 3440927) (lf 1144014372588208174)))) (node (node (node (node (lf 1138823) (lf 12886393012) (lf 1138823) (lf 1138823)) (node (lf 855784546461073558) (lf 675614714117668872) (lf 855784546461073558) (lf 855784546461073558)) (lf 15101305049) (lf 3260741)) (node (node (lf 112710479093893) (lf 1135030264285593696) (lf 112710479093893) (lf 112710479093893)) (node (lf 5839069255) (lf 6124994650483552600078) (lf 5839069255) (lf 5839069255)) (lf 16040943819) (lf 1135014318951071772)) (node (node (lf 1269899) (lf 936833944040112140) (lf 1269899) (lf 1269899)) (node (lf 5436399631) (lf 8560226081394077073430) (lf 5436399631) (lf 5436399631)) (lf 139104664576213) (lf 1008923977362178134)) (node (node (lf 860169) (lf 114359611818032) (lf 860169) (lf 860169)) (node (lf 9076770979996205891734) (lf 1044943972181000240) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445872513900345000124) (lf 963870387358842924))) (node (node (node (lf 10000343173) (lf 954875283268862028) (lf 10000343173) (lf 10000343173)) (node (lf 1548443) (lf 8560036922513145774088) (lf 1548443) (lf 1548443)) (lf 1876131) (lf 3391835)) (node (node (lf 1155209) (lf 9298122900026426048596) (lf 1155209) (lf 1155209)) (node (lf 57729796874311) (lf 7674737325460087685134) (lf 57729796874311) (lf 57729796874311)) (lf 1067481769849749676) (lf 100067236405294)) (node (node (lf 15033958556) (lf 1044920335231418382) (lf 15033958556) (lf 15033958556)) (node (lf 6510223433) (lf 1153012775078117412) (lf 6510223433) (lf 6510223433)) (lf 1684415537856004198) (lf 864786796436111388)) (node (node (lf 130303739125925) (lf 1130517868967493702) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311441764553) (lf 140753326932016) (lf 119311441764553) (lf 119311441764553)) (lf 17249067233) (lf 7822338316140471222316))) (node (node (node (lf 10134610055) (lf 139650863120510) (lf 10134610055) (lf 10134610055)) (node (lf 12953559221) (lf 8560226073697495678984) (lf 12953559221) (lf 12953559221)) (lf 15638241445) (lf 3457393)) (node (node (lf 99516339626117) (lf 747682759421771784) (lf 99516339626117) (lf 99516339626117)) (node (lf 128107668971721) (lf 7674584206371291693076) (lf 128107668971721) (lf 128107668971721)) (lf 139654017663150) (lf 13087801526)) (node (node (lf 1026919682631049378) (lf 140754333892628) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 16309182611) (lf 8560226089090658467876) (lf 16309182611) (lf 16309182611)) (lf 140204310323383) (lf 900825489059938332)) (node (node (lf 131403384971431) (lf 1130533262801600592) (lf 131403384971431) (lf 131403384971431)) (node (lf 1827027) (lf 8560262142076933308496) (lf 1827027) (lf 1827027)) (lf 3383707) (lf 918833291707645998))) (node (node (node (lf 1155085) (lf 1144052856032051324) (lf 1155085) (lf 1155085)) (node (lf 12819292335) (lf 7674584201973245181964) (lf 12819292335) (lf 12819292335)) (lf 16577847527) (lf 3539325)) (node (node (lf 117659959222418) (lf 1098963530357309448) (lf 117659959222418) (lf 117659959222418)) (node (lf 1679437) (lf 7305649325995941199894) (lf 1679437) (lf 1679437)) (lf 1657384043480219696) (lf 954873085252239432)) (node (node (lf 7046750245) (lf 1071946881670430756) (lf 7046750245) (lf 7046750245)) (node (lf 48934106587207) (lf 1098969576328527910) (lf 48934106587207) (lf 48934106587207)) (lf 140753999036632) (lf 9371954881531346681884)) (node (node (lf 16308953267) (lf 1071986464089030764) (lf 16308953267) (lf 16308953267)) (node (lf 14832803997) (lf 8781713147352444665944) (lf 14832803997) (lf 14832803997)) (lf 3309861) (lf 1008911881324986414)))) (node (node (node (node (lf 1204363) (lf 138550680387708) (lf 1204363) (lf 1204363)) (node (lf 1107989974220062870) (lf 8781325793804024987656) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15101272273) (lf 3391821)) (node (node (lf 3154239499) (lf 7896161336625625464904) (lf 3154239499) (lf 3154239499)) (node (lf 127008023044231) (lf 6125057700878335901710) (lf 127008023044231) (lf 127008023044231)) (lf 8389500973) (lf 98967590559788)) (node (node (lf 156134677913620) (lf 1130533258238197772) (lf 156134677913620) (lf 156134677913620)) (node (lf 7449665551) (lf 8560262110191096102934) (lf 7449665551) (lf 7449665551)) (lf 16980549813) (lf 1144037463741677664)) (node (node (lf 15772000427) (lf 127553751547952) (lf 15772000427) (lf 15772000427)) (node (lf 53332287348821) (lf 1044949469739221040) (lf 53332287348821) (lf 53332287348821)) (lf 1720444884832141422) (lf 900825490133680172))) (node (node (node (lf 11074183301) (lf 1144026467618766924) (lf 11074183301) (lf 11074183301)) (node (lf 1564827) (lf 972852292208689160) (lf 1564827) (lf 1564827)) (lf 1892515) (lf 3375457)) (node (node (lf 114358739894408) (lf 9371954913417183887446) (lf 114358739894408) (lf 114358739894408)) (node (lf 5973352521) (lf 8781587005880947834894) (lf 5973352521) (lf 5973352521)) (lf 1957999) (lf 1135014320159031342)) (node (node (lf 417827) (lf 1071941932995690510) (lf 417827) (lf 417827)) (node (lf 15101206729) (lf 1044925280483147812) (lf 15101206729) (lf 15101206729)) (lf 17114783987) (lf 7895990175650529263644)) (node (node (lf 1062944631225090188) (lf 1130531063107223622) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564384969) (lf 8707800060372300988486) (lf 14564384969) (lf 14564384969)) (lf 1157564759124213952) (lf 7896161321232462676012))) (node (node (node (lf 13355901063) (lf 963882482657837132) (lf 13355901063) (lf 13355901063)) (node (lf 12685058205) (lf 8707836055084459556872) (lf 12685058205) (lf 12685058205)) (lf 1892455) (lf 3211639)) (node (node (lf 810733704834072708) (lf 891797947497889800) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1044953874766045382) (lf 972858889278455828) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 7449976913) (lf 139650191876222)) (node (node (lf 10847144907794593103878) (lf 1062934734277804054) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933972369429) (lf 8560262117887677497380) (lf 48933972369429) (lf 48933972369429)) (lf 16577896681) (lf 1008911880117026844)) (node (node (lf 1071952929991475342) (lf 140754334384208) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728715) (lf 1153040265822011472) (lf 1728715) (lf 1728715)) (lf 3424537) (lf 1135006073821823022))) (node (node (node (lf 9887797112474035109892) (lf 1144024269400817736) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 17248559295) (lf 1098955282677366796) (lf 17248559295) (lf 17248559295)) (lf 16577781927) (lf 3473791)) (node (node (lf 188437) (lf 140747891343368) (lf 188437) (lf 188437)) (node (lf 7315529805) (lf 1153011674626949142) (lf 7315529805) (lf 7315529805)) (lf 16577896691) (lf 1144024269602144328)) (node (node (lf 319497) (lf 891803996086911014) (lf 319497) (lf 319497)) (node (lf 65426781003847) (lf 7969885243834116915238) (lf 65426781003847) (lf 65426781003847)) (lf 2072827) (lf 864786797509853228)) (node (node (lf 134702322458773) (lf 1130538762373087342) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101321431) (lf 1153051262549065832) (lf 15101321431) (lf 15101321431)) (lf 3375405) (lf 8265042160611307880494)))) (node (node (node (node (lf 7158066364012550996100) (lf 116561118920788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 516147) (lf 7674584199774221926408) (lf 516147) (lf 516147)) (lf 843877) (lf 3457359)) (node (node (lf 11745222795) (lf 9372081006510169096264) (lf 11745222795) (lf 11745222795)) (node (lf 8486466154191170060422) (lf 8560027918612425900046) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 139104127639725) (lf 918828892922937388)) (node (node (lf 8117414155484147122316) (lf 738675560569667598) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1712209) (lf 8781695096670051434518) (lf 1712209) (lf 1712209)) (lf 139104664461525) (lf 819749700650762268)) (node (node (lf 26941055082509) (lf 130852286480432) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510288983) (lf 140751447654448) (lf 6510288983) (lf 6510288983)) (lf 9445881521099734106334) (lf 1008911881190768684))) (node (node (node (lf 2617368583) (lf 1135030263480287328) (lf 2617368583) (lf 2617368583)) (node (lf 2056371) (lf 140746615554056) (lf 2056371) (lf 2056371)) (lf 1990851) (lf 3490145)) (node (node (lf 12013707411) (lf 698134917183275016) (lf 12013707411) (lf 12013707411)) (node (lf 5973286921) (lf 1153040261392826382) (lf 5973286921) (lf 5973286921)) (lf 8523735087) (lf 13087801524)) (node (node (lf 1466531) (lf 936833944576983060) (lf 1466531) (lf 1466531)) (node (lf 5704933395) (lf 7674737337554715590692) (lf 5704933395) (lf 5704933395)) (lf 17114783959) (lf 918833290499686428)) (node (node (lf 26941189316623) (lf 140750777180230) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101272265) (lf 8707836089169320017990) (lf 15101272265) (lf 15101272265)) (lf 3219847) (lf 8265105209906579554348))) (node (node (node (lf 598025) (lf 1008922876978135124) (lf 598025) (lf 598025)) (node (lf 16980091037) (lf 1153040260990173192) (lf 16980091037) (lf 16980091037)) (lf 7449927751) (lf 3449251)) (node (node (lf 954862087519248516) (lf 972862740790706184) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8560262142083443769480) (lf 1153030366190682132) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449747505) (lf 116561320345684)) (node (node (lf 127005875298439) (lf 137999715532836) (lf 127005875298439) (lf 127005875298439)) (node (lf 134704738771093) (lf 1153051257985663012) (lf 134704738771093) (lf 134704738771093)) (lf 16577798361) (lf 9371846795140289593372)) (node (node (lf 3288719405) (lf 1071975468972752984) (lf 3288719405) (lf 3288719405)) (node (lf 1663131) (lf 8781713142954398154832) (lf 1663131) (lf 1663131)) (lf 3490077) (lf 954863188238303278))) (node (node (node (lf 95118293049483) (lf 1135019269169315916) (lf 95118293049483) (lf 95118293049483)) (node (lf 1663171) (lf 8707800028486463782924) (lf 1663171) (lf 1663171)) (lf 15638257865) (lf 878296495806578716)) (node (node (lf 729111) (lf 738675560435449868) (lf 729111) (lf 729111)) (node (lf 12249124497688531386380) (lf 1153012774138593302) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2007157) (lf 1008918477656555596)) (node (node (lf 3288637449) (lf 972868789379727398) (lf 3288637449) (lf 3288637449)) (node (lf 12618104419557713788950) (lf 8781587019075087368230) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2072701) (lf 105565197271084)) (node (node (lf 1098977826827436180) (lf 7969633025762309292040) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 193520556769360) (lf 3408175) (lf 7896161322331974303790))))) (node (node (node (node (node (lf 1204357) (lf 9298167915131978907694) (lf 1204357) (lf 1204357)) (node (lf 105015642742935) (lf 7969660047360073564168) (lf 105015642742935) (lf 105015642742935)) (lf 15101321433) (lf 3178821)) (node (node (lf 13758603405) (lf 1008923977160851542) (lf 13758603405) (lf 13758603405)) (node (lf 1459221260487163908) (lf 8781316789903305113614) (lf 1459221260487163908) (lf 1459221260487163908)) (lf 16040960235) (lf 918841536836894748)) (node (node (lf 1261056275651919880) (lf 137998104920076) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1062970472298815628) (lf 7674737329858134196246) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 16980549875) (lf 1008922877850550356)) (node (node (lf 401417) (lf 1130534359494672422) (lf 401417) (lf 401417)) (node (lf 9076798002144061571270) (lf 1153055656166457382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141304224653501) (lf 1135006073687605292))) (node (node (node (lf 172037) (lf 954873084245606472) (lf 172037) (lf 172037)) (node (lf 1564861) (lf 747672308155727880) (lf 1564861) (lf 1564861)) (lf 1892581) (lf 3539287)) (node (node (lf 1171593) (lf 9371909871923351961676) (lf 1171593) (lf 1171593)) (node (lf 7047028807) (lf 936826793187737614) (lf 7047028807) (lf 7047028807)) (lf 139104127393965) (lf 1008913530458210348)) (node (node (lf 1581213) (lf 891797947900542990) (lf 1581213) (lf 1581213)) (node (lf 794705) (lf 7674593222366639472676) (lf 794705) (lf 794705)) (lf 2023543) (lf 9371720694350722990108)) (node (node (lf 90673421238059478307651620) (lf 17181138992) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510288969) (lf 140753058463792) (lf 6510288969) (lf 6510288969)) (lf 17249067261) (lf 7896107278036934131756))) (node (node (node (lf 10134560903) (lf 117660630564950) (lf 10134560903) (lf 10134560903)) (node (lf 4094009373) (lf 9002902895471056437256) (lf 4094009373) (lf 4094009373)) (lf 958565) (lf 3342691)) (node (node (lf 1946329107) (lf 698140414741495816) (lf 1946329107) (lf 1946329107)) (node (lf 128107668906183) (lf 7969669061156398088212) (lf 128107668906183) (lf 128107668906183)) (lf 139654017663206) (lf 138550546030716)) (node (node (lf 125906229502117) (lf 1130533258775068692) (lf 125906229502117) (lf 125906229502117)) (node (lf 16309199059) (lf 9076689887159191650340) (lf 16309199059) (lf 16309199059)) (lf 140204310421719) (lf 1008906382558887964)) (node (node (lf 91277957880799342247591950) (lf 1130531063778312272) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1810635) (lf 1153051260267364422) (lf 1810635) (lf 1810635)) (lf 3449251) (lf 9372080991117006307372))) (node (node (node (lf 9597722763) (lf 1144031965311123542) (lf 9597722763) (lf 9597722763)) (node (lf 12953575607) (lf 675616913140924428) (lf 12953575607) (lf 12953575607)) (lf 16577798375) (lf 3416479)) (node (node (lf 118209782145159) (lf 1130533257969762312) (lf 118209782145159) (lf 118209782145159)) (node (lf 13758980235) (lf 1153040261795479572) (lf 13758980235) (lf 13758980235)) (lf 1657385143260479568) (lf 138551552901244)) (node (node (lf 3288653861) (lf 1130531060825522212) (lf 3288653861) (lf 3288653861)) (node (lf 1098999269653364884) (lf 972868784883105830) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140753999134952) (lf 9298122869240100470812)) (node (node (lf 12148170899) (lf 1130533264412213352) (lf 12148170899) (lf 12148170899)) (node (lf 15101304989) (lf 8707908156658962727000) (lf 15101304989) (lf 15101304989)) (lf 3473695) (lf 918839888777412654)))) (node (node (node (node (lf 1204359) (lf 112162401321036) (lf 1204359) (lf 1204359)) (node (lf 1107989974220161190) (lf 7674521149379438624776) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15101305041) (lf 3293509)) (node (node (lf 112711552966797) (lf 1144037463540351072) (lf 112711552966797) (lf 112711552966797)) (node (lf 12027736550504451858438) (lf 675618012652552206) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 9224444023324234301610) (lf 1144021518205829148)) (node (node (lf 1286173) (lf 1044920335097200652) (lf 1286173) (lf 1286173)) (node (lf 7449747471) (lf 8707800033984021921814) (lf 7449747471) (lf 7449747471)) (lf 139104664576181) (lf 1135024766928781398)) (node (node (lf 3154485291) (lf 138002668585008) (lf 3154485291) (lf 3154485291)) (node (lf 9076798002144061472918) (lf 1062958370958917680) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445872513899808129212) (lf 1008906383632629804))) (node (node (node (lf 11074084997) (lf 963882482523619404) (lf 11074084997) (lf 11074084997)) (node (lf 2056381) (lf 1153012773199069192) (lf 2056381) (lf 2056381)) (lf 1925351) (lf 3473755)) (node (node (lf 14026907785) (lf 9371909876321398472788) (lf 14026907785) (lf 14026907785)) (node (lf 57730333745223) (lf 7969885230639977381902) (lf 57730333745223) (lf 57730333745223)) (lf 1135037413930401964) (lf 900827139535339566)) (node (node (lf 303139) (lf 1130531059349127182) (lf 303139) (lf 303139)) (node (lf 123709085556937) (lf 891802890870849572) (lf 123709085556937) (lf 123709085556937)) (lf 1684415537856004182) (lf 7379481341585722294300)) (node (node (lf 130303739076749) (lf 972886381565771846) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564384981) (lf 140753461166128) (lf 14564384981) (lf 14564384981)) (lf 17249067201) (lf 7896125292435443646508))) (node (node (node (lf 11208351879) (lf 963880283634581576) (lf 11208351879) (lf 11208351879)) (node (lf 12953559213) (lf 8707800026287440527368) (lf 12953559213) (lf 12953559213)) (lf 16443613413) (lf 3482023)) (node (node (lf 117108525670533) (lf 1130494775062216712) (lf 117108525670533) (lf 117108525670533)) (node (lf 119311039013001) (lf 8560027921910960783380) (lf 119311039013001) (lf 119311039013001)) (lf 139654017630382) (lf 109964250497096)) (node (node (lf 1026915284114751620) (lf 747682760361295894) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8929188018558074372242) (lf 9002947946860493013028) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140204310192311) (lf 918839887569453084)) (node (node (lf 131403384938639) (lf 1071971070926241872) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827019) (lf 8707836094666878156880) (lf 1827019) (lf 1827019)) (lf 3178765) (lf 954862088726675502))) (node (node (node (lf 24740957888517) (lf 963880284305670216) (lf 24740957888517) (lf 24740957888517)) (node (lf 17114325175) (lf 1153011673955860492) (lf 17114325175) (lf 17114325175)) (lf 16040911047) (lf 3359103)) (node (node (lf 963870385950048390) (lf 1130537656016338952) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5436448843) (lf 7674584207470803320854) (lf 5436448843) (lf 5436448843)) (lf 1990771) (lf 1008916274136809507)) (node (node (lf 401447) (lf 140754334023716) (lf 401447) (lf 401447)) (node (lf 65426915254343) (lf 1107976775717486630) (lf 65426915254343) (lf 65426915254343)) (lf 140753864818904) (lf 9372080982320913285148)) (node (node (lf 16308920467) (lf 1130534364192292972) (lf 16308920467) (lf 16308920467)) (node (lf 16980353229) (lf 1153051261475323992) (lf 16980353229) (lf 16980353229)) (lf 3162407) (lf 1135012670891589678)))) (node (node (node (node (lf 1597579) (lf 139650192015486) (lf 1597579) (lf 1597579)) (node (lf 9076653868811560468630) (lf 1153003977105915912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17248821465) (lf 3457357)) (node (node (lf 122891) (lf 8265105225299742343240) (lf 122891) (lf 122891)) (node (lf 1035945575462789314) (lf 738668407435853838) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7315497005) (lf 100067102187564)) (node (node (lf 156134677913612) (lf 1071941932861472780) (lf 156134677913612) (lf 156134677913612)) (node (lf 1504262754050588742) (lf 8707836062781040951318) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 16443547861) (lf 1144052856904466556)) (node (node (lf 11745452171) (lf 138004279394352) (lf 11745452171) (lf 11745452171)) (node (lf 48934106603593) (lf 1062963868517138480) (lf 48934106603593) (lf 48934106603593)) (lf 1720444884832141374) (lf 918839888643194924))) (node (node (node (lf 1105927) (lf 1135023666410520660) (lf 1105927) (lf 1105927)) (node (lf 2056383) (lf 1044909887320358920) (lf 2056383) (lf 2056383)) (lf 1990891) (lf 3408225)) (node (node (lf 1204243) (lf 9372081014206750490710) (lf 1204243) (lf 1204243)) (node (lf 7047094345) (lf 8560262105793049591822) (lf 7047094345) (lf 7047094345)) (lf 909419) (lf 1144021519413788718)) (node (node (lf 1351843) (lf 1130534357884059662) (lf 1351843) (lf 1351843)) (node (lf 123159329734856) (lf 1062939679261065252) (lf 123159329734856) (lf 123159329734856)) (lf 16577880279) (lf 8264925057125391384604)) (node (node (lf 1062952877763674252) (lf 1062958374113345606) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709622493385) (lf 9076734941847163109446) (lf 123709622493385) (lf 123709622493385)) (lf 3162371) (lf 8265096202707324796972))) (node (node (node (lf 13356032135) (lf 1008918478931624012) (lf 13356032135) (lf 13356032135)) (node (lf 16980091061) (lf 8781623031379431981064) (lf 16980091061) (lf 16980091061)) (lf 7047274567) (lf 3252619)) (node (node (lf 954848892909928580) (lf 1130512367248523272) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 972891882211819656) (lf 140747420860436) (lf 972891882211819656) (lf 972891882211819656)) (lf 7449976881) (lf 139651064447102)) (node (node (lf 100617059360903) (lf 747687708499165220) (lf 100617059360903) (lf 100617059360903)) (node (lf 7852466261) (lf 1153040262869221412) (lf 7852466261) (lf 7852466261)) (lf 16577896665) (lf 1135012669683630108)) (node (node (lf 1071961176664260750) (lf 1044953871208480856) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2056403) (lf 8707908152260916215888) (lf 2056403) (lf 2056403)) (lf 3375389) (lf 1144013273076580398))) (node (node (node (lf 9887797121270128132100) (lf 954875284074168396) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 17248559293) (lf 140746883989516) (lf 17248559293) (lf 17248559293)) (lf 15503777959) (lf 3506559)) (node (node (lf 5972877333) (lf 140754333794312) (lf 5972877333) (lf 5972877333)) (node (lf 5436448781) (lf 747680004737122326) (lf 5436448781) (lf 5436448781)) (lf 16443662547) (lf 954875276826345507)) (node (node (lf 860199) (lf 1130512369261789222) (lf 860199) (lf 860199)) (node (lf 65426781003799) (lf 1153030367398641702) (lf 65426781003799) (lf 65426781003799)) (lf 2089211) (lf 7895990184446622285868)) (node (node (lf 846776247694688404) (lf 1130538762775740532) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 17114603743) (lf 1153052362060709992) (lf 17114603743) (lf 17114603743)) (lf 3391789) (lf 9371846805035894243374)))) (node (node (node (node (lf 1089541) (lf 117660630548566) (lf 1089541) (lf 1089541)) (node (lf 516139) (lf 7969732104954111623176) (lf 516139) (lf 516139)) (lf 942181) (lf 3539279)) (node (node (lf 11745222791) (lf 7896161338824648720460) (lf 11745222791) (lf 11745222791)) (node (lf 1035945575395639430) (lf 1153011674090078222) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 130307900154029) (lf 918841537910636588)) (node (node (lf 19193315342) (lf 747682759824424974) (lf 19193315342) (lf 19193315342)) (node (lf 6510223437) (lf 1153049058022850582) (lf 6510223437) (lf 6510223437)) (lf 139104664461493) (lf 864785696924467228)) (node (node (lf 59926672416805) (lf 138004682096688) (lf 59926672416805) (lf 59926672416805)) (node (lf 5973401673) (lf 1044953867785797680) (lf 5973401673) (lf 5973401673)) (lf 9445881521099734106302) (lf 1135012670757371948))) (node (node (node (lf 4764852231) (lf 1144037462735044704) (lf 4764852231) (lf 4764852231)) (node (lf 1400987) (lf 7674737322161552801800) (lf 1400987) (lf 1400987)) (lf 8929278100447367282850) (lf 3514795)) (node (node (lf 14161191059) (lf 698136016694919176) (lf 14161191059) (lf 14161191059)) (node (lf 7047028745) (lf 9076861011850404134926) (lf 7047028745) (lf 7047028745)) (lf 909359) (lf 116560313475156)) (node (node (lf 1351717) (lf 972862741596012564) (lf 1351717) (lf 1351717)) (node (lf 7718232147) (lf 7969885242734605287460) (lf 7718232147) (lf 7718232147)) (lf 17114783927) (lf 1008905283047260188)) (node (node (lf 61026184060967) (lf 140754334302278) (lf 61026184060967) (lf 61026184060967)) (node (lf 1008925627905638600) (lf 8781623065464292442182) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3293443) (lf 9298122878036193493036))) (node (node (node (lf 13490004103) (lf 1135023666544738388) (lf 13490004103) (lf 13490004103)) (node (lf 1564735) (lf 8707908112678497615880) (lf 1564735) (lf 1564735)) (lf 7449927719) (lf 3187075)) (node (node (lf 1237015) (lf 1130522262853320712) (lf 1237015) (lf 1237015)) (node (lf 1044953874766045320) (lf 7969930269934786052116) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 7315726417) (lf 117660831973462)) (node (node (lf 819750800901554310) (lf 891802896575283236) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1098999269854716114) (lf 1153052357497307172) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 17248985321) (lf 7896125283639350624284)) (node (node (lf 401455) (lf 1130534362850115672) (lf 401455) (lf 401455)) (node (lf 9224371956932425629850) (lf 9076861048134287851600) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522845) (lf 963870387493060654))) (node (node (node (lf 112711552835723) (lf 1144026468424073292) (lf 112711552835723) (lf 112711552835723)) (node (lf 1728707) (lf 1153035863212032012) (lf 1728707) (lf 1728707)) (lf 15638241481) (lf 878297595318222876)) (node (node (lf 172041) (lf 1130493675819008012) (lf 172041) (lf 172041)) (node (lf 1062970472298815690) (lf 936831191234248726) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 13724936101522781798484) (lf 1008918479804039244)) (node (node (lf 7046832165) (lf 1044926383417786406) (lf 7046832165) (lf 7046832165)) (node (lf 135804250415303) (lf 8560262118987189125158) (lf 135804250415303) (lf 135804250415303)) (lf 14020088513050675347516) (lf 918833291573428268)) (node (node (lf 9002857884217955877012) (lf 5534689829625983565832) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 193520556769360) (lf 3506479) (lf 9371900848231422787630))))))
set_option maxRecDepth 524288 in
private def p20244 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c427544998ae21262318c57518ed050e097814282ab04c40aa46058ae2304a2c1c5710b0516662b985988bd718142f545df8c0a177a310c63f0c41180e31f863c8b87180c2e145bf8c6616fa30bc64f0c2d16de33385b68c2b199c30a462b8ce218aa317c6490cb1174633085d08003197c00044258c8e1092316c64508490f0631783c08c5718ac1e046218c620f022dbc62d07810d0e3108342800316dc00045bf8b7e00022e1c5c300010ac6237829680730ac401c420184f60802638c579190d312e13e8c708b1f15d42c745bd8aee16f214cc0550531305e2358c688187042c06144fb8af213ea2cec5770b3916862bb85a08b4715dc2d141638272058a0b0c13902c10bae13e82ea823b042408e4151826e05420a6c1370299053e09b814e82bf04e40af448f8af6123a2c6c5750b19162e2ba858a8b1315d42c4429d84f60a720a5c137029516462ba859096a7092c2c0434f80a60d3a14dc4730535179613785e496a30fbc60b4b4d847208cc1074b4b868a0e1a0dcc5130b6906d60da822b03712cf60258c549663012c593c46f18a92bbe24384a88c8309b432045f38c0617ca0b2cb3103120592566c3f918d50d3e09c820b1895030627b83df01820d3a54cc4870b36131a50ec48907bd180602b8c3e871f17cc21286030c8d0e16234827b14390a6e13d8055070a0a720b2c601169a11a40b282a104f60e3c025829a943b0a8414d438f871e2872300cb3d0c0205941528b4a8c0332ac5a642258ce21804112416582ca2a640248b5295332874651805302ea2c9a536c449195d05961c78a1d169a0594321c27b08d20b2c14d46098272190a1b4c545042505961c78a1d169a2cf45778acd08fa0b4c5a5816516a50d961b283c506d1059609c816504162d440568a6d004a029c54c803f194e18243094acd99562d2c031802d02062b32577caef19660b4c07e8b4a99672bbc07a8acd005a018a658c42909952d4e593816f16612d3e21984350039082629a843e807300e46534205840a0824122460f8272059227fc02106ae0f3427f85c18b82183a304c6610c120f345a7855f16a532be24384ac995b121c265453388ca132a297c1990489108e29984230a5d0e3e5a6838f195715945a94ca9823200c463a4ca788c20dbc1474ca5986a184a651c0f915dd32861e782fe879b111c1ab8286871f04145a5438d871a0f341c74c4d80ae313264fc345071532761ac8286993711841bc828e842b011c0314213842608c410a4c99800e000c0744c97800603aa14bc27b052d0806028829a83fb080411481fc8b2f15cc132859718673014090464380ae30ca295c4250a56190c330865481e30f241e1826f0b4103b6078800f01d9319e29f8c66896702ec06a44af896610a42574c95865e0f8c1834c938cd217e632785f8992309b41064c8f817603aa646c0bb01b5322e5cb8b9909a62e52644c2691889321e1a384fa990b04ec0c9801c9907004421f46518c921942640c1e5048931fe09c8471087d30c60c881d089f310fc2bc84f907bd19960978c310285171633285c518fb18dc20046118cbe184263dc3cb07ba0c022bfc5710afd13de2bc84f698f3110c15b828489ef13dc1ef4c778a42163263ac0bb01ad31ce1f483008bcb15dc1fc854f0b41171e130809b0245126612484990b0513ae24984ea8b7b09ac2d1437d86fa171c2f2458f87de163a27ac32709762f8a06ec5750b1a163c27a844f087d036606c800701b916ee00085bd0b7531c624682ea98df15dc29a85a1079a13ea636c4030b32197633786348bab19742ea4c6b84e21692634c44d0901319e137859e98cb07b41224c638a3615aa630c1e5041d194e00a80ea8b4b15dc2d2429984f60a622e0c5c10ca524d649b893507bd317e319860e85330e04160829898bb0b0c62dc46918a9316605e824480d704340354c5784f60a6262ac27b0535314e23b81d2988f04e46234c4d84f63132623c16508d611dc16d45e1988e1782628c4b503ad0c6618c85e78b92179a2e6c5cd0bc1313e24384c6989b11dc14d4c4b88ea0592624c0bb01d1311e3388634988b06440eb4c4387d20d8214fc27b053d31063128402987f09ec23b829e987b0f8c1978300987716b42d785a71119195e30585d38cae174a614c4431851186e338861a98730f8c1804c378aea163a61ac6610c1130ce23b81648c4719c4311461d8bb218da2e4c5c90c3917de33385f68b9b173431a84028c4b303431b45c78b8e1892618c60f0c6617b2617c3ef060930b61278c189857124427646298c1219843144c29888a13b22cfc5770b3d309e24384aa984b06440e94437886210dc2634c23884e10a42634c218b9619aa60fc06d09223062326c5c90c99304e1238c12983b19bc33145958ae612ec2ca4c1b827604f41224c19832206da2f7c5ef0cbe181a60bc57504b6129c2c845818ae216022ecc6670bb1305613e827f07bd0d8e06284fd06c5304e24a85828c830794267c19104a60912266c4cd085e133a2dcc5b90c8210922fdc6710bf530461a28362981f063427644eb89d6160c3258c0d8cce1992604c5731811302e33885e0981312ec1328599180f048c602c6770bd318fc2f4466f8ce219ba601c06d036d3006114820e97ff19bc2e686630b05177612981b28b97172c2ee4bfd864e100a5fdc2e505fd) (ReplayFast.packedGroup 6 0x34c6085810d1a6d1a4e698822d047e06dc085810d0d26067c0d188fd1a6f053c09b842b00391a4e116823f036e1a4c69883cb07ba0c1469b869d1a7702ac69d469d8216043434e869f003934ee17a82fb121934de11f810b046a04340e886911a72007469b869c9a731a7c69bc09b05f623e269acd3502ce05f44664d3592ae05c44644d339a6605fc0b989569a6725940b3897e9a6308b411f81b70d26042c0868d31003a260c09b8d329a6308b411f81b70d26260c6988d3382ce25a2698c42b029d1a4e1ee810b0796043409c801d08560c1434989131a62053c4b44d31885611c40ce869f05ee27240bf89e502fa120416888e48d270f2c1ee83051a62067c34f82fb0d260f2c1ee8305033e1a7c17d822d0926246c354855f0b2134c62158d3103460bec34f4d31829e23f2349c4e1121d1a46085810d0d261a4400e4d2f833e23f2696c0e3023d18c61f582570c6134ae03881169a530c7c0388117198e33da693c44f06bd34962bd848d07bd348e09d813903a1034e0698d218a360d9268fc19703ad347613e82fe8a3f143c28f843e9a370b7c16b8469053d0236046811c9a330f541e7838a9a2f048c68ac5e10801344e52682a91765344624482ea9a1f09742c64ba983ba12f45d44cf987e633e2686c27103b314f41fc85a083ab076411981d49a170cec3154d09969a074a683c3f70b5a09c42d1434b84d2074a061c34b018534161288c368393063c04d81c89a0712f42ccc2650b313406228814e99ab031466a4c518126314267fc5ff039133f629f85a08bff17a42ff4cfb831e07740d44cf984ba30da67bc2e305f933d62d88cf38a2a1632648c157192133be0408cee99e3099466f4cef80f20072676c1e503f533ae2898ce699d3037c1094ce784b616c4672c3e50b19338e337859899c3055c04f81d099bf12ec2cc4cdd8136049266dc1b119b311440a84cd7849612442c14cd589fa07ea18dc2e30635334e027801c99a3179c18d4c93892a181464981a6999f08e40d94ccd868a0d7a665c23303653326611864682c311ac0b04cc78c2e176a65dc453029932d60d88195095131c606f852704212fce226814c97bf015462b4bc5889a2eae017814e8c7f0b2c31f4b47817e00725a0c3f70b412bb60288b2695970d6c65241a1809e068255fc03508a607d40a8406980d2312a1e0c2fd0c2e0f0254ec05518b52a2e2348a8a891f0b942474a9b83ca084254ac05118b52a2e161820094c711dc0b145318a62298c0c38baa8b0f00042e780768a632eac2c38bf3016614c2542c1e504da08424b1c3c3071525862138c5492bf00bc031467184a630622c3c3070b0d195604483028c93012403144b3805e0124259464788ca1202321c51b18e118be226814e8b0f161c5e2830d014e2afa2c3c0b317bd14c62728bde896711ac22683538c1e058c0a88641029d0c2611981b6860f012c321414b805e052a181c303078e0c1a0d0c1cf0c91046e283843e807b046c01e8a8b034203f454d41a182362a741698352807b046c01e8a9d02ca0c2454d810303422a12211c4f1079a14c4317860c86a719c40b2430985a619c208dc165061a046a0d0c049191d046e01e8647009202b4235860f02c62a7416584790542059454a896114d6019417b802506122d040e68b2f016e2d0c24384c70b2614fc5a3811b15da32d407b84230caa30d42e8828300ee01d41a981a11976045208dc449009202b4535896312be11ac0b1860f04da080c1228587023600b4259864104ae12aa2c3c02505ee2b2c1ac82830c162d242e9858700ee066c2554cb984ce09e25acc4010b6e18da323ccb90c8d2d5627284d916712c960f281f688eb11d40b1464782ca2c943234b45833210fa5a0cc3f16892ca621784a8964b00f40248c3e952b2a545a082d3167d2a5616482cb16a900f654a8165061a00f232bc51b06bd00f654e8165007a2c8c59282cb09ca2ca205bc44500ca00940d180770cae0a1201ec165153a017c5ac864705a62cfc01e8131054202b405b80fd15d902de53582f7004a01946478acb06b20a0c30380b700012d66165804b198e13945ac4cc780962cd426c8cbd167133161fd812c998709bc1224cc187ca162265fc047191d32f6237829e997718ac2eb40b7816e03aa627c3e106c1304e1f182fe96b30c3c14f846f16b12a766518c1300922a745458063005a32ea54ecc13009219146518165189e018c0168cbd061a2b2c07b8a9d167d2b3e07a8ace989f059460980490c8a313a333c0250ccd304e6098a95952e05bc54a4c1382ca0c346094ca5888e0a1a609cca3182618fc5768b490aca3292609c1650ce20594659830d182532f61868aec997703d45424cb9861a0592652c0fd167d107620e828488af009422b8667194a0a3a65bc36107aa0c0265ac37106e62d1a5a2c30f061a2d12659c04b18ad18fe025863e99570b9c0354ca792be258c1ef4ca3842a001c643c04701d531e6224848098ef031c2dd4c4f861a191a609cb41164a05cc5974c0189ca13745ac4bff980209e254ec565169119c654b84e51539199e17b8c788cc331d463184b28cbf3034302465988ca313a327c64f166a05bc594464f82ee0624591464988e2058a323cb2f09ca2d02322c477053918fe234829c8c7b15c45ff40c1982a0302319c04518a913fe15e84fe89d7)) (q (ReplayFast.packedGroup 6 0x241416189b3120a0b0c35f89e9062a02ac49642c38d7e120c19e823f045a112469781b1130a22f44ce82c311aa23a422e802509020b3446e8d3d134a23c269ec48105420dbc21188ed157e040c461499d91d208fc11a846b08d2119c27788cd03a600d40df899d118623c446a83d307960f6446e838706c20d641b787fc930b120c05586bf1a7a11ac23489849a7b120c055823f0d7e08d40eb833d08920b0c0b1898582e2247e4c28975062a247a161c2c3090134be4f284831a5e157c47a4d2f98a608b411d8bf31a6200d40fd4c5382f6232235fc33d090e1afc6978c529a730aa469c4d3b898e169c67e4d2f889212ac232822d07a608d41e584c70b4e16342aa85a098a724142418b4f830e238235fc6bf13cb061c24149a188ca131a35fc483120a0cf4116823f0362238435f8c5d08ca05bc466860f134226962ac88f49343042c1e9823504760f641c380eb04211afe23284510d7d26762b288f492db0a9c46a4945847e08d408680a118a6080249fc57309760994636493b8156236248dc4e511b124160c484828ccf042c084803501ad16e64788a9911e914062438c7e8907140448d8483132a16e424189950a02199c1c9810b021a007413d8905127302cc16a49058906265428082bb120a0f741e580b3131a0c0417b86ea91f709ec16d450189062654280818d11a2199e0178666912710bc25646f7828a06c2333c18312b514064c8850109062654059818d11a118ce085810901ad16e609b895b027205b44b84501867a04340858501003a10b421d822d047e04dc0d885b88a0326342418995120a0cf41ee83cb085610e418086670c1a194425489a70afa16144d084430a02156c27889a48907241419e83dd02160f2c08684830c66007437b898d06020bdc49c843908920f2c1ec8393134e12a42c289a106be0d5c37c46f7890613bc19e86f7132202cc48d46f788921afe16684808c670cf4224823f045a0f2c09b843b036218cc4c884ab0d23158c3484633867a04e409b822d047e06c421d8449046a0f2c11d84ab0c6616342aa8515041e1ae2319c393026e08b41e5823b07b2157c4d0835f03f20d5c35f45b998f612b227fc2a1090113be085810d169d120e19e8449047e08b40058009112623443198991090613fc277842f095a06c401a88fa89df23444c884ff0892120416184ef1312121c05585b889ff112427f8331090116e64918315133913fe11f823508ca11ac234899d03a6262469e83151245120e44988d10c66264415e801f0012002c19e8449120a263463d82f71276120c24384ef887e12a4277857d0a0e268422384fe8907264422483cb04760f644ce89a70abe15644d0835f09f626942238357079a13c421f845b0dee181c24185b89277224c05a823f046a0434232846b03a60282449c33d112624e63198990912700b449c890507960f641c9835906c224ec4c68c7b05ee0ad4030889292770e4c22483d307b20b44240846908ce26244d28387054a0dbc44a491b820a234247dc10112711eb623584808d2315942c646338aca269a19ec33d120a26643488633034a1eb44ad4633867a1a4431987ad805e00d446880ff127118ce1e583dd060a0cf4482899905f61114348822d047e06dc31988d10302256a319c95b003e00b449c8109028617b462f8d3b05110cf6348822d047e06dc1ee83cb067a244c18287ad11ca00bc697863300c226dc47d89310152272417b82a30f4523ee05989b7061a2722319c33d0d221eb4472863300c22c9a319c33d0d221eb4472802f12d208fc11a816702fe260c4f2846b02c60b2c31981d6917702cc4e447ad867a1a440be8969006a03fc4a2433d8d2208b411f81b712da061c19e88bb00c20f641e5802d06c20f7418288fb03460bec3d68d43127e246c593893a9a87042469dc0c90e4122ee116823f036e1a440c388fb05f6061c4b68691045a08fc0db88fb067a22ec59388d511ba068c48d4d3780ca01da48dc3dd07960a9418287a291770a843488187045a08fc0db88fb0d3602ac05b88be867b08b411f81b70d22061c48d833d0d37138c46c433d830e08b411f81b70d2225b448d88bb072623ec0d1801f07ba0f2c18e844505f60c1434d841501561ec445f83ff00ca02dc31a80770542173c2e98b270c1623541448d3700020cf4188862a9a6f00fc69b491b91f60f2c1ee830503460bec48cc02d005e08b411d81f70efd23ee45e802f005a34bc270890f11f6157c48d48fb91f608b41e5823b07b224640ff83671a7535060b8897e9a730af44d740b785f602da4b6c187047e08d44b681d709ae34e269fc0a703ad34ee1ad87809a73029c4744d37815622fa4b6cd3909ae25b40bf81671a6d34e6348802f09ae23a40b8818b1a6f26144f489ed88d6058a349c37f04211a46116823f036e34c4349822d047e06dc11a8d371a8234bc34e869103ae34ec489896905ee2724054817d11c91a46697810b021a1a4469c89ed037e260c09c801d0866058a69cc691021a0284085810d126a04e469c801c9a5f34fc69789129a830f741e583049a7f06740d18968926b24d40e081bd130924d61ee83d307960f6448f81bf126934f608680a09a6f08b411f81b707ba0f2c4cc8d3d12091a4e116823f036e0f741e586931332241469b8d3d860a256c0d282fb0d3934de116823f036e) (q (ReplayFast.packedGroup 6 0xa3e070818112d1038602c8913051e260c4cc80e1014604be0b888e481c30164489810d0066042c0708137003a09ec09789b681c3038402a804b055d0a3e147804900a60abe4aa80f911c90a3e02c8913006604dc085810d003a09ec070c9b701c204be186893081c30164052891280b30384472812f126201b419e804d00b10386097893100da0382097c06d025e239418689b700960cf2097c093063a01b402d80b481c3011419e4077806a34c2039c24b0b05019602b8a6280b303e44aa400191a2000445f805901561a6c472405980ca007c00088bf00a2013c466804d11a208fc11a807311d2074c0df89a500b101ce032801f000222fc232807280eb11243234073890e027c2654065800222fc46888e109ca24ea02cc8c711aa0f4c11a823b07b223c410b839106f21f7a000c8d1003e000446a805702de2332000c8bd004a007c46888bd051e237402c8053118e01d411f8093046a075c157803702b60044001801300ca0cc40004065882a0cdc15082cd016e23844728443090e0194303817f00e623241a884510c6612a40a888c30a3e2b2c47640658c22326c2dc4001803e234445e828b00b2014c463803701c2019400183dd07960bb41828077070634dc2e78001084204bc142835d11910e0e0cd845c80ef181c30580010ba604bc03b88c9033634021aecc1712da2382157c093016901d604980b5051e237400f805900a6231c45e88d1062a23a4238807501ea230a03ac415000618cc1ae835111da009422380730c16174c65688e503460bec69b4073850e0a2415082ed066d016614788dd051622f4032809311a2007c01b8003047e042411a88cd03a201640988463037a037c05a831d082a0c5447484cd055e05542f88c3507060a3403988c30c660d741a888ed004a3292039c5d1004616ec063807300ea066c0d1819d05da23944648451195d0e0e39a880107fe18e42ea8107004631da157c109082a04b41e98235070616bc2d0428f8136007c27788cd00a6231c1c983d307b20a2c1c482af02ae0a3c1b888bd11a208fc11681b711ca068c3c6428f847e024c11a81d7003e014c45e88d1006e000c20e828f08bb067468088c8851f0a94463837107260f4c1ec828b07121e9c1478a6d05b5107611f8093046a075c243801f02b6014c4638371117a00dc0088003002608b41e5823b07b2066c0d8845118fe054414784a90a3e13ec54c858c851f0bb401282a51a6e173c2e986110c16107414742af855e0c5447442af88e222f446882af08b913be0b788d0855f0e4c14588bd11a208fc11683d307b20abc14688e108ca133465681b711ca068c3bb84838a7a0e1a22eccad016e23921c2c4190b19007e16080b3003d0b0619e83dd07960b04180838508e2117448289c509de183a22ec48309ca0cf416083dd0796007c09c8301070a11c430784ef0342120c22e823f021608b408682f70a6609ec00e802f036225940ce89188a6724b418689b289df11c424383d3046a13ba22ec2c1070a11c419e848707ba0f2c18083d3046a183c22e890f09df112469d84a888bb120c1608385034223e400f81390216043422e802f003a09ec186890888bb05fc47e43858d62120c1c289cf09b627121c2c01f058208fc11a8385005e13bc29943858906007c16086b108ba0f741e5813906020cf411f822d03621afc1c2847700c231521c2c3dd07960c041c282f700c21e8c15182b713651afe085810d003a10ac21c84ac88bb066c47a86bf08b923d60178d308d7f1afc0ce8c008d7f139448746b1803e0b0411f823508d614ce69f816288bb24340ce81648587121c29942c189060b0422e82c3054234cc1ee83d307960f6462d86be8587120c358823f058208b422e81b1003e0f741e983cb07b20c0469982c305961afe35f8974858734cc1ee83d307960f6462d82c30d7f059c65346b188ba120c480816711f91a762d3858c85830b0435f88f5047e1afc1ee822d08ba06c4160801f09060f2c151830105ee1a74358819d00c21e8a34ec69d033a1ac6186891c88bb0b0400f8483067a0f7411f810b046a0f2c0868137005e0c04277801d08ba1afc0e888f50d6232b449a46b185ee1ac247ac30d11f11afe053801e88bb09ec00f848312120bdc053827b12ea08fc11a81d1124e06f4358445b82ce0592160c45d12f1007e160801f13ca236200fc321003d0e1622d8908803f0cf4241890505822d3c1ee83cb13ca007c4648301128a119409b8449090e131c254823b07b20c9c47a8585153216a427d86ff087d007e116823f027e06c44f28483067a2414160801f169e0e1446a830b11d1116e1858916870b31ec536401f8906241400f88e10d7e0434085827b027200740be8965006a03fc4a1401f8d7e0b0419e801f089209ec2438c7f07ba0f2c11d83d90c1214e418084fb0a0e12a200fc385003d108e084812c803f007c62d82c70582108c08289c08847007c62d82c70906041426e89dc803f316c35f88e911ea0b1c46e810d021609ec09c801d003e15642af8c3f11e223b41b5845b0845251626e88e88d7f2794466845d82de120a161c97912ae0bdc0ce87a28583241424182c311c211741608d4104f6042c0868139003a00d40be89648583120c48282c311c2117411f86bf046a0b044a281d702e2298c4bf42c192860b0408089d688bb) (ReplayFast.packedGroup 6 0x24d22e7c25b0b9d359612d85070b19358e12d82449ac306c42438d5f88a212a26aec26b0b5e09e20e5c269049e072a277c1ed041d0d361a684fa8447302c337897c83c70fac27741c58446078c0e24d5b897612fc4044d598b6609e24c8c1eb042116261f784a10a2216222c7c26f1321046e1f7858f0b1a126c250811a9a5711a421f4cfb8a2616222edccfb0bb634aa67ec23919f92ffe13385af0a7e2ffa0e2c20f02a607126abc4511a9935560ab81d09aa707ac1224d51832230646a7c1b30066054622681509a9b00bc0a84d4b981619bc4c1823912f9072e0c88c1f0ce6178c4be41c78396087c0e34d49889a06d26a3c4d50b05145e24883028a13145c28489048a4b112c292491b88d6246a60fc24b0bb2303460f497d84ca25f260fc8c3183e160a6a2c53b0901350e2ec81149a8309a413c4a6d849629b4461450584fe0d7a281c033006207da20fc505083e140a482c4c3120934fe23884c69a7b000c06b4c9384ae324c2c84d3b83f600d40fc4d3584ca0482699c265024534c61f4830507aa0d9a697c177145d34a61d683451885052622784aa819b03340a481fc99fb166c67e4d0f827604e40e944e98c9a13a2603c59904ca301a680c1f7194a053a611cc23029d33fe0f285190a1623a2297c57b0a5d33f60e6820e99ab0d141d68cd387d20d7a667c42f0955320e1f48c82923315e448c4ccb83ae0744238860e8d3b095c28a869c996314542d388be811b0fc412a808c8dfb1bf437f801c9937146c1f68c9a930b13f44c2498384ca302c3378982994f09bc67e4ca583ee114c0fd4c9d831e248a1bec39906f9326e0688c82992707e422886a699070ebc6084c7b8a7e084263bc3e905fd248e25f892298e3172c33b4c6d83062da2536c5df14d9314e064811498a3011402481d09883332c13c4c3f886610e426349a584a605144d24c338016006c06b4ba3869214dc285894286fb0cec1be4b4f84ca30cc2cc48e194c205fc5124001867a00044704b45854e28fa566c1e5041926ce03689b2959728f456b80f3160925e61258978953303dc5044a6d8cda15fa531c9e90312238a4f4c8d3031a265a4f2c04701d1277611c81b091e30fb447849d78bd219dc2ca49c983e209124e2c66b0b961afa4dbca2f03022cb24d9c5cb118526be58d80f914b926ae0f2853f041d03be02380ee934b00ac0d84475809211d24cec1d703a211c44ccc0490c1d26565d18b9f09a62e82493c271124d24261f6890885f30be42c1498d83ca25c43208579131926462a785a4931b0794320826d0af623a24c4c4c518d5249e26284c3124d03c62d3853f01e216324c2c13f03f1260e2ca8c71024125fe09e892c92fb1664628812292f3160c61088c292eb15ec0ca824492e3094c0a389018a3207e20d3c495031e069a047c08f120125b6606858292d3042c0f384ce8bf3092c2fc8114811b033404645f998422d4a2edc5f90bb52596029816292b7032c066801c92af0f0c08e495584a608e40f881b092a3109c658494f847208ac0fc494581c6218a4a1c1e909f51a9e0fc81fb006a053a352c6a50d4e10fa49ac4950f6124c629e8acc925b079c00e492784a6133c60d81e9087d23d61f488f506bd248e2e3826119fd24061f8811c8a9b1534480491f83a6246c0eb491d98362d14122491b809e183a48cc1e90489245e1228c1b032a10fa489c1470369243e16f82d500960a7a486c14503692426068811c920b131421f49018a9210fa1a3c34706bd23f65a980c509fa0d9247cc259011e06da47ac3d505fd23c612980d1011e0472476c4930b0523a621f88e502b2083a472c5390a8610fa468c24b192523362b98c6c8f5b0b443d64457848e34a2156c2ad08ad232618f8cf6804f009c64e48c7848e34aa2f8c2570be1230e1258116917f0fcc687464580ae191245dc265181619bc45d48bd99e219745fe48bb8b2a048429380df071520061958402819f033c08e477784961764606811519aa2d4a35fc0c90d63092c08a469b87ee09bc2d04611864e18421bec37d024118ce07181208c230e7420246078ae6100c6368635096a302c6448093024517c628a858a80cf074c0eb806719a517461298ccf03f1173e253858e841314ec10443198632047a1c4c10b021a0e222ddc4870b7311bc2634533876a15b2277c5130b19118e46c88d109ca238222ec45d135e0ad44d5445d854a0a8c4e04421811212a2000c0010162246c468441d8026320a1eec0a5003d0e2609b803300390a162218284870731042c1435d80ea016219ec18d030e265203ac33d055e01d4000835d030e03e44a8435d80ea0cf41578001003e014c0ba818712e10abe01982ae867b01d419e8c5311a10cf60c0818712b50b0669a897112b605ac46842af88a206bc0a7407580ea011c160407586ba0cf41c180b305a6018c0228049009601d405682af02de247a1c1c0ad003e01241c180fd129e05bc4a84383932205bc4be435d87060d744ca816f12fd0e0e1ae818902ee25c21aec04905810cf6001802b003d0b0605980ad05810abe00f804500962634491830d13110a3e01680d680b30a3c4cc80590092061c472412f81620c1202cc999130604bc02c88ba851f01644e480e18162007a02cc0e1063a0f2c1ee82ff00b2244c157828f11c90abe11f822d0212043401581b30121)))) (q (q (ReplayFast.packedGroup 6 0x1094479820d06fd109609884f1084a17cc0aa42998aa20a6447182a10096257a2a8c137089a1ef214cc2bd0572271c4ec82990aa10dfe2bc857708e60dfa49ac57b0af209ec6d344d18af6090411b857708de2bb40e884d0924f10644e1486f91e6156447b47bd8af615e413d8d2a8aa303e44a9437f86fe15423d4c9bf055223da3d3c7a711be0aa44d847a7854a0af446b47a3856e0a9c4d64795936a0aa447146658656194624983828c3b12f4466460d813632722f7c249092a0e0a233c577124d0d3e1a784670901174612b83e519e9117e06486b10c3a2dda155c2ab08be29222e0c10315c913fe27f8a5d0206282227fc10501fe2b9a0a0c14117720ad45e0445f857a2f02220c0fd142d0aae15282a914b905060a082a317a9050614582ab0281107e020846709fd0a260b48b70828703f45894141854a2ee2020c34f089a11fc233855d0ab201046df82bd054a1ea4512854502d226dc52480570c1d01062ac855d1692050420f849509260d3c226847f08821554233855d0ab20ad41528be50b8215144cc87a702862cb414d804b015e2a2c593886f14de2a7c57a804116be00940e1845f051217bc0aa45c1854a110431f89350cca2f2a20fc34f08921134233855917060a94024860f178e151431f41418f2a1e8c224844d0aaa05040f0841e82831e543d18449089a15540a0841f8f3e17444114141869e15642ae87a30f2a2e9415e8141083e208a0a0c44d0aaa286c3de8140883f15542268d9d03fa1e543d1847f005a018c0238049159a212a0a0c34f0892113422085550aba15640a08ba10f4a0a940b48a39171e2dac6e1863e8283050424b81a50b82183420f82b51749107e20f8b9a8b83060451d841f8512170420f460d85121834328841f015e29d2437cb6106ae2d5a3dec35714751e561a787a3089215642f88cfb0b122074140881a869f1e8c224847f0ab20d3c43985f110310d3e3d18449089a11fc2aa855d0ab22064421854503ca21bc4b881f90f2a1ef424a8bef178e2e0c1b8834f16412dde1ca8400969311346de4a6587d20c1249ac44d16ae2d2415e863f14491ef611382290536191410647a38892113423f85550aba15643d187bc90570f841af465d880619742ca47bd8b161ef46db882a8f7b31042c587bd126a36dc6c781e10f0d24d6059812b0b1636dc41e832d17a91ef62c5812b074e0e7c459854510d11ea63d4816914491ea64db8645054a29221e3c3d5078e0d7a3d2c18703022cda3d1c449089a15643d187a51b8a299405985ed815a0c0a0a1c02902d2050c5c385ed06ae317c14447a58ab215743d1855508fe113422487a51b811e9e5a4816916ed1e9624a8dbb19421ef43d4839d07461e9c66687a48f7b0e9c1d2839f0f6e33343de47a39b821124226847f0ab2371c0958495092624d462083a70f4524d6620893497cb05945f2866580520d5c33282889b8f112422685591b8d3726024816297072d740b48b829b8f2eb40bd8b5c9b8b06045ae4dc38a8a18226e0c44d0aba15646de4dbf96ae060452e4dbd96ae05ec5d24d3d801e34f2620c24f188136ee04481b49b73044c30e83fe9b6f09346ce827899430ccc1f18ca1083533361f48ccc96930a945a4458b84a2162a608c3e1075630426d1c3fd0c4a2d4a28bc6370bb23034461807300da145a50ecd27095215ec50e4d9f8b6634126bbc5151b3d35b62d98d6c9a1f09c42cf4ce388d20a5a247c49b091d334604d8cd09247026c4914b47857e368a1a6c25b1aed07be0f7834c847f08fc1ae8491045a06da303c2650c0d019e68780668caf338c20040d38a3614140698657168e0d92159cd97056636d615b8a529b67091c08b4a218312061c0bd8a209b63089c1084a63848e298a1d0c39b07421c120b5ca3302d62d926d7c5d90d7d36b661084989b57014c6474da98bb2230c0368253036e08e43bb4c038eee230c11c8c02853b015414e4da788ee10fa3d5c3a70f5536960c681871b470aa45c64d919b2e36445294a31946e0a9c5184da1848e04526cfc2570b21338e67186349b3b08c411381f89b37146c1b340bf817e035a6ccc16702fa28a26cac1371b2928b61f9859093d328b44f44a6384961e7a484c2551211190e0f48642945b061c5314177945a05da6cbc2bf05522eea6cac13b0365364e15f8d91854e29026c7ca3503022cca6c6c79505021e6253ec19f033a29f26c5c44b089a07e2456c3a3073a22b228fc2570a3e1642516c189030e05bc51645cd84aa25fc0fd81f9026e256a08fc5cd023d3626041801c975711445d54d159a2a047a48bc36103ea0d7a2a4c253122d0ace5d88bcd0566292a277c26f0a9213ba2f0c5e10241330e68a812096d315dc0f28cc282ef05dc5b4818d144d05de0ba8177146d0136026804f159924b660d892d0489361e20185e10245361651a80ff15a9360e5808a3501e62b524bec66f18160644136897c99f70fac67d45db80e2125c2ed4d81824e1cfa6bfc2610c6513a627486749afb112422785669af711246134d7987da0d826bbc4a30a22162a6bac3eb06bd023e12c808e819f0fb412c808b019d35ce08e8abf0361352e1368d4a9ae315140754d6f84a2099c6ac4d6d84a2078a6b5c1c316e135a601a81b089f311cc27c4d6784ca21aa4b6c495049225b2454c9351152125c3e149358926) (ReplayFast.packedGroup 6 0x12161f1828488b3043c00d800b0532035c12584590bbe19b403988ed09c61be406481db15a9116635f83210df1111618e801b0026002c00b844507b61bf222ac1030d61111621c8433085610f40aa87070d7e110e2ef866d00e6181424886550d491076205841118290be618e8bfd0c6e1764606838f05f2230c039806d09220c0c35f86f885f3092c2ec8c0d05f2230a1c7c5d9181a23f435842958746100202cc38f0de210742018059049618dc2ec8c0d0d622d4c06284fd06ca0a5220ec38f0de2016418e841d0c6e0c7c20086eb02aa10961d186ec883b0c7412585d9181a230c039806d05f2124418186ea87030e041af43db85ee0bd44bc43cd984201ca1c7c12b0db50a6613f83e105320e061b0836789fa03142fc429984fe20aa02cc39305321bac125857d087210ac25484930cca23b402c86f10cc619ac2e588c70d320d9c37a840d06b50d9e3378d030d5e25f4367435b8aee0fdc60a435984fe176460686b116a6031427e8366859b18dc14fc5d9181a230c17d807285330a6418e84150de210046d1829f0c6e0fa42ec86ed06b61ac214fc27f0802368c31b84fd0bb21ac4062835b06ce1bb214cc28507c61bc428b8400852b314c376428584fa34741808491042f01b44bc41db86ae0d642fc415584fa09fc1f4835f18ee0c0427e849100da29b2069c4870916075a05bc427112502a6623826d13d901165a38a308073092424a8582806f18dc5fe4027861a0c2c49b4021804200e4304805708ee154401b805b004e0c7411b823d189a0a7c16f83810d2500e602280210aa200dc01384df0071011605b80210aa2279c01384e5133500860108044806f008401b8551008b262c013831d008a138c0ed89b8806f00dc05440af861e24a2054c021004e26d405b84df137100de01b80a9015e02dc2bd828513dd02de013831d008a076a057c4d9004d02a601b813713ce114449a899702de260201bc037015202bc053892f015a265c05b8910815f137c01340a9804e137c47140278042085c054849101a6009c05789b502aa238a057c55111ae02bc5e24027804e00840c3898a804f1544069829513d6085c01380a8852b15ec142c5770b71034e0698217031a15ec2bb828502aa16e44754285804202cc46b40d381a6085a0aac02f00960b1403140d389a602a601080d313720a5446b8bab03360abc485802502aa26d401b81db05da0a1430585d31a6e02a4494429582aa26d44c5857b0aee136c4dd8d3f02e225da0aac98b08a2055414a88d702e225dc1988c16852b262c3d6816f12ed034e09b855101a6279c2288935132e26040b880b311c505e662684d081a704dc0bc893508a2313416280d282f30a544b981790166234a14ac173031602cc46742178af615d40228217004226b42a88295138d008614c8021059a271c0c4898e859b0084022844d02aa113414c80210af615e409b82cd087e11ac4bd816f131d0b36005862f053200841668241045e06dc4c78013048208dc0c3816f11b625ec05181d713d90b362bd84650aee131a14cc57b0aee0a644d08021008a076c16689e709c6265a166c021008a076c14c8241045e15dc1bf82cd00da06dc1c7802f18450e3e26f80d286ff15ec12082370aee131c266847103a10b360d082cd06fe25cc0c580a3119d0dfe0bc81730146234a166c90702e6240a14cc299004201140ed89ef09c6267a14cc021008a0a6426a81db13ce008402281db0312266a14cc44d0af615d425484d509ba266a14ac4e1131d085e6af89cc83b715ec2ba8d5e81a7239c0c5899a8043008405989e8807305d44c0402789ae265a010c57b0af20f2409b844d03b6085c166833102aa11f421f841d002e002c0a880d3004215dc2bd84c713be04dc2bc8295087d008609b85790af6113421f8017083a0f24005815101a615dc2638021004e00e414ac4bb052900e62ba89ef06ae1be42498708804f009c2ac855513f1009e4fb855f13f5008614583d10aee0f5c293836f070e008425d8710804300dc4ef89ef13ea008422280390c2630d41e6802713e62afc4a442958aea15dc38187170e16124c4ed835906ae251c55f89f0842f02ac0ed844d0c8e305c10b899f02e2261a10bc217062a249210bc31502e224820edc0b303b502be120822f015d076e0ed886f11de113414580370af615e41e883c907ae04dc29388f70aca0d7c46f838706ae0dbc44a870508fa10fa0edcabf0ac6231408188de82ab15ec2ba84a8808b0f6c1e48301055e0bfa01bc045006e1e9c0aa85650f5105560aa8045006e1e520aac2a7006e011415f88d6815f02bc0db404582aa011401b80b3002615ec2bc81370f46076c4d68929136a113421f8465061e26ea0edc155016601240228237048207442bb84cd03b6249418a899e83b715dc26681db1256137449b41db8aee133418a830d13a10556150895e826304c44d882a3138504c615a82a5135900de13d857b04820f6c2bc824307a208dc1e48577047a04dc14c8443057e0dfc49a84f9087e11542378425006e0154028804b052a085c0ed88c1119e23cc47581c302621f7c3f28155098214a41c7442585320afc09b837f126a0a844af88cf02e6234a1bfc29905760afc150845308a2109c2218237047a08044b0803700aa015c02588cf11be239c47788c108b2134447584850386)) (q (ReplayFast.packedGroup 6 0x2eca305c39d01c6330a13fc0d104fd17ce08483f1182917b613582788ba7093413c45c1849e09e22dcc5150b6622fa2a8c0851831043e08785510d1516a61908cf689b3021c484410f8dc6043c36243ed80e630742cc439b831e0774468410f87da0934087801b0016035c26c839b09e208c413c43ed80b235b4389427f84fe0fb46cd457d87e2021c08e4551824e1b8a295c27f1af114a612e811c8a2f09c46124505849a33b227cc3ef0d3913c628a825703f5139e0f2826f18f513662d9839a89ab0bec53f44d183ca1186133820c883b0c3454443e78e120164344429f84de26aa142c0c91b71038607085d102561af2077c3e507ee16a420d40e1853e15dc00980e1053e0fdc0a085ad08361184095829f07ee16b420d83e307c209ec00d82d7194e055407786e7053e0f9c6198439085612a40a0828509260c845e78ae301ee2c3a142c2850d0d0f9e08483e706b50a7e20e814109a210e421984c709aa1c0438b8321097627444e7829e89ab0a1409581290d0510760a084d1026210ac21c84ab07c609f40448300853f10745f140e181c20a7a268c12b066a1b6a16dc93905b512161fa838688c30f941f386f300b21a1222ec3210dd5111e24984950d3d103e5c78b2f034a29c21d0c26918610e6e02c8712872f0aec5c6438f814e2ac20a0c1410542004c005806282830a84219842b04f605042408299857a365a0a0c27b02820a646c9845d14a50a660a0827b054a0aec22e8a428283050421c842b04f60a641b5838f054a0e6c1cb848507421bfc2548713092629121d0c27f1ae90e3e13d8299051a290214cc38f07420a6413d82ab0b5e1b7a14cc711087210cc2638298874310cc1c7827b14b2290421c827f0742296c1c383f9098e295c2788461088e12ec33c84b70a550e861c7827b1b26107c529438f828210e4215827b04fe0a941c78397090a0d7c1f584a9081e29121c7c27b054a0aec5218a4704fe0e3c1af83c3083e0e1a1c7c35702820e3a1cbc3a10e1a0e5c383445d8abe0aaa207c6fb09261c3a1c7c3a70e0d05561fc838e828305041528154860b0aec521415582820c1413d87a702aa235414f415582820c1413d87a71a720a7a0a0c27b0f4e05040aa829f84fa09fc20742998976295a0aac27b02aa29041518a4a82ab0ae413d82a91761050613d8d3911b904c61f18d1c80b301640aa827b04fa09fc09883bb082e101c20682a3137a26fc1ef413184f604c40a0845d063a106414f82a5137904c613d8131063a106414c82a5137d050613d827d04fe10740a0840f881e10241ef44839b3a3182182c2bd04f60d62166c2bf1689055602c82a10026002c031815500b209ec18282cd06b30ad41528a3e859b09ec1ac8a4b14a228fc15382cc86b309ec15182b7148229242b28a42860b017402c42cd8aca344a0aac059059a02cc0aa805d0016006c00b80130dfa0a842be8439086610ac24084a9092611ec52f4155859a02cc0aa870700b215f41f483590c960c741508439086610ac13d827d016202ac1828481092212ac23d804509ce077c25a86b319121b8a1e6c3cd0d6110f66d688c685f3093c6ae42cd80b20a8419b82cd0c6e3034039849102aa02c401c827d060a0fa435086c105e3303403984911b510b3618e8059074e10120edcc0b0b8d055618e80590542092c21c8433085609ec21e8daf03b618dc20286c5016202cc62985df0cda01cc30284910d4a19c424086b303be011202cc05905f20b340aa82850e0e36bc0ed864b05e2120c383810f0036002c06b80c915bd120e2be8439085609ec00d80130016005c19880b301561bf425488fb09262ef423c8ab9062a139a178c2cd050a055438380590496006c009800b002e0bc419886fd138a23b2178c155059a0a1438380c9059a0a140aa870705f20164087857104f6006c00586b10bae177c1da866d0e1a035c039833b15ca1244315856505e20b642f686fe850b0be414283bb882a105c203840d13a6275460a428585f2016419a83bb09060a6414f828517a9120e0aa81db02561b721ddc155021e006c0058059066a035c17c83bb082217021ddc40f08222f5214fc9c10832278214cc92713c50a162058c1482ab01640aa83b70531055616681550e2a0be402c801b0026002c00b828507d21bf414f864b0776120c005801b002e004c37e87150afa10e421580b3187e12a424984bb17b9120e47d8479092612ec27343bb87760162142c05907760a120aac059077605521c0c5e3049a0db60f2877682ab0b3414283c302aa0e3c386428584fe0e020aac2cd00b2092c00d80130016005c0aa83310dfa23b433585cb0d6203141b2851b0d890556166835105f2092c2be8571087210ac13d828502aa0b8c25488ed0926198c5da8bcf06da18aa1c7c27b04fe120a166c2f908060b341c780590c6e176460688c300e601b424884c186620c0a166c2cd05f2100a1c7c2f90806016431b8daf071e1be2242c3e90a09116620184459b5e18da221c63708050e3e1dd838e87b7092c33242f980b20be41ed831d0886111414284590c6e303403985d9118601b4248830307761be222cc3930801111617c831d076e121437c42858e0e1bfc1f4828488870f6c02c82f907260c741258439086610ac21e8daf0c6e111420086ff0886314a222c3bd05f30be418e844508b2) (q (ReplayFast.packedGroup 6 0x157c0fc41a580420d6c4ae8907034a266a11bc3e7048208dc1e8840d08d62594053837f03ad103617a83d1046e08f42068559041d103664c821487a30bd42b282f50ab208dc11e821107a2101e235899887a3029c1eb83d107160084059803d02f605a44b943e78042259c0bd899682ff00840bf817312b10eee0bf816713010d6e01083bb06b625aa1ddc19f033a24521adc1a311fd0bee25f84bb10090bd6010896f02f626a213fc34507560d7a089c0c902250136005826d032207943208969021a08fc281801d009a3552115c239045607da13dc00b00f63622091c00b08a21402087c00b0712007a070c007192d034600584ef120901d603a82fb05ea29ea03acbcf05ee2a0200dcd03180a171a009c5cf0ac22d42005c01b0016004c1dc810e8027002c00983fb025a09fc35e401b8016004c070812d0a56034435e400b80ea002c00d80e1082e1034203835b046a168a00dc69d001701d413d801b0016048c0708129082e103420380d7084a10ac1dd83e68857038403a827b0d1e0eee25d83bb18120c345e44425929a252c60a41238026043c36e86e90746100431a866f024616621f3c0c90e1508161fb859c8247004c25d86e8823f12ec5f84013824e12c4095810f0dbe100c31a866f00260f9c08f86a11a06181c325411f8aea12c4095810f0dbe100c31a8c0b023e171c212411f896204ac08786df080618dc2ec86351816004c127807504d232240c882cd0c0e024c08f812301be086436b86c9022a2a6c10280f3014e24ea212c66f19e21ada1f3c4b10256043c36f84030c6a19bc009868f1a06181c33f432384ce2a6a131c2630c390bfe5558d6b175d0b361348c2482ab02140d84141818a045202cc5ab0b79004e0a0812b021e004c18e81551ada10e421584ab00b21aa417f88c71b661c0403686da82ab04ac0878127028219f4009831d0bde35b434641418256043c0aa8127059a05041f383ef0b661a9436041418256043c0938013063a0b34198814107fe18dc2ec86350cde0c8c33e85ef0d1a35bc340432398a608641238cdf0d5505061c9814108490b36095810f00260c7416682ff8bb2110a166c12b021e049c009831d127e1b12142c5b30be109f613e8b37030e288a13ec7a502f628e20b5c2650c65053e59a8181146d04be327817b02d231b2013c2511ab1005e135859e802704ac087815500261aac09588bd021d004e2588017064601b409780270256043c13d814f0be6004c05683e907de0b5c1c985ef0d1a0a14384414f8786004e21c842b002e09f417f84ab064602b4219842b0026002c0a7816b1ade183a097c12f024e1a1402c86f31ade1b3a097c0170256043c03a8141088e049c09781550aca0b341f784f50d410b3600b8447025e050421c842b04fa0bfc25582510d2104be09782cc888f005c056832384fa0c043418302825f04ac196810e8143091c62940178256043c00b8323002e10cc2158481087210ac25680a100ea2f745eb84db172d028609780a1092201d42708c8a825f124400b812b021e111c12881550b6635042c585630cce050425f86ae814301d45ec84d71729005e215800b0962005c0a78164802f10e421584ad0962028400b85b30143028421c842b095a12c4223818317ad028621c842b095a12c413d80a105ae2f140b2812f088e05ec5cb412f8962028413d82d7178a059421c842b095a16cc00b4091834a06745cb40178016005c67c8be10122135434c8a7e81430284093869e81430b4c21c842b095a12c4050844717c10286009801704a204bc13c826901411a7e1698393096204ac087812f0126101431a86371816176434f85ab1a661b163478703118e1aaa34fc439085612b42238a4f01f23452349c17b146512c60958327021d04be0058017016a049c04840af814a075a013c0af0156009a057c575087210ac13d80af0962111c4dc807513de0c5449940af84fa009c1e4812f0aea10e421584aa804f01d413d802713a226b40578315125502be0578692804f1a4c01380af84fa0f240528300804f01d401380ae8b8b17142c14699834a1a7a349c12b021e10e42ba842b09620c9c22389cc8c7b090436240af80ea09ec4dd80af135905ae0b28d9902d50bbe19d82ef0c550c8e18f83230dd511761268cb8826318f42cc40758d261b3418e8c3f08ba0f8c098807506b5117634c83bd0d9a0c9422e86cc8dbf04ac34e4683887210ac34184ac888f111c35484970e011b6e13e8a648da7021408e46cd987e1a741dd86988d8b00840d946b584d2170232bc2650cad1ace5dc82a717b51a9612b8cf28bb7091c2ed45ed8b5609442f646a18e2e0164347469d82aa043a34cc0e10d27043c0aa8c3e88af125c22b468387de12aa333c0e1021e050437a86eb04ca0cac466435381fe2b1a0aac1550d061af20aac68307f6055412a812c82ab1a0c34986cd0aee10cc215801b0026002c137853f09ce31840f280eb02aa0ebc2b081fb03f2199c1a946938d061a4c13786cc8d27006c00981d901d6139c366868384d616bc0938279049e094434183270cfa17bc346468b86620b5a341c5af04d609e4128801b00260764075868300b21b4a344c5af0d0f09ac2e9468384d614fc10882290cf316bc65c455184b21542325c67f00b21ad2166c27b059a0a9c68946138b4e173a166c27b059a) (ReplayFast.packedGroup 6 0x2402c43d980120f62206c0090a990f9e004854687bb0024236404f8012013a1ddc00908490136004804c84f7002413d40d1801203421bfc0090a010ace00484d48237002408d420980120f720d2c00908cd04f600484468277002421c4139801210ca09bc009041101f6004840c803b00241f3401980120dfa008c01d0013192c0d28139027a002410786cb00fa16cc1dd4009827204dc09781a50abe192c0088019044e3674159864f0d9609bc10980eb025a04ec09b8155056604e409781a50abe10ec21a842d0012006424085b50c3a12b42be8cd501b5193e13a81a48c9704e409b812f0ab2069609c8137034a05bc0bd8b2c8c8f05bc0bd8a188c7b03dc0808a0c89eb0d141d5838a840f051427a4203840e080c12240c383d6030a0f6c53903da084220fc569083e15ba30ec25d1459183601786488be7042c1f3823e8b43124c4bc459d84da06440e881570aea096c2ce83e70216354a2cec25b0aea09b40c8823f18ca17ca2a4c3f90a7a169c13885a08a5709b411c81ed030502460488a728a5309bc67e4395872a1522274c1dd0c19069e0ee81a686370f8418d44b3875614aa258c26718c109fe1f0827e88c7008425944618b5a1672215c44d1a9908be117863c843b0b1459841c5843a0712210c2591ae50f7613684b0834f09240d3435f875e0d7a1ecc3f90a8e168202cc25104d6016206ec1ed09f501662d580dd00b1076613585af03b105b60b68ac1037a2e121ddc24f07750f462ba8d62878309c4122415584b205521ddc43b085a04ec09b81b1084236521c4c4bd169d0d6e274859886b3176431b8610859b13f4166433d8b5a0762196ca5d163603cc573431b87ea0eac20d42cd818a3042106c1c303822d920a4c3f30a51022e124866480fb01f41138149027a04dc133869703f209a4356826b0daa10ec21a842d0a2a022a0d2c139026e0a2459d408b8992022c2558ba882ff092424a82cc82db12d417f81c1037e2a920a4c20d00fb05b403e843b085a15d42558695034a05fc2ba8149133505fe05683d082db01f4117813d026e05b41ad827882db01f409c813702fe265c4ae816d12e505fe09c813702fe0eec4b3408b892a1b4203ec07d04f204ec09e82770116091203ec24d00fa1ae2166c32d070501f609c8011003204f4133807d027204f423042b382561aea120c24105520ae456c424194060a8c502423b865e106a106c2670d71075e17183c08117022c08481d70d71022e11a81390022006409e808a83af002400c813d026e07e40fb851b01ad052624a86c68117083403ecd71041d013e136819103ae042412c824503d607b42f0807d01160072019c321063500c6085810d003a0f74691400184d2093413c8191006200cc11d823f03ee07ec1c4855f18a20002019c033064e06440a4804f04d2093460d8969006202b405280b107ce074402981f183e2283c07f8ac483e303d407c8a048307075c21581d0806709a412682790b66013c1348149049a306c4b4819104f207c42ee81470066019c12086470aca02b405883e703060b5a120c191009e05241348969049a306c12080ad01620f9c0c182d88483013c052826903220524320804f03e217740a389690066019c221812b03a2332c0248057024e02c402288991136072c3ad40459b4a01140c48d130546290a0f8c04f011200c402781af03fa113c13484a9014a034a027c1490c8209a42678191049a06c40a2804f09ea0274665404f849a06441348919009e027c2f0404f9912013c16640318322052412682690062255411f82448307014402b81d0806309a40c881830bba09340a481f1048a0e2462881f507960f640188969023202c406b835f04d2093413c8565067a118a11ec29906b20aca0c1c19104d208f405281d10892109c0a4849106ba19040d78999029f28840a78183031a286a11ec269029212441ae8191049a2464018896900ce121c1e480a507410526126823d004207e428d8269049a09e409581270c3a08f401081f90af609042ba85610abe154c0a4863d084206c20a4c23d004207dc06281f90af609042ba81490c9606942818ca9014a035c54d800f1995192e27e857b0aea192c32785f90f860e8c3dc464f9326276427089da8c9719ec258871c8c3b08f40108900891f11bc19a8c548333066424740dd81ba16822a3c54b0a8e0dfa2f0c1910bc117ce0c88c450bc3074460c81230361173628d856886c7176460686b106c61602218ccd10b8d0df6071837c884b10bc0f28431084e10922decbab060511b612d8d65069a30dc24e837e81bb11b461b848701b9167629f869a8b17014462b454d890e11bc1bf454986760dea295c3f51695147e2f083fe8017002c2e6450980161522280c00b0a3d13d6005897e89df002c49644d58016256a08dc00b023512c60058cfe88cf002c482444780161422221c00b08cd10fe005891c8873002c4c6443380161532033c00b00cd082600582088713002c1c4442b80161402212c00b11d1103600588e487cf002c67743d7801632121e4c00b18fd037600580dc86ff002c21f401d8016007211bc237030600840c4895c85eb0bd424a84930efd0bd641984970f0d08de1f382f5046e159417a837f0abe0f241eb835f07a2264c4d188d306ae0af441343d1804205ec0c388ca86ff0084117823d06b7))))) (q (q (q (ReplayFast.packedGroup 6 0x1142111c19102a9052604e809f002102f640080bd0c6a0cac3378223023e0524373854906bd052628780bd0446047c12c8191010a306422881490c6a19bc254848712620d7e678884c8293047c0c88155010a052401a82591832008445e884d07ce336205ec8010c76193408f850f0a5202f411186b90a8a0fcc193835f117a1e84442828110ea0ed441281e10a2a1a94216856a817b0f4412e857504da04240428641017a05221e8c26d0212064400483d1019e027404f853a8a53143c111811f117a200431a86ab0c6e30342a283270a52224444183f9126212d437983b5050221ca294c1090c4a1b8c2e087a104aa2da4686852912611b8e136810904b2064404286811832114424881830b06024c10c8d868d5715141d78c9b064e1aac2e0889107f224c425a86f28d5709640c88085019e05542eeccd918311706312877c8b2309b40848259032202142a8868108a2060a287c22319890f9e12d8271032225a41f383cb06ba08fc24880810bba164403381470a1e06921f3c27103220f9c33885dd0102051c3554223824e088a2a0c8c70f0d088e111811f03b222f42a082690b8216cc6b785d3102d170622b87c7000221022a0c76f1ade1d2a278c6370bb21bc2111c11f07b6076411184f10a82352c04587268a83022c38e422383b209a40c880010e86088c278c6351001107e13585c087231a941e183c5174614546b68251083e174c2a082310ace13c42348390823f047c37188bd01721ba2316cc5f0c591ba60ec87fa8d2f049c3b141db8d2e100208fc32b0dc6076c2018637181a18d408f86e9024e1baa374c6e303b2303408f8267024e1be437a88bd0dd2202a37cc2670452093c4c186ec8deb07944c1880b0dda062c39c46f38c36302c171831705160e1c1c6833901be18ac11081208dd71f8c2a6872a8dd315343944697874e214a106c6e9041a2a9c0df8aa2866f11c44b2411f86561b8c2d9811f0d2e0fec19b84cd17c612ec25f86ea8de31d2c46387928ddb1dec22b8738823f0cac34b86e3076a16cc6b686ed1ade098c3ee83a3099a047a376c5b304a232e40ed87e48dd71f9422e87d68dd32e645be81bd15691a5e0ec86e2878f0fa41e341f383e61a5a12bc26704ad0eee13683ba806308d4018404d84a60132371c32703b61b8c45e87f08dc71b8c0ed87e7080618d460587d90fde199410c87cb0242037c27346e78806211431b8c0d0933212c24c878a8dc7076c35c87d883b7100c0ed86348d1f0ebc69045258192207221ac03911550eb61d68c9e831730340c5422b805e00b411589a485ff10d40c38524830b061459d418b99ae1a3a0bec18b02fa2d6a0b6c16d05fd1b7e1eb81b08993121c23284c883ff113c0ff459b87f2166c1c8404f8742055c02746dd8892352236dc17700ca0b7235bccad0d6d163e1fc858e8daf03e458546b78d6e132a36ac1b708a212a2061c0e501851b4e6a781b68da306441278cdb18591b3e5d184fa8867361408284328d9b109c59446cb946a03f450646c984d206441278c2d08a2034c25446c782163162362ccb5036917c656a80f5160103ce56f8a4b01e62c2a292c16f145d11460db8451036113de27b852486d31a0434640e782ae039c1b441f599a607d46214445888a0a52278c5150be213c2360c1e50a8a09b454d81fb0be334ec63a43e787f21274251844307ce31aa20fc41f0be11af61a2838700aa327a35dc68d12250d9e66a83671a511ae61fc85a7194d1ade0ca81b6878315dc0c883c08d5f31345bc46ad836e06d401a83d68d57110c03346a981ce039400846a1929e06c234fc3c512c51a36252849f003105d634681748d3b14545a846998aa607ea34bc021139113ee23e847f00310d261a484fa8d2b003c00180da8adf11940ea40bd8212064424d80bd07a1078e12d81e2826f04dc687453b83d60042216c4790abe10b21a6c5a7069a0f746b281a50a76343a29ac5350349107e251849d00310d3e2b4841f069e15ba348c0390e451896201862509311a3e2ec8c028d1b06346974685892612543d74683865e0edc47a46818af2319233fc3e3065e19f61de85468cf7105452e466781be149c19187d08bdf352c31a45e7864636ac2584033897e026c2e385e70065161e1b381f8812b0c9c2f7403b80760254011c5d9181a008a05cc261064e026c6c3402384961ac408b88ed0172008c2c3464f849a07943bb83d88b4714542d98db687b3178c33985951a6a149c06f8322845b0fe4113822d0b4634941ec464b8a363352313c51b0a0914de2a085370031163612885ab0b19072625f82610391144e12c86d2878f0cc41e3830086bf0d14289835e80b30fac02c42cd981a176435882cd16a513d61fa84f4886f10dc69283c8888f16c42e74217888e13f447a83c70922085c639461d8b62106a2e4c5c9062d17ae2f581208bf3038c2f9c4bb169d16762488c2c84770f8c11d454d892601ca2a3c3f70b5a106a280c6270bd605aa26ac5e30b8d095e1268c8081e3095c28a80f0893704646b480da88db01f454d446788d600620baca6102ea2e021c1c24b0705111e1f485f916a6031433589b3196d10ee24d8018812329f4048443982d205ec5b24435947a05d45b84433820628020a8c03502a1005e2d78016840b16b4102442d98561872004c0090b39109600485f280b3) (ReplayFast.packedGroup 6 0x12ec09842f5897a04c2177c0ed1609098e2b983e711750976125836283ff07fc14b422f892e01c44638cc70b51087e5e682bd149907fe2c5846f189a07520fbc2df08d20b5a0d4c6c5047207fa09cc10904b20f0208fc5ad1a1902f629e82048117037c27a40098012022c422804f817a1a2402740bd8012022c4074009835200240278cb1023e022c05e813910f106a605e808b009e00240fb811f10f20fcc0d4834d043d07de05e808b001220bc093813990fa184431b8c0d0c6a302c004808b03520f6c0fb411f824e002202cc73d019220b2004c13907f60024096804f0b561172004c08b0e7a022c40d8139009e09bc2bb808b017a16ac128882f0c2218d431b8c0b0bb2182c08f8d2d04321f340498c53105a01641f583d30b1a3414286851d001214ac05b843e83ef00e43cb4139827233120d4c11f0fcd04e605e808b009e04e43088637181a06a40fb87610072047c39080010e6107de0f2824d0c2218dc2ec808b0eee182c10c811518a6031431388a0835302f4045804f0272184431b8c0d0bb2182c08f82190f9a06a408b883300da00e42c1859d0efd06a6027808b0ec200e40f98720827322943af8445113e20bc12681e50eee18dc20083930b5e14fc2e6404f811604e443f808b0272216405e808b0272013c45386970c22182c31b82190bb2314c08a88a30a0a20d2027c0bd011604e445388ab0c2218dc60684350f66093c3088637181a18d4605839d01c618cc08f8d1504321fec04985830922307c117804f0ec504e61218139011602f443c4139811602f409c824310a904e66b78243011602f443c81270486022c05e875f114a092c43c813908aa05762eb85d90bbe19bc31b866d0b32351c20141398496195c2e284bd0d0a072c3fc411d85de175a083cc67053e0cdc27340f185660472045c107011604e4658815d1989022e0ae813901e2041c05e8cc504aa022c1ce84010c6e303424c81e509ce06a414f408b8f36022c444415d82721a240834139820e03c409c815d03ee087e05e85a7117e33e428884ad090e319c076839d0c16038c12f8b1b0aae167a0fbc15d01e204e409384af073a100431b86150c6a186c60581070b260c9c17185c10c1634b4373879f0dca088404c8097092e2d64464833f068200942df865b0a7e14c4296837509720c5a0aec0bd0272049c40f413987f604b407881070bda02f408381390c1608641ce84010c6a088430d82e3063e18ac25485af095e14fc63384b5062e0dd417a8530827304e42d5813904a232e44084139900218dc2ec8c0d0272153434841398a821d9a078c0f1027207dc10f80bd0212041c4238cb102ba0644138835f076a110c217891e843f04e466281f7820e09ac12982790b5e041a09cc0f1027220320aec11f0fb104e60788139024e057408385ed073a100431b85d90c6a302c3058d2d0432024c364806d022e19943a4415d817a204209cc12701e2041c2f680bd02720e742008637181a047c3754139900218d460585c70fbd03c6083857707f6087c078800108461902078c21f01e2041c137857704a607940848245032604e4273829f03ee25940ae82b282730214137857704a607940848245032625d40a38139153631844b2815d08e20acc4ab85a481e3098c10f8107017a097408380f1073a100431b8c0d0656153408f872c8657047c3f7425d8ea60974078888884bb0cac2a684590cd622042e586030d62101406283931a41087e10f825d024e0ff41ce84010c6a302c1edc3db0b210ff605e881e84bb087c05e8263103e0e7420086370c6a302c12e83db812634b212ecc0d001210b210fc21f04ba098e0f98106843f041c05e821e84bb047c3e5421f903e07ce1278678809b15d402640db991a264406d41bb864612c40d4c0e100a6323c6804107817a06ec45e812711160e7419583fd0c72175431d864d0c6e17dc31a8c0b03e6182c696821f0432213404986650b2222443d083f304ba125c08380c5023a01b40f081a8820f038c1ce810703c2303a0ddc3fb04c604b405e83db0376182c3a582190cca35bc3b741bb87b60e7420081bb08ae205c00084f088af0f6c08f87e483770f6c1ce84010c6e17644638c0d08ae06ec2a68d6f0ca1115e1ed8457023e1bb222bc3db073a100431b8c0d0a9a1764463824f023e1f5c328860b0432314c08a87ff018a148467643db8ed2200431b8c0d0a9a219c6b788b684c702f41fd812d04860f6c195880104c618d439a8d4b0e890f6e2f7862507460cac131845707b6181c3c643db8a920f6a2f7c65d0bde200232ec32b1002098c31a8c0b0cba199c69a46519082202c00087c68c4b100431a866f04ca345c2cc8745012612d4195826308ae1f7c644878c87b721941ed87448a9335b43fe453b997e084a287c05f0169090e132860a83e71fc4445811f84c2182a073c13b04860132066c54504da042412a83bb03ca2e8c54280e70a5e00640728209194a033400881f9032e07ca05ec11f017a143c29d88450a921894084813b103515262a488bd10fd189643e80950f2d14ee2878cc48a5316cc352450f817a22f409381d90ec62ff431b8859106a35bc12681e50eee22aa282c0c50a421412254c4a90c4a115c3a444a98ca21e42216c73b0a9a208a1f3c3390c550f461368c80876b09640428c1909520d7e12c8191010a)) (q (ReplayFast.packedGroup 6 0x25a4129808901ca08fc1e0408f8196023c2bb80b904e225a40048141027203961298191011201ec1d381b708a20d34008408f87f602e40658001001204b447880cb001202e41298191011206dc24f845100f60fec000869d0b6a05041f8808f08420394159834f077e027c5d18537050a159c0ad856e828302e406583fb000204b2072c07b06ce021c15980cd813e0272065c00902820fec07284d906ce03340bf80cb011a09540848375017205740cb8611052a216a0cbc637181a00e43c5417f819a03940a083670196023412a810906ea212c05c83fb02bb09b40f2852f04120f440cb801102ae324414f8c61197e16d403e804102e9033605c837501ca0504066884b012a1e2a0a0c12701cb0fec09680b9079609341ba80e5028205fc0ae87c10f8e1c9c308863706da1e4a0aec2650372090c391815d018a189c3c641b98c161efa0bfc17f04861f1c1c8872682ff1efc39184450f690506072837502fe06e404a876f116e184431b814110d906e60dc80390cd6180c14a8611115d06e645b8359044105fe0728375037205fc1ec86270376176460680c50a4e00e46d0859701c61d9a0bfc265038e05fc12484950c1617141c987450682213a0e3c2650c1621920dcc0b903720f646a58c0d0c6a00e445684008373099430581b9049212542e283a310b506e6456821681cb0dd407288bd0f8e1c9c22287bb0a360fa466a8345075e09743d58c7c82bb092c0ae40e5974602e41ba88bd01ca06e428d8cd5038e0bd40628da10bb218dc0ed41b9837200e43358603052a21820dcc1b9042d03961dd854507de00642bd80e48283189c2ec814087df15140f2824d0a32362c36083af18c50dd600483ef06ea100c27c88bd10990276198850e80f7065c04e82e700f601aa1a6c09f069906ee0f2824d037503960f28269049a12c4191815902ae039421f827b003d0f460f283d1004207e2182cd430c6d0a666c88299054a0c121e5c5af07950f9e05685bc830b14bc104417d830a05f44704185974e061451e43db87ce0f6a202cd8b0d4d0ffe07f8ae487e712ec442437996160de45d843d7932a0f5c26b84db17cd0f5e5f684e117d10f2e1268d40874f064412986f686ff2af45e0830d17a90d4e1a98a1086cf09542be431189220fca17ac76f0e4e05fc3ae422191620f2c3b74217880218dc2ec885f0f2202843a4415d82ba045205cc0b9009d06be25e835a835b125412482f483170cec07183a3064e0ffc28f86350c6e088460586230b6e0c44696404f8316013c0d687d1035e1f5430882430c6e1f5c3e48c0d007207cc3b841af809e038c1ce818b1ada1f3c14a833b0c16345431a82210c460c445ac41ad809e062c0ec88bd0fad062e3e5804f87ae013c2018689024e06b41ce83a303161ff410b873483170e8c1d3804f0806049c216824d06ce0dfc202818b07b206ba1bfc3a3074e013c12681af03ca0f64606877706fd0d9e39c87ff06ce1fda0d6c42d080206b431b8635049a099c0f2836d13061ce20d6c4010c6e09340d68422885b22f4405442388021cac3b9865f0c6d1016397864b0e650f5e662800907ae136420284010c6a19bc67887f087af00240468255021213e42be84d901960f5c202c3a30fd10f5e2008637181a1fbc3ec84e716d20a7c02983d700721dd20d6c18b0e5505061238140835706b40d5830288070fbc29443fd818a0fce27e8d3087cf03fc07c8ac8829704bc0a5817687b7285c07a8a0887a702cc18143958a7e0cda188c31107290f2e05087c68723117c3dd437f80721c6210bc21706620e741d387f2842f0e4c1ce821710050d06198821685e7064c65542858d7600620dcc3a7073a0e8c44e81b9116d071e28d8c828373192c45841af8fba192c3ed41539afa309a092c26119b9036e25f809b038e04940a98ce8809b013415a82bb043d01366da8a4a804f018402f80108027009c0268013094e0fbc6cf4013804e096c0268089094e30641f785cf16a20a146bb84cd0372356c0098553035e1a5406c86ad11f2001c05d823301b60c0c0598c2f1a32251450a8105163106be013804d07de06ba142c0270c2601320d7c513025906666c1863d158603ec500413781022432026c199004e04dc0008027026e049c0268199068218c414285a307221a1c0d7894501da1f8442b885d10d6218c0ef8d350ae60cec53382f30bc50d062d98137909201360cc8027009a35bc09b41a583be1fb20ccc1991042009c2d986b481ab000c06a4199906200cc3e94135813a347a013c199026a1e7401387c500361de2013c269004d04d60d2837f026a09a42d985d2826b0dfc1a081a50b6616e435283ef02690dfe0d2825106fe09a46ac4135826a215a1a0cd6f034b2124410812d07e60dd20ccc1a50bda066427487ed0682046c43d4341996208bc3aa41998f0a066408d837e833306640d2c5ed0f3906660cc822f106106666c08820826f0d0443d411b84e2169c2c48137023608a41e581a5033200621e5c5a70a0e31ba09bc42f098a04da1bfc4e90fa50dd60f28515192504d609a874686c708c41a6c23903d2060a179c2f30b6d0d0601987ec8223177c088406784b606440d98c1904e215dc4b4814700ce1314261844307960dfa19bc26f18c22a6c19b85a48657051c2c38ca4826b1e3c2ed87e0826704cc09a8224863f) (q (ReplayFast.packedGroup 6 0x10062528c9487fb0a7c2da409b81361cb2102c1331a8a08121fdc2c919650ba6071875280f312ec25f87f080d7064c03c806b05d21b521f7c3e107ee02f429e85470d7a123c25943e983c208b21eec01d0db90f4e24a83cc87972ebc11681dd03150f060a286c48443004c123411b844204ac38f40c784d209340f2818503f101be3028979079a198c03780c70192046a1dfc427199d0eee20a835386a6041408189fe875f026c1b643ad84a60914277820701020e8a1d4c49307990e9e3668c78874708a44ee439f892a08b21cec01b0435033e06580ce801300246ad41a580120692009c00900250e660048944872700246b34391801222a21c1c00918750df600486a286f700243bc43778012201a1bac0090ed50dc600483a886db00243f0436980121d1a1b1c00910250d86004885686b300244284355801221221a8c00910d10d3e004886a869b002444b434380121d92193c009110d0c4e00488b28623002445a430980121b82182c00911190bd6004887a85e7002443842e180121b0a166c0090f090a560048830850b002441c4281801220f2131c009107d0976004878e848f00243e1424380121ec2116c0090f39088e00487b684430024392421f80121d5210dc0090ed90866004875a842f002439f41c780121cda0c5c0090fd905fe004889882770024447411d801222e208ac0091011044e00487c48223002444d40dd80121bba050c0091051023e00487f48117099416686730bc6165409085270115020e57082a715b101c60c88d6118310176004888d00ba01c41d9888880e3212c0388873051a0024446805d08c22244071850100120e4c446837b06760ee4441405d801201c4439888d010622241468325011e038c05083330166037402e8a4081bb2f7c14b86cd08de11a458b8b1909a62c52050cbb117be2c2a047c07110e60e4c1cf8889010703740418071022a21ca041c00901062234094875701ba0fd403883e306660c0417083d50222000c05085d71816098c2e388910fde212c047854f18aa0e1a050c88300e221cc050879f1046065c3f78325097e10c2088c009111a0ccc1f1808306020b941ea83f5060604a43ab80dd110603240388873074a0444050879f094a14dc192838b18ea2b7a088c1110bad020e004888d02521d5c06e8883019201c443983a500da02b405881130bae04541f18083022202fc56f82b9140d0446004888d07ea044208ac883050221f206ec009111a01c4439827f01ba0c6c08a80ad0abe013208ac009111a03741f0834506c20fd40388873023a0c0418182e705ca349c08a8537071612cc54e8c49009a00b4354411d801221f444683e1068a0d8413f81290eae0fd4117879f047e287455f81b481bb0024446827f068a0f84094875707ea0ccc05880ab083221f4019822f0fde1e7c0c8823f143a06d406e8c1908a631140e8822d086d044645d8110822b002444683f50a6e1af2047c54b131101c6004888d0252045406f80710be62242038c009111a023c1d8833500e20f842a3411580122234047807107ea0eb42a2884a80e301c408a808f10960474448801b0a8a1fbc5428822823b0024446808f07620cd41f18546822b0024446808f07620cd403883e301be17cc088c547112101c6004875711060324446833510fa01c4190893d045e1e7c01987ef109604ec4114071801222343ab887d01b2220c04783b1066a01c401987ef01ce212a047c009111a0ef4004888d1112023c19a811111060f8433e4111801222340948889011e0cd433e800911120e643ab80e3111a0f8c208887d02220c84585411181920e641a880ed01c21a6c63a852715be25041be811d04320452047c5f9112101c643e83210f3e298c04784af00e2272c2d48bcf03ae18641aa811082b71124577413d87ca187209cc5790af60062099c12908c211fc08b812b0fb219fc19a83bd0a8e04ac01983e10b8e178c2ec81df1246086c3a78c5310ed045e2d68117026500e61f28038826709c45a041178a6a341a06ec2270611013602682bf0572087a05cc0091041025629c80dc811f1e7c24b887c807316c41ee4037892a124c3cb4009811e22f404a8133006e045c05c80090bb23034461803900e601b42ce8788826700244208d6f102d045e08b8009117a1d0a08dc66f181615cc1328d331a6a16642ca8133038d045e0478127012b04e4004c08f022e02e408d882300120c9c04a8bfd0efa18dc04485d9181a033c39d844507062d4c358881d09220ff2067c2710aee0fc4067813c823702e408d8008819f021c12c80cf0bba088a09ec2590a260644363817e822f0be42f6808f024e076408b815b0c2204f431b896d0e35056e04780950f0504f6004808f022e111412586110c6e176460688c3022a00e42c1858100da03141888780822f002405c8127011e07642d787410f0e20ec123861103160e7431b883702b6176440a80c5022e319c29f806d027a054c69842098322093c616823f06d100f6053803c838b12d40e241db845236c20e3c3130132025c31585c306ee13cc1a140678aee09c40cb896900ce052424884a306c60d7426741bb84da34220dcc02b07a5065e04083a6809f013c3e9407f80fe0bca0bfc49b01b10576048816482b70c1420041419a96198a09cc8bd104903965888bd306e22eda065c57704e2) (ReplayFast.packedGroup 6 0x2c44a88aef036e0522038c14d067a089c05e83b30b5a0f940778c3719ca144400b8333195d008e0a6833d046a089c08f80bd076616b405583f90a7a008c0ab807108ca0b0c2658c37091a048a038c14d0766008c05e80ab01b204cc0384157829a02f41d983f90a7a0f1434f838700aa04cc593415385560042011c023029904ce0a685ad0a7a04cc299414f856a00420a6c1d9015602e2092c5ff024902ae0a681d9025a07640a680ab06a9053629e85ad076615b409980bd08ca0cf411382311b1612020a5c01102822a7415541498fb20774019879680e30044038846f18aa2cf402a8198821f0e9400840c1969a318410782290da5018e2d8801280b302ec0c280e8802f0164059801319d6005a01cc14903a9005e00980590812005c009805904b60e1400980590832005c009805904b60ccc0318039025215d461b8491093a0d74060810f0ba20362060c0c105d60034329410f821e0eea01cc01300b210540098059066a004400b825b083230dc24e84a3007214dc2b684690555018e009841500b1001e003800f00c5007600e86de8107020c3ac41178a1a0d1a084c6cb020a03e458040f78212041436b40f381e6045c07b8101141d051e07182fa8283043c1a9411795be2b1407d8a04809b013416f801080b3004c2e885b103c604a406c8447002e096c61b813d19ce00e4095805908d215542b1847d08d6004408b8d57015a00f40d88b4d01da05ec21141178842090202cc12900b21804239856d077a32cc0bb405981b2016400883bd05a9044607e8b0c8107032444240598106016419486b2821f03d407e80f9140d042652580fd141d03c6146801081bb1a1c20f82cd09d2013c05283628197103c0658a6b033e29e2065c19d03462d0a050c50b0809026616e823d0021011616c80450021025e14c8010811f0954078406984ea09dc122402387560fba008c011004621d408782f2804700441798023022e21ca011c1410212092c00886d919e2302425d86730132025c5a78131092a008a008c12b01960504084801302fe0374008808f04c201a408881470bca0d3431983810141051e0a0810901ba004c0bf8011011e01a42d78110828304a409382f2826b0d1450e41238ad213dc2b641178ba22062041c083056e0a8c56d407180e20e5c208410f88c2032a084c21902561d32065c84302560d62038c28b054a1042034c1ad007501460288cbc80cf019c084812b00ba032c0338271032e15dc4b48149188a130c1da81090256043c3a785710196019c13881970aee25a40a48c4509860ed40c881d104a601ac06881090256043c1fb805300ae3144038806d00d2124c190835d03ae110c19c814707be06cc1f0815b0ea20cec3a9859b02f9043e08481970aee09c44b481490322019c0658253188a01c40368117021e25e208bc1090256019c02e410f892206cc0a381168213065c2bb827112d2052403380cb04a63114038806d0212000418285a105e904260cb857704e225a40a480670196311426183b50002087a068c4250759031e124822c8157095408481e504de2da42a7858f169a084423880d112c90296095801080ef2d5459a4035827210fa00fc01f0599004603b80110a4e14fc2a2828504c6275c0b5401787ca004a008c011037605640ab826d024e01dc0958013042e005c1668c890322093c21280ab014e029410486d103620a5401080350642080c0f840178502007c063801704c5031e0a08072802309b400882790452083c0e786b500ee031a075c34903de03aa063c2790452084410782510256031c65d8bf30acd031e06f80c70bca1804166801f03c2054c13e8b3715522e3c05980ad061a0242063c4b5018d00c65a78112803f1254140401181a2007c13b8010803f09b467040118256004c068812700ee00440038031003e04d2068c1cd1699007e008800704f6007c018807704da03440e8815902460534214810e824709b40e8812b002612d403b8123005a06e403084911af608dc10180a10b5e098c23d835b02f62b3c5794123816a0cc40a785af19910346008800704f600c4095801300ee02ac0e783031af6052a018c12b096a09b403b8191084a00743408c19036211442f0812301a2024c60382628023049c03b803103d6004403d81f9003a1b420fcc12b002604d614082cd0806085a087c5af098d00c6018812b096a09b403b820f0422073406f82450aee031e5a7826280ef09b4000824d03ca049c22e810f03f212c41918157018e073403b8abf0abe053c056802d003e31d429786810a460f22063c1f90962055c08785e706460794126826d026a1aa42818035003e031a0fcc12b00261174093800107a6082c18982470236193c2d7811280ef055c0f281f900ee0f421e9c10f08ba09b45668545197e15640bb41858a8a323a087c24d08ba079434c824d03ca07ec592826d0962055c087818486270c4c0f283230256049c12685af0d3203141e9896d07b10f4e1e9821a86270c8c0958013062616bc08e43138a4e09942ca86770a8a17a43198312884717c408180fd15851086292873a88232e7c1538b8a87970f2c07e810514150f2e57880f9143d06a6250843a828b16d400484cd079504de1298137028a06a40d84403887a0a5209ec3f5076604f201dc4bd1a062d3c603803b0ce50c7e249824b063d)))) (q (q (ReplayFast.packedGroup 6 0x7c2358035006202946e4816312ca049c01e807107b611ac4b28dc9008100f622e8559064500c601a801f08d6101c0b0891b0c12183c134800300a600f43178127008e010c2e985650ab216bc1c6839902120f2c08984d7033e00c2023c0130892034c2554043803e11ac307803d00a6101c03880411596078416640418aca050201ec01f08d6183c001891b02c200d4009824f000232243688d510112056a01ac0b9003e11ac01a816112ca139c0d34035803e004c01483e9006a157c2da8023007a101c084403d83ca04b412a8404806b00a41f4801f08d604b44d3825506aa02840f2826d1b1600d2014c0e706a9007e01e8355024e007c04680a70742093c01e80ad008206d40d8823304f216bc2af84c9023e00a402781a103750106093801f011a029c1d0824f007a02b436e823f085600bc0208239046606542e9855f0ab206cc05584fb0342119410a81bb06d90106046842b024e063c00f80a70742093c01e80ad036e010413c823104d607c4264877702da19cc67881148083007c04680ad060e10ac0108127031e029c1d0803d047e16bc2b2855900d207c40f382f113ca178c1c681c6807b0234056801f007a093c65c82670ab22d34630842b036100f601e801f011a02b436e80a7025a09642c881af03ae06da01ec08d0a7e09bc0118213041e07ac6434029808e31240fe8362803f0304020808d003e00a42d7817b011a2f1401e84e3037900f60ef818f011a2f14009816f08920efc6bd84ab0902122c168834b02ca061c08a84dd07d900a65e28013016605ec0b284e309ba2d746bd8b5e803f02345e28013007a007c22484af077e35ec176848105a20b2c0148baf173a0c2c5c84029811a0b4c165855f0ab205a45b18b6716da2dbc1b7802906ae010a00fc08d178a00f400980cf02d22dc42af801f03de36744a780a7133a0ebc55040cf811a2f14067803c8183049c020c355025a0304046808701ba05442a18041098212020a8c08d178a0fa401e801302a2008c2da828882a302345e280b904aa14ec59240dd87e2021c0098449077e12ac240848905a20c02067c16916d50306009817d053e02e2046c01301ba05c409680c103022fcc317829f011a05f2060c0dd025a05c404286dd019e06940ee829f0182078c2b281d7086605440aa41e38586319a060c1dd02e209bc29f80c083bb037406781a6835f069423c8491031606bc09d40cf81ba04b40b8826d019e078c32c8c24828b004c0a2410981da070c2b2810882e303741aa41139642284c2b28105162d033e00981e3019e145c1af8aee81bb044c0528127034217cc1a785af01b9044e0898bff05fe156410980df096207ca09fc01303b9044e08980230b5e070c1cc80ed15fa05c450b4113824e063c0f881f9030204fc089836c83f3063c0d081f903e20bc42f182031a6a0452101c1f105e213520fcc1a103e7098c1c4804e83e3004c1a841dd823a0e241bb4187802608840ee83768303061c0c0803c830f061c323418182d2060451341ef8ab2157c24141c78732068e69a81a2810308ac04080b4834f004c2da81a683870e6417741a7834a13340e3417d8b6a0fa40d340a3814600440be8bea8147028c52e418d838606320f4c127031d078e2a8812c83b304e45c841d7832a01f45a641cf92e202aa0b7c16f02f62caa0e6c4d717e204cc5e44149972204cc5d241258292004409241498cf605245e041c9839200440a48bb0839328fc0998a4a838f00245d741c5989a28aa0e1c12302ae29220e0c1c114aa05ac52f41c182fa00445f34037806e017200dc01b023906fe129832a834f12bc1c88bac831f04b41b48013031e02940e3418f873a063c0f9811a831f09841ba857104ce09240ee818f042e09340f281a7181617ec4c182250c66086c1a1854f038a163a0d3c4950bea198c0d389850afd068607a836900260d441b183cd092a0974248849306c2022435885d7181619c40cbc5c706d906365288149177106160bf8ba681cb03941bc837306de2c1a050c1e9014104960998a48814705ac530407782d62aca01fc0170d9900f601e8a1b007e041459940438146061201ec0b302ca010c01e80a7152e0c3459782cb166a01dc26f8b37004616ea051c629032d010e0de803f029e2cca01fc1bf007e0b3c021403f837e00fc59782c90087286c092818d166900fe092828b008a00f4092828b008a0dac0b28b3500862a5c01f82ad015a29a2021c36b024a2cd40518a69055a010c59181a106162ce20dfc1bf024a2cd40be8a1a837f049459a80b3029a05920dec0b302c9046608c8d3c824b159459d40ef824a03ba0ddc1bb037e07040de8afa837f2a340df8a9083772bdc58181c3151d06e660982af187106ce32181fb017e250a0acc15902fe13b20d6c24b0492046a089c39b06fa00ec08941a3862235fc08a419985420a1a0cbc2a105050616150837080230af4008417f88f600420bec2bf002105ae15d801082b30c940084157857200420a6c2b700210526154801082730a9c0084133854a0042091c2a30021047e12986a080ef300403b411780260ff201ec0b3007903be0ee81c881b70fac08b40d58ba2004a05ec26101b502ae09c850880e3003c06a4023829a04a40a683b30b5a0fe401181570835008e038814d00460cf41198227023e02f423081d90666) (ReplayFast.packedGroup 6 0x2d4322800d01ee040c0828ca91409004e00180130d5e004c0a68035189a2dfa01ac01302ae0c1c0e240138026000c08380f102462dd460b846b0c92120463c802500561b74181807501961e5a009c003020e03c45bc8c1708d61924077848118f2009401580910dba0c0c03a8796801f2abc0918ab0801b028c2af809c800701bc0018009008600340078c5d19c602742aa86bc801f02cc028800900de054a006c097003a02cc0218009000601ec036806f189a003c1588179164e0d1400680d3189601c41ef89170581003e02180510012000c03d806d00de02c4007835d006a315414b800d011a0d14688857507bd003e02780b10225000e00e806f0006003c69e8b2701cd003e037803700120144059814a800700dc037806d007a01440378003001205240e68bc702662fba001c03700de0c1c62e8a9d001e000c004801d01ae004a01bc009012e011c01b803b00a2013a01dc06f043a00ea027c0b117e9011e0368035021100de037806d006e013c0238035022a04040ec84db01d104560368aef002e32ba027c06f009e045405980090381045603784e100a207642378100809f01bc08a804f016104560378113009f013c0b583d682272fe426d8bac806f00dc213810881d304e45e440b18162134c2708bae81632fdc26b8ba6806f0144058844908961b740748113004a00da089c0250892014403780b10dba11340368b5d15062eb40ce8d8d0f2d00de03680368213040404bc06f0012025a080c06f167a002401d40978166025a073c00900a202cc07340ff82462c4a023c04701fe018c1d34047808e0144005804d006a2cf2023c0470016157c2ac830719c6027462d8a9d000605041c5801d017d03fe028800b01e3040407840fb81fe03ea083c1c9029e072408381231481041e0ab81c8820304040a78133176504060b580f0811b023403d813481ff053c0998b8881f72e2c0918b9281e303c45d88139179903c6091814d177503be0b28123167d0006341800081d3330400040e7824a000206ec1b90001034e6278000819f30e400040cd99ca0002063c23b0001030609e8000817b081400040b988020002045c08b000102de33f80008157151c00040a386360002050c4610001027e2598000813b09fc000409999420002047cc3d000102361fa8000810f0ee40004085876e000203fc3b3000101f61d8800080f70f840004073877a0002037c335000101b6199800080d70cbc00040698b5a0002028c4190001013e2098000808f102c00040438812000201fc3e3000100f601a8c788077000420c80a2806b00fc05b40258256000200fc4850001006e00d84aa803b04a4000401b8892113c2b54015935e04142204013865a004c54c8a168027040407d8ac88017105c0004009882a0002002c1d300a20742000c005024e063c0008013050200140058009000200940e5826280170004027800b0026002400d400b800a049c0c78009000200940cd82e10076098a004c02505f2001605c8001802a0d54000800509ce014c14f4001802a00040d34005804a0074042801500020694004800500260acc00f81370866002c2b08ad701fe28f200fc025003a0214002808f0786005400081a500260024059801f072a16d453b8b9d05ee0bd200fc01506a900760968015802a0004012801f003a11740f28267153613442ad85390a86073c23a8065047e02c404c401d824e00740c740158d12000401280df024e04fc0c782f10bc6068c00e8009000a0094129801303ca1aa40df850307810026004812d000200240d28015006a00141b382b3007a139c0298116807b00241aa40358046000408381c2802b00040d380098012037c093818f004a022411f8015003b000401281f105e2178c0cb401580020094129867903ca099c4b88975027e01f417885e30bfa0f6408a81df017900260938025002a08e411981950ba625c42d7846d001100560938025011208fc12981b10042095c6ae800980021334004801f03422c0c0c48b1c800b00040128253003e00140068015021a064c00e8021006a095c093815f01d200f4266800903422c0c57d8173163900f601a802504a6357201ac0250326094c0868001034e2da41aa4031814e05da014c07f00d500060128001005200960188035008e029402180250342063c01e8013072604842f185e9181a19dc0398cf10239011e012812c808716bc01181c2806300d41f480a503c20972012c013004a049c02e4025824e00f4021803105ea00f41718321018e23b4334861705fa009432685710cd61884331822d061207840ac84eb185212e425b8023064e342c19f862d0331010e00980430b6a008c0348327045a07840234069810e0fc401a807b017203340474047806a007c0bf81ff01e22e32021c08707e200d403d801f07d202e4047809f013a061201ec013007a049c1cf805c807b004c01a803d00ba02940d085f3023a007c011838301da070c2708b1e807b00d424a822d014a0972018c013095e007c02e85b50276031c5d6803117e900d601a803d03160514011832701c603ba01ec035002600f41bb8043022a07a4124849500dd010e13585af0ba6013a01ec4e9006b0dec1168013048e00cc2e382430bc6049c2ec8c0d031e06b4461807316a61ac4629806d092213f40628d31044500c626d8130803f)) (q (ReplayFast.packedGroup 6 0x74006401385160c340054009804a007401f8003000e02ac3ac873b00122e8c17485f2801b035403180d9001a13fa008c0010076000c04280db035207dc00680ad0b0a0f1a000c007007e000c5fd803b098202b4008804d0d9e000c01d84c1015a013400080390132346c08c8055008100460008003007613040568039003a036400980170022346a00bc03b0526030c13d4013804a2032000c00300761304056804d0132157c000400f81060f343ac400b801600ec00182d5001e002c0018038801f00840188037001e00bc01d800300be0184231842b014e02b4129803d0086083400b8027040e004c2af802a802700840188559004a007400580030176004c07287ea802f005c014404388ca1ada01ec25303aa019c32c8c18806f003c01080310076000c0b2803700be029c05683a3036a1b742ac803d032206c41138183199607b42af80ea807b000c4f68438806f000c349400f804a010c005803d03c2003c01b404380160b6c01d403d804200c401e80630f3e1df43c581e50ab2157c202822703b60954630811b00a60c7c07580090f2d00f60108031008600f4007c021001600ec0018a331726017c030810315a600740078c748063000c0184043801600dc00180f7001a00f60f080690f4100de0018aff01fa2e4a005c0210006002c018c00d14a100be01d8003021a042c01388d8804303e402d8003007200840058014804300ec042807d0006007400580e118ea0ffa006c007001a00c4001800700422f540a180030042001c5ea801d001a018402140218006001c0068061003a00bc01b803d0206008201ec03d15ad00c61658030807b13945744031801a000c0538061003a0dfc01880370079010e081803715c900f60818ae5083a2b7201bccbf014631d2018c0fd002900be01782d5007500be01d8015058a0b2c07e802197aa2fac2728ba4802b00540018b12802b0054582802f001a00c41658020806300540538a93061a2c22017c015063a00bc01e8307006d00be58282d30043139458f4019863e2092004c03b0032001c004868a8033000c01d8009003200ec00180ad0042033a00dc0e3108d006600382d4801300ec00c802f0012006c23b812e803700ec00c84c1005e00240d4868d011e0b94260806b000e243c09786090a8a006a017c08f00430b9427d401980760064056804300760064056806b0099006601d82c708d20c1c004806b007e11fc00c8bfb0916121c010805700ca02a40574021860e0602004c03b001201ac01f8469089a00641728bfb055e033a004c021007601ac01280470092005c00e8089006202e436d804b005e01140d5865519b20f541e782e701a21244346840d014e07d4063829108e601940278213066e037c65f807900ba002404d83cd169e020a027c06904e501261f3804c806300ec0358089060602e4346840d08ee00c40ea404780760b24021c07d0c02010a022c06b01b9010e00581748077001c006403985ae041a00fc7a10eb208bc43f40138026007a01ac2e3062e17ac30f4015800e0052004ca8702062aea003c00900fe01cc01a8ce30aca001c651818c800f01cc01a804300fe15942ae856300760094043801d008a033c18183d505ca11240538047080e203406a8943003212ac2328081000e02f401c828f19c600dc07a814715d5011e109809508cd0116056804380fe01cc01a8ce30aca063201ac07300fe00d4022864502ed00d603f83fb00e600d201dc04700e601fc01d8645008605da023c07300fe338c01d4043807601fc1fd403d9626053458f403b80e600ec004803d0aca00dc00e80e3007a15942ae85630076009403f88470ea621e405081db1116033418f8888807b01cc0048034807701cc004800b031a01fc0398ca2806f03fc5844035801600d40058123029a2f0a01acbdb02722ee2016c01700b900ae0fd81fd04a62f12009c345017d004602a8140801f323c02c809e801b004c008800d000600ac0538307001d00ae009800d000600ac558815713f900ae0088003152a041a009c011029e00b42348013040200aa016c14f001a000c08380a702662ab2008c011029e0044001804d001a029c03b401180060134006838f0006013400680a7029a2ada006c00d00060044078804b006a00b41878b27029a2fa2008c00d060e000c07d803718d200b4008816701dd00de01a802d000611a423280fb09ba048c5df4035805a000c01a803708d211945d8831517a100de01a8003005a2e4c0088c6908b500d6001802d001a03c459e800317262f3423784db17a1003604980350006013408380b5006e003408c8c5a806f000c0268ce3020d00d60a08003009a2a74083402d8126004c0a7802b8006013408380b5005603dc234829d001a32a2015c003009a041c54e80f2802704cc0a780130056040c001830715b100ae009814f0006040c01b4013829e000c016801301e200ac14d801d0cc100ae001814f002605ac088401380060c1c07e801302662c1a009c02d0006007463a8cbf0146156404f40118126004c015814f000600440b5813316f62dcc31f800d003a040c568802d18ea03f457c4011829e0044514402b829e000c01a810f00563134078403782d62b82015c60d0092000c23584070c92120463c800713da0294015802d08960f740ae83650f3100d6001804d020e) (q (ReplayFast.packedGroup 3 0xc0718025000a17cc43f40058006001c00080e306d6009400e803305c60c84005828b0c020c640498009003e1fc40c881d5000a12d412f803480130c84005828b04ca12ec01a4003800e000c00480c10019003e25d8cf118120b8c190867500261722006c001004a007402e800d10fe124c1d4800f018a1a3c00c400d8002009418f808b10ee33c463886be801300040128879111608bc18f802d0f35001e0128023014201a400d80ed002900060048025000e01741258001092200340088593079a04c406483f280230094003805d0002124400e803b016e003a006c025000e0174004803b010a0d02003c0070022) (ReplayFast.packedGroup 0 0x18001003a00943a78007001e1d62001c0070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20244 : (runProg 6 (evenMask 217) (s20244,get4 s20244 0) p20244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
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
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h15 h20 h28 h34 h39 h46 h56 h64 h72 h76 h79 h80 h88 h98 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u28 (R u20 (R u12 Z1421 12) 20) 28)
  have u26 := (R u28 (R u20 (R u12 Z1427 12) 20) 28)
  have u32 := (R u28 (R u20 (R u12 Z1430 12) 20) 28)
  have u60 := (R u28 (R u20 (R u12 Z1433 12) 20) 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s20244 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z5572,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z1359 u92 92),(R Z6752 u88 88),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z3589⟩,⟨⟨(R u72 Z285 72),(R Z5732 u32 32),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u34 Z1723 34),Z7017,(R u34 Z1723 34),(R u34 Z1723 34)⟩,(R (R Z2677 u84 84) u120 120),(R Z4144 u27 27)⟩,⟨⟨(R u12 Z580 12),Z6050,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1972 u98 98),(R Z7336 u88 88),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R (R Z2968 u26 26) u60 60),Z4616⟩,⟨⟨(R u28 (R u20 Z1003 20) 28),Z6428,(R u28 (R u20 Z1003 20) 28),(R u28 (R u20 Z1003 20) 28)⟩,⟨Z2224,(R Z7622 u64 64),Z2224,Z2224⟩,(R (R Z3181 u46 46) u64 64),(R Z5436 u26 26)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z5603 u26 26) u32 32),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u29 Z1476 29),Z6800,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2494 49),Z3706⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z5800,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1818,(R Z7095 u88 88),Z1818,Z1818⟩,Z2777,Z4344⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z6120,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z7391 u64 64),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,Z2991,Z5093⟩,⟨⟨Z1109,(R Z6482 u88 88),Z1109,Z1109⟩,⟨Z2253,(R Z7668 u88 88),Z2253,Z2253⟩,Z3260,(R Z5463 u32 32)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5652 u26 26),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1497 93),Z6849,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2522,Z3765⟩,⟨⟨(R u65 Z447 65),Z5960,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1849,(R Z7169 u64 64),Z1849,Z1849⟩,(R u39 Z2801 39),(R Z4444 u26 26)⟩,⟨⟨(R u20 Z895 20),Z6207,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u45 Z2096 45),Z7533,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u124 Z3033 124),(R Z5125 u26 26)⟩,⟨⟨Z1158,Z6602,Z1158,Z1158⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47),(R Z7781 u64 64),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47)⟩,Z3326,Z5498⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5692 u27 27),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z6873 u64 64),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,(R u49 Z2589 49),Z3868⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z6006,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1871,Z7266,Z1871,Z1871⟩,(R u56 Z2853 56),(R Z4533 u32 32)⟩,⟨⟨(R Z984 u84 84),Z6367,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z2184 u98 98),(R Z7565 u64 64),(R Z2184 u98 98),(R Z2184 u98 98)⟩,(R u124 Z3090 124),Z5163⟩,⟨⟨(R u56 (R u20 Z1214 20) 56),(R Z6650 u64 64),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R u109 Z2356 109),(R Z7811 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3460,(R Z5527 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5580,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1404,(R Z6763 u64 64),Z1404,Z1404⟩,(R u80 Z2470 80),Z3633⟩,⟨⟨(R u72 Z289 72),(R Z5741 u32 32),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z7052 u64 64),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,(R u113 Z2713 113),Z4164⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6066,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u39 Z1981 39),(R Z7369 u64 64),(R u39 Z1981 39),(R u39 Z1981 39)⟩,(R u124 Z2975 124),Z4668⟩,⟨⟨(R u28 (R u20 Z1007 20) 28),(R Z6458 u88 88),(R u28 (R u20 Z1007 20) 28),(R u28 (R u20 Z1007 20) 28)⟩,⟨Z2237,(R Z7652 u88 88),Z2237,Z2237⟩,Z3205,(R Z5442 u26 26)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z5612 u26 26),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u93 Z1485 93),Z6810,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2507 113),Z3726⟩,⟨⟨(R u72 Z386 72),Z5809,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u34 Z1822 34),(R Z7113 u88 88),(R u34 Z1822 34),(R u34 Z1822 34)⟩,(R Z2781 u120 120),Z4364⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z6136,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u56 Z2042 56),Z7495,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3011,(R Z5102 u26 26)⟩,⟨⟨Z1119,(R (R Z6492 u64 64) u88 88),Z1119,Z1119⟩,⟨(R Z2263 u60 60),(R Z7678 u88 88),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3293,Z5468⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5658 u27 27) u32 32),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1509 29),(R Z6855 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2549 113),Z3823⟩,⟨⟨(R u12 Z472 12),Z5974,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1853,(R Z7187 u64 64),Z1853,Z1853⟩,(R Z2835 u120 120),(R Z4468 u26 26)⟩,⟨⟨Z929,Z6220,Z929,Z929⟩,⟨(R u109 Z2121 109),(R Z7538 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3038,(R Z5136 u27 27)⟩,⟨⟨Z1172,Z6610,Z1172,Z1172⟩,⟨(R u109 Z2316 109),(R Z7793 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3335,(R (R Z5509 u26 26) u27 27)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5700 u27 27),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1581 93),(R Z6947 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2604 113),Z3877⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z6014,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u109 Z1917 109),(R Z7282 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R u56 Z2862 56) u64 64),(R Z4552 u32 32)⟩,⟨⟨(R u28 (R u20 Z991 20) 28),Z6382,(R u28 (R u20 Z991 20) 28),(R u28 (R u20 Z991 20) 28)⟩,⟨(R Z2188 u98 98),(R Z7572 u88 88),(R Z2188 u98 98),(R Z2188 u98 98)⟩,(R u124 (R Z3101 u92 92) 124),Z5182⟩,⟨⟨(R u93 Z1287 93),Z6658,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2360 109),Z7819,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3465,(R Z5535 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5592 u26 26) u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1409 u92 92),Z6772,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u80 Z2477 80),Z3642⟩,⟨⟨Z298,(R Z5752 u32 32),Z298,Z298⟩,⟨Z1799,Z7064,Z1799,Z1799⟩,Z2734,Z4314⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z6080,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u39 Z1990 39),Z7375,(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u124 Z2983 124),Z4692⟩,⟨⟨(R u93 Z1070 93),(R Z6466 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2241,(R (R Z7659 u64 64) u88 88),Z2241,Z2241⟩,Z3209,(R Z5452 u27 27)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5620 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1489 93),(R Z6820 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2512 113),Z3739⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z5852,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1827,Z7145,Z1827,Z1827⟩,Z2785,Z4388⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6150,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u72 Z2069 72),(R Z7504 u88 88),(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R (R Z3023 u27 27) u60 60),Z5106⟩,⟨⟨(R Z1142 u88 88),Z6576,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2273,Z7769,Z2273,Z2273⟩,(R u124 Z3302 124),Z5476⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5667 u27 27),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1530 93),(R Z6862 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2555 113),Z3847⟩,⟨⟨Z504,(R Z5982 u88 88),Z504,Z504⟩,⟨Z1863,Z7219,Z1863,Z1863⟩,(R Z2839 u103 103),(R Z4506 u27 27)⟩,⟨⟨(R Z933 u84 84),(R Z6246 u88 88),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2136,Z7544,Z2136,Z2136⟩,Z3051,(R Z5141 u32 32)⟩,⟨⟨(R Z1195 u88 88),Z6616,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2320 109),Z7799,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3373,(R Z5515 u26 26)⟩⟩,⟨⟨⟨Z267,(R Z5712 u32 32),Z267,Z267⟩,⟨(R u93 Z1594 93),(R Z6973 u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2614 113),Z3881⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z6022,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u34 Z1930 34),Z7313,(R u34 Z1930 34),(R u34 Z1930 34)⟩,(R u49 Z2895 49),Z4572⟩,⟨⟨(R u20 Z995 20),(R Z6402 u88 88),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z2198,(R (R Z7577 u64 64) u88 88),Z2198,Z2198⟩,(R u45 (R u29 Z3115 29) 45),(R Z5418 u26 26)⟩,⟨⟨Z1341,Z6680,Z1341,Z1341⟩,⟨(R u109 Z2364 109),(R Z7829 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3500,(R Z5541 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5598 u26 26) u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1468 29),Z6793,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u80 Z2481 80),Z3679⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z5781,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨(R Z1813 u103 103),Z7087,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2754,Z4332⟩,⟨⟨(R u80 Z708 80),Z6090,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R u39 Z1999 39) u47 47),Z7379,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R u124 Z2987 124),Z5088⟩,⟨⟨(R u93 Z1083 93),(R Z6474 u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u12 Z2246 12),(R Z7663 u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R (R Z3235 u47 47) u64 64),(R Z5457 u32 32)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5638 u26 26),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1493 93),(R Z6824 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2516 113),Z3760⟩,⟨⟨(R u1 Z408 1),Z5868,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u34 Z1831 34),Z7153,(R u34 Z1831 34),(R u34 Z1831 34)⟩,(R u56 (R u39 Z2793 39) 56),(R (R Z4422 u26 26) u27 27)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6186 u88 88),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2083,(R Z7508 u88 88),Z2083,Z2083⟩,(R u124 Z3029 124),Z5114⟩,⟨⟨(R Z1147 u88 88),Z6584,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u124 Z2280 124),(R Z7775 u64 64),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3318,Z5492⟩⟩,⟨⟨⟨Z139,(R Z5679 u27 27),Z139,Z139⟩,⟨(R u93 Z1534 93),Z6866,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2579 49),Z3855⟩,⟨⟨(R Z508 u76 76),Z5998,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R Z1867 u98 98),Z7257,(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u56 Z2846 56),(R Z4513 u32 32)⟩,⟨⟨Z980,Z6352,Z980,Z980⟩,⟨(R u34 Z2151 34),Z7553,(R u34 Z2151 34),(R u34 Z2151 34)⟩,(R u124 Z3083 124),(R Z5147 u32 32)⟩,⟨⟨(R Z1199 u88 88),Z6632,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2324 109),Z7804,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3452,(R (R Z5521 u27 27) u32 32)⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z5719 u32 32),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R (R Z1654 u88 88) u92 92),Z7004,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,Z2628,Z3970⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z6030,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1940,Z7324,Z1940,Z1940⟩,(R u113 Z2933 113),Z4596⟩,⟨⟨(R u20 Z999 20),Z6418,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z2209,Z7605,Z2209,Z2209⟩,(R u109 (R u93 Z3150 93) 109),Z5426⟩,⟨⟨(R Z1355 u92 92),(R Z6708 u64 64),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2420 109),(R Z7845 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3531,Z5553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5575,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1400,Z6755,Z1400,Z1400⟩,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z3613⟩,⟨⟨(R u72 Z286 72),(R Z5736 u32 32),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z7030 u64 64),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,Z2681,(R Z4148 u32 32)⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z6052,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R Z1973 u98 98),(R Z7339 u88 88),(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R (R Z2969 u26 26) u60 60),Z4620⟩,⟨⟨(R u28 (R u20 Z1004 20) 28),Z6430,(R u28 (R u20 Z1004 20) 28),(R u28 (R u20 Z1004 20) 28)⟩,⟨Z2225,(R Z7626 u64 64),Z2225,Z2225⟩,(R (R Z3182 u46 46) u64 64),(R Z5437 u26 26)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5606 u26 26) u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1477 29),Z6801,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2496 49),Z3716⟩,⟨⟨(R u72 Z380 72),Z5801,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u34 Z1819 34),Z7099,(R u34 Z1819 34),(R u34 Z1819 34)⟩,Z2778,Z4349⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R Z6122 u88 88),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u39 Z2035 39),(R Z7489 u88 88),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z2992,Z5096⟩,⟨⟨Z1111,(R Z6484 u88 88),Z1111,Z1111⟩,⟨(R u12 Z2255 12),(R Z7669 u88 88),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3261,Z5464⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5653 u27 27) u32 32),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1498 93),Z6850,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 (R u34 Z2525 34) 49),Z3767⟩,⟨⟨Z455,Z5962,Z455,Z455⟩,⟨Z1850,(R Z7176 u88 88),Z1850,Z1850⟩,Z2828,(R Z4449 u26 26)⟩,⟨⟨(R Z908 u26 26),Z6210,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R Z2107 u33 33),Z7534,(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u124 Z3034 124),(R Z5126 u26 26)⟩,⟨⟨Z1167,Z6604,Z1167,Z1167⟩,⟨(R u109 Z2313 109),(R Z7786 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3327,Z5501⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5693 u27 27),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u29 Z1568 29),Z6876,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2591 49),Z3873⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z6008,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7267,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u56 Z2856 56),(R Z4536 u32 32)⟩,⟨⟨(R Z985 u84 84),Z6368,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2185,(R Z7569 u88 88),Z2185,Z2185⟩,(R u124 Z3092 124),Z5164⟩,⟨⟨Z1254,(R Z6652 u64 64),Z1254,Z1254⟩,⟨(R u109 Z2357 109),(R Z7814 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3462,(R Z5530 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5586,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1406,Z6765,Z1406,Z1406⟩,(R u80 Z2471 80),Z3635⟩,⟨⟨Z290,(R Z5742 u32 32),Z290,Z290⟩,⟨Z1765,Z7054,Z1765,Z1765⟩,(R u113 Z2714 113),Z4172⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6068,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u39 Z1983 39),Z7370,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z2976 124),Z4672⟩,⟨⟨(R u20 Z1008 20),(R Z6460 u88 88),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z2238,(R Z7653 u88 88),Z2238,Z2238⟩,Z3206,(R (R Z5443 u27 27) u32 32)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5615 u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1486 93),Z6811,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2509 113),Z3733⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z5816,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1823,(R (R Z7117 u64 64) u88 88),Z1823,Z1823⟩,(R Z2782 u120 120),Z4368⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z6140,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u56 Z2044 56),Z7496,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R Z3020 u60 60),(R Z5103 u27 27)⟩,⟨⟨Z1127,Z6570,Z1127,Z1127⟩,⟨Z2269,(R Z7680 u88 88),Z2269,Z2269⟩,Z3294,Z5472⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5661 u27 27) u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1510 29),Z6856,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2550 113),Z3827⟩,⟨⟨Z491,Z5976,Z491,Z491⟩,⟨Z1854,Z7206,Z1854,Z1854⟩,(R (R Z2836 u103 103) u120 120),(R (R Z4470 u27 27) u32 32)⟩,⟨⟨(R Z930 u84 84),(R Z6230 u64 64),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u109 Z2122 109),Z7539,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3042,(R Z5137 u27 27)⟩,⟨⟨Z1173,Z6611,Z1173,Z1173⟩,⟨(R u109 Z2317 109),(R Z7795 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3337,(R (R Z5510 u26 26) u32 32)⟩⟩,⟨⟨⟨Z244,(R Z5701 u27 27),Z244,Z244⟩,⟨(R u93 Z1583 93),Z6950,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2605 113),Z3878⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z6016,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R Z1920 u103 103),(R Z7289 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R (R u56 Z2864 56) u64 64),Z4556⟩,⟨⟨(R u20 Z992 20),Z6384,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2189,(R Z7573 u88 88),Z2189,Z2189⟩,(R u124 (R Z3102 u92 92) 124),Z5185⟩,⟨⟨(R u93 Z1292 93),Z6660,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2361 109),(R Z7822 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3467,(R Z5536 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5593 u26 26) u27 27),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1410 u92 92),Z6774,(R Z1410 u92 92),(R Z1410 u92 92)⟩,Z2478,Z3644⟩,⟨⟨Z300,Z5754,Z300,Z300⟩,⟨Z1800,(R Z7067 u64 64),Z1800,Z1800⟩,(R u56 Z2748 56),Z4316⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),Z6082,(R (R (R Z693 u13 13) u16 16) u46 46),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,⟨(R u39 Z1993 39),(R Z7376 u64 64),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u124 Z2984 124),Z4704⟩,⟨⟨(R u93 Z1076 93),(R Z6468 u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2242,(R Z7660 u88 88),Z2242,Z2242⟩,Z3211,(R Z5453 u27 27)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5623 u26 26),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1490 93),(R Z6821 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2513 113),Z3756⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z5855,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1828,Z7146,Z1828,Z1828⟩,(R Z2786 u120 120),Z4404⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6152,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u72 Z2071 72),(R Z7505 u88 88),(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R (R Z3024 u27 27) u60 60),Z5108⟩,⟨⟨(R Z1143 u88 88),Z6578,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u124 Z2274 124),Z7770,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3303 124),Z5480⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5671 u27 27),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1531 93),Z6863,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2557 113),Z3848⟩,⟨⟨Z505,(R Z5984 u88 88),Z505,Z505⟩,⟨Z1864,(R Z7230 u88 88),Z1864,Z1864⟩,(R u56 Z2841 56),(R Z4508 u27 27)⟩,⟨⟨Z936,Z6272,Z936,Z936⟩,⟨(R u34 Z2138 34),(R Z7545 u64 64),(R u34 Z2138 34),(R u34 Z2138 34)⟩,(R u124 Z3079 124),(R Z5142 u32 32)⟩,⟨⟨(R Z1196 u88 88),(R Z6626 u64 64),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2321 109),Z7801,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3375,(R Z5516 u26 26)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z5715 u32 32),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1604 u79 79),(R Z6974 u88 88),(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R u113 Z2615 113),Z3882⟩,⟨⟨(R u12 Z567 12),Z6024,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u34 Z1931 34),Z7314,(R u34 Z1931 34),(R u34 Z1931 34)⟩,(R u49 Z2907 49),Z4584⟩,⟨⟨(R u20 Z996 20),(R Z6404 u88 88),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z2199,Z7597,Z2199,Z2199⟩,(R u45 (R u29 Z3121 29) 45),(R Z5419 u27 27)⟩,⟨⟨Z1350,Z6692,Z1350,Z1350⟩,⟨(R u109 Z2365 109),Z7835,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3506,Z5545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5599 u26 26) u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1470 29),(R Z6794 u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2482,Z3680⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z5782,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R Z1814 u103 103),Z7088,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2768,Z4333⟩,⟨⟨(R u80 Z709 80),(R Z6098 u64 64),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z7382 u64 64),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R u124 Z2988 124),(R Z5089 u26 26)⟩,⟨⟨Z1095,(R Z6476 u88 88),Z1095,Z1095⟩,⟨Z2247,(R Z7664 u88 88),Z2247,Z2247⟩,Z3242,(R Z5458 u32 32)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5641 u26 26),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1494 93),(R Z6826 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2517 113),Z3761⟩,⟨⟨(R u65 Z434 65),Z5875,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u34 Z1832 34),Z7154,(R u34 Z1832 34),(R u34 Z1832 34)⟩,(R u56 (R u39 Z2795 39) 56),(R (R Z4426 u26 26) u32 32)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6198,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z2084 45),(R (R Z7511 u64 64) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3030 124),(R (R Z5116 u26 26) u32 32)⟩,⟨⟨Z1148,Z6588,Z1148,Z1148⟩,⟨(R u124 Z2282 124),Z7776,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3319,Z5493⟩⟩,⟨⟨⟨Z141,(R Z5687 u27 27),Z141,Z141⟩,⟨(R u93 Z1535 93),Z6867,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2586 49),Z3856⟩,⟨⟨(R Z509 u76 76),Z6000,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1868 u98 98),Z7259,(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R u56 Z2847 56),(R Z4516 u32 32)⟩,⟨⟨Z981,(R Z6354 u88 88),Z981,Z981⟩,⟨(R u34 Z2156 34),(R Z7556 u64 64),(R u34 Z2156 34),(R u34 Z2156 34)⟩,(R u124 Z3084 124),Z5152⟩,⟨⟨Z1200,Z6636,Z1200,Z1200⟩,⟨(R u109 Z2325 109),(R Z7807 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3455,(R Z5522 u27 27)⟩⟩,⟨⟨⟨(R u72 Z277 72),(R Z5720 u32 32),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7009,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u56 (R u20 Z2647 20) 56),Z4130⟩,⟨⟨(R u12 Z574 12),Z6034,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u34 Z1943 34),Z7328,(R u34 Z1943 34),(R u34 Z1943 34)⟩,Z2942,Z4600⟩,⟨⟨(R u28 (R u20 Z1000 20) 28),Z6420,(R u28 (R u20 Z1000 20) 28),(R u28 (R u20 Z1000 20) 28)⟩,⟨(R Z2211 u47 47),Z7606,(R Z2211 u47 47),(R Z2211 u47 47)⟩,(R u109 (R u93 Z3151 93) 109),Z5430⟩,⟨⟨(R Z1356 u92 92),(R Z6712 u64 64),(R Z1356 u92 92),(R Z1356 u92 92)⟩,Z2435,Z3536,Z5558⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5576,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1401,Z6756,Z1401,Z1401⟩,(R (R (R Z2461 u16 16) u46 46) u64 64),Z3620⟩,⟨⟨(R u72 Z287 72),(R Z5737 u32 32),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z7039,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,(R u49 Z2682 49),Z4152⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z6054 u88 88),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R Z1975 u98 98),(R (R Z7342 u64 64) u88 88),(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R (R Z2972 u26 26) u60 60),Z4652⟩,⟨⟨(R u20 Z1005 20),Z6434,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2235,(R Z7629 u64 64),Z2235,Z2235⟩,Z3195,(R Z5438 u26 26)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z5607 u26 26) u32 32),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z6805 u64 64),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u49 (R Z2505 u33 33) 49),Z3719⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5805,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u34 Z1820 34),(R Z7106 u64 64),(R u34 Z1820 34),(R u34 Z1820 34)⟩,Z2779,Z4350⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R Z6124 u88 88),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z7492,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,Z2997,Z5097⟩,⟨⟨Z1114,(R Z6486 u88 88),Z1114,Z1114⟩,⟨(R u12 Z2257 12),(R (R Z7672 u64 64) u88 88),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3263,Z5466⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5654 u27 27) u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1499 93),Z6851,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 (R u34 Z2528 34) 49),Z3773⟩,⟨⟨Z459,Z5964,Z459,Z459⟩,⟨Z1851,Z7180,Z1851,Z1851⟩,Z2831,(R Z4452 u26 26)⟩,⟨⟨Z926,Z6214,Z926,Z926⟩,⟨(R u109 Z2110 109),Z7535,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3035 124),(R Z5132 u27 27)⟩,⟨⟨Z1170,Z6606,Z1170,Z1170⟩,⟨(R u109 Z2314 109),Z7789,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3331,Z5502⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5696 u27 27),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z6877 u64 64),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,(R u113 Z2602 113),Z3874⟩,⟨⟨Z554,Z6010,Z554,Z554⟩,⟨(R u109 Z1905 109),(R Z7271 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u56 Z2859 56),(R Z4545 u32 32)⟩,⟨⟨(R Z986 u84 84),Z6378,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z2186 u98 98),(R Z7570 u88 88),(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R u124 Z3095 124),Z5178⟩,⟨⟨(R u93 Z1281 93),Z6654,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2358 109),(R Z7816 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3463,(R Z5531 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5587 u26 26) u27 27) u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1407 u92 92),(R Z6767 u88 88),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u80 Z2474 80),Z3637⟩,⟨⟨Z291,(R Z5745 u32 32),Z291,Z291⟩,⟨(R u39 Z1770 39),Z7055,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2719 113),Z4184⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6070,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u39 Z1984 39),Z7371,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2978,Z4676⟩,⟨⟨(R u28 (R u20 Z1009 20) 28),(R Z6462 u88 88),(R u28 (R u20 Z1009 20) 28),(R u28 (R u20 Z1009 20) 28)⟩,⟨Z2239,(R Z7654 u88 88),Z2239,Z2239⟩,Z3207,(R Z5448 u27 27)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5618 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1487 93),Z6812,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2510 113),Z3735⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5841,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1824,Z7137,Z1824,Z1824⟩,(R Z2783 u120 120),(R Z4374 u27 27)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z6146,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u56 Z2047 56),(R Z7500 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R Z3021 u27 27) u60 60),(R Z5104 u32 32)⟩,⟨⟨Z1128,Z6572,Z1128,Z1128⟩,⟨Z2270,(R (R Z7681 u64 64) u88 88),Z2270,Z2270⟩,(R u124 Z3296 124),Z5474⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5662 u27 27) u32 32),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1527 93),Z6857,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2552 113),Z3829⟩,⟨⟨Z502,Z5978,Z502,Z502⟩,⟨Z1861,Z7207,Z1861,Z1861⟩,(R (R Z2837 u103 103) u120 120),(R (R Z4472 u27 27) u32 32)⟩,⟨⟨(R Z931 u84 84),(R Z6232 u64 64),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 Z2128 109),Z7540,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3043,(R Z5138 u32 32)⟩,⟨⟨Z1187,Z6612,Z1187,Z1187⟩,⟨(R u109 Z2318 109),Z7797,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3341,(R Z5512 u26 26)⟩⟩,⟨⟨⟨Z247,(R Z5707 u27 27),Z247,Z247⟩,⟨(R u93 Z1590 93),Z6951,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2612 113),Z3879⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z6018,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1924,Z7311,Z1924,Z1924⟩,(R (R u56 Z2866 56) u64 64),Z4564⟩,⟨⟨(R u20 Z993 20),Z6386,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z2191,(R Z7575 u88 88),Z2191,Z2191⟩,(R u124 (R Z3103 u92 92) 124),Z5186⟩,⟨⟨(R u93 Z1293 93),Z6674,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2362 109),Z7823,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3495,(R Z5537 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5596 u26 26) u27 27),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1411 u92 92),Z6775,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u80 Z2479 80),Z3672⟩,⟨⟨(R u15 Z314 15),Z5768,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1811,Z7082,Z1811,Z1811⟩,(R u56 Z2749 56),(R Z4318 u26 26)⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z6084,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u39 Z1996 39),Z7377,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z2985 124),Z4708⟩,⟨⟨(R u93 Z1077 93),(R Z6470 u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2243,(R Z7661 u88 88),Z2243,Z2243⟩,(R (R Z3232 u47 47) u64 64),(R Z5454 u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5624 u26 26),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1491 93),(R Z6822 u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2514 113),Z3758⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5856,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u34 Z1829 34),Z7148,(R u34 Z1829 34),(R u34 Z1829 34)⟩,Z2787,Z4416⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6154,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u72 Z2074 72),(R Z7506 u88 88),(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u124 Z3026 124),Z5109⟩,⟨⟨(R Z1144 u88 88),Z6580,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u124 Z2276 124),Z7771,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R Z3314 u120 120),Z5488⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5674 u27 27),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1532 93),Z6864,(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2575,Z3852⟩,⟨⟨(R Z506 u76 76),Z5994,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1865 u98 98),(R Z7231 u88 88),(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u56 Z2843 56),(R Z4510 u27 27)⟩,⟨⟨(R Z962 u27 27),Z6274,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z2140,Z7546,Z2140,Z2140⟩,(R u124 Z3080 124),(R Z5143 u32 32)⟩,⟨⟨(R Z1197 u88 88),(R Z6628 u64 64),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2322 109),(R Z7802 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3434,(R Z5519 u26 26)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z5716 u32 32),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u80 Z1642 80),(R Z6979 u88 88),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u113 Z2616 113),Z3884⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z6026 u64 64),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u34 Z1936 34),(R Z7319 u64 64),(R u34 Z1936 34),(R u34 Z1936 34)⟩,(R u113 Z2921 113),Z4588⟩,⟨⟨(R u28 (R u20 Z997 20) 28),Z6414,(R u28 (R u20 Z997 20) 28),(R u28 (R u20 Z997 20) 28)⟩,⟨Z2203,Z7598,Z2203,Z2203⟩,(R u109 (R u93 Z3141 93) 109),(R Z5420 u32 32)⟩,⟨⟨Z1353,Z6696,Z1353,Z1353⟩,⟨(R u109 Z2409 109),(R Z7836 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3527,Z5546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5601 u26 26) u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1473 29),Z6798,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2490 49),Z3684⟩,⟨⟨(R u72 Z329 72),Z5788,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1815,Z7089,Z1815,Z1815⟩,Z2769,Z4334⟩,⟨⟨Z722,Z6114,Z722,Z722⟩,⟨Z2030,Z7384,Z2030,Z2030⟩,Z2989,(R Z5090 u27 27)⟩,⟨⟨Z1107,(R Z6478 u88 88),Z1107,Z1107⟩,⟨(R u12 Z2249 12),(R (R Z7666 u64 64) u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3258,(R Z5459 u32 32)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5645 u26 26),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1495 93),(R (R Z6828 u64 64) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2518 113),Z3762⟩,⟨⟨(R u65 Z440 65),Z5954,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u34 Z1833 34),(R Z7157 u64 64),(R u34 Z1833 34),(R u34 Z1833 34)⟩,(R u56 Z2796 56),(R (R Z4428 u26 26) u32 32)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6202,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z2090 45),Z7531,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u124 Z3031 124),(R Z5118 u26 26)⟩,⟨⟨Z1154,(R Z6598 u64 64),Z1154,Z1154⟩,⟨(R u124 Z2285 124),Z7777,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3320,Z5494⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z5688 u27 27),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u93 Z1536 93),(R Z6868 u64 64),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2587 49),Z3861⟩,⟨⟨(R Z511 u76 76),Z6002,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1869,(R Z7264 u64 64),Z1869,Z1869⟩,(R u56 Z2850 56),(R Z4528 u32 32)⟩,⟨⟨Z982,(R Z6356 u88 88),Z982,Z982⟩,⟨Z2178,(R Z7560 u64 64),Z2178,Z2178⟩,(R u124 Z3086 124),Z5156⟩,⟨⟨(R u56 Z1205 56),Z6638,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 Z2326 109),Z7808,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3456,(R Z5525 u27 27)⟩⟩,⟨⟨⟨Z281,(R Z5723 u32 32),Z281,Z281⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7011,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u124 Z2662 124),Z4132⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z6046,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R Z1948 u46 46),(R Z7331 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2946,Z4602⟩,⟨⟨(R u20 Z1001 20),Z6422,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z2212 u47 47),Z7608,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3158,(R (R Z5432 u26 26) u32 32)⟩,⟨⟨(R Z1357 u92 92),Z6741,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R (R (R Z2456 u46 46) u47 47) u64 64),Z3538,Z5566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1403,Z6757,Z1403,Z1403⟩,(R u80 Z2468 80),Z3632⟩,⟨⟨(R u72 Z288 72),(R Z5738 u32 32),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z7049,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,(R u113 Z2708 113),Z4156⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z6056 u88 88),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R Z1976 u98 98),Z7362,(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R u124 Z2973 124),Z4656⟩,⟨⟨(R u28 (R u20 Z1006 20) 28),Z6436,(R u28 (R u20 Z1006 20) 28),(R u28 (R u20 Z1006 20) 28)⟩,⟨Z2236,(R Z7631 u64 64),Z2236,Z2236⟩,Z3199,(R Z5441 u26 26)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z5610 u26 26),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u93 Z1484 93),(R Z6806 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2506 113),Z3724⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5806,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u34 Z1821 34),(R Z7110 u88 88),(R u34 Z1821 34),(R u34 Z1821 34)⟩,Z2780,Z4352⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z6134,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z7493,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,Z2999,Z5101⟩,⟨⟨Z1117,(R (R Z6490 u64 64) u88 88),Z1117,Z1117⟩,⟨(R u12 Z2260 12),(R (R Z7677 u64 64) u88 88),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u124 Z3291 124),Z5467⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5657 u27 27) u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1508 29),Z6853,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 (R u34 Z2530 34) 49),Z3774⟩,⟨⟨(R u12 Z460 12),Z5966,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1852,Z7181,Z1852,Z1852⟩,(R (R Z2834 u103 103) u120 120),(R Z4462 u26 26)⟩,⟨⟨Z927,Z6216,Z927,Z927⟩,⟨(R u109 Z2115 109),Z7537,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3037,(R Z5133 u27 27)⟩,⟨⟨Z1171,Z6608,Z1171,Z1171⟩,⟨(R u109 Z2315 109),(R Z7790 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3333,Z5508⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5697 u27 27),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1580 93),(R Z6920 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2603 113),Z3875⟩,⟨⟨Z558,Z6012,Z558,Z558⟩,⟨(R u109 Z1906 109),(R Z7277 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R u56 Z2861 56) u64 64),(R Z4548 u32 32)⟩,⟨⟨(R u20 Z990 20),Z6380,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z2187 u98 98),(R Z7571 u88 88),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u124 (R Z3100 u92 92) 124),Z5181⟩,⟨⟨(R u93 Z1286 93),Z6656,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2359 109),Z7818,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3464,(R Z5533 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5589 u26 26) u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1408 u92 92),Z6771,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u80 Z2476 80),Z3639⟩,⟨⟨Z293,(R Z5746 u32 32),Z293,Z293⟩,⟨(R Z1789 u33 33),(R Z7056 u88 88),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2731,Z4188⟩,⟨⟨Z671,Z6078,Z671,Z671⟩,⟨(R u39 Z1987 39),Z7372,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2979,Z4688⟩,⟨⟨(R u29 Z1044 29),(R Z6464 u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2240,(R Z7655 u88 88),Z2240,Z2240⟩,Z3208,(R Z5449 u27 27)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5619 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1488 93),(R Z6817 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2511 113),Z3738⟩,⟨⟨(R u72 Z392 72),Z5842,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1826,Z7138,Z1826,Z1826⟩,(R Z2784 u120 120),Z4384⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6148,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2067,(R Z7503 u88 88),Z2067,Z2067⟩,(R (R Z3022 u27 27) u60 60),Z5105⟩,⟨⟨Z1140,Z6574,Z1140,Z1140⟩,⟨(R u124 Z2271 124),(R (R Z7684 u64 64) u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u124 Z3297 124),Z5475⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5666 u27 27),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1528 93),Z6858,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2553 113),Z3830⟩,⟨⟨Z503,Z5980,Z503,Z503⟩,⟨Z1862,Z7209,Z1862,Z1862⟩,(R (R Z2838 u103 103) u120 120),(R Z4476 u27 27)⟩,⟨⟨(R Z932 u84 84),Z6242,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2133,Z7543,Z2133,Z2133⟩,Z3044,(R Z5139 u32 32)⟩,⟨⟨Z1193,Z6614,Z1193,Z1193⟩,⟨(R u109 Z2319 109),Z7798,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3372,(R Z5514 u26 26)⟩⟩,⟨⟨⟨Z264,(R Z5711 u32 32),Z264,Z264⟩,⟨(R u93 Z1592 93),(R Z6958 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2613 113),Z3880⟩,⟨⟨(R Z562 u76 76),Z6020,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u34 Z1925 34),Z7312,(R u34 Z1925 34),(R u34 Z1925 34)⟩,Z2893,Z4569⟩,⟨⟨(R u28 (R u20 Z994 20) 28),(R Z6400 u64 64),(R u28 (R u20 Z994 20) 28),(R u28 (R u20 Z994 20) 28)⟩,⟨Z2197,(R Z7576 u88 88),Z2197,Z2197⟩,(R u124 (R Z3104 u92 92) 124),Z5192⟩,⟨⟨(R u93 Z1299 93),Z6676,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2363 109),(R Z7826 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3498,(R Z5540 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5597 u26 26) u27 27),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1412,(R Z6778 u64 64),Z1412,Z1412⟩,(R u80 Z2480 80),Z3675⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z5774,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨(R Z1812 u103 103),(R Z7083 u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u56 Z2750 56),(R Z4322 u27 27)⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z6086,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R (R u39 Z1998 39) u47 47),Z7378,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,(R u124 Z2986 124),Z4732⟩,⟨⟨(R u93 Z1082 93),(R Z6472 u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2244,(R Z7662 u88 88),Z2244,Z2244⟩,(R (R Z3234 u47 47) u64 64),(R Z5455 u32 32)⟩⟩,⟨⟨⟨Z88,(R Z5636 u26 26),Z88,Z88⟩,⟨(R u93 Z1492 93),(R Z6823 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2515 113),Z3759⟩,⟨⟨Z406,Z5862,Z406,Z406⟩,⟨(R u34 Z1830 34),Z7152,(R u34 Z1830 34),(R u34 Z1830 34)⟩,(R u56 (R u39 Z2790 39) 56),Z4420⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6156,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7507 u88 88),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u124 Z3028 124),Z5110⟩,⟨⟨(R Z1145 u88 88),Z6582,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2279,Z7774,Z2279,Z2279⟩,Z3317,Z5489⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5675 u27 27),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1533 93),Z6865,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2578 49),Z3854⟩,⟨⟨(R Z507 u76 76),Z5996,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1866 u98 98),(R (R Z7237 u64 64) u88 88),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u56 Z2844 56),(R Z4512 u27 27)⟩,⟨⟨Z979,Z6350,Z979,Z979⟩,⟨(R u34 Z2150 34),(R Z7551 u64 64),(R u34 Z2150 34),(R u34 Z2150 34)⟩,(R u124 Z3081 124),(R Z5146 u32 32)⟩,⟨⟨(R Z1198 u88 88),Z6630,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2323 109),Z7803,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3451,(R Z5520 u26 26)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z5718 u32 32),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u80 Z1648 80),(R (R Z6981 u64 64) u88 88),(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u113 Z2617 113),Z3885⟩,⟨⟨(R u12 Z569 12),(R Z6028 u64 64),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u34 Z1937 34),(R Z7320 u88 88),(R u34 Z1937 34),(R u34 Z1937 34)⟩,(R u113 Z2927 113),Z4593⟩,⟨⟨(R u28 (R u20 Z998 20) 28),Z6416,(R u28 (R u20 Z998 20) 28),(R u28 (R u20 Z998 20) 28)⟩,⟨Z2205,(R Z7604 u64 64),Z2205,Z2205⟩,(R u109 (R u93 Z3147 93) 109),Z5425⟩,⟨⟨(R Z1354 u92 92),Z6704,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2411 109),(R Z7839 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3528,Z5550⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5602 u26 26) u32 32),Z35,Z35⟩,⟨(R u29 Z1474 29),Z6799,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2492 49),Z3688⟩,⟨⟨(R u72 Z332 72),Z5796,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1817 u103 103),(R Z7094 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2770,Z4336⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z6118,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u39 Z2032 39),(R Z7387 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2990,(R Z5091 u32 32)⟩,⟨⟨Z1108,(R Z6480 u88 88),Z1108,Z1108⟩,⟨(R u12 Z2251 12),(R Z7667 u88 88),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3259,(R Z5462 u32 32)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5646 u26 26),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1496 93),Z6848,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2521 113),Z3763⟩,⟨⟨(R u65 Z441 65),Z5958,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u34 Z1834 34),Z7165,(R u34 Z1834 34),(R u34 Z1834 34)⟩,(R u56 (R u39 Z2797 39) 56),(R Z4442 u26 26)⟩,⟨⟨Z883,Z6206,Z883,Z883⟩,⟨(R u45 Z2095 45),Z7532,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u124 Z3032 124),(R Z5122 u26 26)⟩,⟨⟨Z1155,(R Z6600 u64 64),Z1155,Z1155⟩,⟨(R Z2290 u76 76),Z7778,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3325,Z5497⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5691 u27 27),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1553,Z6869,Z1553,Z1553⟩,(R u49 Z2588 49),Z3866⟩,⟨⟨Z512,Z6004,Z512,Z512⟩,⟨(R Z1870 u98 98),Z7265,(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u56 Z2852 56),(R Z4532 u32 32)⟩,⟨⟨(R Z983 u84 84),Z6366,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z2183 u98 98),(R Z7563 u64 64),(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R u124 Z3089 124),Z5159⟩,⟨⟨(R u56 (R u20 Z1208 20) 56),Z6640,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨(R u109 Z2328 109),Z7810,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3458,(R Z5526 u27 27)⟩⟩,⟨⟨⟨Z283,(R Z5724 u32 32),Z283,Z283⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7015 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u124 Z2668 124),Z4136⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z6048,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R Z1971 u98 98),(R Z7335 u88 88),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R Z2967 u60 60),Z4604⟩,⟨⟨(R u20 Z1002 20),Z6426,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z2223,Z7612,Z2223,Z2223⟩,(R Z3180 u64 64),(R Z5434 u26 26)⟩,⟨⟨Z1358,Z6748,Z1358,Z1358⟩,(R (R (R Z2457 u16 16) u46 46) u47 47),Z3542,Z5571⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20244 ok20244)
