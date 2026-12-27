import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s38077 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 7231952413996934955016) (lf 57349)) (node (lf 1400995) (lf 1080969474624847936) (lf 1400995) (lf 1400995)) (node (lf 46734412128261) (lf 900814494748966956) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 1062934733606715404) (lf 1892455) (lf 1892455))) (node (node (lf 1188959098322862084) (lf 3473791) (lf 9932505108) (lf 1188959098322862084)) (node (lf 33538393350181) (lf 92368640851984) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 864785690750533676) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 1130531059885998102) (lf 16175194347) (lf 16175194347))) (node (node (lf 96216999387271) (lf 1008913529384468508) (lf 127556637229126) (lf 96216999387271)) (node (lf 64324987412517) (lf 7895918118056491204636) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748119) (lf 7379562419573154644020) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913385) (lf 891803996086911014) (lf 7986913385) (lf 7986913385))) (node (node (lf 10256777031044682629126) (lf 94568939421740) (lf 140753058463792) (lf 10256777031044682629126)) (node (lf 2056371) (lf 774711505488019486) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 117653516222540) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 1044943975603830854) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3539291) (lf 9076689871766028861448) (lf 1335435)) (node (lf 6641602578041397330052) (lf 10939433036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 900818892795478068) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 828747553117241358) (lf 16040911047) (lf 16040911047))) (node (node (lf 110512261111941) (lf 864770297789153296) (lf 7305658333195195957270) (lf 110512261111941)) (node (lf 1062952877763674276) (lf 8855211853688846254096) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040681615) (lf 94563637755948) (lf 16040681615) (lf 16040681615)) (node (lf 7584194609) (lf 16845930564) (lf 7584194609) (lf 7584194609))) (node (node (lf 1140973581) (lf 864780749256523806) (lf 135255768875116) (lf 1140973581)) (node (lf 134702591025317) (lf 7084324429206577840156) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106603593) (lf 1080962874132299828) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056427) (lf 138001057775664) (lf 2056427) (lf 2056427))) (node (node (lf 12416360585) (lf 1008901984982138926) (lf 9002983986652628320312) (lf 12416360585)) (node (lf 12953559221) (lf 774706002426953758) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490649) (lf 16845438984) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211559) (lf 1130534362850115672) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 101164465455116) (lf 10000343173)) (node (lf 1035920284480454790) (lf 1008923970718318659) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286983) (lf 109962437689416) (lf 5973286983) (lf 5973286983)) (node (lf 132506789159081) (lf 1130538755930636302) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 15944059559947) (lf 1080943082922598416) (lf 129753513033766) (lf 15944059559947)) (node (lf 91276186993368266130636814) (lf 864770297587744784) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7584096329) (lf 8855247898978539700270) (lf 7584096329) (lf 7584096329)) (node (lf 16577880275) (lf 16846340214) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 1008913529518686238) (lf 8781695104366632828964) (lf 1543675923)) (node (lf 65424633159703) (lf 810733699934355484) (lf 65424633159703) (lf 65424633159703)) (node (lf 778323) (lf 117653516156982) (lf 778323) (lf 778323)) (node (lf 141303352131776) (lf 138005219033136) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1269899) (lf 1008913530995081268) (lf 8560262135479863541828) (lf 1269899)) (node (lf 516127) (lf 8264952079822667284510) (lf 516127) (lf 516127)) (node (lf 1925351) (lf 1062934733338279944) (lf 1925351) (lf 1925351)) (node (lf 3309873) (lf 1130538762373087342) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4764852231) (lf 3424633) (lf 8707836057283482812428) (lf 4764852231)) (node (lf 1044936279962468488) (lf 8264843985735028801552) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 99135754527523827993837576) (lf 783720896786710572) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315693645) (lf 1130537656821645332) (lf 7315693645) (lf 7315693645))) (node (node (lf 6346382602072256233604) (lf 107212853133340) (lf 108863999754296) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 79170474967056) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327403610133) (lf 95663149383726) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 1044925283906158628) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645553156114) (lf 117660831776854) (lf 1107986671322202160) (lf 10182981059645553156114)) (node (lf 516147) (lf 8265006121918684200988) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 1008911876090331200) (lf 2056395) (lf 2056395)) (node (lf 3211529) (lf 972885282054144068) (lf 3211529) (lf 3211529))) (node (node (lf 10551960965571011592206) (lf 123151745310774) (lf 9076897071433748742214) (lf 10551960965571011592206)) (node (lf 1153027620231151800) (lf 8265042151815214858270) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 738675560435449868) (lf 7315693637) (lf 7315693637)) (node (lf 3506497) (lf 7305586267904576503816) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 90119) (lf 3375445) (lf 1153022668803866632) (lf 90119)) (node (lf 10773348927599370608674) (lf 109956263641155) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681115941660810297348) (lf 1008900885806055468) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 1098963530625744908) (lf 7047274535) (lf 7047274535))) (node (node (lf 1188989885118226438) (lf 878287698908119056) (lf 134150351650836) (lf 1188989885118226438)) (node (lf 59926403915789) (lf 92368641097744) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663115) (lf 963864884029079596) (lf 1663115) (lf 1663115)) (node (lf 16175194287) (lf 1130538756467507222) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 92369916772382) (lf 135253218738246) (lf 11745239183)) (node (lf 64324987297813) (lf 810740302372831260) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 8265006135112823734324) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986815033) (lf 1044926383417786406) (lf 7986815033) (lf 7986815033))) (node (node (lf 10671546503) (lf 810743601377476654) (lf 140753863868464) (lf 10671546503)) (node (lf 9224227824150015983770) (lf 864783498035593246) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778327) (lf 1080981565829988428) (lf 778327) (lf 778327)) (node (lf 3522845) (lf 1071965573368102982) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3440993) (lf 1153040260990173192) (lf 1089541)) (node (lf 1368103) (lf 117653516156995) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 105564391079990) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 891797947900542990) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490266249) (lf 79169937760272) (lf 9076897045045469675542) (lf 13490266249)) (node (lf 1062952877763625100) (lf 7379481334988652527632) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130856783528134) (lf 963864884029325356) (lf 130856783528134) (lf 130856783528134)) (node (lf 141303419363565) (lf 14496235547) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 26939175837705) (lf 900827138461597726) (lf 17181818990) (lf 26939175837705)) (node (lf 6936804533563976614036) (lf 7895981168451274506268) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332425) (lf 900825483422728246) (lf 53332287332425) (lf 53332287332425)) (node (lf 208914457788476) (lf 138001997414448) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 101165137297544) (lf 1080971124630487086) (lf 8781713129760258621496) (lf 101165137297544)) (node (lf 12685058205) (lf 6641611579735509680158) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668572) (lf 1130494775062216712) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326247) (lf 1062977065811017832) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3309933) (lf 134149814779916) (lf 11074117765)) (node (lf 128104447402149) (lf 1080987063388209187) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964745) (lf 1080973873006903368) (lf 48933166964745) (lf 48933166964745)) (node (lf 1049465172316979368) (lf 1130493676355878932) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42333143965709) (lf 734173611149213724) (lf 17181229094) (lf 42333143965709)) (node (lf 855780147877691534) (lf 963849490866290704) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513271053890715720) (lf 95663149203502) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 2007157) (lf 747687708499165220) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 107213927809068) (lf 7305739406784581795878) (lf 14161207443)) (node (lf 35737953558581) (lf 8855247889082935050268) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 123151745450038) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 972878684984377400) (lf 3195139) (lf 3195139))) (node (node (lf 10478164998020038606860) (lf 105557613084726) (lf 1153040265016705092) (lf 10478164998020038606860)) (node (lf 105565935485086) (lf 86867056181278) (lf 105565935485086) (lf 105565935485086)) (node (lf 1990891) (lf 1098963530357309448) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 140753998102555) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 101164599672846) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 6420178585559972954128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668906183) (lf 783720898799976492) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057823917) (lf 1130493676490096662) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 774704907278172292) (lf 900827138327379996) (lf 134152767569976) (lf 774704907278172292)) (node (lf 11216124826914795126800) (lf 1080943082922999824) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 102762974726248130400632852) (lf 963865983540953134) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974935) (lf 1071946881670430756) (lf 974935) (lf 974935))) (node (node (lf 12147925139) (lf 783720904101576748) (lf 1044942872669356080) (lf 12147925139)) (node (lf 11584834534455200006170) (lf 7896107269240841109532) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321749) (lf 1080969471202066496) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 1062957274601717828) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572064459407374) (lf 900825483422752832) (lf 9076897081329353392216) (lf 86441664369572064459407374)) (node (lf 140750441906360) (lf 1008893184392658974) (lf 140750441906360) (lf 140750441906360)) (node (lf 6778560549) (lf 85221546786828) (lf 6778560549) (lf 6778560549)) (node (lf 3195205) (lf 118756383326216) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 8707745983091911983112) (lf 1204357)) (node (lf 99517413531813) (lf 109964249694280) (lf 99517413531813) (lf 99517413531813)) (node (lf 109964384813188) (lf 900815594260594734) (lf 109964384813188) (lf 109964384813188)) (node (lf 7986798663) (lf 140747891376140) (lf 7986798663) (lf 7986798663))) (node (node (lf 110510650499207) (lf 92369916657680) (lf 1153022669609173012) (lf 110510650499207)) (node (lf 90673421238057828838834188) (lf 6420241635954756255760) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6241755205) (lf 864785692092792876) (lf 6241755205) (lf 6241755205)) (node (lf 1974385) (lf 11141341222) (lf 1974385) (lf 1974385))) (node (node (lf 96217938911367) (lf 783715955963707422) (lf 134154915053656) (lf 96217938911367)) (node (lf 101716973740181) (lf 92369446338588) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 8265042163909842763828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852466233) (lf 1071947981182058534) (lf 7852466233) (lf 7852466233))) (node (node (lf 118208171532423) (lf 864786796906020910) (lf 8560172056890246201400) (lf 118208171532423)) (node (lf 4362575901) (lf 963862689837924382) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 1080987063388209236) (lf 1843423) (lf 1843423)) (node (lf 3490079) (lf 1107994370387132486) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 8781713103371979554824) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 123158389325900) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14430036103) (lf 117659019165750) (lf 14430036103) (lf 14430036103)) (node (lf 7584161865) (lf 1130531059349127182) (lf 7584161865) (lf 7584161865))) (node (node (lf 2885787659) (lf 79170474893328) (lf 108862657576996) (lf 2885787659)) (node (lf 26941189316623) (lf 8855220860888101011472) (lf 26941189316623) (lf 26941189316623)) (node (lf 130856783495310) (lf 8855401020266358947884) (lf 130856783495310) (lf 130856783495310)) (node (lf 140753663541484) (lf 16846225512) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10035244958226898321416) (lf 89620801552414) (lf 8781397866791225835556) (lf 10035244958226898321416)) (node (lf 9002857884217955877012) (lf 783712100693688348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509769) (lf 1008911876090232886) (lf 123709622509769) (lf 123709622509769)) (node (lf 210014640521278) (lf 138004279394352) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 118759605059720) (lf 900818892459933748) (lf 9076897063737167347768) (lf 118759605059720)) (node (lf 4362592303) (lf 783713202218582046) (lf 4362592303) (lf 4362592303)) (node (lf 876645) (lf 1130504670667014152) (lf 876645) (lf 876645)) (node (lf 3440941) (lf 1130537662458789992) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 9002749775282748817420) (lf 13221798021)) (node (lf 101716168319113) (lf 756690508969115664) (lf 101716168319113) (lf 101716168319113)) (node (lf 4899512329) (lf 131952670539852) (lf 4899512329) (lf 4899512329)) (node (lf 7315742763) (lf 1130504671472320532) (lf 7315742763) (lf 7315742763))) (node (node (lf 81000834017446539126980612) (lf 774708756574732316) (lf 14496235568) (lf 81000834017446539126980612)) (node (lf 1071961176664227982) (lf 864770298930003984) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 7379562416274619760686) (lf 16309215443) (lf 16309215443)) (node (lf 958517) (lf 828752501791981604) (lf 958517) (lf 958517))) (node (node (lf 29139004465171) (lf 11275624502) (lf 7969876236634862157862) (lf 29139004465171)) (node (lf 106115288703145) (lf 85767544553500) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810587) (lf 1080987063388209206) (lf 1810587) (lf 1810587)) (node (lf 3293443) (lf 1071957876786708536) (lf 3293443) (lf 3293443))) (node (node (lf 990878240020267148) (lf 109964249595958) (lf 9076843027138708570180) (lf 990878240020267148)) (node (lf 11806208975238779568176) (lf 7379562407478526738462) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 140747891343368) (lf 1990819) (lf 1990819)) (node (lf 3391803) (lf 7231754255613330292744) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134610055) (lf 3441021) (lf 127552879132686) (lf 10134610055)) (node (lf 11745452171) (lf 7379409277394614468624) (lf 11745452171) (lf 11745452171)) (node (lf 119310502109321) (lf 810742494550982700) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957302050988) (lf 137998776008726) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 25840603766799) (lf 89620667334684) (lf 118760409858116) (lf 25840603766799)) (node (lf 3691421747) (lf 6346391615862070296604) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 8855401021365870575662) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896951) (lf 1107975678689460260) (lf 7986896951) (lf 7986896951))) (node (node (lf 12147925125) (lf 94568939175980) (lf 140750642249776) (lf 12147925125)) (node (lf 1548443) (lf 1008892084881031196) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 109956800544840) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 1098986071620747332) (lf 3244303) (lf 3244303))) (node (node (lf 999903581552459918) (lf 105564055699520) (lf 1153051262549065832) (lf 999903581552459918)) (node (lf 680003) (lf 1080950779504394270) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 882790748511567884) (lf 15638241445) (lf 15638241445)) (node (lf 3342661) (lf 135249057988616) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 7969885227341442498568) (lf 1204359)) (node (lf 125906229469349) (lf 1008916280780783688) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 1008901985317683246) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 738675560569667598) (lf 16577798375) (lf 16577798375))) (node (node (lf 92918464454789) (lf 878297594512916496) (lf 118757322850326) (lf 92918464454789)) (node (lf 130304812884133) (lf 7379472327789397770256) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 900814488574951468) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856913457) (lf 12349300792) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6420178585566483398790) (lf 878300893987373086) (lf 134155988795496) (lf 6420178585566483398790)) (node (lf 103916265447589) (lf 1080956280015552540) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061472918) (lf 1008905279020564532) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693418338862694456) (lf 1107976778201088038) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 14563860629) (lf 95668450983982) (lf 7969885253729721565240) (lf 14563860629)) (node (lf 499765) (lf 6641602572536254922782) (lf 499765) (lf 499765)) (node (lf 1826975) (lf 698139315229851656) (lf 1826975) (lf 1826975)) (node (lf 3227941) (lf 1044953871208480856) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3342691) (lf 7969633027961332547596) (lf 2483200005)) (node (lf 127004935774343) (lf 117660831105108) (lf 127004935774343) (lf 127004935774343)) (node (lf 4899528773) (lf 105564391178304) (lf 4899528773) (lf 4899528773)) (node (lf 128108608430249) (lf 1130534357884059662) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476787339) (lf 1008885487810928656) (lf 17181212708) (lf 11476787339)) (node (lf 61026049810471) (lf 810727102864588816) (lf 61026049810471) (lf 61026049810471)) (node (lf 5167980561) (lf 810743595539005486) (lf 5167980561) (lf 5167980561)) (node (lf 7986913395) (lf 16846274670) (lf 7986913395) (lf 7986913395))) (node (node (lf 79724123619464) (lf 963857187447791646) (lf 140748494602276) (lf 79724123619464)) (node (lf 65424767508519) (lf 8264925057125391384604) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159866687688) (lf 963880277192015926) (lf 123159866687688) (lf 123159866687688)) (node (lf 17248944352) (lf 138004682096688) (lf 17248944352) (lf 17248944352))) (node (node (lf 253979) (lf 107214463991860) (lf 8707755023276515573828) (lf 253979)) (node (lf 4228309023) (lf 7379508364282998194206) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 972862740790706184) (lf 1925349) (lf 1925349)) (node (lf 3457327) (lf 1130537662727225452) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 7305793435686459179020) (lf 2617319431)) (node (lf 828755251310133384) (lf 7084252365015470014480) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7047159881) (lf 1008923975550238806) (lf 7047159881) (lf 7047159881)) (node (lf 7584194667) (lf 1044920335634071572) (lf 7584194667) (lf 7584194667))) (node (node (lf 86321394720901) (lf 810737553593761820) (lf 16375513136) (lf 86321394720901)) (node (lf 35737416622097) (lf 900799095949033488) (lf 35737416622097) (lf 35737416622097)) (node (lf 48933972369477) (lf 8265006131814288850990) (lf 48933972369477) (lf 48933972369477)) (node (lf 134706416615604) (lf 891802896575283236) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46731190509573) (lf 11274911779) (lf 8707908129171172032550) (lf 46731190509573)) (node (lf 105565532881064) (lf 7379562406379015110684) (lf 105565532881064) (lf 105565532881064)) (node (lf 1826971) (lf 8265042170506912530496) (lf 1826971) (lf 1826971)) (node (lf 3482023) (lf 140749837656120) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 117653516083254) (lf 1153040265150922822) (lf 1302559)) (node (lf 1441187618913452080) (lf 8265006123018195828766) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852597349) (lf 1130484879725854732) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 7231790284410349322248) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3359103) (lf 135249460641806) (lf 13355901063)) (node (lf 26941055131685) (lf 8855148803294062952464) (lf 26941055131685) (lf 26941055131685)) (node (lf 972888033719779464) (lf 810742496564248620) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584211051) (lf 891797948437413910) (lf 7584211051) (lf 7584211051))) (node (node (lf 87420906365067) (lf 963856087936163868) (lf 134153572876356) (lf 87420906365067)) (node (lf 1089970077883973778) (lf 7084261378811794538524) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 103367511432038939215151174) (lf 98961684086836) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577872086) (lf 137999849750566) (lf 16577872086) (lf 16577872086))) (node (node (lf 30238650327059) (lf 900814488306475052) (lf 1062968266563715120) (lf 30238650327059)) (node (lf 1564827) (lf 1080949679992766492) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 1008916274136907848) (lf 6241755165) (lf 6241755165)) (node (lf 3162391) (lf 140750642962500) (lf 3162391) (lf 3162391))) (node (node (lf 352291) (lf 963877535526600768) (lf 1153055660864077932) (lf 352291)) (node (lf 1728707) (lf 783720904437121068) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 972862741059141644) (lf 16443547845) (lf 16443547845)) (node (lf 3293511) (lf 972852292208689160) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 7305739390291907379208) (lf 90117)) (node (lf 1466531) (lf 1080969471201927232) (lf 1466531) (lf 1466531)) (node (lf 97926681115943860034904130) (lf 94569274900524) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449944167) (lf 1130533258238197772) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740205138888510980100) (lf 3506559) (lf 107762072190996) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 864783497096069136) (lf 26941055082509) (lf 26941055082509)) (node (lf 7181279307) (lf 900814488306368556) (lf 7181279307) (lf 7181279307)) (node (lf 132507192090799) (lf 1130533258909286422) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731956871) (lf 1080953531236483100) (lf 129755660517446) (lf 9731956871)) (node (lf 31339638464533) (lf 8264852999531353325596) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 864790089602433076) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986913369) (lf 1130512369261789222) (lf 7986913369) (lf 7986913369))) (node (node (lf 10256777044238822162438) (lf 963864889196724268) (lf 1099008059235991600) (lf 10256777044238822162438)) (node (lf 1400987) (lf 783718704742776862) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 123151745450060) (lf 6510338135) (lf 6510338135)) (node (lf 3440925) (lf 1130531063107223622) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3318163) (lf 8560262102494514708488) (lf 1597579)) (node (lf 8412490009117514285188) (lf 5637767235) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736550504384708614) (lf 98967321411636) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 1130504671069667342) (lf 16040911015) (lf 16040911015))) (node (node (lf 11342585993) (lf 900809545336029200) (lf 140747555078166) (lf 11342585993)) (node (lf 1062944631225090188) (lf 6641611572038928285712) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966907023) (lf 963864884029259820) (lf 14966907023) (lf 14966907023)) (node (lf 7584161841) (lf 13288128539) (lf 7584161841) (lf 7584161841))) (node (node (lf 26939175854089) (lf 864777994370547742) (lf 17181802604) (lf 26939175854089)) (node (lf 134702591025301) (lf 7379472334386467536924) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 8265105214304626065460) (lf 5973401685) (lf 5973401685)) (node (lf 208914994790492) (lf 107762541953072) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 14563844233) (lf 1008901980485607470) (lf 9076770962947600744504) (lf 14563844233)) (node (lf 12953559213) (lf 774706002963824670) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474265) (lf 738675560167014408) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227943) (lf 1130537661385048152) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3342697) (lf 107761535320076) (lf 11074084997)) (node (lf 1035923583015338118) (lf 1008923977362178134) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028807) (lf 109962437754952) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110461640) (lf 9932333076) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 24740957888523) (lf 1080953530431176720) (lf 130853024677926) (lf 24740957888523)) (node (lf 91277957943850287122169894) (lf 900799095143579664) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6510157841) (lf 864786790262161454) (lf 6510157841) (lf 6510157841)) (node (lf 16577880243) (lf 2097179) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 1080950779504255006) (lf 1153055656032239652) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 810733700471226396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778267) (lf 123151745384502) (lf 778267) (lf 778267)) (node (lf 141303352131776) (lf 882806692436803640) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1286173) (lf 1080962874132037667) (lf 8707836088069808390212) (lf 1286173)) (node (lf 12953575599) (lf 8855247890182446678046) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 1130533257969762312) (lf 1990887) (lf 1990887)) (node (lf 3375413) (lf 1130538762775740532) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617434119) (lf 3449251) (lf 82472901722126) (lf 2617434119)) (node (lf 1044936279962452104) (lf 8855139796094808195088) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119310502125765) (lf 7084333445201925619756) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315497005) (lf 140747891441684) (lf 7315497005) (lf 7315497005))) (node (node (lf 702640716170477700) (lf 864780749122306076) (lf 118759604551736) (lf 702640716170477700)) (node (lf 62125695672337) (lf 1080943082922934288) (lf 62125695672337) (lf 62125695672337)) (node (lf 64327135043605) (lf 963865983540887598) (lf 64327135043605) (lf 64327135043605)) (node (lf 974963) (lf 1130531060825522212) (lf 974963) (lf 974963))) (node (node (lf 10182981059645083369476) (lf 123156577935456) (lf 140749836845104) (lf 10182981059645083369476)) (node (lf 516139) (lf 8855301932278463594524) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 1080969471202000960) (lf 1663131) (lf 1663131)) (node (lf 3227913) (lf 1130522266879852612) (lf 3227913) (lf 3227913))) (node (node (lf 10551960982613777399830) (lf 123158389325878) (lf 8707908156658962727000) (lf 10551960982613777399830)) (node (lf 1153027620231151800) (lf 8855337962174994251806) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 1130493675819008012) (lf 7315693605) (lf 7315693605)) (node (lf 3522881) (lf 9127198728) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 7305793433487435923464) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 109964249628744) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115943859833552900) (lf 1080958479844114476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986864231) (lf 1130537656284774412) (lf 7986864231) (lf 7986864231))) (node (node (lf 1188989885118226436) (lf 734173610343907344) (lf 135249863294996) (lf 1188989885118226436)) (node (lf 90671650296583557193433100) (lf 963862688898400272) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772246155) (lf 1008900880973873196) (lf 15772246155) (lf 15772246155)) (node (lf 16040943791) (lf 11006148635) (lf 16040943791) (lf 16040943791))) (node (node (lf 96217938911371) (lf 774708756708950046) (lf 17181491270) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 92369446158364) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 8855301945472603127860) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986683961) (lf 1130531060959739942) (lf 7986683961) (lf 7986683961))) (node (node (lf 14429708439) (lf 95668450803758) (lf 140753998102576) (lf 14429708439)) (node (lf 1548349) (lf 900812295054622750) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 1080987063388209228) (lf 6376054815) (lf 6376054815)) (node (lf 3359007) (lf 1130534361642156102) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3490145) (lf 8707908112678497615880) (lf 872488965)) (node (lf 10846928735012479320070) (lf 117660831105100) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023060679) (lf 109962437656630) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266164902) (lf 972862741193359374) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454313395251101828) (lf 89619861962768) (lf 1153055655092715542) (lf 7379454313395251101828)) (node (lf 1433647) (lf 783705505100316688) (lf 1433647) (lf 1433647)) (node (lf 122059348295822) (lf 1008900880974118956) (lf 122059348295822) (lf 122059348295822)) (node (lf 141303419363561) (lf 14496784472) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1140957193) (lf 89620801486878) (lf 135256305746036) (lf 1140957193)) (node (lf 9002857885867424759972) (lf 8264916049926136627228) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288981) (lf 105558217064502) (lf 6510288981) (lf 6510288981)) (node (lf 1711431637323710524) (lf 118757658394672) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 118757323341960) (lf 98966985687092) (lf 9003074058645175894072) (lf 118757323341960)) (node (lf 12684992669) (lf 783713200205316126) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668568) (lf 85221278351368) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326251) (lf 1130533264412213352) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221601413) (lf 3342701) (lf 135249326424076) (lf 13221601413)) (node (lf 101716168335497) (lf 1080987066810892384) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 11274977356) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110232232) (lf 747682760227078164) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 42334217707533) (lf 711654507528044572) (lf 12348489776) (lf 42334217707533)) (node (lf 1071961176664260774) (lf 1008885487811084304) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1513271052548505616) (lf 963865983540707374) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 7852679253) (lf 1130494776941264932) (lf 7852679253) (lf 7852679253))) (node (node (lf 14161436819) (lf 95668787241006) (lf 7969822193439333613606) (lf 14161436819)) (node (lf 3825655861) (lf 864776894657511452) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 131948912214070) (lf 1810643) (lf 1810643)) (node (lf 3219847) (lf 1130522266074546232) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663780156267462668) (lf 107215269134390) (lf 8707908145663846449220) (lf 85837127663780156267462668)) (node (lf 1581121) (lf 963857187447685150) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1130537656016338952) (lf 1925315) (lf 1925315)) (node (lf 3424567) (lf 140753998405750) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3375485) (lf 107761669537806) (lf 10134560903)) (node (lf 11745468587) (lf 6641539514444890226704) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 7895990184446622285868) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957302051044) (lf 747682760361295894) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 774704907479523460) (lf 89620667269148) (lf 135252279214136) (lf 774704907479523460)) (node (lf 11216124835161333678096) (lf 8855401004873196158992) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 102762974726246480931749908) (lf 1008901980485746734) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974903) (lf 1130534359360454692) (lf 974903) (lf 974903))) (node (node (lf 99516339626131) (lf 878297596391964716) (lf 1062957271447273520) (lf 99516339626131)) (node (lf 1564861) (lf 8265042150715703230492) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 8265105220901695832128) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 1130533261996294212) (lf 3195149) (lf 3195149))) (node (node (lf 855771350710796430) (lf 900827140743299136) (lf 1153055659521900632) (lf 855771350710796430)) (node (lf 565315) (lf 1080950779504328734) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 137998104920076) (lf 15906709733) (lf 15906709733)) (node (lf 3227973) (lf 127552476479496) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 9002893888271801679880) (lf 1335429)) (node (lf 95119098552453) (lf 963880277192015939) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026930679425286276) (lf 95668786528302) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798631) (lf 698140415144149006) (lf 7986798631) (lf 7986798631))) (node (node (lf 11342520455) (lf 774708755769425936) (lf 7305793440084505690132) (lf 11342520455)) (node (lf 95119232770189) (lf 6641602564839673528336) (lf 95119232770189) (lf 95119232770189)) (node (lf 7315497029) (lf 7896071249239915102252) (lf 7315497029) (lf 7315497029)) (node (lf 7584211053) (lf 16845684774) (lf 7584211053) (lf 7584211053))) (node (node (lf 10671480967) (lf 878297595452440606) (lf 135254426697816) (lf 10671480967)) (node (lf 134702591025331) (lf 92369446404124) (lf 134702591025331) (lf 134702591025331)) (node (lf 8191327264458147414166) (lf 8855337974269622157364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7047159865) (lf 1130534359494672422) (lf 7047159865) (lf 7047159865))) (node (node (lf 963857191810515078) (lf 864786790463569966) (lf 9002893914660080746552) (lf 963857191810515078)) (node (lf 532541) (lf 1008898686111711262) (lf 532541) (lf 532541)) (node (lf 15101321375) (lf 8855446079352376918102) (lf 15101321375) (lf 15101321375)) (node (lf 3522847) (lf 1130538759688732742) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3195235) (lf 1153051256106614792) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 131948912148547) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044231) (lf 123156577386550) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282160193960349040712) (lf 1062934733740933134) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9597722763) (lf 107212048072720) (lf 129753378816036) (lf 9597722763)) (node (lf 61026184060967) (lf 810727101388193808) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071978770662473870) (lf 8855446056262632734764) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140753663541480) (lf 15838961772) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 79724190736521) (lf 86867056287774) (lf 1153012775078117412) (lf 79724190736521)) (node (lf 9002857885867424645268) (lf 7084333436405832597532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272279) (lf 1080969471201902646) (lf 15101272279) (lf 15101272279)) (node (lf 210014103650366) (lf 129752774836272) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 118759605043336) (lf 98966985867316) (lf 1153055657374416952) (lf 118759605043336)) (node (lf 4362592287) (lf 8264925058224903012382) (lf 4362592287) (lf 4362592287)) (node (lf 843843) (lf 882790748243132424) (lf 843843) (lf 843843)) (node (lf 3457325) (lf 1130538761970434152) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3309935) (lf 972854491231944716) (lf 1105927)) (node (lf 128105521160357) (lf 6346382602065745772560) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745221) (lf 117659019165780) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960235) (lf 882790749048438804) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720907) (lf 783715955829489692) (lf 15570108464) (lf 86321394720907)) (node (lf 35737416622125) (lf 8265006115321614434320) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 864786791067549742) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 1130504672546062372) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190509587) (lf 105564391891008) (lf 8560172046994641551398) (lf 46731190509587)) (node (lf 12953526453) (lf 963856087936057372) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 900825483691229248) (lf 1827027) (lf 1827027)) (node (lf 3350935) (lf 1130534360702631992) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651873428) (lf 5637693494) (lf 1153056757691367492) (lf 990895282651873428)) (node (lf 1441187619047702584) (lf 864777994974527518) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 140754333794312) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473723) (lf 7969624018563054534664) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208351879) (lf 3473789) (lf 129751902421006) (lf 11208351879)) (node (lf 15771984011) (lf 711647911062257680) (lf 15771984011) (lf 15771984011)) (node (lf 128106595131529) (lf 7084360466799689891884) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307833233580) (lf 1130504671606538262) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 25840603750407) (lf 85767544659996) (lf 127556503011396) (lf 25840603750407)) (node (lf 12148170899) (lf 6420178592157042720796) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 8855446057362144362542) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 1130538757407031332) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626117) (lf 864785697394393132) (lf 1044943972181000240) (lf 99516339626117)) (node (lf 2056381) (lf 1080949679992700956) (lf 2056381) (lf 2056381)) (node (lf 761941) (lf 1008916274136842312) (lf 761941) (lf 761941)) (node (lf 3457297) (lf 1130537660042870852) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140077751713934) (lf 105558753960000) (lf 9076897090125446414440) (lf 8191210140077751713934)) (node (lf 1614019) (lf 8265105202209998159902) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1130511268005314572) (lf 16443613413) (lf 16443613413)) (node (lf 3162439) (lf 17180983304) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 8560181037701221892104) (lf 1335431)) (node (lf 125905424130181) (lf 1080973872671359048) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736550504451858498) (lf 1080959579355742254) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638257863) (lf 747682759824424974) (lf 15638257863) (lf 15638257863))) (node (node (lf 110510650499205) (lf 810737552788455440) (lf 134150485868566) (lf 110510650499205)) (node (lf 130303739076749) (lf 774698305845559312) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 900814489111822380) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584210993) (lf 16845832248) (lf 7584210993) (lf 7584210993))) (node (node (lf 1187857) (lf 89620801306654) (lf 135255500439656) (lf 1187857)) (node (lf 103916265447573) (lf 6420241642551826022428) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 1080962874132234292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693418338057388088) (lf 1130538757541249062) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 12416376969) (lf 107214061273134) (lf 8560181064089500958776) (lf 12416376969)) (node (lf 4094009373) (lf 774706000950558750) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 1130484879457419272) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 1130531064315183192) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 1152999579327774732) (lf 4630683653)) (node (lf 783718705347707014) (lf 123151745450051) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 48933166964805) (lf 105564391243840) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789388489) (lf 1098963530759962638) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624270987) (lf 1008895936393117712) (lf 11140464678) (lf 13624270987)) (node (lf 61026049810447) (lf 810727103401459728) (lf 61026049810447) (lf 61026049810447)) (node (lf 7584096333) (lf 810743596075876398) (lf 7584096333) (lf 7584096333)) (node (lf 16577896691) (lf 16375832692) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731948684) (lf 963877533244899358) (lf 9002839860469435924516) (lf 9731948684)) (node (lf 65424767508503) (lf 810733698457960476) (lf 65424767508503) (lf 65424767508503)) (node (lf 778333) (lf 1008916274136809526) (lf 778333) (lf 778333)) (node (lf 17248944320) (lf 134150821412912) (lf 17248944320) (lf 17248944320))) (node (node (lf 1286299) (lf 963869287243235380) (lf 9002902928456405270596) (lf 1286299)) (node (lf 516151) (lf 810734799445983262) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 1130522262853320712) (lf 1990885) (lf 1990885)) (node (lf 3178801) (lf 1099009161364930670) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 7969876222341210996748) (lf 4764803079)) (node (lf 1044936279962468516) (lf 7379400270195359711248) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5973286921) (lf 1080981569588297814) (lf 5973286921) (lf 5973286921)) (node (lf 7315742797) (lf 1130533258775068692) (lf 7315742797) (lf 7315742797))) (node (node (lf 95117487743109) (lf 810733699330375708) (lf 16509747248) (lf 95117487743109)) (node (lf 62126769446959) (lf 7896107262643771342864) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327135158293) (lf 900815588086579246) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443654324) (lf 1130512369127571492) (lf 16443654324) (lf 16443654324))) (node (node (lf 46732801187861) (lf 11275624524) (lf 9076897053841562697766) (lf 46732801187861)) (node (lf 516157) (lf 864776895462899740) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 8855337980866691924032) (lf 1728715) (lf 1728715)) (node (lf 3514795) (lf 140754334187576) (lf 3514795) (lf 3514795))) (node (node (lf 34636696838159) (lf 117660831105078) (lf 8707908146763358076998) (lf 34636696838159)) (node (lf 141300197744825) (lf 8855301933377975222302) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258181) (lf 698140415009931276) (lf 7047258181) (lf 7047258181)) (node (lf 3375425) (lf 7305577260705321746440) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 17181032462) (lf 13356032135)) (node (lf 26941055131661) (lf 774711504548495376) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044945627757707400) (lf 7896017206044386557996) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 1130512368188047382) (lf 7584210991) (lf 7584210991))) (node (node (lf 96216999387275) (lf 963877533110681628) (lf 135253084520516) (lf 96216999387275)) (node (lf 1482805) (lf 7379409283991684235292) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 963869282075590708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928259798) (lf 1130504672680280102) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47830836371463) (lf 900827139401121836) (lf 1098997064119550000) (lf 47830836371463)) (node (lf 2056383) (lf 8265105201110486532124) (lf 2056383) (lf 2056383)) (node (lf 761885) (lf 1080973869248577608) (lf 761885) (lf 761885)) (node (lf 3211543) (lf 140754334285892) (lf 3211543) (lf 3211543))) (node (node (lf 417827) (lf 1008911880586788928) (lf 9076897093423981297774) (lf 417827)) (node (lf 1613893) (lf 810742502201393196) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1130522263121756172) (lf 16443547813) (lf 16443547813)) (node (lf 3342663) (lf 1044909887320358920) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 8560117987306438590472) (lf 155653)) (node (lf 1351717) (lf 109956263641123) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 94569274966060) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986815079) (lf 1071941932861472780) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740205138888510980100) (lf 3539327) (lf 108861583835156) (lf 9740205138888510980100)) (node (lf 59926672416805) (lf 900812294115098640) (lf 59926672416805) (lf 59926672416805)) (node (lf 5167996939) (lf 94563100704812) (lf 5167996939) (lf 5167996939)) (node (lf 16175194343) (lf 1130534358420930582) (lf 16175194343) (lf 16175194343))) (node (node (lf 96217938927759) (lf 1080949679992627228) (lf 130855172161606) (lf 96217938927759)) (node (lf 64325255864357) (lf 8855148809891132719132) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804653084887) (lf 864790090139303988) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986913337) (lf 972868789379727398) (lf 7986913337) (lf 7986913337))) (node (node (lf 10671546515) (lf 1008900885470511148) (lf 140753326932016) (lf 10671546515)) (node (lf 2056363) (lf 810740302507048990) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 131948912214092) (lf 794719) (lf 794719)) (node (lf 3473693) (lf 1062958374113345606) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3375457) (lf 8707836055084459556872) (lf 1335443)) (node (lf 8412526037914533249156) (lf 13086916684) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430052551) (lf 98967321477172) (lf 14430052551) (lf 14430052551)) (node (lf 16577781959) (lf 882790748645785614) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490069641) (lf 900799095143686160) (lf 9002902903167637831702) (lf 13490069641)) (node (lf 1062952877763674252) (lf 783705503623921680) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040648847) (lf 1008900880974053420) (lf 16040648847) (lf 16040648847)) (node (lf 13577312605488510992432) (lf 13288824902) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1140973577) (lf 878307491057238046) (lf 134156391448686) (lf 1140973577)) (node (lf 134702859460757) (lf 774704902915325980) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288983) (lf 8855401024664405458996) (lf 6510288983) (lf 6510288983)) (node (lf 208914994790460) (lf 138001863180336) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 14564139157) (lf 1008913530592428078) (lf 9003056044246666379320) (lf 14564139157)) (node (lf 12953559197) (lf 8264916051025648255006) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095064) (lf 1130493675550572552) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260711) (lf 1130538760896692312) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3195245) (lf 118756651761676) (lf 13221568645)) (node (lf 101716168335525) (lf 1080981565829988419) (lf 101716168335525) (lf 101716168335525)) (node (lf 4899528713) (lf 963880282695057480) (lf 4899528713) (lf 4899528713)) (node (lf 1080992019110461608) (lf 10403086356) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 42333143932939) (lf 1080943082922860560) (lf 134151559610406) (lf 42333143932939)) (node (lf 91277957943850287122169870) (lf 79169937915920) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583899665) (lf 900815587817996334) (lf 7583899665) (lf 7583899665)) (node (lf 16309182643) (lf 2097307) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 1080971123556745246) (lf 1153056755543883812) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 7896017197248293535772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680011) (lf 131948912148534) (lf 680011) (lf 680011)) (node (lf 3162371) (lf 1130511270958104632) (lf 3162371) (lf 3162371))) (node (node (lf 10478020865789331144716) (lf 1080962877555081268) (lf 8781623064364780814404) (lf 10478020865789331144716)) (node (lf 12953575583) (lf 900806791724974110) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 1071941932593037320) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 140753864188020) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764917767) (lf 3539321) (lf 91268994875406) (lf 4764917767)) (node (lf 1400875) (lf 756691608480759824) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 7379481350381815316524) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016382146554406048989228) (lf 10403102742) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 774698310208405636) (lf 864776894858919964) (lf 127555697705016) (lf 774698310208405636)) (node (lf 62126769446929) (lf 963849490866536464) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762974726248130400632900) (lf 1008901980485681198) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986896983) (lf 1062939682415673380) (lf 7986896983) (lf 7986896983))) (node (node (lf 10182981059645553156100) (lf 123158389915744) (lf 891820483057057840) (lf 10182981059645553156100)) (node (lf 516123) (lf 900805692481929244) (lf 516123) (lf 516123)) (node (lf 9224371956932425629850) (lf 963875879145603136) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260681) (lf 1044942876092203076) (lf 3260681) (lf 3260681))) (node (node (lf 10551960982613777399822) (lf 131952334995510) (lf 9003056061838852423768) (lf 10551960982613777399822)) (node (lf 140750441922748) (lf 86867056361502) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564549) (lf 747682759690207244) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 107761266884616) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 7969876220142187741192) (lf 1106053)) (node (lf 10773348927598900822020) (lf 109956800512035) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907571875973) (lf 95668786348078) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927751) (lf 1107970729880502284) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731907719) (lf 711647910458277904) (lf 17181081620) (lf 9731907719)) (node (lf 90673421238059478307651620) (lf 1008898685172187152) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5167996997) (lf 1080958476085542956) (lf 5167996997) (lf 5167996997)) (node (lf 16040911023) (lf 11007123492) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671480971) (lf 774706001822973982) (lf 127557845188696) (lf 10671480971)) (node (lf 93091568025198314593337364) (lf 864783497901375516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164807) (lf 900818886621462580) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852597337) (lf 1062940781927301158) (lf 7852597337) (lf 7852597337))) (node (node (lf 14429642887) (lf 95662008352814) (lf 7305793459875714990136) (lf 14429642887)) (node (lf 4362575925) (lf 92369580556318) (lf 4362575925) (lf 4362575925)) (node (lf 778271) (lf 1008923970718318676) (lf 778271) (lf 778271)) (node (lf 3408159) (lf 1098987171132375110) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 9076842994153359736840) (lf 1409359877)) (node (lf 10847144912193109418018) (lf 123156241842252) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 118210990497927) (lf 11274911798) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 1130522263255973902) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 107212048007184) (lf 11006246948) (lf 1138699)) (node (lf 26941189349415) (lf 783705505637187600) (lf 26941189349415) (lf 26941189349415)) (node (lf 130855441318030) (lf 1080958476085788716) (lf 130855441318030) (lf 130855441318030)) (node (lf 141303419347177) (lf 16846094424) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3288473613) (lf 86866519416862) (lf 17181868148) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 8855211860285916020764) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973385289) (lf 105558753935414) (lf 5973385289) (lf 5973385289)) (node (lf 210014640652382) (lf 138003205521456) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 118759605059732) (lf 864790095440904244) (lf 9003083065844430651448) (lf 118759605059732)) (node (lf 1564735) (lf 7084333437505344225310) (lf 1564735) (lf 1564735)) (node (lf 140752589652184) (lf 137997836484616) (lf 140752589652184) (lf 140752589652184)) (node (lf 3375405) (lf 1071984265065775208) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3162479) (lf 17181016076) (lf 11074183301)) (node (lf 128105521160359) (lf 1080987068958376032) (lf 128105521160359) (lf 128105521160359)) (node (lf 5973286981) (lf 117659019165772) (lf 5973286981) (lf 5973286981)) (node (lf 1080992018976014504) (lf 1130494775867523092) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 42333143932933) (lf 878288799225069596) (lf 13153894448) (lf 42333143932933)) (node (lf 1071952929991475342) (lf 1080943082922754064) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513271053890682896) (lf 1008901980485500974) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 958565) (lf 90170355744804) (lf 958565) (lf 958565))) (node (node (lf 7748434236364146507923) (lf 98967322124340) (lf 9002839861568947552294) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 900805692213346332) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 1008923970718318646) (lf 1810635) (lf 1810635)) (node (lf 3227907) (lf 1130531062167699512) (lf 3227907) (lf 3227907))) (node (node (lf 103914386137229) (lf 109955995058211) (lf 8781695121958818873412) (lf 103914386137229)) (node (lf 35738356228145) (lf 1008893184392478750) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925283) (lf 1107970729612066824) (lf 1925283) (lf 1925283)) (node (lf 3506487) (lf 140754334695542) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208302727) (lf 3391869) (lf 108861181181966) (lf 11208302727)) (node (lf 11611234443) (lf 711647909585862672) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 8264925065921484406828) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080994218402152620) (lf 1130494776001740822) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1171471) (lf 85767007789084) (lf 17181376568) (lf 1171471)) (node (lf 11216124835161333661712) (lf 8855446040869469945872) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 102762974726248130400518164) (lf 1080959575597416494) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986798679) (lf 1098968479434702884) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312389) (lf 810742501865848876) (lf 1071964470836232240) (lf 10537312389)) (node (lf 1548467) (lf 85767544733724) (lf 1548467) (lf 1548467)) (node (lf 794717) (lf 8855401031261475225664) (lf 794717) (lf 794717)) (node (lf 3244301) (lf 1071964473856475204) (lf 3244301) (lf 3244301))) (node (node (lf 999886538786652302) (lf 105564055633984) (lf 1153056759033544792) (lf 999886538786652302)) (node (lf 581699) (lf 963857187447930910) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 828747552983023628) (lf 16443580645) (lf 16443580645)) (node (lf 3260741) (lf 129751499767816) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 9076680864566774104072) (lf 1597573)) (node (lf 125905692598437) (lf 963880284506996808) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026930679425286276) (lf 95668786593838) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 1130485979371716622) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490004103) (lf 878296495001272336) (lf 8560172037099036901396) (lf 13490004103)) (node (lf 130303739125925) (lf 774698304369164304) (lf 130303739125925) (lf 130303739125925)) (node (lf 5167947789) (lf 8265006130714777223212) (lf 5167947789) (lf 5167947789)) (node (lf 62129856946225) (lf 1269808) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11745222791) (lf 810737553727979550) (lf 17181638744) (lf 11745222791)) (node (lf 134702322573477) (lf 963862689703706652) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061571222) (lf 98961684267060) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693418338862825560) (lf 1098969578946330662) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10134659209) (lf 900815593925050414) (lf 9076680890955053170744) (lf 10134659209)) (node (lf 4094074925) (lf 1080956280149770270) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 698134917183275016) (lf 1827031) (lf 1827031)) (node (lf 3178789) (lf 140750777180230) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3228003) (lf 1153056753664835592) (lf 2483134469)) (node (lf 96218610196615) (lf 131954482479180) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466154191170060422) (lf 131952670539830) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 1130533258372415502) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476770955) (lf 963849490866397200) (lf 134151425392676) (lf 11476770955)) (node (lf 61026184060943) (lf 7084360451406527102992) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510190665) (lf 810743594062610478) (lf 6510190665) (lf 6510190665)) (node (lf 140753663525096) (lf 16846258284) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 79724123619464) (lf 107212987596830) (lf 972867685371478052) (lf 79724123619464)) (node (lf 31339772796951) (lf 783712102706954268) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564384969) (lf 109956263641142) (lf 14564384969) (lf 14564384969)) (node (lf 1720439936224313406) (lf 138004547862576) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1269787) (lf 98961684070435) (lf 7969885260326791331908) (lf 1269787)) (node (lf 532543) (lf 810734797969588254) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 1130511267736879112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359023) (lf 1071986464089030764) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3342703) (lf 1098955282677366796) (lf 1006706695)) (node (lf 128104447385737) (lf 6641530507245635469328) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166948361) (lf 123156577386580) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 1130511268542185492) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95117487743115) (lf 783712101566103580) (lf 15838576688) (lf 95117487743115)) (node (lf 26941189365777) (lf 8855301925681393827856) (lf 26941189365777) (lf 26941189365777)) (node (lf 16309182611) (lf 864786791604420654) (lf 16309182611) (lf 16309182611)) (node (lf 7852433461) (lf 882795697320525860) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801122323) (lf 109962438402120) (lf 9076689888258703278118) (lf 46732801122323)) (node (lf 12416622761) (lf 1008892084880850972) (lf 12416622761) (lf 12416622761)) (node (lf 1827019) (lf 900825484228100160) (lf 1827019) (lf 1827019)) (node (lf 3416479) (lf 1130537659237564472) (lf 3416479) (lf 3416479))) (node (node (lf 990895282651873420) (lf 13086916662) (lf 8560262136579375169606) (lf 990895282651873420)) (node (lf 1441187619047702576) (lf 864777995511398430) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876069) (lf 698136016963354636) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 78074452492296) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355835527) (lf 3506557) (lf 130851414065166) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 711647911599128592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906121) (lf 7379508371979579588652) (lf 128107668906121) (lf 128107668906121)) (node (lf 131957302001836) (lf 882790749182656534) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 81604190059559036492267526) (lf 107212853379100) (lf 129755526299716) (lf 81604190059559036492267526)) (node (lf 16308936883) (lf 6641539521041959993372) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 900818886352879668) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805928259798) (lf 140748495478820) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 810733704834072708) (lf 864785690951942188) (lf 1062958370958917680) (lf 810733704834072708)) (node (lf 1564851) (lf 963856087936303132) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 1080973869248512072) (lf 6241820701) (lf 6241820701)) (node (lf 3195157) (lf 1107993270875504708) (lf 3195157) (lf 3195157))) (node (node (lf 303139) (lf 107215269298240) (lf 1153056760107286632) (lf 303139)) (node (lf 1630403) (lf 8855401012569777553438) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 891797947766325260) (lf 15906676933) (lf 15906676933)) (node (lf 3211591) (lf 7305658325498614562824) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 8707754990291166740488) (lf 1597575)) (node (lf 99517413499013) (lf 1080973869248479299) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027664485213765386246) (lf 98967321231412) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257831) (lf 85221681004558) (lf 15638257831) (lf 15638257831))) (node (node (lf 11342520453) (lf 89619861782544) (lf 135249997512726) (lf 11342520453)) (node (lf 130304812884109) (lf 774698306382430224) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040681671) (lf 8265042159511796252716) (lf 16040681671) (lf 16040681671)) (node (lf 7584194665) (lf 13153894427) (lf 7584194665) (lf 7584194665))) (node (node (lf 9346855575561) (lf 86865915330590) (lf 17181769832) (lf 9346855575561)) (node (lf 134702859493557) (lf 6641602571436743295004) (lf 134702859493557) (lf 134702859493557)) (node (lf 1777753) (lf 963869282075836468) (lf 1777753) (lf 1777753)) (node (lf 1693417238545760312) (lf 140748629696550) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 14563860617) (lf 107214061338670) (lf 9076689898154307928120) (lf 14563860617)) (node (lf 499757) (lf 7084324430306089467934) (lf 499757) (lf 499757)) (node (lf 6510338137) (lf 698140414741495816) (lf 6510338137) (lf 6510338137)) (node (lf 3326245) (lf 1130533263338471512) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 90169349013516) (lf 4630814725)) (node (lf 1035923583082487970) (lf 123158389325908) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 57729259987013) (lf 963875884648546368) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388457) (lf 1130537656418992142) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7453250302387237781643) (lf 1008885487811190800) (lf 107763280150566) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 8264952072126085890064) (lf 34637770711055) (lf 34637770711055)) (node (lf 6510190609) (lf 7896017207143898185774) (lf 6510190609) (lf 6510190609)) (node (lf 16443662547) (lf 16846323828) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731948680) (lf 1008895937332641822) (lf 8707836070477622345764) (lf 9731948680)) (node (lf 30239992635415) (lf 7084360458003596869660) (lf 30239992635415) (lf 30239992635415)) (node (lf 761931) (lf 1080973869248479286) (lf 761931) (lf 761931)) (node (lf 17248813248) (lf 138005084799024) (lf 17248813248) (lf 17248813248))) (node (node (lf 1302683) (lf 1008905283517022260) (lf 9076689904751377694788) (lf 1302683)) (node (lf 4228243487) (lf 810734799982854174) (lf 4228243487) (lf 4228243487)) (node (lf 1876163) (lf 1044920334828765192) (lf 1876163) (lf 1876163)) (node (lf 3211569) (lf 1130537662861443182) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1543626759) (lf 3375481) (lf 8560172032700990390284) (lf 1543626759)) (node (lf 1044928033423917192) (lf 702640711807500304) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7047028745) (lf 1080987067146436704) (lf 7047028745) (lf 7047028745)) (node (lf 7584194637) (lf 1071941933398343700) (lf 7584194637) (lf 7584194637))) (node (node (lf 95118293082253) (lf 89620667088924) (lf 2097200) (lf 95118293082253)) (node (lf 62125695688721) (lf 8265042144118633463824) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327403610181) (lf 900815588623450158) (lf 64327403610181) (lf 64327403610181)) (node (lf 134706416615604) (lf 972867689868099620) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801122309) (lf 13087604812) (lf 1153055656166457382) (lf 46732801122309)) (node (lf 499755) (lf 864776895999770652) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 105558754033728) (lf 2056403) (lf 2056403)) (node (lf 3547567) (lf 891820488761327684) (lf 3547567) (lf 3547567))) (node (node (lf 52228882882575) (lf 123151745204259) (lf 9003056051943247773766) (lf 52228882882575)) (node (lf 141300197728441) (lf 900806791993557022) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258149) (lf 10403020812) (lf 7047258149) (lf 7047258149)) (node (lf 3408193) (lf 8559955857719852957704) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 972855590743572494) (lf 7305658333200028598407)) (node (lf 59926672416811) (lf 783718703803252752) (lf 59926672416811) (lf 59926672416811)) (node (lf 1044953874296258696) (lf 8264952087519248678956) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449927727) (lf 1130522263792844822) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956875) (lf 1008895937198424092) (lf 17181474884) (lf 9731956875)) (node (lf 31339638579237) (lf 711654508132024348) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038389123694614) (lf 1008905279020384308) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577773782) (lf 882796796832153638) (lf 16577773782) (lf 16577773782))) (node (node (lf 47832447049751) (lf 94568939356204) (lf 1062977062656868400) (lf 47832447049751)) (node (lf 1466539) (lf 8855401011470265925660) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 8265105225299742343240) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 972886381565771846) (lf 3277079) (lf 3277079))) (node (node (lf 1351843) (lf 1008911876090257472) (lf 1153056760912593012) (lf 1351843)) (node (lf 46734412161093) (lf 94569274720300) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 1044920335097200652) (lf 15369543845) (lf 15369543845)) (node (lf 3424585) (lf 1071931485487235080) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 286725) (lf 3293521) (lf 9076626821371245559816) (lf 286725)) (node (lf 10773132750418740527108) (lf 109962102145096) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681079912863791333380) (lf 963864889532268588) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 1130534357749841932) (lf 7047274567) (lf 7047274567))) (node (node (lf 1188989884648439812) (lf 702640711203520528) (lf 118757188632596) (lf 1188989884648439812)) (node (lf 59926672416781) (lf 92368641032208) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925323) (lf 94563637575724) (lf 1925323) (lf 1925323)) (node (lf 132507192058031) (lf 1130537656955863062) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671497359) (lf 1080971123422527516) (lf 134153707094086) (lf 10671497359)) (node (lf 64325255864341) (lf 774711505353801756) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415303) (lf 7896071253637961613364) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986815065) (lf 1130522264866586662) (lf 7986815065) (lf 7986815065))) (node (node (lf 14429642899) (lf 1080958479508570156) (lf 1108019656671526960) (lf 14429642899)) (node (lf 2056347) (lf 92369580376094) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 1008923970718318668) (lf 6510338079) (lf 6510338079)) (node (lf 3490077) (lf 1130533262130511942) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 9002983960264349253640) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 117658683621452) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503794375) (lf 1008905283852566580) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 1130511268139532302) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261177481) (lf 900827137522073616) (lf 9002983967960930648086) (lf 110512261177481)) (node (lf 8707709974640019669132) (lf 7084333429808762830864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845455) (lf 1080958476085723180) (lf 16040845455) (lf 16040845455)) (node (lf 132507192107241) (lf 16845946950) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3288473615) (lf 900806791725080606) (lf 135255903092846) (lf 3288473615)) (node (lf 134702322458773) (lf 774704903452196892) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401673) (lf 8855446060660679245876) (lf 5973401673) (lf 5973401673)) (node (lf 208914994659388) (lf 108862053597232) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 14564139145) (lf 1080959579020197934) (lf 9076843020541638803512) (lf 14564139145)) (node (lf 12685058221) (lf 8855211861385427648542) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942040) (lf 747682759421771784) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309863) (lf 140751985139800) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 129751768203276) (lf 10000375941)) (node (lf 92919941079177) (lf 1080981571400237142) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745223) (lf 1008916278968844360) (lf 57730333745223) (lf 57730333745223)) (node (lf 8855486620552901755048) (lf 738675560972320788) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 24740957921293) (lf 1080971122617221136) (lf 135251071254566) (lf 24740957921293)) (node (lf 131403384938639) (lf 79170474786832) (lf 131403384938639) (lf 131403384938639)) (node (lf 7584096273) (lf 95662612332590) (lf 7584096273) (lf 7584096273)) (node (lf 9224480056519836713138) (lf 2097403) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 94569275613228) (lf 140748628820006) (lf 14161191059)) (node (lf 1515577) (lf 8264952078723155656732) (lf 1515577) (lf 1515577)) (node (lf 12765570287955020955674) (lf 117653516222518) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3187075) (lf 1130512370469748792) (lf 3187075) (lf 3187075))) (node (node (lf 10478164998020038606868) (lf 105564055535670) (lf 9002983993249698086980) (lf 10478164998020038606868)) (node (lf 12819226783) (lf 86866519310366) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 1130534357481406472) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 140754334679156) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 9529851918) (lf 4765048839)) (node (lf 3154485291) (lf 6346391609265000529936) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 783720898263105580) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873069) (lf 16845553686) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 774704907479523466) (lf 900805692213452828) (lf 129754720993336) (lf 774704907479523466)) (node (lf 11216124835161333678124) (lf 1008885487811330064) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 102762089264516544363790356) (lf 1080959575597350958) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974951) (lf 1130533259848810532) (lf 974951) (lf 974951))) (node (node (lf 10537312403) (lf 131952670957680) (lf 972885277557686320) (lf 10537312403)) (node (lf 417835) (lf 900805693018800156) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 1008911876090396736) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 1130531062973005892) (lf 3293449) (lf 3293449))) (node (node (lf 10551960982613777367054) (lf 900825489529700416) (lf 9076843038133824847960) (lf 10551960982613777367054)) (node (lf 140750441922744) (lf 963857187447865374) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564517) (lf 1130494775330652172) (lf 7852564517) (lf 7852564517)) (node (lf 3178821) (lf 108860778528776) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 8560172030501967134728) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 109956800512067) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125357748953282) (lf 864786797241565230) (lf 125357748953282) (lf 125357748953282)) (node (lf 7449927719) (lf 1130538755796418572) (lf 7449927719) (lf 7449927719))) (node (node (lf 92918464454791) (lf 878288798419763216) (lf 140747420860436) (lf 92918464454791)) (node (lf 90673421238059478307651596) (lf 1080956279210246160) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551710733) (lf 864785691555921964) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080995317913796782) (lf 16845668388) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11745222795) (lf 878296495940796446) (lf 129756868477016) (lf 11745222795)) (node (lf 101716973740197) (lf 900812294920405020) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 900818887158333492) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852597305) (lf 1130533259983028262) (lf 7852597305) (lf 7852597305))) (node (node (lf 118208171532435) (lf 107214061092910) (lf 7969876246530466807864) (lf 118208171532435)) (node (lf 4362575917) (lf 92369580621854) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 1080981565829988436) (lf 15101321431) (lf 15101321431)) (node (lf 3440927) (lf 1130537660177088582) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 1153049057083326472) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 123151745384515) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503909063) (lf 11274977334) (lf 15503909063) (lf 15503909063)) (node (lf 7584161895) (lf 1044920335231418382) (lf 7584161895) (lf 7584161895))) (node (node (lf 1006739467) (lf 89619862028304) (lf 107763145932836) (lf 1006739467)) (node (lf 61026184060971) (lf 8264925050528321617936) (lf 61026184060971) (lf 61026184060971)) (node (lf 130856783528078) (lf 8265105209906579554348) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507124990184) (lf 15570526312) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3288473609) (lf 107212987531294) (lf 17181884534) (lf 3288473609)) (node (lf 9002839869819446395028) (lf 6641611578635998052380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288969) (lf 963875879145439286) (lf 6510288969) (lf 6510288969)) (node (lf 210014640652350) (lf 127553751547952) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 972878684649324680) (lf 900818886352863267) (lf 1153052358839484472) (lf 972878684649324680)) (node (lf 4362592311) (lf 7379481342685233922078) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 828747552714588168) (lf 843877) (lf 843877)) (node (lf 3391789) (lf 1130534363923857512) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3244399) (lf 7969732107153134878732) (lf 13221666949)) (node (lf 128104447402121) (lf 5829873768000938803216) (lf 128104447402121) (lf 128104447402121)) (node (lf 7047028805) (lf 123156577386572) (lf 7047028805) (lf 7047028805)) (node (lf 7449976939) (lf 137998641790996) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217805837) (lf 92369916755996) (lf 13288128560) (lf 42334217805837)) (node (lf 1071961176664260750) (lf 864770298393133072) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839167571) (lf 1080959575597170734) (lf 5839167571) (lf 5839167571)) (node (lf 958549) (lf 137999715532836) (lf 958549) (lf 958549))) (node (node (lf 1220629) (lf 11274731555) (lf 9076626837863919976486) (lf 1220629)) (node (lf 4362543157) (lf 85767007682588) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 1080981565829988406) (lf 2056413) (lf 2056413)) (node (lf 3260675) (lf 1130533261190987832) (lf 3260675) (lf 3260675))) (node (node (lf 846763051944411276) (lf 109955995164726) (lf 9003056050843736145988) (lf 846763051944411276)) (node (lf 11806208975238779568176) (lf 1080950779504148510) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 1130538755527983112) (lf 1990851) (lf 1990851)) (node (lf 3359035) (lf 76974940848136) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 118756785979406) (lf 13355786375)) (node (lf 15772000427) (lf 7084261372214724771856) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 8855220876281263800364) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080994218402152620) (lf 85222217875478) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 17043571204107) (lf 107212853313564) (lf 108864805060676) (lf 17043571204107)) (node (lf 1466419) (lf 756691609286066204) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 8265105211006091182126) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 1130537657895387172) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147990677) (lf 810742495423397932) (lf 1098986069003108400) (lf 12147990677)) (node (lf 1548459) (lf 963856087936237596) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 8855446067257749012544) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 1130534361507938372) (lf 3162383) (lf 3162383))) (node (node (lf 999903581552459926) (lf 107215269232704) (lf 8781713156148537688168) (lf 999903581552459926)) (node (lf 614467) (lf 1008893184392724510) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1130504670935449612) (lf 15638241477) (lf 15638241477)) (node (lf 3293509) (lf 134149546344456) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1153029265873731592) (lf 1138823)) (node (lf 99517145063557) (lf 1008916274136809539) (lf 99517145063557) (lf 99517145063557)) (node (lf 125357547602052) (lf 963865989043896366) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040927463) (lf 10403037198) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731907717) (lf 783715955024183312) (lf 108861718052886) (lf 9731907717)) (node (lf 103915460010125) (lf 7084324422609508073488) (lf 103915460010125) (lf 103915460010125)) (node (lf 7315496973) (lf 8855301941074556616748) (lf 7315496973) (lf 7315496973)) (node (lf 7584211049) (lf 2056240) (lf 7584211049) (lf 7584211049))) (node (node (lf 11745353871) (lf 810734798842003486) (lf 129757942218856) (lf 11745353871)) (node (lf 134702322573461) (lf 1008898685977493532) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076770979996205891734) (lf 963869282075770932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693418338862825528) (lf 1130537658029604902) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 12416376981) (lf 900827139535339566) (lf 1153029269094957112) (lf 12416376981)) (node (lf 4094074909) (lf 6420241643651337650206) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 1130480481410842632) (lf 14967038111) (lf 14967038111)) (node (lf 3195173) (lf 140754334302278) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 78074720927756) (lf 4630618117)) (node (lf 127005338443943) (lf 117653516222531) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646665) (lf 900825489865244736) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 1071941932995690510) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624254603) (lf 963877532305375248) (lf 135250937036836) (lf 13624254603)) (node (lf 25841409253391) (lf 7379508356586416799760) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583932489) (lf 7379508373079091216430) (lf 7583932489) (lf 7583932489)) (node (lf 1990771) (lf 15973179502) (lf 1990771) (lf 1990771))) (node (node (lf 79724123619464) (lf 963859941058854942) (lf 1098968476816900132) (lf 79724123619464)) (node (lf 31339772698647) (lf 7895990175650529263644) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272265) (lf 109956800512054) (lf 15101272265) (lf 15101272265)) (node (lf 141303419248833) (lf 130852286480432) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 237595) (lf 98966985932852) (lf 8560181070686570725444) (lf 237595)) (node (lf 4228309039) (lf 7084360459103108497438) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 1130512367248523272) (lf 1892581) (lf 1892581)) (node (lf 3408175) (lf 1130534364192292972) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1543577607) (lf 3457393) (lf 140746883989516) (lf 1543577607)) (node (lf 128105521160329) (lf 702640710331105296) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 131952670539860) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 891797948303196180) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049483) (lf 878297595318222876) (lf 15972810800) (lf 95118293049483)) (node (lf 62125695688749) (lf 900799095412162576) (lf 62125695688749) (lf 62125695688749)) (node (lf 1089988771729391762) (lf 7896071250339426730030) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443654372) (lf 1130511269615927332) (lf 16443654372) (lf 16443654372))) (node (node (lf 29139004465157) (lf 109964250382408) (lf 9076770953051996094502) (lf 29139004465157)) (node (lf 12953526441) (lf 1080949679992520732) (lf 12953526441) (lf 12953526441)) (node (lf 2056415) (lf 7896107289032050409536) (lf 2056415) (lf 2056415)) (node (lf 3449251) (lf 1130538758749208632) (lf 3449251) (lf 3449251))) (node (node (lf 8117414155484147122316) (lf 117658683621430) (lf 9002983994349209714758) (lf 8117414155484147122316)) (node (lf 1441187619047669808) (lf 7896071241543333707806) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315726437) (lf 698139315498287116) (lf 7315726437) (lf 7315726437)) (node (lf 3522875) (lf 7969633025762309292040) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208417415) (lf 3539325) (lf 134149948997646) (lf 11208417415)) (node (lf 1417261) (lf 8264852992934283558928) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258756) (lf 810742496027377708) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1957999) (lf 1130511268676403222) (lf 1957999) (lf 1957999))) (node (node (lf 9961448974183116652550) (lf 963856087935901724) (lf 130855037943876) (lf 9961448974183116652550)) (node (lf 16308920467) (lf 711654506655629340) (lf 16308920467) (lf 16308920467)) (node (lf 65426780905495) (lf 98961147215924) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577872102) (lf 91269867372582) (lf 16577872102) (lf 16577872102))) (node (node (lf 1237015) (lf 900814494413422636) (lf 1071965570347876400) (lf 1237015)) (node (lf 1564843) (lf 1008892084881096732) (lf 1564843) (lf 1564843)) (node (lf 761933) (lf 963880277192114248) (lf 761933) (lf 761933)) (node (lf 3277077) (lf 1130538759554515012) (lf 3277077) (lf 3277077))) (node (node (lf 319523) (lf 963875879145463872) (lf 9003083094431732973676) (lf 319523)) (node (lf 1663171) (lf 8855446048566051340318) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1130512367516958732) (lf 15906676901) (lf 15906676901)) (node (lf 3227975) (lf 882780298319101960) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 9002902895471056437256) (lf 1204363)) (node (lf 125906229502117) (lf 1080973874818842696) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736542807803314182) (lf 864790095776448564) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 137998239137806) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490004101) (lf 864780748316999696) (lf 17181098006) (lf 13490004101)) (node (lf 846771849111306380) (lf 8264916043329066860560) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13624729743) (lf 8855337969871575646252) (lf 13624729743) (lf 13624729743)) (node (lf 62129722695729) (lf 13154607172) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 26939175854093) (lf 107212987351070) (lf 134156257230956) (lf 26939175854093)) (node (lf 101716973625493) (lf 774704901438930972) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 1008905279020630068) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056435) (lf 140754334040102) (lf 2056435) (lf 2056435))) (node (node (lf 14564139159) (lf 963865988708352046) (lf 8560262128882793775160) (lf 14564139159)) (node (lf 499741) (lf 7379472335485979164702) (lf 499741) (lf 499741)) (node (lf 1585320401457348696) (lf 10402988040) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162407) (lf 1071975468972752984) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3228009) (lf 9395634188) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 131948912214083) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 1008911880922333248) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474212521) (lf 1107970730014720014) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1155085) (lf 1008913528579162128) (lf 118758396592166) (lf 1155085)) (node (lf 61026049777679) (lf 8855247882485865283600) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583932433) (lf 8264952088618760306734) (lf 7583932433) (lf 7583932433)) (node (lf 16443662515) (lf 16510050422) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731932296) (lf 1008893184392585246) (lf 8707908128071660404772) (lf 9731932296)) (node (lf 65424633258007) (lf 7379508363183486566428) (lf 65424633258007) (lf 65424633258007)) (node (lf 761883) (lf 5637767222) (lf 761883) (lf 761883)) (node (lf 141303352131776) (lf 135250333057072) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1269907) (lf 1008905279020490804) (lf 1153030369411907652) (lf 1269907)) (node (lf 516143) (lf 7896017198347805163550) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 1130531058946473992) (lf 1876131) (lf 1876131)) (node (lf 3244337) (lf 1108016360619688046) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617368583) (lf 3408249) (lf 9002893890470824935436) (lf 2617368583)) (node (lf 8560118005452542083208) (lf 702640712344371216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745161) (lf 6641611587432091074604) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584194605) (lf 1130534358286712852) (lf 7584194605) (lf 7584194605))) (node (node (lf 95118293049477) (lf 85766403702812) (lf 107764488110136) (lf 95118293049477)) (node (lf 35737416605713) (lf 8855337954478412857360) (lf 35737416605713) (lf 35737416605713)) (node (lf 48933972254741) (lf 8265042160611307880494) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443539636) (lf 1130522264732368932) (lf 16443539636) (lf 16443539636))) (node (node (lf 10182836931262867980292) (lf 13087604820) (lf 1098979471933243440) (lf 10182836931262867980292)) (node (lf 499739) (lf 7896071240443822080028) (lf 499739) (lf 499739)) (node (lf 1728667) (lf 963875879145537600) (lf 1728667) (lf 1728667)) (node (lf 3178761) (lf 1130512371275055172) (lf 3178761) (lf 3178761))) (node (node (lf 10551816850382935736334) (lf 123156241842230) (lf 1153049061244076102) (lf 10551816850382935736334)) (node (lf 106115624304824) (lf 900806792530427934) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852630117) (lf 16845471756) (lf 7852630117) (lf 7852630117)) (node (lf 3473729) (lf 6124994647185017716744) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122313) (lf 3441023) (lf 140747018207246) (lf 1122313)) (node (lf 59926403964965) (lf 810740301567524880) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044953874296242312) (lf 8855247897879028072492) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13503521126143666995246) (lf 1044920335768289302) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 87420906365063) (lf 1008892084880957468) (lf 118760544075846) (lf 87420906365063)) (node (lf 31339638579221) (lf 711654508668895260) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748167) (lf 1080962874132054068) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805928259798) (lf 1130511269750145062) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10256632915856606773254) (lf 107213927055404) (lf 1071984262045827120) (lf 10256632915856606773254)) (node (lf 1466523) (lf 8855446047466539712540) (lf 1466523) (lf 1466523)) (node (lf 15034196124) (lf 8855401035659521736776) (lf 15034196124) (lf 15034196124)) (node (lf 3375389) (lf 1130522267014070342) (lf 3375389) (lf 3375389))) (node (node (lf 1368227) (lf 1008913531800387648) (lf 1368227) (lf 1368227)) (node (lf 55531042086981) (lf 864785697729937452) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041038983332) (lf 1130531059214909452) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457357) (lf 140746615554056) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p38077 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b5a9bbc3eb0bca137420452eb8fb21fec20f451987ea119c97545178a2e154c28c53758d7617e42e9537389be10229b8c5f925d948961f99224a6b70d049ad536f8c2213dc210536d9082021c3b3c8230ecd4dae312806f08694da601f813301c94d9e2f68648a59707d4965535b83ee4d6a9b2c7a30ee3216c3b853638b9e170c9b0c50908694d7e0fb822f26bb4c5c043535b8c12018c118433390a21df2197c33306da0cba9acc1b90b0a0f04398921503c54d5e2ca84250a214d562c785a4a51301ec94446df8b2216a236dd12d21720c2484646758766161c96146718dbe16ec36d45b98cea16e433853538aee032c9628663051e4d4643987b390b21eca9a7c4b1095202ec08c534d816603829a5c10d004d090e1e38242a693174401353478aae12aa421c7d910851d1e3a3883a841707d401a828904154d1635d9262a68702cc08c40e58166039237ec6bb0db91be637c85c30df94aae1f992aaa68307fc3138242a67f0f0c94b45ad8a9216b299ec5910b4a16b62a684a8882f0fcc20b45ab8b5a15242d5533b8afa4b323ebc88506d21f943eb4345868a21fc3e5c8630f954ce61f985f9082d4a4e1e3929283ab06ec0ea533787861a3a99ac5930b494cce05980e2a66307040dd80e2a65f08041368026a603016c980532d867208c2995c3c307bd4ca6081813c8fe71d7c3a3c7470fe6107a993c01b0ba54c9630a841f87da107a207c3f3081d468e992870f0e1a468a992d1b10e2647a2991c55909554c861f6806708414c7e1f98045082d467e3828703233d4c761b88383053d4c6e0ff86230ba54c661189317a4461d7a280c1490a02135a98ac59109554c4e125862300da08fa988c06925914c3e36886cf15754c3604287978f2e4c2e43487608f7f216c3df53098c6608bc983d2231075201e4118806a60b219c3dd5303825a4122980c3ed083e021443cc7f310ce1d7a404c87910f6202297fc45d088636da97ec26b05914bee7aa83031cc14be60ad92f78d9e398297ac06909554bce36886cf18494bc627292ef90e22036431880ca5db0fcc23892eb808a1052360c5d30e3e1b042b252e98be61aa433552e78c2e1912972c6bf0dad4b8e1d883d090db15ec971875590da1d54413859ea5c715ec39152e187220f4a430c8710e321d5e3ab8860a5bf0e4c39252dd8ada1c8a203c3eb080d106e1f6841aa5b71e5496cc8670fe54b5e19c8c2aa5ab07d410552d380d201bc25552d18c2e190a35ec6d70e3e1af2967c3eb0bb6113c203476d8eda1e62966c5910b491af635e8564a5970c0c2ee803904194b2613580b9023140de0968127206d03ae0c5859703e5039e073800f01d54b0e961859ea55f0ec495752c78dd21cb2962c39d0cc61ca2961c3d5258320ac41687e083df06f40f7478f89f64a043c741f18aa215240f852bf836e167c27081c687d307f402185fb0642094411243e787d20dac1f3474b809e10423a4c00b0e961d2295ec7332577484c41252b98bde103a95bc1ff049a090295ac5dd04154ace2838434a5631874120514ba2961c1c8a751578e261c248ab52af87260f52956c3f303fa014401352ab8bea105a71cc26b053d1dd64348774909b219c4264e379c7238dc2b252a98bfa014420947ef90461fba953c8690f2d4a9635d86fa8f3b141c37d47538ea61e7205ec1c101794a6e10980268f174a6c3c552a38cee0b3a950c62704814a7e0ff82428eb715f43ad529d822e0b3a94dc87b10494a662e486d8a52f09ac167529586ae496a949c599037a045c0f8529183fe18a4121528f874a0f923b6c85b0ed949fe0dd927e8fdb1fb43bbc8510eed211e42d8846a51b1aec36b528b90d21fa2944c6290481204643d8810a50f1e0441347af90de1eba942d21b104d4a0e408887b10d5205e4168816a5031d5c40a527f874a075293ec7ef10461e6a93dc3a324a949e60c581b0a4ef1fa4434883c99a30ed41df8cd0a4eb1b441cc87268f8721e443d87c2a4e709ac16552718c32190a937c6eb225549b62f686d90b86190a935c5b70ded1936326870d0e1e438a326d0e50e224432325c64b0b6e1932934d0e922221c4c88c526787b221d2932c0bf0cae4952931c61f0ded215e1e08bc48eb31d6442b5239873648e2930d21310d5497e43e925da436493a92dc3a307bd493e1cb924ea4b30d5c1ef520d86a6483292bc20104060e2292ac26b0549494e382870321c5494638187012219493e2bd86d10e4d49361d79228a49748c41e952498fba1e064378780a48f48c41e8524584220e9c14f5243822207c23e2c86f0f8949061fb83f90ac948fe29184cf09d148f626784faa477197c14752398af6197c394523784d60e9c1c45235836e15ec0e35233869e1b441e887252463486c3ee522f875248b60b781d2a4570ec41d78cc4a4530bc41a252278af61c9a912c5f90829488e433879e8fc722141e8875d8eba1f8a418c747106216d23dcc8590f7148861e1873a8f6b21ec3da521f8286009a90ec1bd03e1486e437886ca4331f6c90bc87b0f1548564418791905a1e42909c87b10f1484605f82a4a41f0d44906c3a107bd482e1d382a0a41321e443d87da8eb70eac0ea43d98eb61e1a0e9c1bb03a50f5e1ec835b07ad481e0db856f0722071a902c1b90b0e0ecc0f15203815206ca900c655070615928ffc4870951) (ReplayFast.packedGroup 6 0x1faaa1ac59303d950ce0578748a8630114208542f80de49a2a16c045283d50ae76c8edb0ac950a62cc81eca84f125420353bfa77e101aa12c5eb0d4e191aa11d27728354c1e983941aa843506c2ed803b107a4a2c204541f8bde10529f0c05f27c15076304822ea837176c31954198c4210d28a0c6a30d364502a0bc495259d50560309374a6a74d4c99254138bea105289fc6a30d4244faa01c5530ab612aa9eac489004d4f369b9864aa777034c0135375a64a18541589352a6e71cdc1f3536f8b2648729b2c57d03a14d7e07b9365045d4d4e3fd87a9045d4c26355864aa5d34b342c8940ca58f188c11f47778eee002a95fc5eb0c854ad63148434a4d3186c21a524da59a1644a0152438ade4afa91dc6270ded480602c935ea33f182498451578bae4f52121c1bd0485452e1ce935290f7194c974486fa2ae452a434c7212401219e1ce923a8c9b1934934486380aa4f8242dc6952799216602c938890730fcc9ba483780ce4dba41ac067277520b6380919e905707d495a48238b124b1a0e3c1b7038d077e0dc81de83cb06e40f2420983ea0822107c1f5041d081e0fa8206841b07d410641c9836e07220e5c1b7039507160db81c488070fac201440587d61012205c3eb081520861a4924c83d306e40f441e38372078a0f0c1b903c108ce0fb8232845707dc115442187da1082117c1f7045d08b60fb822c903f0f1c921442387da108a3f2c45326e51e4e3f287928f131f943c447d1905a1f423ecc82d105509a63ec82688ed31f643b4475190461d423fcc8230ff11ffe42c87fe8ee721643b947fd90c61ff23e3c8630f8d1eae43787aa8e9f21bc3a747d390f61f4a3e4c87b0f91201642d88048ed721a43b5474590ce1d122dac8390b69207641b85b4903720d42da45479042151a40cc81d0a8d1f4e40c85468fa3207c2a347ab9036151a1b4c7d306d11d3e3e8836884d31eac134400b8e9e002a3a6c74d00151d163a2800a8ea31d44005537b8be64dea9d4c061275150462be9334a6c701e49b1538d80ce4e329b5c3f526d54c4e0ff93128417178c105450187f21402992c067264903ae0de80ea8e970fcc3a5525b8786496a95cc3f325711d6e0dd875a829b06fc0a646c78e3e1b1a13ac20104e908fe0ff823e847b07fc11e41cf8376073a0e8c1bb03a1075e0dd81d6844f07f4113422583fa0892111c1fd044508ee0ff823a88230fcc20846558e42195221ac3f508690be610182f889af0fe426b422183fa08820f6c1bd03d907ce0de81f283d706f40f55227873e489aa07c077254121163128844a56f01dc95b529180f64a42954c3f3255116c60c28026862f16c433f42a9862e0e22151c2a306de0aa2a06c54d095d502e2fc85188fab151c1b487d5103d4dce01d9372a813007c070540788d60fd4283936aa80b1524a01c54d09550c6e2fa831a8f0f1e1c1b487d5905a1f52a00c24b048301b40ff862304814ffe036824b25411ea63ec87a8a773152c9dc53fd8c3e1bd2984c1f705661a6498453fba60e18ca975c60725d5090e0ff824303d54fe69bf8632a7ef156c28d53f583fe189c11e52a183fe4a82405c86f10154dce1f585db26e54f961f693e4a54b189c95253f3828e15929f8c1f7057e08ba204c3eb081108c60fb8230882707dc30484128fe7181c3f953ef823a02129f6c5f325194fae303841ea7d300b404353e7821e009a9f2c4f308414df60fb937ca7c713e440ac547102a218c40e53e18c124e229efc0b70ac94f762ed86030d3218ca9edc12901094e7e35d85f9273d4f66329866a90871da44218632a7af210c3b453d58d3e18ca9e9c14103054f4698b8080a6c301e49b053cf89461592422c3f500f2143c21a44b190d22112256c4ad0aaa12c23b7c8670edd213e42d884ea79b0a1c2f08499275d4f2e3cf82e8a793185403381f70566193c11793c78cfe1ea43ec8854a71717bc9c54851815a03da3e7c287093203423bec87b0f9e0da23b2c77d10a21d929cec61b27394f161d38330a71307dc9c453c38bd6194c353866ea7830c1c2718162a77f16bc20f53bd8ed21f643fd841d87da10729ddc33727194e16033938527194a260ff9288a56307fc958461180ce18429dcc5490a214ede033808b270b4e143d453b587460a7a20ac3f308294ece20f93b181ee1dc43fb53a18c321912982c55b0aaa14423cfd3050f3d4e0e30e824f08e64e823bcc8670ef1104e19b823086370fcc025841286230c6c18883888c2318449c1808aa70f4e1c043408b83ee022a9d7c64f0cc94eb627786f8a6c3186c1fa846926c14dbe1f6834126de4e349c1d3830ff14eae1fa85eb00961194209539d8bde4e72959c3f50c3211a495953a98c1a107a9d3c5af260120ce43488330b694e960ff8240a747186c23293a18bde19229cfc3230db94cb60fb80590117184c996408981120004045539d88ca190a9cdc3eb006210229ccc0bf027d4e2e1f9938aa72f18549805395821204f29c9c7810f194c2e252813c8fd34c2c3f45391839a05d29bbc03126ed4e3e305867ea717013c9c5538d83ee185411852b78c3a4ada9c5c46f08294c660fb8337263202229c4c2b1045d4e1e3b493858fb21fec992461187da18442788420a5d74bac3d4538390461e9a9c0c61f24c61724347537fa5b220ea9bec2b3045d4dee33693798b92)) (q (ReplayFast.packedGroup 6 0x574443855f18cf657be1e0858d0e6557b61ab8c42abd7122405e55e982de073aaf3c14f2af157961e1920ca5334a6433755e38aee1ca23ebc6eb05e21f5c39841458d8605121f1c3a107c557864309226abbf1c64aa3873083d305f439a921503d14a8e07692a2abbb15f436f4baf8dd62ebcaaf867b0e5d576e33185770e554b162bb92c4abb30d9c13c830aabaf1a2408484aeabab028c1aa81b2aba7133c29184faaba3203427455b5891256d2ae7c6690cce174aacbc5892b2d573637495cb876a1cc2ae4c1090591571e43b954cab8b08441798328ab87484cae0c5852a7156fe1d580dd039e059c0b6808d01464cbcac74809899e148c37484e910121cc2a96c58b07821ba4a96954cab7b01e40d855b781b656daaddc211065156e633d8732ab6f035401355b581fa02f2ad9c73b0b5556c624684e4ab5f1f4443a55ada48e1c9aad5c2f12b531b54ac455a78b1a54e2ad2d2310e51568e2be875b03a6011c06b8167004d56861789588ab3f08a41a1558987325622acec6230479566e37587312a8e1c5aacac3ab2b29566634482ca901f1e2440755978dd21cc2acac57d2a4d564e2958b66ab1f0374ac7559190d649d2ac7c1cf054a0a7c0b6958aab1b0a7cac5c5f70449562618687c72b0f21c4393558586ae024c0d85583873e15ec32b8728ab0305bc196557f84220caaabec3a32a7d55ee3698718aaf31b24196557781ba073aabac6eb1a7155ce43e921b244e1b3c6bd55718a964b32ab7c533259955b60398026aad714ccab4c431031a145aab3c6cf0da2343aab0c57d2ac15596a9c86cf10fa486c96e55638ae649d2191c3230ce1558639b86deaabf0efc1e08baeaa630f1ca98555d87821cc490a81e4aab7484c398555990fa555e90d9274aaab15042725553866255461be82a0aa9f15cc3678726aa9b1b3c913554ba4c21c9aaa4c7192a8f1d5c43f5545a4c254e2aa1c7d11105550640684e4aa7f0f0c1f2553d8afa5112a9dc6f30e6154e61dd86eb0e6154de178877caa6b0e542b880cf2a67056c0e55531820a4dbaa97c35707cd54b69308730aa57205c44155298eae1c72a93c0dd03a9549614f952384de19aa850c5f30db217243354ff5809a08827f0c57d03a93f7e8508fe100ce01947ef4fe1a1423fd40318fe0a143015c02c805b214121e602c84490c2a021c43c8420aa4317a4a58551f8be254760218222a85f11b4a17551b80aa048c0405519a95e1e5c044521f80e2487aa8bc12f01115456a588129261905160a282f8aa2701cca365511805e04a498694faaa1f04ac04443698c120164a0e823105e20edc16287b906d1512e30485dd0d4618ca963c4e328951eb603992c6857b05e43a442b78bba00bc30480550ec21d7c953922310560834431941d04620bc41ca82b7057a1df43d6828eaa1b00b422a948eaa17012411155098606081aa83c5e706120204a82c7970419536602694d8a723011c9c85503809a17ec1938224aa03160c26793e2a9ff012c20854fd88c61052a7dc5dd296153e62fe8051082d53de3ee83d2a9eb181c225802f29e71774421427584ea0e22a78c031010d53be2ee86030d32525ca5853ef805601549f754ed8a12118c95a54eb8056180c09586971087210c04254e98a0613fc2b253f98c064fe2a73c5e9291d53962f492d504ee0392912c04f2449538e14182e8a9c3179ca5852b184924ac2a6fc5ef29754f3e24f93cea6fb183c9be54dd8996536e4028762a9b3094c2f894d7863e0892a68c30529a153562f68642a9a717a420354d18bce0832a13c5e9284d533e306802b02564c02a66c5ef299711bc32454c9866e30aaa63c60f00b2049415f94c5810a530e98b822ea983186c2348648a97f187432454bd80ee4ac2a5dc465082952e6314823ea96f1a8c2218632a96b125462054b3880e49dc31954b1806a0a0c96a54af807652b6181820ca95713bc21154a980c60cdc11854a78bf60892a52c5490a29528e1d39254a94317c4236949f8c361922a4ec1870299526e03692b0a9330f0c9075497a54e20f431954958bde1462a49c03d0bd2523c18187f10ea60832a48c0670c2a4df2a47c4df08115236a268794a917513c31954898d22190aa1ec6172879521e02182a2a90b17f4112548387460f7c1bb82a4a90317f4111547f80860882a3ec06f08da02aaa3dc04508e602aaa3cc337186151de01e85dd0c6620f495392d528eb09dc9b453078c124c1aa39c59b0e8151c602c93e8a8df185403382b326a5514e01d9452a887181c221841f25b220eca21546d858e188c94f52c7858e4b1aa11d423282d4f9626a86c302994efe03293e4a763167c3d588269003132c401880125164b649df53a980c24ea415a93b0a8d7154c2ad84aea8d3053401354678ab2158c2555465883212b2a31c5c10cd55186a0b849528a9517ea27941aa8bb0f141f2545b8c2e17ac353864495cb14942958ae4a8b3124c9675457a59e5156a1b84caa8a7137c20254518bd61912209c06308254c1e9f086a3260d4fe620f869727f1513e41d944da5b24c92a0bc037282d512e2f28408a887510c319474d8e9a03da9afc2b126bd51262db92eca88f18643245445874a074aa21c5d50829510619b9384a87f0bcc0a6543d8d56190aa1dc4e31ae142c68588439215d1d363b8874ca87315542d25437900a) (q (ReplayFast.packedGroup 6 0x265e1b88383054a265c6058dc11bc9319e6ee821b008a0dc41c182a5112a3adc34a864f1e66319c2f1820b0f32211c6d5d64b0cc9319e02281c1037a3b5424c8c6718060ad404c81191c31225644a8eb692ff187411f4895838206fc956821b008600a41b88383054a193c34a897f1b5637c46ca85e1112a379411f86290c3a37d46fe843f00b64fe26d5c695050e36ac24c85e110b6319c653884905661fbc2038dc108a2369a6e0c23f0c3a1aba6d5c2871b66265c77e823f0c5218747ae8f6500b6112c2eb94ea932f0acc5fc497f8d2a013402181c1037e4ab4014821712fe0a1c4cb8db3025236ac77e82b30c1e0164174879f045d36ae0e081bf255a09247b2860308ba455c4d4d3d72a1d265e14381bb0932178442d8c67164a31dc42482b30fde101c205815b1c96366412484571cb125fe34a864f008607040df92ad005237c46ca88951bca09246fe84570c06455c4bdc83d2516516244ac2b30c1e01649e3822e84370dc41c182a5037e0de40e0821b112a07f410292ad2cbe25fc01383f512f636ac14396471c0a37c46fa8de52c8a0b2c34a82b31bfa26a412a86411b2a10fc4cb4dab87ea0e0c0dd83791c023ed47b48f851b560b2c78682b31336033c46b4dab8c1a00dc12382491b823ea4094843f00b6021434c93d7283525ee759837107060a940e081bf112a59640fe802712fe081410d83792c8e0b2cb309374912b086c1b88383054a06fc1bc81c11b563cccb2c8895059607fc01383f32c960fcc70084951ed122567999659037e07040de896b26ea59847da8ee505660ad401a8f0d1c6607fc08c8027023622544bd8fa8a6eb25ac0df81c11c0238141598de503fe009c1f9964a9e673cccb218e009e670a0c1438ee49c6f38dc15a82b11e2138de2b185590aa2157c70d82b31c6d36ae1b88383054a3ccc6d58de884370dc41c182a504363ccc6f4897f1b573b34144966092ff37a4799837107060a940df81bb038207f4956965f004e3c8c1fa84990bc200dc793897f11de031c45693751416101c05387f11b561da4b285375887a10fc79782551b55086e1b88383054a06fc1bc81c12c9a592410d82c92cb607f4956965f004e0fd4b328de51baa37c46fa805f26ea10f421f8dfd04aa3652b32c2872cd225aab2dc37906e20e0c152964d04360b24b2481bf03825994143965b12d6009c1f99669acb21264b33cefd05623892b32cde51baa3784158828512d5596eb24828706e20e0c1529649043659344a385bf0ac6156425596592cb6592ab31c3f50955597e0df81c12cbd086eb24837107060a94b26821b050e598624b9658843706fc0e081bd0d4259846f082852cb2592c1f980270ba216fc2e385cd128e261c20a86890436029c08c5661894a37d40df81c1037a07f495680271be2592c21c895d146a282c34486410232029c23d565f844607f42de8026acbb0ecc1e95659837e07044be897f004d59261b88383054a59340df81c11c023c34b24802703fa16fc7728283128e59647b4965b1f0a185470081fd1dca0a0c4a381bb11a200d42df897d082a032421b88932602029c6e0565b882a119c232825cacb30dc41c182a503fa3b947008283092a25f2b2bc0a704b959261b88383054a593470083f31ed2595cb248ee4acaf3c341fa8f850c2a0fcc7b480370b7a088cb2b8fa904aa3704094843f2601595e78683f51f0a019c30a83f31ed210f42ed96570ff2107ab2bc615108252dab29d28b258d59360df81c103fe009c1f983f50b7a59347008f691f0a00dcb298ee50446091c1248dc11f5204a422b96558c0e4c02b29c3f31ed25926141849512fd25ee1f98f690bd20a0c01b83f51f0a25241278dc1087e592244ac89507ea3e141f98f69087a20ac4bd89490f36029c3b38dc12ca3016c042564dac9a591ab27d497105559361f9828512fe592e24b84931be1592602d9514ac8f16f41fa83f32c8e0a1c24b897eac8f37c46fa8de10bc2088c12382491b2a37f4018845700b61a7c303936d0c6559167028e010bae0dc41c182a51bd206fc1bc81c11bca0b2c159896b050a37840fe92ad004e37c41fa8df500ce10f48cf496b837e07044b58969004d590e1428de0ac83033c0e4421b8c8209740fe80270436174ab1fc52b15d158f62b6924b0e5158ee10081ff059106460c78191004d58e62c281b70ade1eaab1bc271059d58d62c295c12576167ab19c5c30b6e1b72b18c597031607b2b17c597031607bab16c56f2c4958ae2b79625250e167a215c635085611da2aac55b0aaa1452b14c1e50f171e2c2cf5627a426485c1e095ef03ca19dc07684b2a7ef16549fb84b2ac4b0e6c06381c8ac4710e42289002ac4316dc2e0961f8ce61abab0ec0bf01da04ea047c08f0279586e3ee83d0ac3305bc19756178a921534aeb4545814604fa273c545091a139a168c595086212ca166c2d106ee0b32af4c3a92bd158561a7834d19e9584e299933aaaf706340d855478e62551c1a7957aac231d742a3560f8dd2574a409c8132c1b486caa6560b8afa48bab04d2090e6148ce36886632bb648cc43588712bb31df43e395d8ac0f03b497456058e6e16aab01c67704520f0c16556018ada49d2affc26705aa452aafec1672bf7134c0a655f987864962afbc041015507a62c683c10de607a2afac073047557ce94484acaba3) (ReplayFast.packedGroup 6 0x1d8495381c1037e4ab40dd81f726fa3ba4141820712f225dc5918027009e397432181510d221d2406284caa8db1a9c9ce53b38c5e3a541c181bf06e207046fe8dbd1e1204a4a368fad27663d94956829f1dc209741418fb514f54ecea368fad00b204a4015849508a202143b0875f2516488c20385af10b24ecaa36c059025200ac0df81c10d360acc9be87a30f4e1efc3b382e9010a0a0c2288ee1255a3d92a2ac02b006237c29fcc60d26011db63b092a72a423de2068c76d01a14f66017802b1bc14ece2528e2ea75302bc9d9529985921a3a317c0090c5e10dc5758e998bea103a575c45d089e36ca4d4c13f023125be7cf93dd1ec118be9fc8e951b3e18bc00481b5025e26a46fc86a312de4ea420c8de10bba00bca8b87610ec61d9c9458805108218cc30186051c0a3a64283941908c612946f884cd099604e42048569091a540457549a99d2a367ca2a946d28aa00242fb93f927b23a546cf812f28aa1a8c0e081bf03fa0fd401392ad27f20024a308f6d1352180c31985d91ee24a6409f8a8ea53317dc10b82132531515674a8d9f28aa3a32b1fcf5d26ea3b52a36c02b025e06fc0e092ad28da59547ae546da82e1fc43b4950ea7f3002474a862f1b3e4fe4a2a946d1d1953be0618744a8db002474a8d9f0c5e4fe4a368691025e06fc0e092ad28c23db430189a90c661764a778f70a9eb172433954ef801207040df92ad27da3dd43848f4329d70c84338546da8aa06fc0e086a92a1e1d849458ef5255a505c7bc5455a9f61e6c3b3950ea7f304bc3488df912de4ea46f085dd005e545c3b0876725164a9c420820d27f218cc6f886030c0a118c7028e990a0e50629fcc2fb1bc200bc2ee84090da619c470453a992de0fd40df81c103fa17dc95680271be200a40268dd72a2e1d843b3928b10824b1c9ee941b1c12381430286090ca638346f286bb263525be0df81c11bea4ea4303805b255a37c4018896f28354ea66f08df526eb016ca7a5349810a016c75252a58ac615642544fcb80ce467a7e2c0af023e4ea27dac4a50271372628392a48c5f3a540048383037e0dc40e0862f1b9236546d985f5255a0a7c6d194ef1b8a194c6e886a90cd9372674a8009037e070438687071b924ab474c93ed1c123bb4a8894ef00b201547dd8f1528da38ea74cce0d1de25444a77805b00aa3efc7c884a51c7d37267b893ed1ee918be004870d0e0e18bc6e493ed1b9918be0048e950e263ed474c928b107a18bc7c2c6a3283518be74a80090e263ed474c928b107a4f743f588050e0e1c34303862f1d2a00249ba8f851f8a129409781392c7e13327e2c6a926913ed6383870d0ec21d9c945884127ba4dd47da86a91f964fb47e24fb59f6a505c70453759f7e4fb47dd5349aa1e384274cc0310fca3a64a878dd7032e021c02b8dda9f6b17cc9f693d91f7d3ea6329931a9f0b3e449f68f8c9ed3176c2ee8f2300a23b327a8c1bf0382173c9a44f0d80b6021a2e0c5c10ce53b9626f8c4a9c6717ac700c6a70c8500260048e949b5704b424a8a9a90932a6459180c91931086e1818bfa80130024759420b80ae0202004c37107060a9410d80091092367c10580451d3e0a1c24c8c67980602640968a9a841700a46ca8045008601046f88f331bc2319c6fe86170416592c6d58475013a4d9a6d5cdd71be237e426f8ca08417375c6f08df106e20dfc1054c6790561e6c3f79458932f5154203484990923772421c05b0d3e175c22586071085225622e84a51f012126094828700fe0dc41c182a5092e04fc54d476b8fd2021233ec8490fde101a105ce090662138c1848c7880130e0c33e82ab043600a41b882a50012082c3b587cf050a178c96a8799108e22546e280451ed922563e785e3050a193c34a8665132e0114b25476b86e20e0c15282ab04161dac44a8997825a365244ac0431d191dae2f08029050a4b543cc88470ed638146e28499013a300a3b5c5e107f6193c34a8daa841700a43b586950416365402280431be23ccc6f085e105d24b54258d2a70f79082e34a828705d21ef425892a710b6082c3e7c7cf00a201146d147cf9b66010c76a476b9c0a371414380451eda126460180991535002633e82ab043600a40048f33112a178c96a87990f7e04bc35082e880130e0c1bc867d0596086c1b882a5025e07040df92ad055600a4004876b0d2a1f3c633828705d21f043b380808f9f1a540e081bf255a02143b0876325161efc700476b9c0a3db414384991806085c1228c77190a0d2c7a84009838206fc9568009132e02243b0876325161dac3df8e331c0a1f3c7b64e338d2a380617482871be21784b258406932f002463389971b8311447b64c6788a237c24cbc695050e0ba43de876b2c96034244ac0291e66378477481290d2a0ba43de87c10ed61d9c0408009092e034233ec8950cfa3a324b7d3d7010919f66338d9f0cfa225475b8f330d2a082c3cc87bf02520ba41598e910ac6156494884a890d3161cb14467d98ce0dc41c182a50436225475b86951e6615442ac85630abe21a40148de11b2a178c96a87952446265c33e8de50d6f01649be467d8c9e1a546f085e300524b543cc88470cca4a9c41e87951b8237f430e824d2c9637b46f081f5002600541b8837f009e17bc6eb83290ba60c0c35b896f18be19f44184dc18c0618cc22592911be9)))) (q (q (ReplayFast.packedGroup 6 0x3a540048d9d254a36bc6d98dbd088610e47b24dbd825a06ec6de809b1b8a0264a5a8e9e9b8b2b5c52d80cf1531026e050809b14a22a1c0678a7a9b7b04b40df81c11b7a009a6d9c12d037e070402280271b6636f66de8e8d0506252405388929b7b25dc6dcc2831d1936ce21b94129b5f00241b883831b320a7c9e14d9d9b3a37926d3d44f289536760df81c11b3a37c42fa8045082a009c21b85cd28de19bc70286a91c21367630a843928de38149e18dfd0d46517a6cac3710706366414f8e9500120fcc2de85cb0cde1a446ca8df11bca10e430a946f1c0a4f0ca2f8dfc9b2b36742e583710706366414f80090b7a19bc0d783792b3236526d1c2831da936562e585bd0cde0fcc20c85630ab207040de811909521aa47bc8495087236526cec56308324c8a6ccc1c1037e07f40d78043004e2a8474a8ddd038206fc0fe8043004e4ab474f812d092a10e44568d959416029c4ae4aa187ea3a92502c1fd0086009a4bcc38306f207040de8119094a0b2a4a4c1bf0382251c4a480268c5f10649524317860a2fea0d7c0091d2a18bc0d783170bd64a943e7c6530d4e19aa3dec35504b11db62f586a725a11d267b68e250f5a3bf2202c61d0c890c5e0df81bb038237f46de8f81005604bc22283ed00b61db418b82831dc207f4956847b1eca2d945028a0b0186009c0268e59080a1d840414405a5161d240a98404862f37f46de8f81025e1db402d8445005606fc0dd81c1062e3b840fe92ad08f63d945b28c991416009c026821d1cb234340ad80830fd2101218bc05b088a00ac18b476d80b6111401581bf038212547b292ad1dc20c5e9d39514835f18bc0d78eae83cf1144a8041af862e00241c183710bd606bc32986a728b609249ec41af801217ac18b862903ce10dc3e781af03ce37442288f788c8f116c2288f6083cf06bc0e081bf07ea0c5c0ff80271d2a00240f384690c8e1ef43568e111f4e545c3b0876d25163de477a8495009a514c73147bd862e18a400485eb07060dc43de4647801217ac18b862907060dc432387bd8c8a09243ddc29f0b71079e0d78e950012079c6ca8dc51b661a6c24a86471ae9079e2ac8563095e0c5c74a812f03ce09246cc41e79d2a0c5c0d7838306e20a7c09785590ac612bc3dd8ddd0506079a3ddc979153109ee2c6955c83cf04bc77494dd1da906be00485eb038206fc1fa831703fe009c74a856307060dc42ac92ad08ca013c14f84af0f7604bc3de8aa118ca079c42281ae83cf0dc41bf8329256a15642af851502ee4a440de80ed036a06ec0848a7114b62a6455b8ac3072e0bc41e0858d04f6079a6ccd4b902122a12632c24d25112a860e081bf07ea07fc013804f08ca4ab43148aa1049a532a550c1bd01da18a40da837103760dfc194929f021229c452d8a99156e2b0c1cb82f1078216340f2827b8f1a1d3c13c827b1bc11ef674a8009062e0dc41c181c1037e4ab414f87bb025e119495a84ef07ea07fc013804f005218a43de8de11bae116c6fc92b326c238346ed80570282082ca83875f1c121de49b38183049a0cec6f647bd8ab2158c3de84ae92f3042494847bda52211940e081bf07ea07fc013804f255a17ac314810912f23ba414194890f7925e623281c1037e0fd40ff8027009e4ab42f586290d361ef41418ef50f9f1ab432147bd95421ab453d837106f20dfc126832907c22a545498a9706923d623ddc1c1037e0fd40ff8027009e4ab41fd8d951b8a1f3c34d8283274636641b8837f049a36bc194830318fe191e3568dd0862f3a541c181bf06f207049d989791b2a369c0968c650c8e0b2c6e282b30c1e1a6c6ce92ad1b4600d414182e90f7a1eec953884d062e4b526cecda71b2a36cc22684951b724acc9b08dcd1b3a0d04663464798ca10dc9d9861b07ea191a632c9791b2a4ecc30d80090bd60fd40df81c118ca194c353946d03fa4ab40138db3009a191c33784951b3211a41098ee51b7151b600493b318ca1a9c32985eb07060dc49ecc29f0cdd31964bc8da71b2a4ecc74a8383037e0dc41bc81c105963714159869b27b24ab4232829f1b460a0c63253d99b2a36cc24a8c1319b6190467349799d2a04bc9d980090bd60fd41c181bf06e207044bc8de500b259149ec9455010a1d7c911937d2c8638129ecd64512f2379402c8e95025e06fc0e092ad28da4f647029647810a4c5c9be564592f2379474a812f037e07042288df1255a51b49ec8f1d1c0926a617d867092f325e41fa93b30c3626a2a36d3b328da00224d4c4370ac60e0c2ac8379038206f432382cb135212baa71ced50d36538a9e8c4511df93c7602c93d126f9191e00485eb070606fc1b881c10ca61a9c3378647053e084c0fe802692f33a5409793b3001217ac1fa8383037e0dc40e089791e3a590e32986a70cde0a7c0fe80270426516a78ec02b0c360fd40df81c11e3a07f4013804d2c86016404287610ebe1d8c9459223100a4df47b68e5d092a4b1ca298fbb1f3e11a4a6a86910995590e7888efd29bb1a6c24a94dd01113c760158f1d1dfa3b24a80d52124fa509a78ec02b00b202143b0875f254e488c9be8ee92a423db24bcce95025e4ecc30d83f500120e0c0df837103824ab4232829f28da25e402c8f1c92f307040df92ad0bd625e478ecf111d921a6c1418c9f0d5a3c724bcc02b010a1d8c402875f2446) (q (ReplayFast.packedGroup 6 0x5312460c00900a606bc03f81bb1bba507477b8de51cd61a8c0158a8f1182298c56f808504c211f43af8763034a1efc72582e9028253ba6eec00900a606bc3d387671bba0212706cdfd1bb63794706844b106d39fe73f8ddd8056377273fc1af001203d441c80731d661aa47ca8e7f088a4e5c7844e7f8c0e112c0d793009c7f176c2034e3b8ca61aa43474d95888a11747c04839a8ce03d60d7800900fe3acc1c1837900f601d416480f5263a097409c883918ce29f46ca8a7b05ae2a3a717cf091e224f7477e40f5801201ec03a807900a600340d788391c7603d422e8e2e81eb10dc03f8eb301ea504c57540f59bfa39fc7848dd1005602bc07a875f041538ee03a807900f6014c71d8dfd1cfe38bc7848dd11dc138ee03a85630ab212bc00d8eb30ca617dc00e86210ba601d403c807b00a61a8c79d8e1b1c263754304802b010a1d7c3b3922310824d6c3198e3f0bb21aec71d4f3b80f63cec3af922327c23a4279dd3ef1bb920e61bc800900ea0e0c03d82c900f2006c7598ef71c3a3cbc6f48e6f0c1200ac22e94c727de3cdc3b0875f0ece194c310928b24462104a0b935b1e463cfc41c8f3b0bb218cc348868ea28310dc9544fa78b4a1ce27b2c0491ec925ae2f5896a9ecb17dc14d82229eb304cc0044ee5801a00fc00447d58ac61564969800883bb1fa49f441db83b607743ea4ee180564fbc05780f50ebd398e12994c09cb30ac419b951b262e08aa71bc38306e206ec0e080e301ce01241504a05837e07040ff807b004d1d162f4803d0b674c3496a4179837e070450240f583ee1dbc911822f045603d42d981790e89384622e860929e537e61588aaa9be316340f24895888a22526f0cf3305123b326e6c5d70c6536e62bd839f0e51368e90c83d29b3301eca5c4d958d523b12633c5630ab212ba550c2b114f92526a7d84b189620ba243cd3d722ad1dde22294ce8ea70acc9e5937c82c71ddc0b1474989e621e20d7c0091d2a377408f81291c2e01a46cf40a1807a17a405095208137017c9af4009835e25240ff8dcd1d2a06fc0e08ddd0012093c123809b07ea0274013409b81363d947708f81092a00dc14185e925aa10e4050d27d080d026e2b185590aa2157c35180a10136505ca1187f10c0e1d4ca7d942a81373d7476a860729f61774a4b4009835e25240ff8dcd00122a8404d80a18886113c7ae409b954200244a480a10c4608fc1558e951bba04b433b81af03fe3734114809b1eba1d2430380612751026e0e081bf129207fc04d80271d2a02843d68ddd025a125409d88ac81373a5400486a3129206bc0ff8dcd1bba04b41c1837100860a7ca30809a95433a540048949035e07fc6e680a10c4608fc6ee812d070606fc1b881c107ea009c021829f18ce026ca0b87f10ea653ec746409b808606ec550809b1801319e351844f0d122a846054009801225240d781ff1b9a0284a2d87ad1d2a37741c181bf06e207047b2849528ce0fd40138043053e3b841418c669523598c01340a1835e25240ff8dcd1d2a06fc0dd8a911b2a092c12380a11bc237f47028df11bda00f42ee844f27ba20f4953820d25960bec6eb804102e9028674a81af12922a446ca824706e20e0c14f85630ab212a4096824703fe37342b181bf037615640e081bd07ea009c04c80a11b8a12bc08c82ab1c2236ac2278da29b2b06bc4a481ff0ac606fc2ac81c11b2a010c6dc4d959d2a06bc4a48a911b3207fc6e6838306e20de414f8df90052010495294b905560b3c6ca812d1c2204246d54e119eca3b547b694e3096253ea6cacdfd1be2113c6ca4df98ac606fc2ac81c11b73009c6d7c3f50951366613b8d990086597a6ccc1ff1b9a2a846cc844f1bfa368e1418ee09b3307fc6e68aa1037e07043178e3707ea009c01480411b2a04b414184951dc24504a2b4d95837637846fe8e051bae17a4351860328424f7426f883d1bf24a9c235820d02b62c3a548c563035e252400485590bd6093c30e8a9109512a866d18df092d71ab43224949835e3a541c1837106f207040de8d99053e25247088aa1059625ac08c4a9188da19224b5c11b12d636e46ee496b952225aa550c94900123a540d78d9906e20e0c14f8d951b5e2a8271bc5630ab215442af8df5050650aa708c9491b2a0dc41c18d99053e06bc74a80091c2236bc6ce8e949c232a846cece9105663ada550c5630ab215442af84a51bea50ac7c0828329f61a8c3cd87ef282e3d747ca8dcd0d52261a4a4c3710706366414f81af1d2a00246ce8aa11c6e4f0c6d982831ba253ec3cd87ef1292505cb334949825a17d40228dcd1126252405384149ba338bc1588f089b673b241588e18954336741bc838305920dc46cc829f03762a844b488d3019e2662550ce951b3a04b41bc8383059236541b88d99053e06bc00481bf038237346d98aa1004e374454882831daa113c7704a91952202645fc4dd18ac615646de4dcd837e07041f98045004d36ce74a8d9d025a0de41c182c91b2a0dc46cc829f035e06fc0dd81c1154236cc0134dbda78612ba6d9c09b1b8a02646084d9d870636541b88d99053e06bc74a80090ac606fc2ac81c11bea37946ea83f5095e36cc01380451be236749e193071bf936ce1bc838305923a546f28dd5024e0ac409d88969b3b37c49e1844f1bf936566ca841906e20e0c6cc829f035e) (ReplayFast.packedGroup 6 0x39646f642bd837a1f3c77e8e6b1c360fac24a80af115229cc15e8ac48f9f37e43e78e751b92384a706ceb304a6516c6334df99e8638846e4c4951bf11f3e19b8e591c4a1254562462f8f9e18ba6cec2491ec91f3e75980f50bd61f3a4b7c01d264d1de632986a70c2e158c2ac87790d1d2256203927d25a91de608a84aa836b3a540da92a501ea1de430e81b51d66158c2ac8895058e12aa3bcc779036a0034004804900963acc07a838303760de477e8ec91e02016c21f92a50c2e22541648109025e1d1413b80e68ef301640da80291d6603d43bc92a50c2e2254155896f18ca3e44309812f2989319630a935292df3acc0da80f50ef24a9430b80130bd6005432985d3001a0024023804b00521aec0978059010a4e5c3b08f5d1cae594c7c64779801a00240258451088a3d720dac00d0012012c07a8eb307060de430d81b504521de4959936108d238cc165896f08a23a7a4b7c2291b3a3afc732834119891de602c861b0092011c02580290026005475985eb0c8e1de44b78e47025e02143a2875f04ee488c9be93c31cb925be025864700b2012475993e90ec21d7c945922326fa04bc4b7950d1dba3e7c3a28277278525be0248eb30b5e17a41178ee90556225632986a70d1d1de632380591d66394c76a812f27d23c74a83875f1eda3dc491186530ba61aec7ba861310b2129471241b5825e3acc07a800d001202fc0238049036a3a443bc804b005222546328dc901121d8494592a712de3d0ca738ed092df0034004804b008e01241b8837f065200a4759896f1daa4b1c7768ef50d5a42824b7ceb312de5424a6882771ee23de46ebc6ad26f537267b08edd1e922bae2f4951892df17a4a574895801a00240238e448ef3186c2f5856306e215641bf84691c661de4257832901da4a44084812f037a06ec52d8a71156e16341e0839703ca1e343c081c90aea2b620dac45103691de612694c0836b0034004804b1dfa04bc00680090092012c76a80471ca603d421b80290c8e49a4277861b25664d847ba8e7500ae082c0a095070ebe3dc43bc93670306093419d8f4281eb01fc75980f5036a10dc18d8aeb1d5d218e0fe8049004d06d60da8eae8fe317d4025841686d3048c04242b780b2467a0dac89501ea375c431804b008e01240da82b71d2a1a8c1b484a51c1a37749ee941b1cba18147df87f127ba4b1c3f28fbb1b9225ba706ced50bba3db43018dfd8c6637766ee884086d31a8c02582b70092011c1fa8eb31bfa3b547298e250bba015404287610ece4a9c420820d0c660c2430286031ee23dd41b48f6c9bfb1a8c02582b70092011c1fa807f1d6606ec3f8813d01ce09dc70687610ece4a9c420882b27ba506c7238605258e37f2706c08500aa385a3f8c7f10ed202226fecee91de23bb41b4c6530d7617cc98d42b78376046c09781251e4638742528f370c061a5ca0d883d254e37f407341b590c6003444a81b5023604bc09289791c3906d604480f510c60124023804b0026375c44a80bf0ece210470682b700b206d215bc76710821d8494583f51d663bdc77e8e2f1c961a8c3298621258e506c78a86050be63c6435d85d2836b17743b092a7041a20ac1ca876710821d7c91181b528963844a0e869704ce0adc1b44e0d9daa3b347648e098bb6381635186090c65218e44a83f5140a375c07a81bb038203a499882770236218c415879b0ece0214460c0591d21218e998811b1d6607040dd80e9053609dc1fa8a051d9a3b2435180590ea60214774875f2446218c4604dd7912a0fd407a807f1d6600a4018802f005a28149558dd6918312944604dd79daa394c2fb8f650536089c18f8260912b03d475992a5112a375c0148031005e06ec0e080e905364aac76a4dd79bae04bc7028761269138160978eb30ac606ec2ac85510abe070495380e904ee0a6c41596552855375e75986531bae0124006827701b63814953882b1d19381670287f527d63a92702c1c1037a016c02c80551e0238a416381189baf0124023804b0376039c08d8dd70ec202226ebceb3254e375c729963f1daa1a442ee820d0cde0c242f98f709baf4a9c9458eb30bb6595472b8ed9258e08347c682fb0be6022436e866f0ece1aec34888411f221814a0d48959d6606ec0e08f2700b6181c6eb8895010a1d843b392a7108237f40748f690c661a442dc4dfd9d6609dc14d882b1d9922560dd81c11129375e02d81bb0382046c6eb802901c5375e08d81bb0382038c08d86070376012476680e704ee20ac96d841e9b2b09dc07448c18376070441c8e18912b00a40178ecd10730a6c07440f5801203d441c8073112a36544608de51e02533c78848c1801220e4039889501ea3654460807100a606bc3048dfd28aa00ac0168de91bea376c7068e051bae3f2c98c85d91bda4e7c7044dfd8c12002402981af010a1d7c911941d1bfa0acc9808f269bfb18240d793011f1123060048053035e3cbc6fe8f091f5a00acb234895801220e403980f5035e22544608f811bfa3c240159396918320e444a81af11821e9c6eec7670111230641c8e7f112a3acc32981af1182181c98094550bea19aa460c0f5107239fc44a88c11d66002403880731e0239e49ad8f910c3e38ec7ca48c1801201c40398053055604044608f811e023774a0e48c18012014c0d783ed118237f4784802b0c2a))) (q (ReplayFast.packedGroup 6 0xebc5e64fad85b20b7c6364f7587623dd27d4cd831f3f1f747ccd21b15213e5603992a09f2301cc9d24f8da4920f5a7c4c2df06c53e0620b847e9efb40dc81f812120cd3de6964934324893dd61d78ccc9ee30bd41c44f6d81e207927b4c17d03bd1bee2dd85b70df50a9e15383309ec3211c3cc4daf87ee36ba79bc3a71e6d3d7616c8c189eb31b5c8964f518cba448a7a4c06d04753d0e09090569e771f7490d8f3a9e7f0b9416f8cb29e770e4caa78d909e6f0a84187c30f07113cae1d382d905ca3c9c67982110d0d3c9e1728c5c9e470b649574efd8cc63bf278cc75d07a53c561d981e486c70e4c962914b10ee0d8c3ae83d49e2305f42c581e29e1b0e9c1088c6706613c2632e95e29e0b15ecb124e299c52088c021847e9e0348e42bd92672c490a9e1be82a68d971b2c4194efd81960a3a340c6810d0a174a77bc0a91deb08441314ef18b2a12ba776c3a7043e1a1e13582a08d071a0c34385d29dd30eecacd4e5998ca56fa6e6c0591cb114f63048dcc89cf14f42734ee5872658f2770c4491e193b762c295649db3181ca5b4ed5849252f2768c44f28453b3622793069d93016498c4ebf877e56e26cac5831b29079e01781e6841700b41054eaf87525602755c3a72afd3a4622f94709cff00e4a844e79806a509a73ac03b291d39be02f938884d307e41344e1987363862708c58d1c2138061dd8e00940b0e7c5024e6b807a534a71dc61f1c75399622a93769cbb00ec9634e57873a576a729c3ab2a4d392e02794fc9c8f01e4a764e45878a4dba717c6950c1a0ad4327867e9c57468c38087090e0e468240fc1bd103d07ce2cc81f290c717dc431476d8bf21db2714c0512901389612a951e9c4311cca16407b80f64ad270dc3c1242e484c70d4e1d878a58ba70dc58d1c22078c37081770a2938662bc96409c2f4aa418d829e9c2716344358877242e484c3ae81e52bde0ad49574e1187821cc2706c39f0af61e0490d81c72bce489a700c5892a750f3e1c782df079d37e62ba96249beb163490b92131bdb078c19d873092ab15e44aa41f3878e045c0f9450d8c4a143421a4de58b0a167a6edc3ab2b45375611b85d30e3e0bd491b4c6581ba57a211bc2370d0e49ca35fc16f06aa0cbc19486bf05e6174c3438c649ba320942cf478f8f1e078a6e4c3771b830dac1504163815e00cc0b14137820e04da42bc3bb10ad36f62cc8db3820e48726cfc59f25761cc26cac51f2479319e1be836d04220a82632c2cb059e02ccab64adb874e55441954a918726553a502c57b039125e60399340915322a4257495581920722460c52b1aa922a69a180750951225632b86b090c7012414d8226907317cc7d4477980b2507214cc5f70532088a3b6c04f082d191e0df81c110c5158e28386f88ab34fec11741798bb6114c8cf40f581ea05e46cf41b586ae09620bcc1b502f201a47ac41799d6605e4323855900de519a2acc4371dca158c0df85590aa20704004831b0b4a1db41fa8a05004e12bc74f837907060b24227844d1f323cac7158f050d4e0ac44d084c1134d1db674f8eab08763a92323c1b51dca158c0df8559038202343238a911d2a385c1bc81ff2c7626541588e908c8f3b942b181bf0ab207040538a9106f207fcb1d894b1d22385c1588e94836b3b940da9331001106d604a81790ab2157c3238009035e01bc0358513036a1db47978f271cde3cac3bc84f315b51db60bc8647001206bc1bc806d070601a4164876d036a01bc6e8877901262a123bcc44308b23df23b6c09314f906d632380091d661db403781b48c8f3b94998462f8bd21de20bcc6470c5e3b940378009266218bc323806f08d60fd47728a05038206fc013817900123acc18d88390ac6156409984af0eda3aba41ccee50c5a1f5474f80a3089e25523eac0ab034e096a323c62f1dca1f5432393308f9f019c6324779807a2252323c5630ab204cc255462f81ea367a15ec03d0bd24b520dac5630ab201a425940f59d6603d415e84370eda4a9407a8eb30ac615640da800900ea365425741b5857a10dc759831b07ea06d450280f51d2a0e0c0df8379038218bc03a84a527a2191c6e0802705960acc959898b0dd63afa317c2bd086e3acc07a861b0bd6380463342bd857a18bc75242bd857a3a540da80f51d660fd450293ab10721de44bc811b11823a7c1fa8a05038206fc01381fd0f9e00c4042875f24464df425288a88f9f1f3c77e477987ea06d4502877900b2015470d477986f20fd40da8a0507060b2474a812f038206fc41c802703fa3d4415e80f51d664eac3bc86a71b66389477e8ed5056200bc4ca8085084a1d7c91193fd2712184c7ba4db3836a0fd450280f51d6607f43e78031010a1d7c911861b1d2a17ac0dd81c101d209dc3218745084a36cc11786130df63bc23e7c1bb03821f3c7644839857a03d475993ab07ea06d45028e95037607040298d9510721de26cac61b0bd61a9c21486428ef304bc3bc88a9837607047748f6d0f9f36543a247798376070434d8d950ea63b243a28efc857b3acc07a85630ab200243bc8075057a4c746de47799d2a18bc00481af00a63acc07a8df5005602143af922328ce01cc780937d0ef23e2215ec1b51d2a00240d78053003a3acc07a85eb00fe0e0c1bc8a0500f201d4a5d82c90272515404287611c1a0af46f28ddb1baa) (q (ReplayFast.packedGroup 6 0x3cfc3da4005823603040588667000a0d9c0b283b50726259416f83631f520f524b2c3b50726322c3b9834d12c73c64442436782360e4c0588667076a42841ea87dd24360d9c3ed92130ee60d8c5f495a71a8500160608689000a19044a0c73d0d65001608d83930162199c1da90a107aa1f7490d83670fb6484c21b816f03861a4417d873d26a642443b983630992200c3ba8a9100091dce3b98c8a82cb05bc1e381652c5e027429c81b283e34a2428b416587520f1caf4922d01ca07c20b0c18d085a145a002c165000a058240fd21503c5199e1da80b101820e4c40f82df1916199c5d289410efe1e046fa94f68ccf02c4060881f05be322c1e389630efe484c7008667195d258e06080b1103e250616f8b2b07262554652481f876a0e4c1ea87db0fba484c3c0934b1c02207c4a0858d03e6509a4a0c3b507260f543ee87810fb6484ca9c934a92031e0416f86be909704b4502481fa8562dea35fc7dd07a91a0e101927c816303041c980b10d7e05bc34182e51e4e292c526884b103e2fdc3288d508d0705bc1da839307aa1f7490d884b076a0e4c1ea87dd24361f6c90992170d064a946f895ef01da19dc4809289059924063ee921b07264a941da87db242e16340f181772426384437095ef0cee37c407689011e12354470093f71b2524069098d4327ee38046c346bf8162030413583931e5602c43da4683878e0ed41ea87db242630cc7008c590ccf045c07540b18182046c058816f076a09ac1d383930d060844922884b2c320a8419480df10d621dc2f9866704060dd4909875d0d7e0f4c4f18df51c022504b178a428d070e4c4b189651866313c2bb881f1726194439386830d920dd47574651876a1942341c16f189e15dc4b187290e4e195c3648eed1d5e0e0417a8682903f0e9c1e395e9245a035c06f85490a9e207c91b802690ab57bc9518df081631a441da826b074e0e4c0588211248a0a8405f86570cce19a407a92b30e5221ac43a887707b21d7450293a707a6240447e8df51baa0f1c58140b1876a0aac1c98b17186602c44d283d310fa1e347008c5903e62e4c2c68dec83e7062c0f946839096259442a86830cae4a82795c2e51e4e3cac5bf92450cae15ec05f87291ebb499c50249a5a4361e042bd8a050e5202fc32b94a290ab1ca44258577189d1f7e43a83d912a9030606093070f6b1cfc86e41df8d921c9c913853b2a722d52077c1b9242e1ed40ef877c818303047d680ef18da0d8c67240ef9eea03047d6839307aa1f7490d811b01de0d9c42a80f10fbd21567ba8fad07260f543ed92171be21f7e5d2836317d11dcead38ba486cf0ea4af4922d0a92159c39386c91d5e58641ba93fc826316347b640ef81823dd47d6839307aa1f743c0934b0e7a4c32060cf75072604c41b38ccd17660304077865190d621dc134cdf51e3103be2c6816f0ca207940778ce50aee06e413b869107261ca4393884b0cb61b247ae8eaf07aa0bbc3ed877d242609a4af78e1110aa4e3a328c3930f1a485c90d87db10963d741ea436787260b6495787dd24363efc0b7836682630e9c09880ed0ca226844d280c12bd248b406b80df0a9207b42d8c1890b6103066668f750d220302328c13101da0e9c1c982d9255e1f7490d865102de48b42a48567243a1c9c1ba95788ca30b6495787dd0f021f6c909813101da0e4ca25814f246a2d54700963116f50d9e425873d26a6458a098cf7506ce04c46728ceb0ca23d7477b84b919bd19461c98f9f07a904c61d3922d0ace57a406f80d7017e05bc1c982d9255e1f743ef921b0ee61c9c42581310d9201fc75781a904060bcc0c48965004d0d9e7ba86911f7e030466640b18af60e9c13b87dd06ce1e0490d8a0512aa489c39480b10bbe19427dfc39305b24abc3ee878124363efca25c2d9255e1f7490d83932896212e1d382111095512e39e935321d9030659c857b07260d341e987dd01825072a15cf05195d509e5d28f0516054eae6368f0516714d2e9d58c8a8227044c9a5484b86520cbc63386c90cae1c92366c21104b519962bd872881831f7490d8781074e09dc59c9227140a25541b386cd018219463288269109619921b3c7dd0fb606dc70682ef0ef90ae61b382b90685508e1de81e4a83b486c39453fda43a012407253e7822a4f9a91bc1bf05e648da9fdc14f02de2d849f7c57b073e4f2c0e341118a6a06c2085c11102154f6610e8171065d4f461028328a797499c91353b38f661e129d5cf0516a94ea65488c54a74f2d544aa8d42a73f08749995389a6860034072537b8dae0caa11fc077047d4dde36b832ca6bf05ac0b980269def190477b5353869a30ca9a4d24907a94c9e2fd86d6a64748640f2531d87620ecc5d94fbf829e48d47df5319832207ba986c34d21d94c1e16c82e519e54b6e1a68bcca5a70df41b7832a8217042c0134219843202a413152d182d2009a963c2f50d8d4aee195832d009a088a95ac65f19494ace2bb857b16e14ab62438654a54b2fdc7848be8a54309ac1d39273059e528c15081ff016601cc71b8211043a4e9491b85c524fb0bcc01342c1874e48dc92b82f50ba5077e160833d03bd452e8a5877ea47b3c143c488772a9a359a8d1c39d0af63c149338728a297485c0f250a185be302282bc55b095140de1658f91059d3f2e0b783309f7f2a445bb4fbb8766) (ReplayFast.packedGroup 6 0xcbaa5bcc0905c63172a57d4b7059d50dea1b84c881df53740778005295d53761a980eea9a7190435954cb8d7649ac36b53f58dd643aa9d5d52b09f128c61c783d48d7b0cb498686bc945b28b4518802694974984a2a4773a61a542c19440ef81de292c3b9873d07524fd23b9ca4b0e72292c3b9873c9d5f21acaa747738ee603bc917854d0a9257a452583a902364eac1ef80ef02de0ea41ba8eaf261a432c86986d70e121aec86d53ab8d5622a23b9c0ef02de0ea40b283df06ea0eb43b98eaf261a0b5436b8ce5199a172435d86630dd619cc890530d865217ec1964fad8dc2146a525c16507ce43747d68a4b19b148f619585f725752dc61ce954e94970b6416a8c948573484c70840ef857203bca65496582e2292a15cc3a127ea03bc59c83bf02ca2cac1ce826705aa2c0c098878d0f5e3bf45b840efa61a03ba145c3b507a9077e1db92130f920ae43be40ef82ca03bc91e8c9481df0e840ef93f501de0efc9d582d504ce0a2c1778267073606dc3be877f1e090a2e063839b02ca0cac1968205051625929d5c1650ee5077e0b293ab0f1221dcaa68cea81df03bc0ef94cb800a2d82a13d23107a9077e36480ef02ca077c64a8c6d07223eb41d883d5279748c491353b3892639aa9a5c6250ded13ee37784cf0a4605f427d40ef87424fd40774f7587b2220a0efd3cb1e0903bea6586c902ca0efc9a5877301de509c58140ef873a099c16a80ef026221ac3c8888303bd0a2e9d9828a8ee73dd43c888830ee5532e36481652995533e1e2920ca96b1e24a5a54cb96724f2c9d55427a796509a13ac5610176121c13a534ba6962f343bf83bf242e04c2a60d24907a51e3e37784cf0b161e3aa5ed343001a4cca793cf27187d52ee0c49428a96f1a349d282c8a8971dfc9fed2132b4d0c561be831505414fee1d3821d285537d6311868e843f1864a2586f682cb05941aa8df482cb087c0b283c3261a0dd41d38df504223aac19486c927f537d6986821f02ca0f0c61f49ff81ae02f24d2c39f12a925e634482cc8fbf37d44354165843e4c340b289a50fbe34c41e494b704961cf437590dd1fe644bc091897920f51f7ea5e83a7043e0dd4a5d821106520ddc922804705423aac36489a5261a05944fd89ff0fbe2d840b580d7004e01cc9fe54bd843e05941e454bb934a059410f83c9296f57d411d93fd80ee50a2956c11328514a86374827aa0af0e7c91a49a5a61a059466c873d1a621bac86e912f21920acc6b391290d9e498c35d912c82cb0d4c160821f20ae4a441e28377074e046c0b2821105420f9c35686a904c62694256507182de06a282bc21f06ee0e9c160816504220a8412d86ad07cd0596619821f078a0592762d5cf255a174a4d2c0691ef10b0639c83e6843f52dc98694af20ae087c3449057261a52dc69894bb17b216341e0826b059e03b495081e4843f52dc98694bb17b216341e093fd13fe415c13583a71ade1cfc7629071059e19dc311868b2bde0b0443e85bb043e26941508b6110725862838cbd913f627fc0768073021e07943c6921b134a2d846b085770cba1c8c364907102e605ac9f353fda61a52dc82b94bd27fa415aa5ed2a517b1207e1e0858d103e57baa5bc353296d52ee9499056a9731ba46a642c185824c6a952c3c1254926961cf89a4a96f496c82b54af86aa30fa82bd05706aa4c34a578c3ea96b21dc39554af86a6415aa51c0e3053d525e0f780712439523e1d3817301be073a86bc86b2426380285dd0bb20ce0afc86b54899fc604ac81f548185ba31729a4c6370ba548de9649343054941c61d3832f065a087493e416582ca2e4c836c6eb04f541a621290638b2a12a282bd30d2902084482b83a707be336483182630c3a4a7c039807703d62f640788fd5025e419a831d05700da4d24a40824f25220e9c1ef8d3119b2046c04e80a91ab252245ec8f7901e241b483c907120d20cec2239063033a41ba82bc3a707be34c41d383df19b25204108825b04b227fc08d809d012652245ec8f7901e2419c832906905ba0acc19b8d6f20ea418c3539057246d52264fd89ff1bd952061d383df187d51c633b92130e5d37562ca8dd4a8db21f470054678c321bdaa30c39f246a1e24ae3545f89ae1592a2bc58b078238040be881ea8ab0efcacb544b8b7619123efc57b073e195c39587df1ac137b62cc81ef1bda4872983c3bd260d50ae01f829ea7fb09ac08b82c8a54b09ac164927301da19dc9528df095b7087c56d53f5878a0f7a120c2cf04820b229d4c06d27490b0638f82c0a74f485475f507da0a63fe408e907ca71f098c12d934980da4d02986c3cb00094c1e33d8131254b4854af752a38dc219dc39752a18f22220cad3529d84d63db61e38f6ca46f4cbc150522d8aee125c3945163a7ea5674948823b2bea01dc9fb50a1a806144a848d3f5252208ec03b8516838b053c0e2505785e6050c1944fbf87261c9a7d4c5430e613dd65d2813118d93db6344929c9e7f1b8470841c5817e071215cc2b90e5d3caea8984a89ddb062c0d64ded830a044a6ead0570a2532be212847881df03c40774a4da6922552525c217065d25960a781c7038a15d40638caa8ccf05c4194436787222552002c005068e0d541c983b507a61f7490d93a886c71cf486e4165983203c45c940c180d201c40d540b1833e07ba002c0b1000a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ffaa6ed52129ba4b942f985ed0d5d29f6b6d8a7cadfb170cb7dc5b70dad5be60fe937b84064deab7bc63b082d509e1c994271f7d1ef610887bc970729945c482d917054dee2e885bf26f55bd65488393249544d690d92c4a0a7414c1449134ade714ac53a56f19b460792b77c3bd10d1243e49792c5121d5bb6aff8b9cadd7130c25e8cda918314bc46056e9897a3102b73c2d515055b962958a9cadc712f46af56e18a562f92b6fc0dd027d5b762a5814cada72e0c1698b80ac53161c1d996288967156c25946bb865a1aec9bb4a7dada629f2b6dc2df05b22fe2b6cc5250a5e31129bbd30d26ed5b5e1ce8c62adab0e745ff56d385a629eab68d54f18755b3e0839630ad9b00640068174ad9738649248a308fc70ed43f195968dbb173c2de86dcad23028c09e5643aa5e590c61346a58d4a2202b21d6cd074a54bc79396432d9e2a32b21d6d12d9a0e94a9796910e6a54fcb218b931866302460c81b90b1a0bc4aa296caada354bc62e56cf81ba073c9478377053e562e152804d2b155b36a978c272a5e5b3458b47b78b1a1edc92756cdad221cd4a978b932aa230cab65c87d1d7d5b26217851aad2354bc7938a8c8ccb0e7c3c0921b140a199405f96909b673afc9308f088f6f498475f47358b320f146d942c38cf616340dc82f107760b5caa2826710fa1e343db873503c60d0416156c7a4c21ca2b62c2f12a895b0e3388d1f23113a463bc93171d215b062fd86d89a3f1b4468f56bf810e1e5c96a496fad2a25bc2e956bd81be5aee0b681cead73007c00c811892df25bc0118118ad6f129423b56b584b609640548642aa6704541664f49872e15d4a99423b84763d2403b81a8ad6706dc0dc8b02ad635aa4ac856afaa324b12ac0c3930692558ca5bd23125c55206a8c9562a633165c98c4f3b876a0e34ac04f27a9023cec79390dca90352dc79d90dd2afa5202b52c3972b3d04c61df8130a96f3ceca5b90dc9e775a941e58f3b05ca0d8a79dc0051a4e0e3479d965a904305dc41041dfa4263ea40ef407d886201f2b56c3930e515aae2498d74ad530e64b2fd2132cbe150ca9c54bb822652ec01356a789a605341c085648d83189436056a5aa5e001468496a38da25a86338912cad3f2154435554584ce0e543a7550b8aee49d2395c3990e551ebe07684ac860334245ec858d1a625514ab18d66851b1ebc3a78301051951761d2945ca56b542c32e92b4aa17542c659563f872e58fab4ec6d122595a6e10a825aa69318f49a4559d872e56744aa5699853e194cb4bc5f70cd55a56010801b02311c6637785230e315606ac083d4ad2719c486c56918cae0a8aa9bc3b72a6d347e3678d1eaabb0e7caae46c58d8a134c17c568f86925592aedc3c30746576ab46d2092b4d591eb4696471a115a361a7834b1a615a2e178830aa81b1524a0654f7876a53dab44c4d50d8d5a1eb1786f8ad0b4374093907aad07048c7f956818e3e0bdc1c4567f803e00440714855a42e484c42a567d8e7255f2b3dc38d2cb5597e178965eacf3109423e567785b229361c88a4cac830e44b20567587323c22b39d59b24ce558a91ac39f246959c6109966f813a098ab36d267134948d643e8885246a3c62b35c1fd03fe096ab34c3a324b1599e01f80e2accb16dc3475259878a4962b31c3c52cc30e8c1f2565f8dd6077ab2dc3b52c7959661a08e10acab1f6cb29d2132b2d567e37583bb06960bc40dc858d1c2209ec3eb887f01da09943e5959f05915946076827aac9b21f4acb564b89e6078ab24c61b0ba5591e1a68cfca813484c75f5391808e50249c856458d7658cc37b5643877e0eec6665641876a58fe92e87dd2c7b0d3c1e95235873e48d2b1dc3bb0de60d1470055f584d64954af9c2a10092579e2f88224abc7485c3ef55db84d6499443e878d10a9571e3c4887724e956fe92795b9a4c2565aad4c5ed0c8a170c36c55a38be20a8aacec78910ee493a91ac781243648d41839226ab370e5c2ba815b038d560692e87dcaaff15ec0ad95a8aadb1f74ab2c3af07a549961cf857b0f02486c932485587822152aaec9a524ce3c22788c3b91e21499650292650e5155462bd9549aab2569aa42c051290954ee2f686d8a96b15ec1cf94b51409529e02494a6a903520460c55278042004c07155218092011c194551f81ce4132a5cc6eb29713f8e0928fe285730ae43ed55158dd655227ddd60907ad199e10b86669be316341e081e28fbf0f046f840ef8c6a109c23d400581de4a4c00243cfa9de010c194416582de1dccaf44005aa2a1f7c1a38165000a322c6988d491f763e7c1e74005aa2a05940028c9517b2359c6b086cf1cae54669fe886aaa2b0d4c3ef544b8bda1b5c2e186449e0b0e8499547df82ca3c140028c951a622f646b083b90e7a43b43ef92c49e0b3c141d4932b01dd3c160b28f05241a03bc0b283c31e0b001464a8d3117b22d84a258f04aa17198c6c5427f84fe1c92a84c5f10bda0cbaa83c425214316548504979822e25e2a80c67701da0b32a7ed5f30599539ea73886aa9ef258c39954f384e257aa3acc20103fe0b2a352c7590d4953be194930d04451a362fb866c8d171a2c34685d2a9cf484ca7394ed8cee57baa73c3b90372485c9098df1067e03b43be8265059d538ea57807705910cfe1dd858d1c220cfc0f14f718e3e3dc2a6ec0470092) (ReplayFast.packedGroup 6 0x6c4b9680771fa60984b6c8a8a932f4a441308fd515ca400a214c47d084a10a4b9648a3aee606cc0b48171036222a407284ad07ea01e488783a12df2009c2448ef12e59154e07286ab095a186cbb981b100f20fd435681b302de05a40b88fd50aa610d477884892ea6039c01388a31b55154e21b864115ca265c7f444b38aa612caa07c07908693f4e00b800d01c12a2e7e98a8b14a22a24a968a64a0fb18a42e950398b0e1dfc90b8fd7824e07927e9d07d1fa63f5c0949038a3373bc421a5003a21a3fa422e8a849fc7503c2884fd59fc65cd40978fd48cab0d4c39e427384e61952800d001087a400a8c8d191087e466a762c5d304de3b12bb1d761201a5d8c81157758b6e10d27e9c11f02463f4abb4c5852b953b7624484aa94db0dd41b5832a91531664072859b243a0f1439e40e591520394354910f074e0d4c1ef83c51db929a6af7873314d20edc536539f83fa5da29c4c3a705424e7c15248a9aee6039434486ab221e0e841ef9513078a09849c4948911515dce1a9910eaee358d45c3576f8aae158425454dd8b2a36baa5ed63514d941c6a6e963515853de6b1a8a94914f22b425a88a69dbb0e9c1a9925b290648dca5e807120e109d61fc85cf0b8a1bdc28840e5aede3de403a85ad04ea01cc08a80e5221e166c1a997710cae1ab41309701297a3b72bb8c353290648bca5e4f7981ca443c7bc835324b53de607283a7246e3de49a186571dbb522476e576fa99e443a18ac3a7043a4f6418a8328aedb0fe42e785c50dee146abb5c39103915d86bb091c1087e4752bb4c20105415d9e3c087dd2ecb0ed41e95763887a4062bb0c44b08ae46d25c0cb8117110a2e1c9828a97032e04532575f8bee19ca451c8a30a5222babaec70d21a55d6e32b80f4adb70ed4492549d89a652723b2c765030149661c783b505a60f5291ed23d16420b6458d523d85be0b5459940e58b361cf41d0923d24b20d5413a80ed01ca5c04a44856d2db65d6cbae8e192e86299a70cce190f1221dc962575dae8629cabadd743149d5d662978b64adb75b6cb72852b10ea297c57083d91c315d5e2958a88ae030d4c917816f2e0216b291ec2750b361cf41a9923cae27130c25e852b1ae15ba6b8996e91509135626a9376aeab4b145335753a552103c3a585f9065d4aee36b92baa47b1cf41d0873d07be0dd4ba986af26f248f2a6ec4b52c6a2b129bcc5f326f219ca072d4dd01c95d4eba886492576170c36b57518bda17c4195574f8ad258d276eca891dba2a02b10c86d082120a6934962108690a9e1da942684eb09d432082a708f6443c1a894f904c50a9e13a8641054e443a251c3c325210a9e1a88261074257e4948405180a20a9a13ac4a304ea20a4b9fc47b25561aba414d10f10520e9c13a86ad2e7e48341bb933305495d363758b52ae9714942958becae7f128c2d6922e862b0e9c18a561f8ad654a62b48a24a3ff21a4b1a891e905309d4251882908f64aac357882984ea20a49a684a301da18ec20b84790a3a5224887920d078a16142b691fe90530ea413a84a30b5a03940ea42758946003413a83a7043a20a423d847d0096013c14f837d06ee4b241948599016120a613a821d074e128c31686ad05460a84023804b06fa554c23c83290d9214741a3856d0b0a167ca94882884eb128c13a847b081a013c028910f2c3e172436b8353065d09d62cd84a30c6a18ec13a95e50e7947fe2cf8825104e485c3c087df2e7d09d600980152e6606f42cc84a923fe174c17a873d07420f1413a5747ac6a2a02ba2c5851b3d22a65438a7b15125d14540486d875205cc02581ce89475d1c251849f221e5d2c32b920d078a0f0c454948910d95d2e1d083532df2109403a83f50d5e11a41a981b32e2a5cb2a44cfcf29115d262b7856914bd517e179945ea9eb16eca7a510f8b361cf24cbd3a3132e00c487849978d221ab49d1910f21e2124c2f08996a8bf0e0417a945eae8f01d42cd83a902de073c39e920d078a0f0c9a157458cc63b72ba1c3c110d15d061c9965cae7f5cfc533572983fa5ca2b9fca4f1c3229cab9ec0c915e15ceeb9d889705a6224ab9dc2df05b225a2b9cc5bf0b9a19cab9bc5f72a395276179949c8b8316dc2e0478b8b0e1e2c0f05735824e3f8ab99c00f001a0462b98c4bd1aa55cbe1d3832cae5b06cc0d8816903255b5686890bf221a41bc76690f0ada35b54b6855938a5e564ab95c0a702794b4602392d0ae5307fc12c40ef8c82098c13094f901de4a7aaa9c3a72aa55c9e1ba836b06615c9602092d0ae470bcc1985721868e0f4ab8fcb89069a2e1ab69d6d3171151a60d0819b28d15c76037804301553f8e7f1906690db2b945328a8910da2942b8dc5870f16078a18cc0cb018e2bf2187c319061d5c666408ac12c562d2ab8bc1ab063e06c2b8ac17102d2044ab89c4c3096a2a1ab88c5f90dad0a9e1d3804b009e0a9ab87c6030c653f3e096812f1f9d5c361be836f0661319e63383551d555c2e292852b1ac9135e21a85c309ad5c260b4817127cd5c1e179816902995c160c585350a2536ae88790d1208a43c41438daa90db161c367886c97030b7c5c057038ada3efa607ca7d181d49f692b927d07115c060d981a90a1214e2366c3550d99430e15a82b121852b9657296ff884a5b9e295852f15b15b6e2958ae1258a2a72607cc0f2dce)) (q (ReplayFast.packedGroup 6 0x10847a34e41af2a488c9be82511c82388c7a984a5289a3d1a720d79524464df496c808b1c823f0425293251f255e2e43782472f2a4b64bc5841f1e055e2e12382511df65e54bcc8f85107a4a2cbc6978aaf43091c1fa87210e3e07f4bc885d31dfe17ec78b8e5d032a3932bc6c3f50e4215841c385570a9e07f431294070d825e4478385f70bf63bfc78785df1e2d21be38f886f2f1a5e7e312979d8a1e1bfabc6c2472f3921be123825110de5e34bc580670e123e4abcecea700ce3a4abc6cf4700ce3bea437c24704a221bcbc6579b8d92195c391486f833a21bc0ce979d2f363d5abcec19d06721c4c7d2578d848e0944bca979924465e74bc693e11c821c24711579d848e5e54911979d045a3a4abcec24704a25e54bcc979d1e360acc2528fc0af3b09440ce979b8e121c1c7a55799a4463be479084131ce21c247a087131e5a142c37c579584a20954bca8f311e421c3c79e85fb0e124a347a057978d2e3ca43108f38af2b20ec128824704aa3e1475857918e421c7c0fe83f30bfa174a2efc5df09ba124c201578f8562129471857839e160ce41c2837b0c420b2c7d782b301523312bc0c3f51e163d3439083850ac21c7c1c3855706f6153c0fe85fd08ce1b042e98fb30c420ce41658faf056633127c2c7210ac20e1c2ab854f03fa3e141fa8e090bfa1b04bc14e09af023bec7048f44af030fd439085610e3e0e1c2ab854f03fa5e0436085d30c425e3c3848f76af1f4f743848fc0af0317dc2fd97810c121c3c78b5781a2ae5dfe3878fb89f0b5dfcbc797932f220aac7c28f032f023bfa7c2c7cf1f0a3d7abc8d7932f223d1cbc08f44af27181c3048f02af231c848ab97910c3e1a3c348941b1ed638ec7bd57918e123ddcbc08f92af1f1c8438f81fd07e617f42e9861f2f055e3677d978b8e123c6abc1d7832f131c4c3838f56af075e0c7a58f5726e25e1e3808f54af071c3cbc197858e123e92bc1d3710e123f0abbfd77f1e8e3e2c9ee870f0e263d7c7c793711efd5dfebbf8f530e1e3ef4bc08f6f26e21c4c7d057818bb63b62bbfc6070d324f7431985d92efe51bc77f577fa8de3bec78b871326e23c1a716cf071e5a4f84716577d8bb617647b95437a766124ca1b577b80da092c0555779850a4b522acc05f05621562827c285209d5dde1d281ce8847185c311825c80cb019427b8422adb310e424985e1083e000420345598c121562b5fc3b50ada5b621aec52b0ad23792162c3d506ba0b12921c7dd0fc21e0490d87d92486489aab2c34d2ac9529e2c983c503dd4db614296bea3b30c84a5351bf8062181c9b6941a8f3f5ddc8df844d23b10b9e03382b326fa1e7c1735777888210e48e453db80564f6abb9c02f01095dc602c808487c70f0c1f153218c2a4c8242dc2551ec919f624c80370cfa216aba9c4c1096e313a107c03d041d58261da85892c120a2ab9accad0cc63612571d73515be12d45715735898612f46ba572dad9a57dab80c7ef08155bbe26084c715ad4c661e29318adb30e4c6f29745104e20bc90d875d1f7e1c141e9568990c23efab40c39305c2197cad28a30ac7b0d3c3f156278782565aae8c38d2c79563e2c185250b3d551eab186d52ba154861cb81c692ff01cc4bf519ba33612b2a79c3bf2e8913ee2c584fa9dc300bc7704f6987723da24b2c35512c94ace2b692b2821f043ca7954ef85ee5a22a72c38301ea195c1b882a4a4670e7491941db8372076aa6ec03d29c953062c696269013162440447d787761f5aa4ec3ab2b1d200621c8800a8470ed4aa3541d8b7a1922a07c3bb198523d61c888f4a7ab06fcb4052e1904e379295ec10702792b6e2f68ada9c270ec470952bb8b0a4af42cf47738a12503a35ed00d089e408a32ad1c708a2409a253c39d0e4d03be1cd81c881cb03bc35592e101ca0d54a89826081cb166c32a92e101de129c25080e501fa040c354859b0ee61cf41d3939f18ca4834a41837506f20dec2bf924125a21af23b9d2e101ca03f4081859b0e7a0e84906813f06ea54843b981692df2009c2e785bd2575194632892c4a5c304f40725211872650728ffc52b15fd29a6b1a8c8081df166c077873c91eb53040e448a982d25272077c0e507420d4c39a813f027a02cc08180ef03665cb4b7c94dd25a108f62b6859e81df0e84072813f06a60f7c1ba9521027a040caf2859b047a05bc63294ef01de5c0211ec51d0742039409f835307be0dd4a90813d02060eb405987350ada08f407442758d9e23d211ed6f901da02cc8ff92d106520844434977081cb09d4344823d1152039433b851d0ada3f542c2859f104a484c53450bf8b0e167c41292132bdd41be07896eea0071ca443a87d91bc93f4e7068a0506fa484213ac59b0caa09d26d5c3b325c109d62cd82750e79367e2c383c11b3d09d613a8dab04c203941d083df094612b26d5c23d0a3a03942b68fd52e8d2b9603d84ac932f03c4a114275847a03942cd85530c364d842349773035205c40b4853904ea16fc451d7290c9109d61fa8ef108624f5211ec0e504ea5dcc8878f0511461aac3428ef5047a3f544cb96e715ca11f2550c3c907112a2e2ab8561095d265e83790d1154242fa2a9c6ab095910a62ca851284eb5dcc0d9816902e206c445480e50aa6228c344910f07425be42148997151616540c6827527aa12aa545c1b302de) (q (ReplayFast.packedGroup 6 0x1c3c3488e6c8bb317647838d391e2e1fcc3808f1a8fe71c7c3ce45d987ea1c842b083870aae153c0fe87071e361b042fd870d1e2d01960328e928ac7218c09f44218e3e4d2a032c5d91076488c11580650fe636b42108d391b961c043868dcf1b761c7c2b192631b6e52446e345d9845601943f98dad084218243908561070e155c2a781fd13a236d41f985fd0d4634e46e585d90e0218cc6e786c125fd274611587f31b5a10844e88dcb0e1a36ec38f87011b9e383c21e8db70f3b18943ce4e0f8e3e4f749318dc693a334e403247f388421fcc4e8844b00b24baa702c7f927d51a3639091211c1e0a6c34649d18fe6488c41d87a70ece1e8494584210c12019438f8e3f1c0a2744bc885fd07e61c842b083870aae153c0fe8e890bb23e3c7d186c10e0e3f0a702cd391c0938fe3f9922310761e9c3b384210c12019469c8e3f2f223a2402c85d70bb23cf47c78fb908ba4f6c231831b1c153a2622e86330d465e5a71fc0651a721fcc911883b0f4e1d9c3d0928b08423816bbe845d0c1218cc70286a31e493816304863300b200c471f84bf01091fce210845d00ca1c7c4e88ebd08421fcc74b80591c0a21043b3937d0e02142c7444e05aefa3812744c71f1eee498c7b74d398e3e27423f9ce9700b21084304806526fa1fcc351812f1a720c8418f8fbd1cbe17640168e818c664f5cbb84d3980b24df42fe83f30e4215841c385570a9e07f469c8fc10d823e2c044875f25b24eb49904d3980b24df438f87011a711fce210805900ca3a043f995169d035e4430f86210e3e3e4c38089d11f1d34e6b608fbc93a30c84b6046398c423e0a210c06504a63ac2045c6950ea501967408eb11d36019411583730aae0dec2ae81fd0be23a1c04586370c3218e421089d10a2238c41f086ff0e3e0dcc1c0819926ed274671889d11a721ba47e649d18dd63f3237fd6151a520d2c680442183fa17c474392a91c621bfc7cb408b83fa17c4743808b1d361c8438f97910ba610847af803108a23ca438f86f71e0601647c9932d0f4e1d9c097808488431084018843f1df63a249db8f130c821bac4e84f139c623c7a744cf411e36185474486411ba651bc7e04e898c8648047e682b30d563f02210c71f08421bdc7bb44219dfe185499687a70ff2016c37484450841022e7408e9b045607f46df85f11d0e36dc04597911d1236d2045cda90c2a019c6d6838506f6186430b8dcf0596371c045833905661e9c70a87f929553a267438e891b9e3bee38f86f69d1336dc6d48339270a10e46db4e878e421c7c1fa96489d0308ac31682609cfb1c842b083870aae153c7bb8f5f07ea1b0273dc5fd0e3e1b5a73bc70f1b9539ce23192a89ce31c04b7e8f549cdb38c47ad412b805604ac0424dd38e421a3c15587ce89331264203450b88ae53c2032c22b0aae1574130822d0a16180431b86170c36146c0328e311f9901967ef8dd300ca0e141bd82cb1e523c0c7c5833905663852032c38506f60b2c0328e6d1e260cec27b8e150cf6353a032c08b06721e9c3fc80651d0a38541598e709c2b1ba46654dd3870a0dec1658f211df639cc7a38f53068213dc70a46ff9ef610fc6e9450b83fa08ac13085f1045a1c8438f97910ba609842ab855d07ea146c37f850b1cee39ec6e78f93087e3dda73dc9db06720d047394e779b523c0c21f8efe8dff0fd421b86410dfe38c478f85570aba0fd428d8fcd0672276e37489da9c630dcc1bd883787be1cea37fcefb1ce63d1c41b8f568a17155c2ae83f50a36274450a86f31eae3c6c19b8e88845b1c7ca33422b8e3e0944115822d0a161bfc9a58e309cdf11642278f629c6338c42ab855d1c83144c37c4e31886e501c9548e31087a3d1438f870f0dee5bec7b94e318e3e3d1c38786f72df63e3a711ce231eae1c3c7e14e238e125e1a70ac2b3199514662fe851890df3ddc41ac7091e891bfe11682511d361c24760450b833a094411584370dfe2114116850b0dfe08ac21b8251108a5e2411646ff845608b421b92a90c23110c2278f5e8a175e147a5422d84aa3ac2115c251048e0954bca92230a163d347858f3104563a043088f83045a501c2358fb32f061dca308c50b04aa5e54123944d1e1508b628582552f2a488c1288f4d048e3c2c798822b1d021c7c1168e3100be39bc04586012f3a3eca116c255048e09442858f312f020fd4bca92231e9a3c2c39083850ac20e1c2ab837b0a9e07f425282cb1f5e183c159822d0c220ce43608fb28c233ebc7b38f9b1e6217dc2fd8fab1f62137434a86af19d908ae0318835066e4df47c1822b2f1e3eba285d79525b2488c12882472f323e1441e928b0a1621bc30493e11c82184403194a926fa388c7a98f4b277e12947a346118e3e155c2ae8e731c2a39f43088e891cee39ec28980670dfe4df430f8e849cef1c842b083870aae153c0fe83f50c4a1b04bc885f70bf639dc74185df1d0d184673e83390c225e2a720d3e10c1239047398e1526b63a2419c938d2f1708b473d82b3094a3a129add407264a39ea720c60929524d6c7ab9407264a3d1a437c2471d25142e12382512f2a5e647c2883d2516142c30086092f425e4a285c24704a25e54bcc92230e3e21bcbc593e11c825e7c96c922326fa5e3438f850b0dfe187c9928f8a8a1713bc28584210e263dfabc6c71f1ea6187c37f84ef0a1e) (ReplayFast.packedGroup 6 0x3d942fb868d0ba61a4430086211da2381a360c3f50e421c7c0fe8f6b1ede17dc31085d2870f088c0fe884715560fd438f81fd1c7e0e1c38687071f723f0c34686f10c4a573a1c3c3f50e4215841c385570a9e07f47ce8fa30bee1c043608fa495571e74032846b280e2aac0ce9289092a399c69a8e93185b0d047604aab80ca3ad47b28dde8bbf109c1fa879d00ca1c841c2871f06f607f47d58f671b7e3d942fb8dff0e8e174c79884951e1618840968faf05960acc66d80a51555109e2138eb11d42019494484930d3a195c1fa879d00ca1c8438f81fd185a18842e985fb0bbe3c5c6cd870d1e0d366e78b846b034650ec72645df8c12124c34e85d7188218cc235883d107620fc9459223100a129471685df09963cf40938e3c884f109c1fa87210e3e07f46df8dc70c42174c2fd8d399b96339e380870d1b9e1fcc6dd4427884e36d424986930cee195c0328c2d8d5e3142213c6930cee195c3ce806503fa010c61684270d5e339c2498c5099cf175c03786930cee0fd41c2837306f6153c6738d39059e389c6cc85591dfd34e609980b32666009c0b381d299cf195c1c28373054a37cc24b8287194d109e3ce84270bf61a4c33b86571e4a1abc79e84931aea11ac6738f2c884f1a4c33b865707ea1e74390871f03fa174c79286af0926109c6ba4c2d8d26195c7b384931e623d9c33b879d0d5e35d42358f9b185a17ec7d88ce789ba3612616c79d1aea19dc032837b03fa1d1c7148f0b24e60acc673477985661de24bdc2231d4d257e3f4977092bb04a402c94c492b33ee438089578fe64482423cf6b0bee20c673d8e7c8de31c84baf468d8e425a5a32cc561268d088e1118ea08c6b01849f543398d565dba111c3ed0f3a0194390871f03fa0ce401d868d0bc2088c2f88493188225744ac84070ba61f9c30086170c3218d462886930cb23f04371883084471a3419c803b0f3a019411185fb0de21daea2c92771b351bc67d8849309c6312a111c68d0bc20ce401d83ed0f3a0194390871f03fa088c3b5849312ba25642038c510cb2174c3f386930c02488c7d788312636187c7858fb30de24e323b5c2230d1a0194249869d18a1088e34685e1067200ec3ce86910446181c4bd863284471a4434685e1067200ec20c879d00ca1c7c0fe849318822574203847b0fd6010c423822304ee4ebc3408fae8d1b0ce43ce80651c7e1a346168d390bca138c621895f1bb23eac4ab876a9bb30194390871f03fa3d942fb8dff0ba618d43354c2d80ca125462584e31f7230b4a2d8fb08d1b38fc19c80650c0e1a3424a8ed118961a8c2718f3c8d1b0ce471f86070f3a34e472e84e30e021f9ca1092d90d221a8c34693251df63be26cdc6070d3a506a69cc0651f723d94705476b8f3a01946ec8f651b863cd402d8031273604bc3b54499806e126219cc0651a72540c20c87210672124c24a8d9b0be237bc4ab866b0d4e5dba4abc5f10f3a0194390871f03fa3ee479a89570ba6187430b8f0f28de3eda4abc95712be11d426e8f9c9bdf0194a81879d1bb23d947dc8dc31e6a179402d8031025e02143b0928b0d9e10226ecc5f10f3a1c846cb8e03006219ac6f586a7025e4fe47034d9b892a124c03295031b36376403295031eca3d3cbbf8faa9bb337bc705870f1bfd366e032950308321e7473b831f0bee3ee474481a508ed0ce669c80651896366c0d286cf1a7201943ce95030e420ce47d886071bb23ee47b285f70cd6382c3488ed09bb3176c303869d0c6620f441d928b25b25b62616c4192edd0ce67aa806512ba1c8438f81fd0be2174c30e86191e2e3f0c19c8c2c9b3701942b9895d0f3a310420c87210e3e155c2ae81fd08ee17c42e986190a2230b43678c4d0776202269cc0651bb2366c6258d3925ed37660328493092a396c7b28dd89b373c4c38f86d708321e7403287210e3e0dcc1c081fd1cc20cb47448225002a010c02485d31b3611ec6ec87770c2e397a789c06506e60e042fb85fb261a396c730849318961b546114f0380b64fa277dc71f24753a2662186d5184139de02694d690df0acc608479d886e21bc954879d1ce3111421c8db48f3b21bc21b92a90f3a36dc2288f5e9cdf3e0c21c8f6690df01941b983811cde21bc73894849cdf1e747508e5588723a9a437c4370f3a4aa4437844d08723dfa437cf5f08823d8a3cece550f3a39dc7448efb1cde069ca03886e9df71e7428c8e769ce34dc47384e89845614647b3479d8f3a08ac72a91411ecd1e7672a843708be4aa438f8f631cf61e747bb4e7b8e121c047a28d391ee539de72a91411b6939c60d181a7065939562278e549cdb07dc35c83410b6a1ea41194e559d6208ae0fe85f11d0d01961158065048a09240fe87470bf63ac475e870f1d3508ae1158ea69c1f00c4a2c47478e421c7c1fa907c8c4f5dfc7a7422b8c4e08ac03282491b7e09146d8871f0e8e1c3c36b8dca8e8f0194124822b0c4e36fc1228db10bf639da313c62700ca0924758462780ca1d1cbc886271c1e1c3c3848e7b1f85383e03287472f22189c1228e711ead1d1e3a38065048a383c71f844b00b646fc3488e311f8d38fe38f93269c1f1d1c7b98f250896181c02d841f0ff61fe43b48841010e543c8ab802d1be63dac72a89d1864e218a3a3c065048a1d1c3878f448e8f0194122844b0c0e016c3a386072836)))) (q (q (ReplayFast.packedGroup 6 0x376487f4e358872459a6ecc4370b8a16f432483f31b5d374e14190609b5f110c21c91c094871714a0e49eb88724712474d7610892117c22a91b6911310ec223900e8acb37642b2476b88a6406a2b2c3f507e615948068439203115961fa83f3088a11448da4275aa2a54e2033d44121d5019600a85cb0b7a0fd41f98e3500ca09d403385650b4615f433588ef08f2241c32e90f5092a12fc8238889026650122b2c0151c6a019413a8067091f14dc966406780ce23a42be848f07ea3a9c52192cc891f019c2e585c507ea0fdc1fc85910aca5dbc255868f058e374c74942759d8e38d42de83f70b9e0fe436b912d04ea15f471e4065802a16f42e78065091e15f413a8f58891f1b7c032c065002a38d439b876b1b5e123a3b5c0151c6a019452183f507e611dc355876a891f290c03383f507ee0fe447489eb0afa50441da8565125216042c795ef142a123c44186e90f22444cb2591089b5f19dc3b5c5911b5d019603383f507ee0fcc2ab80651d423b1c7538e8f095200f435586a91d621dac75a4e3d8b22159271ac1bb0b7a173c13a86d71d75019e1fa80671c7a38d421c8ea49c7b0fd472a4e359c6a019c1fb83f91c1216842d185649c130fd4704406787ea0fcc75090fd21de3a7c2208a4321e1005600a84370b8a16f471f80670c913826226843921fd019e00a8e3f1c6a0fd41f98e3d0d221aac356806708a237bc21c91031fce433c88285e104aa42c401e82851c125de2033ce3f07ea0fcc87790cd21ee43d4222860d0c9e3f9412790bd00ce0acc9e3937c9c7f0fd41f98e3f21de110c8794e3f8872113c8804e3d9c52005271ac3f507e643f421c910a9c5310dc2e285bd0c85376622d83f507e63762704cf61275d376622684412015286650c9056938307e40fd874e91670b6c95744e187ea0fcc0528478891f17142e786f4802b123c27088b3002a0fcc4e08a3d1d4243f474f8a438b46168492048bf87ea0fdc2cc88be938316f42e786d707e61b3c87c48b3802a14742bd88b31c124b8245fc107095522ce00a857b117e209c45948bfa43638a2270cdef09c22892459c51d1bc9138624784e1104e217c45980150a6a1b3c00a851d0af60fd41f98de5117e290c23d862d0dd21c52459c537002b0fd41f98479014a173c2de86d707e6005445988ad0d9e37bc87c48b3802a173c2de86d7073e0fcc367954f10ea0f64502812d22de37648bd4015802a070c01180e307e622cc51280c91bde410a45fd673014a22fc00289c09c5b125c87a4e29a44e1b3c5124e27897612f405288c69c1f149451584bd014a22da704c39f0f02486c703d22d1409223e44784bd125d37be24a84931bbd28669338db889c31e0490d905709c6489a247c48f0b7a173c1f98a110dae1b3ca3084e12221136e364814f27dd123e2478a1109de17142de85cf0dae1bd436786e92255123e28e8a0b1bde15ec0db8a150a6628642cf88270f02486c82b8a05244e36e424787ab09b628426f7c589142a14cc2c28a189bbf3d746dc4dd989ba137c9f7440b89c6102a6e7c5e326d9047622e85db0062101c3f48dce810304740404dcf80aa049422e80849557015c55545b380b600bc2d94d9b8bba18ca555c02f010d25eeb94895292bf01649ed87e9093125761d2953e92b30e7432f856d0e51028624a80a092af1abc1518c9e8933178424c48478bce0a0c25894b08d831b04886844321fd20c6418909709ea4422418c4f309e242723cec4e12106137484444e189c2137c87c46f18bc65de2360c45908824402346c5dd1db1189e32996650cd517ee62e8631188d176601e84088baf0e7c9258db88a7b0acc67643878b361ce2115c46f2551022e02c812f0115088ea7c806592f6088c03292888447088c4bd822b070e1e742fd869d0bae14f47928eff0ab20164713919f094a3dba29ec2230f3a0e1c4bd822b0bf61a74707928b107a14f477c85d91c1117ee7b38f311e1600c42f08493025e0ade4af8406844725ec11583870f3a088c7b58fab0062176c15b8f0f1e6a177e304812f0d463a0215bc22303fa1c7c390897b07ea0adc7db86210ba617ec7dc83871ed600c41158fab0f3a01943d68f351c6a04bc02a80850ec24a2c7328e5d1f3a396c0d28626856f088c4bd822b1f560e1c032838506f619dc34b82b71e1e366479a86af059e04bc0848a8e856f088c7b5897b04563eac2ed83870f3a01648cf8f348447177c4bd822b07ea0e1c3ce80650e3e07f47b285f70d1a1bc4ae787470c42088c24a8dff1c0e37ac6f385db056d088e0fe897b0bee08ac11188311ecd177e4bd8065070a0dec0fe85df1ed61b042fb86770e8e3c941658eff0566304a2efc5df12f608ac1fa83870f3a1c7c0fe8031108e3eac2fb868d0de2573c6ec87471e6218043108f0b1f5e0acc4ae4847870e00c403f897b0456177c23f879d0bb64b3c3f3928b244620f44ab868d108e1a44b87495792f60e1c4ac8f0f0c12016411886eb12ad25664bd81fd0e8e17ec4ac45df8f3a01946204387844607f41c385f104563d7c2ef8aab1f0e124cbb787210e3e185c2e98a350d563e5a555c22304561a343568f968bbf088c1c3822b1e521a44350868d1f0d0e1e11183871d4d109e2b0855725e90e1e03284270bbe0e1c6e18db51eca1a344238d970d22180c768484787ea0194390871f03fa) (q (ReplayFast.packedGroup 6 0x1ebe477890f002a0fd43d787de921f01944f18569114e24d2483c8a70dd6247a47dc5852b99238645388e091df00741da806513c6229c50f851d0a6a5d1445b962911c31ba449d48d789ee43fa466c2df146122b61c89564914f00541fa83f70b3212a2447c6e92845007600e89f5114e24941e0806513c615a400e801507ea14ac434971b2e8a03b40bb86e10dd2223a453c01d1eaa27e403289e30ad2147c6f28825242638044e5488fa7ee27e236ec6cf0ae620222e7c3b50b0a15b47b045c5872619d22ded6290cea0ad495d458187225d92270c0ed115900762e784e10b7a007403289e3002a0fd41fb85ad095212b42ca80ed1ca616044a28907148e1f7c2b79217104a563a2c0c4e10b7a00541fa85ad1ca616f41fa8015095a042407683f7095216042e78f5b11ae4e9c3ef45bd803a01942e285bc8b9f007403285c589c20f142e245cb8b0a3afa2e2c3a30e720f920f0c3c324e5008e8fd915b0566461a00ec5c5003a173c36e86f7253e078401185bd8b8a172c36e85cf0b7a25bc00e929f111e01944f18015114e22b44c7899d117f14acb1a48a7803a171436e929f0b9e1bdc00a906520ea41e483382b30dd6263a36ec4e1002a171400e83c324e64e9427082e7874657e2011c4e1074600542e28023078609acafc9036804717142e786f7003a4a7c01181e1878a387490688c70dba26e4270869104ee0f2c00a83f523c247ec8ad82e7230d008e270801507ea008c2d68e52804701944f1858507ea22dc01188e1119a5704441879103c23da40bb88fb0b2a5db2011c8b7002a0fd41fb84a90b2a231c13d806513c600541fb83f5095216544638585114e223c1cf80230e6221f490d89190e52039432b80a3014a290c35748b781da00541fa84ac915b430c85d48a787ce0d4c36e89b92259226606e829e911f01942b689e291031ce4a2e48238a4a58aa3dcc10905990fce1fa83f30c8202a423d44e180ca278c27088a72c3e171400e83f7002a466c07683f50952165408488bf1eba557c4948a150a4a21a2396c0e92911138600a83f507ee12a483484ad0b321ee408484e1122624ec525890e89c30fd400a84ad01da138428e872c8f730fd400a84ad01da0fdc254859909c2147403289e3111e1cb603289e30ada5d0a270c3f307ea11e403289e3002a0fdcb0f84a920d212b42cc80ed09c2223c707974287f3088c76f8ed709ba3bba162c3851045046693092c4802b005403289e280470efc1dd898e802b005445f867700460464505892f0aca0f0428e95292575046639680230d12161433b83f50ad612d4494955f2bde4aec441851d0f221f640f281e301da05dc850958f1429008e00a872d0cee1a2408c892f122615ac1df80232575046600a86770782008cb0f92ba8047147427040158b0a1cb433b83f5003a0fdc0118015115a15ac3448899077e1ccc44187d9058a046425585952b1e22da162c6770b0a005439688ad0d1222641df873311061f642b58de5114e0fd41f983f90a3a11e472f8e0e802b1614396867707ea0fdc25e868913360efc3998881110622143dc87910eba04c44478599095603b400a89ef05b20b1200ac4bd0e5a1a244cd86770b0a0efc39988830f2204c44478599114e0fd41f98015074a0f140f78f6707ca1aac0cd847a802b12f400a88ee914f229c25e84c314153dfe2a4851a9ef70894150462f850a18ba7b1d6c72bdd38fe24a8493208d38261ab8f6693b70ec41ea472d80ca1cb2463c6eb13b5208e11182a08e5b278cb0f85c50b961a3c411872d0a3a19dc1fa83f7118e042425585810e7238241e1928f217e3d6a713c0a5027938264f1961f0b3e209490992bb2bde5b6a51ac7392a7d28ae1cd828703912896111838506e60a8250fc3f507e63d8a411c3f507ee166408b84aa8e5b19dc2e585c50d1e287c949806513c60fd41f9872d11061e443ec88231c4e11e2411c06513c616141fa83f9125e0f040f18177085228ac51285691c111cb603289e307f2161439695ef0dc24d5c411893a943f01944f18565143e12ec50548c79c7e231c25e8a349ecf0e941ef4f6388f217142de83f507e611dc05486449c7f12ec71f4f6187264b0a46bc01511ad2b8e57184bb2ddd3d7e96083d29ebb14e42b24f5b802a233248cc8cd249e24627acd557104d3d5e37591209eab0fd42cb818b2ed93d4e12a86489e9f15d4369923e9e9b5d9c0e34f4b8c5a1c72789d59b101e13a275dcebb232240121b0c34f0da20e4c93a958910ee0d8478c4a3d8da243624f1c9e3147a17142de85cf0dae3c4a7a3c6d1223d3c9e3ce90869e3f4984af74f17a462597274fc3b51d3d3c4e37b86cf24dd3c2e1a0919c9d774004225845723193a9621f8fea9d3f0e34b2a965a8e831d047934e818dd2497c7084e7d86a60f9a73dc3932b5939961cc92472ac5398627b90a69cbf165cb824e5b814a06ca72ad249038d26e636789b89c7f131c4564e3d877e4aea4dcc6d1137138d61da97449c53209c90d95629c13147c2cf4dd984aa08926d7d261152127ae418909881d70f14075479f87864bf22b2c56508820fcc70483f521dd15962b283f507e6376471e8daf049e38d471f91511c521e7c3488daf0d561ab44f593c92385393614194b49c7f10e471e4e299c7e38a48864e3f9c7a10f41f990f09c7b0fd487f4dd987ea) (ReplayFast.packedGroup 6 0x1a8424b812f194e2a6c7da86ae884f0b1c1fc82c50446109c6e18d97092e16d4601897d0bf21d1c12e44278d46117409784268b6b1a8c1fc8223025a109c22e8d3887f3088c2da83f91dcd16d614282831c05109e4ab8fb515310b1e16287210bea19ca162c223070a0dcc14f831b058907d604581f51d6108b62df866a83eb08b47638223070a0dcc3518ea1089e0b1c0fa86a914361eec213838506f6189c2da8659059218a412593a48b6b005401f83810aba02cca34442780de109a0faceb90bc2180c22786a30e4202846cd883d254e0af413b86730be607d4a3b8a8a83eb176c01e81f51c150b1e00a8ec7011608b4750844f0e42158438f85570b6a17543028dc70d5220e46fa8dcb058e339c25546058446369401e85db0e424f7441e928b254e176415e820d04ee19cc2f986d31b95175611685d51d4117861118e8e8bab04bc763808b0b6a113c35187210baa2b7c2f08df5058e04f22f0c1ff0ac2155c25484af0e8e03b408385f317c63af4380827a8bab04bc22786a91d7237749ee45b584460974749844f0bb61a8c111838506f6312435482cb18220acc7758dc7007a177a116cea10116088c11685b50bfe175400a85e10d3e088c390871f0926113c6ba8339140e1abc77785d30c3e1c0477945e1802a088c1c2837305421c8438f8ee3050a124c3508c99194e25f421c86af0c72174a2eac01504460e141b982a10e421c7c30085d30baa3b8c142849312f917562278493140d16d6045822d04460e141b982a10baa16d43028609089e124c64c82851de63bec76545d58d92088c1c283730542022c1a3855706f63b8c14284930d4232646538439089a1abc38e8f830cee129442e921d242657bc5d045b5889e1a7c2f083390926088ca59803b0646392219cc69f0bc200f4142964e845b088c7738fab0d4600f42f4844f045a0ce4a0d883d254e26a410643398c0a18248908efb1e1d08b600a8fab04461c8438f85ff1f7208b430086090ba607fc787422d84463b9c2f4803d283620f40fad28b254e1764369820c8117005476382230e420e1438f8373011607fc30e824d1df6174c325896b26ce17542f786ab054208b44bf81f506723ad41118e8f050a300219cc2230b6a3b5c7b582850cf24da419c84971be519e62b085571b6a04bcaeb8a7a8b6b114422685b51f3a069c6e145b58926368419cc22306e6153c0d0936903ae0ce414283f9850e378a19cc22307020dcc1988b2519424be463b41f584463b3c79c8f351e4a3cf47a081f5007a193c24983eb0c161ae440e87ef2766102c2288e4f034236b2116cec70116093432586ab1515022e7638721070a0dec19c808b0c36129435592988117186c2da808b274625ac9b3822d1e5a3cd47928f3d0926113426e8d70845b0e141bd82cb0c3619242ea822306e60a8432586910ac24e8c0fb806f23364da411683f91f6e241c7b7849318050fe61fc8f0f1dfe379c226867c87f30acc608852d182908b61118fa11dbe3c1c7d18dfb056604b442341f7870a0dec165822306e60a843e781f7045a11342288dba845b3004116828510de3c3a116c2231d960fe41598cdc83ef088c1c283730542371c7d0890708b63002045c5b504460e141b9855706f6153c12b88ef05960a840fb808b1b8e3e847db890708b61a844bb8913193d022e111822d1dbe3c1c6dd808b1f3908b6111869b045a36a46d28dc305660a146378969122508b6111845b025e08b47878ee704630acc307805929865dca116c69b045a3a1c2f7863d2d561f3a116c22312ee265414282b31d9507de12b82231e5a3be47678f391b5a3cd4307805908b600bc32785e3298e387c03a9269045a21147a086eb03ee08c44e787a10dc620ca116c5570aba08b428a45b5870a0dec3f988e105963a5c9b089191d2619e42da8ec08cf34d8473345b583ea3ae43098063068208c43d482b3131a262c74386e30baa18f42da8679199d24661118eeb1d963bcc73482b30d360d044c58ccf122718f474348e18fe60dec9b0861b04460e141b993a312d64d9c32490370542175448988e11dd63b2c7738ef31cd23b5c77782b30c1e193c03183eb1cd923864708f1b1e1e3bfc14284930dd63212470c919185a3a144708e82923330345fe82b3120d244e1118ef91e6a3b3c79c8f411e4a3cf40fb860f0c9e124c01e83eb0d72207436797008f9f088c77f8f6b1b6a3b5c7b7808b850a022a19ccec7121e0ce412b8ea70e4215842ab84a9287a185c2f7868f1ce20aac3e78e92921f0ce4325490784463bac1428fb691df1ab47d348e185660a145fc48c7823e0fda45bc6712ace3af235fc3b3072215bc0e4878120721afa453cf23243204c2323c015054a0a84059929a8acb0df41b7832887ef0a0c4a443f5802a03649dd43f3802a191c004406580ca125c249905a80cb418424a91c2803b05bcadd401580ca278c00a801d0a3a15942958a10803b0fd41f9801c87eb007445b806513c60fd41fb86eb13aa16541ae94c11049007600e83b500ca278c45389350ad2241cba248b7802a019445388b71eba24a245bc8c707e722dc13d4015802a0fd425680ed07e64a841f9801507ee41a400e83b500ca278c470890f0f5f1494ba243f3802a1ebc1fb906907e625823d7c7af0f22220c477806513c615a42c2801d002a0fdc83495cd1471))) (q (ReplayFast.packedGroup 6 0x1d740e487df023e0f523dac7b51869255e15a95ee8f6b278c56680a30f6a278c09f8acc9103041ca14486f878e04140f547b592ae2f3c43788811a661ed416c82d3159a037464647b5931e35446a2856b110234cc1d88957179e1ed456680dd191a0e3c2c28a3125861f6c25a92131a7a1ccc4fc81070cee12b23dac98f11021ed46994957931e35444f78957159927be4408d33131e354406e8c8d1a8a27bc169856b076627d6331891e93df333c4f18acd131e35446a2856b0b0e12d469e810913de167c28e89f9139627d24fcc98f1aa210944facd4f0a3e352a4f7c109131e35442c388811a660ecc41292130e6619dcb9594fc93c7263c4ab8d5091470f1c45149d58a5a0ff42b884ec9397428425689b982ee19dc40f49a9871a58f24cec2d325c5263e4c78d4a933714b41fe90f0931f15f4b058cff2ac655bc6a7886b110234cc4b0c3b52ca522061d28881179e352c6a28571078225846a8857d03a6053cab786cf1012353a4b0c59b12c126362f6928c92ef56c43e9496f8a561ea24b0c73907ce0d4c6a58cff0da65a824abc4bd1a89252689a8826910327944408929874a15f47f0892903a525162c187a89277134c0c78514926b565c497d2090b0124a6a5388371c8924962c38996923f0e4cad283d492030e44063890101dd24662c285690eaa558a489c4250851243e41292132c4d241e1c88f4c91df053c3c090568f6b0b641e587b491c31cec2d448b782125a42451c59326de00540f7486fa526333a42ec0a30365211e2ba815b1e2504ae228812a9087186436183069073027c04a8026856f00c422882b6906f02cc0238014906b4874419c36b03a91fce16f8f8d2c491fbe1358dc124e51fa630b94248f9f017c9be45d98bd2137c2ec436980aa0da2310d3e1262e546a040c6530c420c1a015c055005602023ddd079024a3fc23d4c5690b3d058e82b8163140916d61c08373044616d200ac015243d1dde00a93188ecb00547624683802a1a0a3a3c0152e291c8600a97088e03005493e46e7802a4b42371c0152e491a2e00a935e8d030054a5d45b1802a16c233ec015255919e600a868a8cb300543404639802a37b230fc01527cd044e00a81128217005408545d3802a376a2b0c0152b9d064600a81908aaf0054adb4427802a39621fcc015265d0c1e00a85d2804f005401342c588a24eca12fc05702821d9455541f7824a4c020fac0431bb107760ee950c8117022c0fb842704be07d43f98307058a158422782c510690c1e0fa87f31c4507d697f862d03ea4dc438f8e2328921bda12fc61f03ee18b4045822304b6097c045861f0aae0dec7498e9b243a0c1c5c58883078216343c894c903c50c1e045861f04be155c1bd8e931d36487496b8e111715097e04581f70c3e18b4111830704be03b41bd8e931d364b5c13d8ec12d0e2e2a1c2c56d20050c1e04581f70c3e109c3168223070a1c7c1b9838104b6068c1948c21060e1b642f982a118024da41fc461f9d8e022c0fb84270c3e18e497f863903ee18b4045822304c63b1c213837306f60f7c39e8c37076a14cc6218c452b722a4231ccec70116109c0fb822306e60e0431c81a3065222da31cc61f08863a9a313c5732a8d187e313807b0702141c316865903fe1d1c31c85f504460dcc195861f116d19660ff87470be6189c31cc6af1c61189e94886891c61187e2b08709089e3d122b0c44f1eed137609380f68953498470844218aae15742108e40884f07dc0458ead0e263a6a18bc31718ee197463f43178cc6197c68d41f79d62022c76382230e420e1438f83730952187ca9d81f71c621ab415084dd084e0c5c2b083072716189c31c84511e8a0c147b9463998021b441428fb88c4f088c76b8ee708a2124c620456184460e141b982a118422fec22884450ac20a1476b93a31db515867b593a31f0d109e31384271b59137600a97292691109e6108451088a3c949d18f28862f088c6d88da5084e0c5c6e541f79d8e022c1b9837b0ac207dc31e883683ef1c7c30f953b0ac217bc2f5864b0d5607dc7968f3d0c4e3c946d684dd08b6343a0fbd76f251207da2b0c01504461c8438f85608c3f005411187210e3e0dcc1c097510ac3158474385d30c3a187c12c864a8c3f18dc48745618b8e228a254ceb11d8e022c1bd837307be187c763808b06f60dcc1ef873b0ac21aac2ab84a91d8e1cf4299942e8c4f088c7908ecf060a3cf230fc5570a9e169439e43078446187c7698eef060e392230fd2fb060a0c2472846118bd617821fcc22307f23b3c6f582891e69181630e824f27511786356866c8b6b0ca436c412b9cf21fa409542c780b25dca162c71f2e21022e0458e9683eb1844737408b83ea50c40fa82c501163b1c11182c70b6a1784302913f1dc63b9c6d28edb025e016c421802928851816111860525fe300412e861f107a20ec95392d91056000401793eb1b6d187e351868d1b361b9c77d8f928c0b3eac6df8f83025e178c2d9c4450b65178616287210bea19b4354976e8b6b0b1411187210b6a17d418d866d0d221aa42f08da51db6378c3bb8eea8bc30a0c6ff8d971bee175609793748b6b088c213812f0b6a3b9c7d58f870d464dd22dac42707f2012c11182850d423b8c76d805b2885109e1118da5050a370a163c08b03ea53fc16382c507f2109c7d58dbf1bfe) (q (ReplayFast.packedGroup 6 0x371e1a789b6993f0a9c5c54c158af60e440fe83d31822175c47a87dd050e199460a49ab869e0d344d548ef876a15ec5c59426854f0a9c4c196f906d658bc50088f103fa23ba153c2a713065be41b583a713ae5be41d385330b1e171c2df80130ba207f401086f72ade152c36b851501d20cbc0ca813e91df15ec1c883d511de509a153c8f12df20dac1d383cb193e0a9a6e1c20104063adc75c8388854f07f41534dc1817e3d226dfc6650f1925364a689471b770e9c4dd4db7840607f49e24c9f83fe080405395c903690a9e2bd82a7051623be36487dd11de0cba513c10725d1275e347973a9377080c0fe832b09b60ca249ac3b51269260e2e885c70dea23c41c8820303fa0ed44eb85810fb61f7490987812436565c6089057140a493c364814f13760cc41d38a27019e260a4ebc3b503fa0d344eb86e92b2e582464f887d12e21e0485b8283140936d63ed921724263032478c8f111b936a62b986cf0a465a22478c34d11e134e62b68393069e3c5c93a4c49a50a563a478c3af11e130b66da8970980330048238bfb97f6312481e4c11a7960f4a3c7c17d0f1d30363ef95012bdd26164c282d3134128061d983af123523c6b7a88f08c2307fc10083c70c21277e1c6838f12d927162c28732930f15b4a13488bab3637e44b6468f83fe0804acc42898ade58d20dac1b51a72224c17088c2836b227c50082e312e5029e053896913220b844d340a7814e25cc16d8986814f0b4c16b8a008047008c1a981fd014e0dac9bd802380462544053802307860f144a58909128e25340dc858d073a0a22011c0a70786008c4c5897111162e2c2e385bf03fe17440fe86d90d1e0f6cb5a868f0e6e277c4be886b242e04c40da889c8d1f0e740ff81fd231245746db82b31e3e1c92011cb8b014e0f0c2e385bf0ba21bdc36c802313120d2c37591b107b647f2011c5bf0ba21a3c36c8b8b014e17442e386f703fe1bac8fe802307b61aacb35468f9716029c1e185cd0b8e16fc2e8868f0dee1b642e685bf0cda27144b489a70cbe3d5a4e2c1ff0dd6008a4bec56d094d222e5c580a707860f1448589111116246c2e385bf0ba21bdc36c86eb230d222e16a888b036b028c0da48d1850a1ca23c3c7872a691cb629597448bc31b444d543dd8da20dce37589aa8513099c3eb40a78b7e174405382890db20dcc5c581fd1dde3cf414297391f710dce14485bf0ba2029c36c85cd182a3cf47e383730e6e19b44c386a11f710dce144896d130a15b42c2927510d6484ca9c89708513029c1b980e186a65be2053c72d014e25f41d283a107ba23442f08357171616fc2e886d90cae171c00981fd00420a2407080a50c921ad432f896692fb23442f0820104060e240fe8e8d050a3a52468c0a706ae251a053c5e107be029c46889870cba25f24d8c6930e6523461d0896d074a23449b98985249e21ac90995c112e1029e1ef872d0bc216fc2e881fd07160e841d280a7119e25342bd86d9181a493c6088288814f197c2e8966b2a7626c42e385bf002607f401089c50c860a2405380e093631744b35953b002607f4010864126e626c446c86d10512028c07049b183fa15ec61689bd136214bc2c28bfb0b3e4a1c5024c2d802607f40108ce701c20a246d480c7185936d632f89e4851336d41448287226d36d6828828520a91cb62f0872d1b6a0e840da8c0d0b7e17440fe86d9128e36de8c48285228536d61f2872d8bc20804101872d071207f47468e95050a06d44a3472d874a1cb41ee9729074a0e841c588cf129a22442bd813f249e304605f887507b20722308c1050591178607a92570bc21842395c44f296518461d283a10b7e17440fe872b0c22233c4a689470db21b446da4611874a0e841ab85cd03fe004c10085d103fa0084b3583e7182254ec30880e10266435487390b32182447c1649073060a0ac44c44db5a1b2393485a472b836a0e941d0838b1122233c4a6857b1b6a1e2443b86d10e5536d62bd8a8ba73207222f0c0f524ae17841d2872d8026008439641b583fe07f40da45e18bc22a2a608c5cd1b692a2e1d283a10026008408d80e1151630422f0c5e1074a004c010811b01c236dcb3583dd025a41326dbc3a50026008408d80e10742173412b8db587ce18442e881fd208e439c8598c012a7625b4182911e8bc343542f083dd21b917861d280130042046c07085e1151640fa6d8c20104060e8c9cf975b0711271636889c49b5b1b444de4da98da2226a6d2c94d02b6233a6d1c3a3002608040fe8021294536861a48ca69b2f17342df83ab1aeb19ac9cf4d3985be0b944c34ce781465ca2653c6652ad9327e2c495cb0cca21f263fcc7f088a11448494c7f9fb610e47ec4c6f8e9e586a624c285207d30b681e83052081308638290ec97171b445c54c158da225b2608c94d0b7e174436c86d120913036368894c8bc317342df966b0bc20f9a600cbfb21660a0c86a4bfb85120a1c85649b393661b545104b8b8d9e26da545c947018e233a525c09d04260962523c6eb1595290e0388079280928e607a86571bc1287e94481e09437001456e4a15800a2a323acc88920150b3e1678759021528460be834b0dde0ee4914478f8a461e3a505cda303c5281e2bc80c911e927e62b987aa93df43ac871870721c9278e1d882d32d95263e1d9839110fa220c44287810f22) (ReplayFast.packedGroup 6 0x193c34b8603089e176c1f584c92db2516473584030fea001c01d90b70d96422ca81912a8993193c3f387eb25b22134402841b0cfe13241df856d0f5d218638990ea906715b4368886124e907ae0f681eb0a9220ca44bd56315fd22260df855729c9210e1c892c28f1f0d3c0ef41cd839a4e423b2cc65293916d638f85b48e4b0ee43c7468f82b63d3a205c03b0815199e2248888843318fc10c42038406210a322c0bf147118d62cb893a8b9b110c31a420f8bd2083a29dc7b516ad07d62f881f4851b0e54146431582e20c521bfc6590ec90cae1bf945e861f0e7477e421986aa0862181c5eb15b5088e111830e85ff0d54333422d876623320efcf5f0b3d038635683db2cd500860ef822d00420e8c9cf820103fa0a7c17f80dd01c217342df866b0cae07fc18189891332262c1cc85770e5221ac90b921306564324a2e89112cb237c2195c7372b822682181c1ff0e4a0f14b4a83030d52138460a4303a1920ac483d42ff85fe03861d180e085ff08040fe83a3053e02fc9cf86570b7e07fc2e88ddf11a623641cc8da3193e23ac2bb872910d6485c36886d905fe23f439a88c9077a161c0f282b121890bfe39b912c8043077c10081fd00424e7c151920b075602fc32282ff055e238a17fc645017e23c4157c57b055b571c5024021845a077c195802106d60eb410081fd053e02fc32b82ad055e26641c985770e5221dc3ae83d3068e0d3cb7c8988855f0b6445583930aee1ca443b875d07a60d1c1a796f911350ab610081fd1132377c47840218cae08040fe82af05fe226401088f1054e15e415689a11bbe199405f8827053e0e9c3228d392b1e2444b17899e855b08040fe889905590bfe32b82af05fe1c941d582ac85ff080c10080f5133214ec44e83890756234a157c2af05fe269c4dd889685ff0b6416d88c2855f07f41008899193e23c41d38645055e0b6c34789e4855f07f4100889911e21a3c4c542ad876223c41c881b70cae07fc0fe8db90bae21ac43a834707b236ec82b864505fe0c0c3be82ad055e44cc3549130804307f41008899054e004c00d80250042266451683b11dca256c1a38ce6913b225c448c0c91bbd14ee04583b50a760e4c2bb8729129621dc320875d2e4259aa29dc2d911220e4c2bb86410e5259ac43b83471e310cae11681df0a760caa392c65701ea495c0ff8e931d8e0acc3548dc28a770a7405f89910cae377c47189ed01ba15dc44f88cf10d6254c29d834706aa271cb5489ac8a77254c4bd80a90972279a195c1df040207f414f81df0756238c1d389ad2ce627c2116c1df065614ec39281ff002608040fe822d273e0a8c1b583ab26660b22116c89f03fe08040fe8657045a27b42bb889d053e549c467886b242e484c6068f6d1241233e10181fd0e521c8c1cc86c91f9626b244ec57707160eac394966d11c508b62e6822c8a77077c0ff853a8e4b07f410088990c22238c49081ff03fa199443e878d181914ee0f089bd144a17342df86890cd50cae0ef81ff03fa0cac308853b076a1c941a38ce7121225346df923518191c961c881fd07a619943ee453b83fa080444c861103fe233c4648ce706aa0d1c46c838d103d0cae0fe832b0a7623c41c88725068e329c44e82e513c91c962e385bf03fe07f439282e52d6a2242392c5c70b7e07fc0fe96b512cd1a3e1c88da08a7707f41009527053e0dac347432b87260caa1e6c3552df10cae1d5939f0b9a16fc33583ab273e0cac1e683472df226aa1e6c1ff103d0cae32b832b076a0f341e9853b24221f721e6c1ff04020ed41e987db0fba484c90d87330cee0b2c1e3892b0aee5ab2195c657068e0f34485872510fa486c195490b8b0a1624485893d2c2624da485c2011ed91c960ff82010e6619dc16583c7069a246a195c20303fa1c94b5686c90aee0cac4d94899875622620efc1df128d207e6da965c83bf207c0ef8c2c9127255c3ef41df804625cc1aa897113be25b4ab287db2426224c01189732aca1f6c909921705e20ebc40f890b03be25a2485c1ff0c222e2a449c02312e6224cb9d81b513020f1cad3890a985b171c2e886f727ea25c240fc02312e60d344b8466d8cda44a41b5873b193e008a336c81f0e7619b240fc5cd0b8e4cda336c36b0b9a16fc6ba81ff219207f485c90dd0b9a16fc2e8866d004606d405391230c2230b4142890b103e0d04931912e993f17342df8d7481a300d406892d4982b41d41599064971730344854a218a6e16aa500cdb10045077e37581de93af570c3ed412187220ecc2c383d502424c8a4dec3c31b6126ee17282dd132126de0728004930714c496649818236275a46ec6eb11b924c62998eec9207234c33d8902922b066c0d385148d4b1a94af746458c8a26b2477cdbb13760e844b94645854e19144de89b7111714acb5f464591e22e2c1a78391076a3042153c983054e23c4322888b068e0e442df85d10dae23bc2bd83d30fba1e040e3814f1b6e260470c8a2091df260c15383472dea222e1d6962f140119161a38b8b0722191460883ad076658bc498464587223044b3983ad076658bc48a42a7854e222c4c185330b7e174436c85c70b7e07fc0fe96b50c8a1932445c2a7130623c41da88ef182a327c91393ef10ea0f6450280bf1b8e59cc6e5888b1b4a339c44d4dcb840207f414f836b2c5e1a3c4c48e131229)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c884940b00c5019e3038d9b088e019a105c02b2236034485b908b00721bc43cd87670d3e00d4863836904164dd422f909d2212391c88942e981a242dc01a90c70056446c845803904560ad48938623055617d420a800d253d08ae1158ff102460ba4890831b20961a8c46342e98d3e0ade3788285096108ae01a90c7008a0adc825831b04564484884869f0de20a143cc940b0f7e44ac174811b2ef6100a15bc8c70d3e504c890422b86364484378879525b21732068c02b2236422c0688001006600b48258ff10456091c03692891eca4e9488491210c46449c71792a910a610dc70240d18056446c0688ff1056e091c0369289274a44243118061224e4aa421b93eb1f8a1fdc825884f1eca38bc89042b781a23fc4015911b0457431c9f087a70ff214642e6910881a300ac88d8621218e4aa406891092512118c12281f790c2444a068d2a9086e546c3af92d900aa4faa015d08b01a241e486d81f7221200ac86380350b6642da015d4951fe2048c016805529be16cc02590b720960a0c057802b01ee0aac6cc824d21d639fc3cb951a80571dc43b1802a83ef034483c806121b617bc8458127056e185c20f81f70456431c01a8f53216d08ae2f7822a83ef422c86d80d120f20184093841f056e185c7f8802d088a4e5c86383f708de3c0c0fb87610b5e06a495385de88df0934a6643f781a204f47f890db07ee444a20fc419086e11cc2378ff1222600b49cb90c701061d843af92a725b2107c20e85af1062177e03b92b7256243aca5690b6856f0344a32422b849e52fa0fbc44503ed034684580d100e201a403a8073213a3fc488490c7010242dc01687490455034606890b7056e08ae1159112856f034485b85b3056e44222d9c46525510ade06890b7056e3fc495890c7211600b402c8449270d0ade23992a881a317bc068911308de103a068d08b0102431c06890db056e0fdc7f8824f008a02aa1fbc51d00fe04bc22d8a85049a06ca15bc51d2116436c01c843708e611947f89109025e4fe489387ad049a480a068d0db0072034421b847308ca3fc409f910900b6373c117c7f122410346068911321b608bc7f8824f021225fa117c11b007201fc22d813f01120c6c3b09121254e1bc2068c11b21b611bc9c18ff1027e012c18d94df224244242f182850b65020601a90da80cf444c9b880638e1e44aa01ac035221208bc7f8806321f6525488d86a300ce41e425291270566020408d813307ee412a040c06321f608bc7f880352212019c83c84a5224e525488d804508ce01bc10282290faa1cac22c911280cf08bc7f880352212018c87d949522361a8c23382b127c2231c09387a320961efc18d82e9050a4482031c08120f200d4884811f010241e41178ff1006a4424307869b00c60284825803f026651dc88d846d00cd018e34d80d1010241e401a9109045e3fc421b844f089a446c889861b0ee64274031875304ee0a0c9b4904a81a3020483c822f1fe2046c096904b007e0344a6e4231894a4422068c08120f200d488487952446034408fc4a5224d03461178ff10fce4df422680632226067484e4081824e08bc7f880d1209600fc02f82b1006a44240378ecd2236186c236811f04620af43ca87990ede1efc26e82e9015a1a443509121004217aca6a808129de009a118c035221208bc7f8846d0c360a147199120823f00d4884822f1fe211b4037861b00be03b4893919b0d36121c3a98277050a44842f5866f0d5a44ba068c5e90506047c057849501a108be11790fb08a2177c88d822f21f617a402c812f04620adc3a29127092609dc9e191208bbf08bc87d85e9005e115c2ef422f80b200d4884822f22361824353937d27c2449c3d0c4a520f11a9e01787a124464a9c3d794fb0de210dc825831b224108be0178059006a442423286a70f9e41e415883690ec21d7c95392230de208bc89085af063652c482547cf806a44242528231224d1a9e01a910908ca17bc30d80590d4e41e42529127025e116c9be91130f4e392c3b987672116082c84e46a78d4e116c88946a7824600d488484650bde186c0178e4b0ee6422c84e820b0ec23c749539127273a1bc43539120806b00d43e784451fe11f3e01a87cf113710e487d47cf806a10dca1687ce806b226c01a8ff0913700bc426c12f272d1f3e88d85dd0f9e21347f8802f0bbd213601a87cf8886446a3d7c02f0bba1d7c3ca883b010a4b541718632806b00d46d3911a8413513c76c4035a82a41e40348035209600fca2681330f2a537487d8473063651ec89082570bc61bc414290eb007208248458305244a44aa01ad46f224e028487d8473291a00d430b86f129c2448489586a729a9019e3e7806700d60674055911304ae06543d790ea80cf44240338257034e444c3f5c51710623112033c06721391f3ea3e825721d61f3c84e833715861f9c89384a5024e41e23f3d46f221208c47f8869b0c1e046c093812d20f2412c01f872b21f651dc88d947d04ae43ac3e7909d29521e8495394dc8f9f4d840ca91130f5f524c845472b80de0814114949508ce446c05585dd233e096c0cd8063213908c609782308d971a64301812f08ba37f234bc2470536436c86393690f9e41e2264c6030d2e113ca0d883d2516176c3958e6b000200c485b8ff1048e436c8cf90c688071c3c87540078926) (ReplayFast.packedGroup 6 0xac87d8063009a431c04081a321164a2c72e912b00da5bf49d24081809a431c02c910921b600bc88d8607005643ec12390b70672448412590eb0e1e44ac03c883d0d1901e695382bd04ee4de2031c02f22360134863911300c6092c4304063a22600bc88d80590fd6066c4304059809a431c94480590a3a436c02690c7005e446c01590fb048e092c85b90eb00c6412c3518079224e129483c81270102200c26584930e1e44bc1179120810300bc88d92a72596068c8454079805e446c351802b21f6180c9ee84c928ee20fc24890790f7e201409382b505d638d426640638056028487d4059a226016402690c7049643ac0178713223501660269289218d013686d804d221200bc88d802b21f6176c104404d810242dc86d802f2236182401590fb00f241e4252804d224e018c34c805880f300ac87d802f1d9a446a026c081216e013489090db005e446c304802b21f61294893869927ba20ec911869700b33b44825404d810242dc0fe802f2236182401590fb0bb60134319883d10764a2c911849920960164884806304a2436c87593e1082641e484e8837033a422c3f2911280c700bc88d802b21f65c7409990db1d9a41e202cc02b21f600bc88d86090bb6522c026c02f22361a7c86d402f805e431c118804d1fe201e488981a7009a3fc403c9113033a427423a805900c600bc86394c921d501e6041908b29b201e2041c04d1fe2018ca50910900b200bc863802b21f64c943fa928b28a6124c24a912110b6412a03cd0eb00c6540c105405980b2018e0268ff1005e0c8c8634059886e018c85b85f100b2527c88440598056226a026c02f218e00ac87d804d21d6016421f84552212444c86d8035216e17c47314059805e431c118804d21d600bc8638059005643ec01894d904a6422c86d80870ec21d7c94592231cba1adc895912723b2516c825895f2241013601790c700b200ac87d803100f24d7402640798056114487d4077805643ec2038e7509261254845912113a2412a026c02f218e00ac87d8031010641e4026909d1b9a436a026c02f218e016401590fb0062020c03f807722121eec042875f0ede41e403190b726c201e4889804d211607742d7885921b501360fe802f218e01340a18027015a436c15884dc810701dc884802f218e129489386b721b501de01790c700b200ac87d803100ee1fec3b4808680ef00bc115406380c600be01590fb00ee093c7f88451005643ec03b824f1fe200c412690eb21b6092485b80830ec24a9c37882bd29a2448413b802f2255020e041908b005643ec03b824f1fe200c486d8249216e07fc1b48aab20f2427441b80a12095020e01590fb00ee093c7f8824d21d6092485b812b08a22baa03bd49b0256020c8758ff100ee422c01590fb08a22bac85b8ed5035104ae7f8812f21b5020ea4d8ff1256e427402b802b21f6114403b908b0076187404187612516397489593670256412c8ec90b7058a1764890911328b611a489393f9221104ae01590fb1cf253ac85b40778c3a01dc9d48ff080ef00ac87d807f0062114403b909d00ae04ac85b92b12a0601cc89587bb0bca020c3b0928b080e124c24a91211b3a412a095c077213a015c30e81f7005643ec22880310c3a0494042876125160b14890896b225d01de30e81ff005643ec0a18077047e4ac415590b7025641e441b90db03ce412a095c02b21f611440188055024a04ac043904b0ebe011c3b78851004d07de7c89078805f375c897402b805e3fc40fb911b00564e0c863402ba1b60c1401581f722364e2c889802f1fe20fdc0ca88310a2e427401a90b729b251e487543f783ee446c0178ff10647095411841f7805607dc3b6912a83ef07dc0178ff108e2019a182c02f1fe2119c0fb402f805e0c8a105c711225500be031802b0416446c9c59113009e537c884876d225600bc87585ef082a10dc95b909d1062016c9de8aaa805f179c0178ee1060a5412105c20b064753e485b420b8416442486d86a30ba908c604090b6841707dc231911300561c4c38690eb064644aa0fbc74b0055019e386911280c70204863402ba1b6019c85b85fd00c64bb4015911b00c6444c03390b703ee0fa4105422ba64a431a0fbc1f72235082e386912a80c7019c85b806320f200ac8458ff1005a082c115910922823fc48638059223604bc042875f24461de408f422b9fe2082c863802b2236422c016844b1099082e015911b0456082c893422b84564484015911b00c641e484582310896181c43c8f028457019c85b806320f200ac88d822b224e1eb412290eb06371c3c174d12f045f21ec895422b8056446c105d08b005a019c85b845d025e4fe48849289048a43ac3898e732225034622e951680cf018c83c802b2236422c01c80d104164484033883d254e53ec3f8904a80cf446c1158ff122361174252806684173fc401a90c7223600e434f86f1254e20f422e8d9b0c06544c89340d1a2360344953883d041608ae346910884170114233841081a353ec41594752095018e015911b01a242dc2ee806304163fc423391090b9a4dfc76c420b80c610dc06890b70056446c02a81232a22082c117904a80cf449c30186991b35018e06890b7006a431c015911b211600e411582ab056a449c17491210d3e1bc4953883d00c63fc4091820a80c700ac88d931321d6)) (q (ReplayFast.packedGroup 6 0x159c2a6854b07961cec1b4842520d24d5c92686ab0d0a5adc23e8045082e16ec37b436983720fc41f78a3715221634ad743218a6e4b342b383b3072606e41f883ef0b161f4c3ed886b1f7e1c441e942fd85fa14dc1f68321063628dc21290fe86c7109447c432194420c8c0dc83f107de0c844f98737130628fc2b3857d0b1a1f4451188f310ea0ce632e8db8864306e41904323837228dc190c58d06090c6e1f583f10d9e15cc9788a90860f10944e543058ae60b3a17ec58b07e20fb437484f9250221fcb1342eb8d9e15cc27242e98fe243f2167c3eb07e20fbc367954110310b1610a863d04c50af61da8267071e31ba153c89715e90a1690b921311250a061d580dd24a9096e03a926881a3328463b96731649020e04180d084a3059c105424b8ada5564ae04249876a0e4cb5f856d07a61c2c388954b2ed1091e50d8d1084870cbc71281b283ab0eac0ea403d8fb6484c1da8585136200f2009c013111108fe00988368463004c41c422f8026228a115c0131251083600986468417004c1fa401580260052104c0130eed08060098e8683ff004c1bf41fd80261d1a0fbc0130e41079e00986e683bb004c37141d180261a2a0dac0130d01064e00985b08323004c33e412b802619e208fc0130cb1047600986388227004c30f410b8026044a070c013021502c60098560814f004c0c840818026155a02cc0130ba501360098306804f004c01340238d261a748bf4021839e07441b5801b8a9207ba009c081023a006c02c8013009a008c10081fd113218440538193004202c416989950a5e5afa058c59b0e7a00841ce856d0b8e17440fe86f7138e5704375887d228a486c468404d8102047402c80230049004e040811d00b2006c0118013004b166c1b14013804607fc0108277036a004c44f82d512f22642009c023004209dc0098201004a047cb9d812b078e161416786770e6621f490d804d12f9016600d8081023a008c02c80b113f6038408f88ba81c308040fe88990c2203820edc1072d21064e0ff81fd0c82595a058c081023a02c400d40598036020408e8059016315f4058836b03a6064c0d29410832707fc0fe825903465042058c59303fe07f40f793350162067412c4059804616fc2e880590e7a1b646d6918881c326144fd401b8102047402c8081023a008c2df85d10db2171c0ff86f700020dcc1cc801b138e178448d89ab21b2207c01082d31315006e2e385d10dee00042df86d903fe006c01283dd225a038439e96130325038686283412135008e0118d97004609dc01083a3273e3a5c86e80e11401047604081ff03fa076c011811d074609dc05f939f0cae008474b90dd140226f41ed825b0d5a19b46ef890283b7076c15388e301020e7c0ee80bf140a1e2443b954f13e107760fe81dd06aa23bc6738bfb2346227a0eec5bf0ba207f44d686d90da2436485a9049050600820edc5c70ba21bdc00088dd03fa1cf486e90b900420a0c1428dde82871bbc000412b876a227c1e083bf124218444c8411f85be0082040c5c70ba2020208ec20103fa4ed401140d19c7e410a050c52b10d10216784886b242657c2041ce3f1c5902064a886f700f31bac00040778dea01b6374800080cf2a444b0886a80c7552cb13405987520f3202ac34f1cf5013636788ae807b15b448f4037846a54ca01ad2891fc500c635986530d6900be10e868280570984021825a800f0174057874c800300bc88d802b21f6113c86d80011fe200ac87d8031000e21043b3836920f20134017911b0bb611ec25286cb224d001e017911b0d4600d48908007222600bc88d802b21f64f7489380011fe200c42ed86330c0e44240978037010a1d84945941720960c6c87581a521163974895805900f242da01bc0550f4100d6017911b005643ec9ee912700023fc42ed869f0c66181c8848493023a1e82003c02f00560004026851d08fd0006000912121b6001c8638035216e00bc88d8609005643ec3518ed11d9a412c83c829b26d10006017911b000e431c30490db005643ec2ed869f0c66156441e883b20f24a2ca26910928b200048cf811e800f436c01590fb00da001c30080372242124c31790b7048e4e9201bc02f223601340038607221211ac8898603224e00bc88d870d05d1001e86d802f22361a8c003804d005643ec017911b0bb618cca59883b25b2124c7689121209600dc23591090b9a41e4a3b9369053642da01bc02b21f600bc88d80070bb618cc768904b2966123441e928b081215c4953806d21b6013488984770e1a136473a86292256422c03b90b7057a08340ca9477050209e484e90790486049c05280a90342299487582fd03b5001e017911b005643ec01b803b007a412c84590b7048e540c7b2912b2242100c1f4912b009a00bc88d9401224e001c884846b00cd001e017911b0056001c87d404d809a44ba02cc32110c501360268ff1005643ec017911b0102176c02c91270c0618cc420876701a2436a02cc02b21f601347f8803100b24a2c017911b28b2448404080632212129435487bb027a2b7a040c02f22361a8c86d4063a1b600bc88d802b21f601347f885db1db2016c42087670a15016686d883d0ec200ac87d804d1fe200c4017911b0bb64f741b4912720f2129476c9108809b00ac87d802f2236176c02c910921b6013441e8ed8809b) (q (ReplayFast.packedGroup 6 0x167a18dc585064628da175c2eb0b3d08261b28208860b10c49fb4209859e290418d8e1d127e16340dc82cf060a28ea075c59707d60fb407583c52eee02cc0f78209009643c428490ee88e70fc41f781b90b0e4ec222fd2c505a652da209c4d3031e05aca1f440d859e23fc20682cf11fe58d446f440d8ad223ca18dc2cf063628ea1b2c365059e15b4203c577145d07ae0f580f981fe03e401343f58ada312493a437f878a006ca22432385d61ea218dc2cf063627f2175c2eb104d0b3e1fa8573081a0fd41bf82cf080e284c296849b06461232203c3f50a460d96203836508bd10361fa837f08e60b3c1f883ed13d227dc290858913920eec379840c87eb0dfc51b83f5059e283c49983c108e90fd620984cb09920dfca53822b02ee23e41fa928110fe4a4ca2a88d4899711cc4f944c986fe16242c6848d91f208ac49c441388e627cc1678413091a16240db83f107de15ec20387ab0a4e21f4264448d882606dca5381770af61232264d627124d12361f883ef0b1220541fa441386fe28da203c3f107da0fbc2c486e927c50bae40583eb07e20baa1bfc53306fe163c2d28473059e27a42be84d911c90dfe1bf857d26a90dfe24682cf0826101c25b873511ce06dc5078927073e16341bf4413891a0b3c20984c90972581450e44c9891a0b3c2099605118912362d5873714661cdc1678a090c62123416784c9141112361f583ed0919101e16785ab0e6e28fc48284cb080d13664f9849b8a5a101a239c49b08e6136226ec67114791366511852d063513262968a2289370b3c2398a0887d30fa427a8e1088eb149c22f4473859e136424d84c909b211d426e84b9116211cc51b89d30dd6041c440924d0a1e444a117c3ab0eb6035c0e980df045d137618d84d98992136429684dd059e229416789cf076a11d41a68a072822239a26ec2cf0a5a148cb678a1289b313241678a0f09b222c429396cf146d136616784b9141d132626484d912660b3c5078527146e1634ab7856706d1136616784d90a5a249a26cc5710b1a0da2265c52d1439132623a831b1266132499d88f2899316340dc83f107de15e41c887d30efe21ac916976a89631b4c888449b8636283a24cc1771101125637c800089231044207800d2ee911d628e831b08e91236878910d273a43fa23ac51d0a6611cc51b4413896e12fc45243f782ce06d217ec3f107de1624aa18e00859f11d416783cb07ee1a4424682fd0825123629895b287ef0bf423a89430b220fdc16782fd12660c6c28e85230b56169449c854d084a029483486ab08f911d61fb810708ea14c4212924c88eb0b3c1da83f7110205dc23a8a3713b20c6c54886eb0a3a21aca388a2688eb1624acb952b07e911ce1da845e88df1b4c42341438df2050a22fc3f107da117a235c6e9081b4eacacb43f7859e0fc41f683f70a3a14c41da840d146e117e37495970b124eaa206c2cf0a3a0c6a1fbc3f7059e0e4c17e840d08be11aca0888f3152258bc43b83c711be1d7446a834d05b24b8a235d6131195117e16782fd08be5044209c939082624ca22fc8f911e6104e291831a881b104c16783b505fa117c235840d146e5bd41a689d888d70ed449996f5069a2472206c2cf079616ac39d818b081911a61a696f4881b10942148dd52142134426986ab2d6e047c206810a88bf0ed40db83f107de162420fc7ab2c99104e17e857b0ae623cca08893287ef22c417e888d07ee0b3c18d8523116a4cd40c584038a96244a1fbc2cf0a3a0c6c45842cf87ee104c167841f080622c420385231c3a22d220fc4130e6a0fda209c40305fa15ec1fb82cf111a0fac1f889330d9e553420388710a3a203427580a5029e056c0d98353122d100e17e83f7059e0fac1f78403111a232c2be959524fe243405f892d0aee4b1433188730ffe126a201c3f7059e08ac1e28dbd110d0d8e3c089a4859f0fdc16781b7073e0d8c20184130b564cd439b854b0a9a0dfc2c4841f097e28a49ab906925264e0220fce1d1489104e28e84078af60fac1f8954d0d9e4bc2201c363078a070c08d8a23019212fc51f87372cc2547a1b1c57b05fa0fac1f889332a9a1b3c438880d09ca14742d5892d0e6e12fc4a142cf859e0d942a1835f080621ac9098407045654e446f42cf85fa0d8c465857d130624e4167893286c70fb411588f30d9e104c182858911f20d8c298898323ae16b42a5934526ad104e2918e1d11f1102639b9660880f0bf4465857d1306565c49c440385fa100caa78932880708acaa788f2859f16242b98523059d0fde1fb89f70b120bf449183f107de100c47281b70af61f4c435954d13e5100e374858907e20fb4a08851d252613e44c9928110fe51521fbc42513060bf4491854b1cbd0fd61f883ed0dd213f21f4c1b907e20fbc2a3879303c50f7618380ed03ca09ec3c886e1110653b41e6c425260a41a2190c2e50aee197448f42fd85fa14dc0dc8321079a16ac39b858d13e60fc41f785730a461f4c4fb886b130655342be88e4879b0c842c8858d0a6e06e41f883ef0b4a159c2be87d30f560f34435887d07ba0fa41cc839f11b62414af28ebf11a90fa61bf8f09147d0f76501833911c90f3651188ed073e0dfa190c537064216aa1bfc3f107de15cc1b9c7d31d5d0da61c981b907e20fbc3e987db10d659743888fbe86430bf41908537259a) (ReplayFast.packedGroup 6 0x31aa308c2dd05aa32c22dfc5bf16f9182e1e09039109517a637c8561800213763758c30896317a42b0411589922d4a01bc0590d12045401b94fc83930e5c0e4428b8a5612c2075c0eb0516579426e45d19e02181c00043f18df217e4000436385e255fa145c28b01d60fc42e883ef0c22182c25f8ce306c62f9a308c0eb07de18446788d892bfe32c4b348c5a8c2303ac1e2968707de18442dc85db224212fc2f3461187de03acb3484bf1899182e678836317e9174614580eb07de18445b785d10a6e12e45b445d1897e58145be40eb87de182c30f860b051603ac1f782ab25260ed42e8960b0c5e0fa4a13460b81d60fbc6af862116be4a4c5eb89a50b1a182c3bf462185160fbc2be92cd1abe14dc25c8d568ba323dc58085d116dd00de01b805881d70fbc03c80eb0c3f0ed42bd8a4d0c4103ae03c839305160ed407583ef2c16187c1da83e9284e15cc5f688a719d1187e1da83ef2c1618bc31980550c3d18ce2be85e1075601640e9801707ed18be2b985771b0101e603c8d2e8c53582c1f496a081d72d4c1a680eb07a11886a1386cf1b01187e65e8d172bfe31ea308c28b2c16137633890d907d31b443678d1c85170fa426e83ef000a348c14587dd2436558c6c643e989ba0ed41f445e187565af21f4c39307aa1f6c90983e9130d177e9a888668a8f4984ab144dd8bbe17841f784dd07de5794b4984bd0a8d137600284dd1a4517362c386008b8f171c2e6460ba42654e469746098f023f4a303c6eb191117f690d8665249e08445df45df8bc2177c1f785fd000a180e68f96928bfb17f41f74601873a13aa2fec6f90002150c2fc89250f22220c25e95a71a8117e63758e148bbf0fbc2ef85e9000a361c5bd959d1a4517a61f786f9000212f42f3c6eb1a81177e1f785610bbe12f46518d810bc70e742c284ea8bc30fbcb718d6a8bbf0f142ec811c8bbb05bc0d645db8cba197c65145d982da037cbbb45d18b1a0ecc19085770726247ca1383d50cc2196c3ed92132b9657bc30586b90cfe213c2e845d585ca316a2e9c14d004d08be2be822e81d71f747cc8b74800f03ac003416381d6058a005c0eb00151746075881a8b9b03ac40e45c781d61d422d7c3b10b5d0d8e09893070f1a0d8c6c445bf85c62ca2187c2d504ce0c3a2d9c12d207516c63758d2e851b486cb5692df0a7e0a321f4c58507d2173a2d7c3af199516961ce85588ae312244ff456180f235322acc4eb1ac9048635f812d0241155e1d28a348aab499441345478da2345a2a1c6eb179514862b683228a33305c16a8c0680ab1b4402a450ba4263cfa00dd48f245e57a40b7854b01ae064c00d8375029a06d227ed54f24c2570201ec2db007a22ca275d54f250a25ba26cd59b0f02209c4b744cb8e16167a11ec7db104a21ac1e9823d0e225c0a19fc3c10372485c909833f0ef913261c99539241255920abcdf102ae1f7a24dc57b0efe21ac5158db888e709ac42a959087e31cdc86e43ef959201e637c807887db00f4145415781d61b4402e924f27de21d40a0815707b2060c50294330ef50f3610596ba86cb4b04ab2431b8efe21ac7034139814604e2167c5f9081d04de28e847281d704dc167858501d615bc1f883ef2c7206dc9d8851d0f1a21f41e68e1d07da0bf6af787df1be2384433b831a826f04dc17e82cf0b0a03ac2b783f107de58e40db93b10a3a1e3443e89232bde0d943ef8df11c2219dc4fb831b81da05dc370847285fb0b3c2c280eb0ade0fc41f79639036e4ec43ee887d063504de09b82cf0b0a03ac2b783f107de58e40db93b10fba21f417e831b87220ed4bb4870b07a50bf6167858501d615bc1f883ef2c7206dc9d8851d10fa272445083bb05fa130c4fb820913d104de167858501d615bc1f883ef2c720c6c3c4887d0b3222040838dbd075a1ccc33b84af0912064c04b8137017e036cbb580ef12e90c6e07582cf0ade06dc1f883ef0b0a151a167c2cf063627f4075849b0b1a162449f8a412d9e07cc45e89a305b2001479d89be89370b3c4f082cf063627f4075834d0dd624bcae5431b859e0c6c51d448d872205f42c58a0a88eb0ecc47a440789a24b1a1f5c3b12ced0da6381872686371b3c075839f0af60b3c1f583f127de59ccaa7814f137e21c41a98005101a22f4272851d0a5a396c50b40eb859e0c6c1b4893f11fe03ac51d86cf0a4615cc520962f05d611d41d683c7117a27f44f089a3069a0b6473d436986360b3c075858d08ea27f4203836888eb0c6c16780eb07e20fbc51d85231482387449f81b90b1a27e443e95a713c111ce2aa8ef088c710c4214440d8b0e0e4c1d98fd707a90fb62958932863703ac18d83cd8a4a0f321b2c3f107de06e4aa1836487d31c0c39843cd8a5628da1b2c3c107d10c6e075852b0635030605981ab018200fc013435f82de22a4af4820b031a02340d542eb85d658c40b6816701f10c6e2c2856d059e0fc41f7831b13e61cf41248ec32c210c6e1f883ef1c3a24cc0dc87ab10fa569c4e942098e621ccc3708677079903ae1b2840d01d60822184c3ab2aed0bae0c5962f2c6200841ba836b01fe074cb6e820a81d70c6c2b6858507d60fc41f683ef08e60bac9d8859f06be209c90d87271d3a3aa475184632c424aa4745874b01d6390c184891682e705cc08542eb88ea15b42c282ea88eb5afc4f943239eb2)))) (q (q (ReplayFast.packedGroup 6 0x115e02d802d2e9207cc22b80a70fba130455f8ab115aa0ec4ae8449d893a53a222bca5b15b259cc55b405b80b651cc338912d0a6a131c2618d130da635ea225c44b08ae10f47524457a202115c7f3444ba1de43cc2258fe48deb4aa4151412d825a4372043c045009e06aa02dd47315c6109401684ef010e244c269910b00b60d6437a470392261344212851724c63752043c42509de061c88a910b00b60d64876870b0e2244bcb22912c80b710dc0548ff300b610743fd8769010e4fa4014817521191bd60d881ad013e05d2378ca4f14d659cc53a46e786aa3bda371c47d08f21b662f784168d970eccae846bf8a3a17f4b7346b98ada209c053d21b014e4c3c7df41d7875606041fc816d03ad17f621285fc8d3f0b9416c869e8d6f14ac66a46a78a6a17a632080a92cf1104e3678d14863f1b443678d0484d3131c25e8d6283ab14ac56341d1876a2094134882e82d729d4ab18a6a814f2b44ab18ab4805b029c016856d2dce0382053c02d02d6029c0e841618a562b4469c8aba814f10940b580a7005a58c429a831f0dc205849dc81d4863f5bcc9ac8177060d0c16295824915a105ae01680a72c62161429a859b0e7a15b42cf8825104e485c909921b01be38446f886e102ee05840b981d50ce205aa0eac3ab02de22a418241738a965292070c5850b3e20bc3ae963504922b02053c0ed0b361cf401680a702e60382053c425005a029c0ea859b0e7a0b1eb73911482e700b42b696e7082605ca0eac0ed005a15b428e85e902e716142cf8825104e485c90d87df01bf29d45488a6e814f029c06f802d02e60746295862e82e719c42cd873d02d74c3c8f540df814e10dc2cd873d005a13bcaf480d701be074445485bf0181029e2cd873d005a029c070c67103a9029e076851d005a15b40b580a701be035c21b859b0e7a0eac27781d103a603842a585491f59029e0168177014e1e2cb5f8a6e81c31a9c070817283a308fc0e8910b213e01a40398ff3219218549908ec90ff643b43b4831f058e42e20b5c16b0ce2166c39e802d03ab4c3c896416b8756073c016856d0a3a03b40ea854b0a9205ac2c2859f105e1d740b986e10a3605dc3c5824914dd05ce2c2859f104a556c1e08e3514dd05ae0b581728d4f38d4a798aa6824f049c7a144e98d9e13a234fc52b19d91a661da83bf281d029e06b80a68d2f042c269868da79e10a2053c0df014d1a2e26197308867153405e4239886608e4315468189a21b1a33fd3cf0a3512ce25984288cfb035c2df440daac621ac43b92170eba103233cc3b50b0a0e341a781df14161474295852f02ee0c1c25e84251ae1191e1c6968e8b7f0634323430583ae060606b85be805b00b42c3859b0bc2060491788a92bd21cf42b685490a9a035c01384310cf2530428e8dd0830317841d5802d0b0e060433e85670ad215ac0ea81d31a2a035c0b3838d069e59ec01394f70fb6063433b921724261f7c70880ed0dc20c1233ec02d03020f042c3859b0e7a19c489685950cf21474b14859f2e8a4aecb8d80ed105e1b8433b81770eba4fdc27f86e118421c1448a968307ad19e61e08587222a0f74b89466f8dc219dc07693f6860f145c370827b01da42820c0c56d0bc20f042cd873d030224943ef8df10cda03b40bb826b0ae20c1c28e974525761b8433b93f7086213fc0138167029a0dd494b4307a22a0c1c460466d897a334a0c0c78d243612f46ae95631a05057e1bb949707f103862cb83c7243a07bc0c780e0807314ac5ea402d8bd217840e1859b09de19b4337867902de22a4af4873d211a035c0138053031a427c0a081810ef61dd40af802d007200ec7f990b921fa0254954467991162ef2337c5e90cc919b6332967b0fc21f641ae84bd17c9104e2b6962f075a58c40c585970bc2104c917816f2bd2152c06b80c1004e147403a8fad2e89199625e8bd28cc314ac52f465b831a561232cc4310a2d194e1258bc88c8f061c013463981ae0a7a319c42d08f118be55d862984962b1a30fc18702ce06b2308c535004e08c4abd45fda69e06346ea45f9853e0a8c2f595228bd317841fbd62f06ea58c40c5810d036a0fdcafd401d875600721a2c6eb068a57022eac3bd01e202822e8d2c11bc916fe06f80268a3314ac65444b18fb225ba0c1c18300170ccc00542c9876a15bc48040eb857222b201bc0eb07de12c401b82c90a324dcc1ab85e88a330fbc07584b1006e0b2428c83c30c3e0d5c7b385bf0df200042e880788a331464308856186ae4dca164c6f90002181c16f85b0806f00dc1d186f9059257e42b042c9896203ac01b86f907de0b2439b952f0ac10b2637c80010bf20b7403cc6eb1a9d00de01b807905920ed41f781150baa2e441b08633189917562ea83b506c218cc2f345d58bfa1f744568bca822b2c042c6811480f300dc03c8b5f059218a45eb42c9a52601e201bc079096200dc16443618af6263c70842c980f212c407583ef25260b241728bf506c22df42bd898f2b4e353a1b0c57d2c160eac0e98d250c5e053c1b042c9a52617545eb82c916be18a6314887d2b4e34ba314d21b24ca493c1d38d06859309ac2f080590c52006411a922102260b222eac5d5187918ce2bd8367140e1e2438288771f7d1886178834b2afd01e607583ef0df201e400082d90bf1187e60382e318b518463088cf105c6) (q (ReplayFast.packedGroup 6 0xf040148e1d00e215b4182971b25765d1443481770cdd154e71591e4846f08dc03885528c13087c28845b38b0e13aa2b8d5830c11154e54784bb150d0f961df8aa4848b19ec71e4237870e54bc01440e1a552385c1504071805201c4abe80e0846b08dc1358245046a38e4343818127aa02c2070c02900e254bc070912921ba0e8c1f283c50b2a458c86482b3014e5baa281c71f0162289227fc5030a2d00b62df802c809b18f402640e189fe01c401483a31c3a5ccca9780e100d24c449a18553021e39f411240e1805201c427f952f1c3a5ccc25285710a6a038423e96f7195d15c601480712a5e5ba22aac5f30661154e964866081c314d407043e1944a0e8c79b83e089ff01c4b424127824e16cc83f422386ae0982038c02900e208542cd80f70445134611286a9054103de1d195f924b6579413583c301ee165439c868903c24a247ca851b033e1442111c3a32bf24cfc3cf862327523f5210ac0f5035e084e32b8e36841f1b3c5de420d84460a7a103c5eb2b45038e1be814d07f1038623e84790bde4b9a038c0e1005208341c3807100d2081a038c38700e2166c4db80e2841b038421280290d72500c7be8fd50cb251140ca802c81c712f407142078b2a0e8c70e80a70d5248da071cc23073216142758c4a81c301c4b7440738b7649aa038c07100520e8c33c83df078a0ddc2ca8425070e190403996b90aaa0834354934e80e702a47ea407180520e8c33c83df078a0ddc1ba859501c20e1c0388069246e4d0c33486a90d5a49149a7842f03fe134433886c70a0e1932038c029074619e41ef83c501c201c41c3859b136e52249a1807300ea1a7c6ea84bd0986147410340e19faa024c01483a30cf20f7c1bb821300e216541bd83750b3603840d195fb004e15c424495eb09fe12aa070cfd5012600a41d1867907be0ddc109838700e219e401483a307be083c070837b0b3616547be90a1085e07fc26880e30c3e0602109c213285501c601483a30cf20f7c1e28377042a01c49a192450d7d085601483a30cf20f7c1ba8fd5032a56ec0148679070e0e8c1ef85530b7e12241bb95eb0ae20dec2cd82148d7f12f42618d350496343210ad4ff0ce208522ffc6d127dd140e26886f689ff140c27f92911496038a10acef10d7e1aa435582150bfd1afe2ca8ef101c6134408f4553ace2292c94885528d731094a02430784c20c1c12c469f84c209642f8943c88470974211929e824741dc86c81231fdd19e61ab80288cc34d0c14f46598b2a12ac244966681c715fc071933127bd0a96af982a48b3b10bc30b90628abb011499c455580e601a413044e384d60e8cac6927a885716dca31441d8abe03da1aec4a5143d0ba6793911109c643c2163d5250545087610892d32489083e94893410a2d081e68689191ae10586284940482434d0c0388658821f0a942fb829e81ef15743628388817b009c0c080bc81c318f4b4d402d8a6a244a014c029005a15b401484bd1aba22fc695402d95a214ac014802d2e9258d456040ad8a5635a2030c42b0161016e6968d2b07fa34a2014c0e100c2016c88784ef0d1202b421b8425221612b40b087f5254e22a40148112815b00b488781212e920d74163406180b60384887826b055604841d382fb005a13bc5718437084a442c0b087f50fee4a9c3b8802900c202b41088f65021e22a429a82310b7e5c5a056c27721720a7c10782e880530bec13b8029043a081c85c4061874e0a841529389043a038c83d80ad00c203da1aec51d20e103861ae851d005a0484ba480e086bb1074370910f222a00b4090805b2dce10941ae8305068e062cb1881fd03591076887911502425b9c212851703160c121aec661125e5da2096cac3096a2b12090c12d00b60e9c1ae841d0aaa048425e856f17ca16141da8de524ca1474294887d04122f7222bc54112dd0d761ae929d025b10740968391076a0f5416c84bd2aca331a096c59b0e7a10742b787dd0f0204b4bb5435da52610741c883b506ba20bc3ae83d507a60b9416c834d199d0d7620e83910ade0d7422b8de486bb1f6c909835d098e57046a544578d3e0f541d783b10a56332220ec02d0b3a15b420e88272436209490b805b0cf2109422b86b904d61a2425693890cae5ab235cc6b92c6a1afa22bc02d08ad1afe57b892516611ae62958aff124a2cd233cc02d2b265afa2cec02d083a20bc3ae882724364a4c2ce460d966a22fc59845fd83161c0a2cecf2315222cd222bc4c7097a2dca20ec02d097a0d745b6441b85b2276a206c15b120d0c1e2f88642860b165428e96f30d7e26e4183405b8ce2443c896930f221e19c4016805b225a0c7c20684bd060a14ac22b43058ada2f9433c860a814f14d42fe405b8ada016c05387dd104e1614182859e80b7443c338841b00b6443c016841d08af14d488a441d8a3a12f42ce852b076a182c5b692350411016e887867100b6106e18f912c80b7016c94e802d08361072206c4c3081a115a305c4bd1a2910361c983b50b0a1834206967324862ee430583d4881b2cfc2068afa8c1b2d9c0908bde88af35545ac96731a01107679196ea8837161425e84c316ca0e7c9218d7082c31074992841b00c24324306907b2a2644a202dc05b08ae14d4a3986b9222a0584b7946b9831614d43814457805a016cba496e708ae1ae437885870b3d) (ReplayFast.packedGroup 6 0x16142638c972c5a58ac3bf851d098634cc9098d5b1c02082401b401ba99e006a0ecc52b16b9006e00d8a5903b2131c2618b6316b21b9c58641d996420e745ae84fd1695006e00d859b0e7a1d84af4816f07520764277818b2c5e58c41fb837526d221b417f8049181e44e47ff908f214645c412f8c3b07fa30e2184c6e90ada53ca0dac0370a4a15bc1b44189869a20d207bc1070b3236f4440836b030a062410583cd01ee06d205ec3091ca617840b3854d017909269098248907f14942958b74907b028c072483b8dd201e241cc51d100903fe91795e901b2034c07f4805900a05c4402818b012e06aa41bc4eb197520d63778da8906715bc11e430bae920c2c961838f14a520ae2928036903f12f45b6481d807e4d3240dc0370f8b563cb2988248de715b411e45658de63804a958d94861b3804563430b8ade210a102c30b061a08140a782630aca06ca13fc2f1072a1f7413f87c52d1509fe3ed87dd0efa486c13f45d3812e06842e948198e72590a35ec6bd102b113422c845b201d204e68f91b28f9f09b401342cd987e1f3c62e412b821204ac1664633811a14d431947c3871a1bacb4587c32b95146e2ca85bf0a351f9645487e5011a02023f2c0d5115216fc8b187e50101203e052813e900b58c445480f881ff064c2a5854903de07b41ba80ff01f2079c0a648038352028c1e747b98d121ee207dc0fb2c6d0ae615c8580881b15d4206478b872a1e2c22f476585a630620c1c70d10f9054e0a981828a1714d423c4111814a0442146c6f929720002080c26b02021d920f5c39306920a34b0d41398a16041c06d8097026904161358104817b037407c81eb031202f2080c3ab0bc203740e7813902ce04023fdc1670ff51ffe06e83ab039e059c2f084270ff704d413687f98206009a3fbc1091c4d142e6de888106ee06140c48193010256d20f8c50b03e11f5613187d504b11fd67a4880f0d1d1fae406868f1acd1d4e1aa9202820b21bc1e38105030a06243a9808102711f9e04680268fab18743ea929e8fcb040c03e47d58122190a3e8c16902e2009a3e7c2db183109b613695b4891b14d4a8341fb869a12320fcc1f903f61df23dfc34b2d611eee2c486e92ba64a0caa747af8da20e6403147ad8b121ba440995d28f5710942d689828f5348547b444e9899e13a21b9c4cf06e5046608c95968f4f22040838a430f475034a0c94048f430204a43813e831f220408392bd00d6063a3cfd0d725891e6e29884768ecf06e42c58523099e1d9a33dc67b1ec51e661088351241e3724bcd8a6c8f2f36bcad34661876606e41788660831f063c1f2408f8206023a3cac25b095d1e4e39b96628acb14747a544db8c321bec324421d8422491410e84db0ac903cea2a80f2883f133c20f478bacbe1f6a3c3d4e7258919461c78650857b0b4c1a482f105791deeb46967a8ef3258cae543b187620b4c2bb89f4846b08d425740f39be21f7c708814101e61bac0c14777ac3a5daa3bac531195d03ae37580ea8ee7420426f90d08ee31a8c88e4759aec623a43ac45558ce2447a14ac2950ac90df616b90d4858f0b1c1be855482c705040b1476f8c5a3bd23b6c6ef10651da6083940c8ecf56c43e8476386fa0dbc1964761893600da3afc6f32e891d6e34286b28ea70414a71886e89371be40364091820602421b4c6e929e509263ed849b146108f61c983b50b0a5afc124823d0fba484c90d83692ed11d4656282df19091d364eb956482af0e3c1c88b24824f493c435921702ad045e08b81268e9318f433947478b3659f2048c09102791cae3318ba683e3484c90b8df1181a05dc0f8471f949e033c533410f875609ac06e810e850309ac44c410181f604040134235827604f4244872a841b09ac106871f07863d9c94783a5050208d435481e0841b0374106474582121a24a7e47338cee1ee218dc39f06351cae01f80e88e430e7427e40998132097238fc3a501ba2264ac597768e1b0efcb62470391060822378c4eb15c11b363678b268d8f032cb9e46c581da05dca8346bfaa9e2f9205ec3f901791ae60df96a6868b0eec1a2448d877212321e6c011079900ee01d93c08bbb0d4c2ee469f874e571200ec35500391a1e28f8944828713bc0a146798afa123a2f2c029006d102e2f2840a842b046c10a466f84aa5282106d25b04d60f0ca7283a3041919861a792328c470e4460845c78766282a2b8c029153513862b684018726077a09bc58710fa1e344138e112bde37c43ef859f0dc219dc0bb80ed026d0ffe20083ff0b8d13460a0800684e7099c139448b869a5704904845f871e2672219c39308bd0f96040813a84e70e6c0db82f10f0d03de90e8377086620d2038c48b04e500a6014807101ee55f21c3c3c304d6118c214835d295d03de014838700e2166c07b430584d6134481b40f784261a2407b933e842703d410994e4844702a4320822282d7486c2b84071805201c473e816a846f186c28840a787760f92038c23709c21aac01480711c3a15b42ca8305014e41c2270c029046e05ac906837700e238742b680e5060a4feca5e86230862128c21286cd015505ae01483a300e238742c2856d0cc20f7c1d683050b3e20944139217243605ac0f292bb0c4658d433b84a309c22a92330c02906ae00a470e80710ada5d1c182d6ff060919661cf84ea8c47))) (q (ReplayFast.packedGroup 6 0x1324541422d8a3a4a4c782859b0e7a43b4b8f822d035205dc2b683c12e3508b62c3814f02de15b42cf8827105e1e0490d875d0b0e5b442e29207045a1832154c325055100ee0a0840b0fda00ea2e2cbff17fa22b458345438a56357227fc52b1921132eb1a8c8c870b090409e433daec61d6447486670ed50c6e22291d4857715b43aa92dc852313bc24d41e7ac1e2d420b1c4ff0a2501f67ba80ee805300a403e83a10036058c2f283530d6e15b42c286f907be00041ba83ad0a865d34706878d104e078c0f2859f02ee03b428e81b1027606b404680d503cd058e2ea802900fa00dc37c80010c0e058cba68e190bcd00a603e833d0142006c2ea86f1005239f42e2835307420f7c1ba866d0b0e15ac14882bb063638349098285104e384426590ca85772c7c45f8b268523099c70c92c5073a198c435833f070a14ac5a8402980360284378829100520ef42c384bd0faa294c1cf831b242e484c0f289c505760cfc54a47d5805212f42c38e190c190a46014856b097a0a44b728f788523028400d86f12bd202fc0b783bd03720d4c1d08267258a0e7433182908f9f190423e46f186a61bc473e87cf0b8b22a40728097011a028c2e247cf8cda1c0c70c839f0e9f2e6c27e8ba28e072bc457f872115ed1bc601486f1104e486c25e97548de315ac25e85852de6167a2eac07d06a6166c1604571a43604da19ec07d06a60cf41d085710cda48341ba856d0baa383409b45d596da22fc5a7457181420cf42b8856d0b0e1754381839f0de115c62c3922f0ace1c0c378839d0ae11c0e1de8587132e41bc3c897130a3a1c0a2eac56d14ba17545b6460d8c1a297a396c52b0a5e35ea362c52f193519b6454816f2bd2034c06c820b0b7e02340d4465981de078a306c60114a50cf600d833c8bbf025c3f3433d8ada2f1cb709634847f08fc0d842ef817e099c16b85df12b10a4643588730efa1ecc17793d1052105ae19f886a80fb18342f1807d00362f5c2c3833d006e31940b5460d80fa006c5f38d5f0b0e0e4c2758d808b8b1f943e7407d80fa17142f1c56b047917162f1807d0b0e02841de85c50a3a0f74295852f1ae112361cf858710d25c6c2cf928701dd01f605085e300fa15b41de85870c1a123428e88c10a562d7418d921703ca1b140f1448d877a161c0dc88692e36167c0768177104e1e04246839f0cda2704077448d891a12d45ac460d9aba19645ad407d8ada183425e807d0d6f31942f2407d82de0ef42c388a90cf60d7caf4851d041621a4046818d01da06a41aa916300f919ee54b860115a118362b685871aba14ac275906f073a2b3c6328c8e8bc71bcc00d8bd30142178c3068af917a62f5401c866daa9a21c440686cf073e15ac2758def2aa918361af85350bd312d45e845e380525bb4537433d867a2d7a2e2c56d07260fc22dec52b174516962b7856915fd156632f839d0cf512aeb7e94d484230d5405182111dea0c0c3ea43f1877a16f219ec39f0ab10c261c984eb16f107b607e84aa82d7169464940a18036054c5d4858701422cbc1cf88368143054c2b6801b175207b40b58cb5077203742138135197603b405040c392de209441392170f0258d46f887df00ba030a0b5c15302d6317a0f6c1531546054c25e8cb882d7006c5d48587073a20da0b2c69b0d423d8a0b1d20d06ea0d4c1f383a1107a05920a9c1530036058c0f6858706a60e842b6830918ca18341cf816b0b890c262c38353074248341f88375067a0c241cf8e0d0b8b13ac43e95a719910cf61a983a102de5ddc40180d301b216fa0f6c5e30036054c0b1858703da31a44b788252426569c63041ed8b0e0e742758aad097a33820b1c3530742058c2f48b9718ca2eac579816b10fa57020e3c5351cb5058e2f4866c82a715b411e86b70036054c2c3856d0b3e209c90d85c503da319419e41538de62eb2077c05d02c6071a061c39b01de030c0e3803302a51a5634a83848cdb178c5cb45e9873a16142758bb08bc700a41f845c59666553466a45b1872613aa0f6cbad0b0e07b21bfc56d0b8907b666a96d709d5006e379801b06fe1cd409c81ec86ff006c379833d1c3a0fc219ec66d154d0c2658d85e3166907b66318585073a13ac66a401b83da1cd40f6801b0de6041cb488c1e83db07b4144c5e50052126a0f6c1ed00361bcc55a8e1d07de0a24a2a887d24362a4c52a839b2a9e2aea144ce1d07de2aec29285690dd2515443e887f10164a046ca817706fe053c27441ed851238740f6428980361bcc25e8d0284bf14ac68241ed806e1494184401b8de6006c39a81072d9e2204b488177036a0efc2c2873110fe4a0461e8d95187506d637485b080371bcc00d81ed1c3a06d20f6c01b03da097c56a85cb10fa486caa68ad084bf07b400d856f077e1f142f2825e83db006c2b783bf03da00a440d41ed85120efc2c2801b0ade06dc54b839b04ce17a401b86e90a4a515443e887f0e9e4a0437c8ac115060d545688599099e583c20f84f902ee0cd419e8481083207b4795914e8bd322a40c5962f03220dd41b582ff15050a2600d83bf05120da42f24289877e006c144803706d315bc3e2428980361cb41448d2d192257047ba962c851316141b482890a3a17a4460472d8316006c2cd8c0f0e7a428c61d83bf0b0a15bc8b1914706d20d043964369990214acb15425f877e) (q (ReplayFast.packedGroup 6 0x38740c586710e7a0fdc0b6802100921b6a060c01102da030401040a78036029c25e8113aac621ac9098e0128aa331a053c0a70226380443f8757030503de07b817e83b3566c3c088270a56115c23741838da608ca0bfc17f03b2060c70e929300360e5c0ef858503ce324466a962d2c560efc3bf84c30a3a484c1048d5483cf16142b783b5059231a420d82d90fb64b0c90984c30a3a082464d41dfa526060c70e817f04322ab454e8ad1077e496416985850fb60c2c909851d04125b9a0c1c1d902fe08640c1803703be050c64341df8b0a208a0c1d293003607640db817f04322ab41f78183153907660bf8219103e297a0bfc1d90b0a13640bf41d983be079c70e8b4b03b25d3a0f3c59903be4a4c2b482190b0a09041e2883f03de167c0bb88252426204401b8e0103cd09062b48b4b006e1a6428f875e83bf1614949801b076a0e341e5821903be48f41ea84b10fc1077e1da8241006e15a452b85850c8e077c3ed851d0a52484c1048a5a848315a42c1851f03bf0e341e592c303be48f41a48a56843309cc94982410e6a5b3c0db801b0432351c6548ce9057a359210cc1b7043209f46438cc913c634fa13ece012412191a139d293003609045a882732d9e2dd2139ce01110a1d74323827c848315a4949801b0482566c1cb877f0f02484c3ee882704e61a1c00d8569061a58bc1d6818b2c620f4c1a385852b963794370851d0c6a06c404b80f8861b191c66592591911090639a92932d9e09045af8b371652122c5a9422d8a4a08b210cd29319aa34b410c946c84fb1cd45ae42738e6a009413e830d252636f4b6783ad1abe324c66b82731a5d0c3600d81f31a0d09f60db85830a3e133c0bf815b110205dc2b28d2b190254d43bf87830fa620342734241820e22040bb85652d222c2a0c1cac703060c32119c34b0e3108b61a5876c843332443868d2c83ab2e1c27e8b8e83a31ce4a97417fa526006a0b2c6cf00c5044e54a8119158902b60be8564804b0bec012801b0052160c056856d09de5d2c089859e82a72bfc3008af0815b15b40564113904a484ca2a8152815b0bec012802902a60ef43e24039904a209c909921b258a2f1c7008be6804b1bcc0bf8025007202b4b0b922e807315b4056803906aa044c28e81d102ca5b9a0e8c51d06aa5c4c0b2c641043202a40e88f808227044c0b2838f0b0e167c33a882724360e3c1b292c50ea1074610b966e82cb161c01c94990cf65264056859b0e7a1a24a69868a822705942b685870226167c413921b072607440ea41658072526427f816483ab2a4464340ad804a08b408983c1015a5794b85922f0ace149437c80012d0201e2056c22d0226147401281c306be02b41c7874d0a76131c0ea40ad845a1474012835f0b0e579405684c70cf5044e28e802502de044c119835f0ea600e2116c025045a161c2b6859f104a209c909921b12b254e43da422dabca05942b683b32576132c1bf83930d2905962b68a688227149428c4025a52615b401281132bca08f45ce4113804a15b408995e5047a2c82089c0250ada08f41cf85872bca044a0a0c16507d9044e2758c90804b15b411e95e5004a4a4c2c28140804b044c2b680252bca0e742c3822d09d62d72116c5870b3e209c90d839d0e52129c412921703720ecc33a84e1240a09f43be833504d1009608995e50ada0e6c2c3859f104e1e0490d872914560092089c1130ada579411e81d880fb4d6413d807d1c21044e2b68e190a56579411e8d5c81df03bc6f840578b0e167c41381b9073e13ac4e0848c807308b401c80572bca5c2c46088a9013e08c4212859502263b72119c52b0d8908b601c9293045a579433d858714dd08b6af2822d0b0e15b42cf882724362094909921700ae08cc01c859b0e7a0c6425386c9064a22a412081a7222909060b783a9079e58643b183750086044c1204325806e3c442004319ab4e3202119c22d046615b42c3859f27fa2092119c5870ada167c413921b046658ac25382698d9e2d42119cc872a9a2c7a116c03902ff161494995e502832f543008b9c807300e4bab80390282161c1c984eb151100e601c822d0a4a00dc2c3817f07660e4c1ea87db242e48140f2817701da1474a839712807308b41e59293007108b60a0858706fe05fe16f85b1180905061e592931702173a092c6c706322e8202bc057024a0d4c1a39293028214740bf816f245e06ac2a681770072161c11688c10cf609a43449068845b161c1c985c680735b8401c85bd1f125bca0bfc17f0282015c0928353068e0c942c3851d07260eccba085c70fb61f740bb92170f0206ac0f2814f01da481ca83959282ff05040928353068e4a4c2d291ff007216f43f996f2828304941a983470282161c0bf922f0ace167c413921b07c65b420bfc1410b0e04941a983470ada167c417875d2e8258d4b8c4141824a0d4c1a39293170205043328a6e828315b42e883d680af04941a980370556166c39e86f91fe600042928347222a067c0d2909f211a050402b84f722164a2486483410c2608cc3d28333045a05fa264c52b185d10066968569036a367a116c22d18521c9461d422d8b0615b41d9971b03be05f411643e38b0e0ecc20043258a5630ea116c38f17f9049611681b30b0a166c2648ff307c60c9409281f720f51326782873c881714ac5c743259502) (ReplayFast.packedGroup 6 0xe409b860b0ce205742b686d124ea092c86c886b050a33220aec395074a0f0cafc959f185d04de01281130042194c5de4039822600e4012862e825b044c01c8021004a0574096856d0b0e04dc2b68b430f5e49d42b88b74825b00940108039022605742c38abb2e9249d41fa8875006e1f642cf851d0259057653a85a5177a2bfcae3962c825b21ac90b921305f9044e0108025025a19c40ae81130a6a0a2a089c39d0b66044a102c59502c5057601c80370b061802096c021004a04b42e6852b12322ee2096c4c3007200940ae839509fa04b20f8c4310a3505761ce84fd1565029e0539053050e413a053d13d1ba645e202acff528fe06ca01cc1830072147402a815d040a07c40528e27018604fc05383570a4a314a0f8c205007200940b2852f049634da0aec183007214740108025040a05740528e27027e03b405f80a706ae07c41578b1283e32d0c5de8cf90b0e0ee40e3d14b14090576102802500720084ac981650a4a14bc3688bdf141a489c43592132b4e049a06cc23f0365029e052823f1cb5015601c818300aa0d5c053852b18ad029e012818300aa0d5c1a38039004214ac61283950b7219c420584c90372580432f86d107720bc443588712bb2460a02ac0d9004a00e42dc867100aa14ac69097350da246ac1a587b480ab081401c851d0306057405281b102ee166c39c80552a5e029c264415d830600e4295815d06ae08b20aec0390042060c06c872d074a4cac297815c82cb14bc6874055804a01520aec56d02ba12ec2ac8cda82bb12ec5ee40d9830600e428e80d902ca082c102815d004a19c413981c706ae07c20e3c1c7029e17fa139c51d0a5e1b449f7814f2bda193442e864a82bb0e54ac996010da202944388b130f8e1d5c1ab815d16a107c662b80a5072a12ec0f88ce1058634fa0f8c56f03e21dfc545422d8a5e310a105c16501b200e40c18021040a14bc5ef820b02220d5c205420b82ee029c5e442058a5600e20b2c0d9007214740c185250a5620fc15e86d118a64fbc1ab814f2405036601c80250a56348402ac4bb1a2900e62b680390b0e0c8c02a40c3814a14d4713813f016603642df81ab04a218cc21684170c7611f202ac0390b0e15b40128755073a4b14aa78d148073060c02a83a500720084012811302ca3824047854506ea0f3410580d304a216fcafd405580aa030c1ca85870ada1b443aa872682bb0d2c1788204818701542c3856d004a0e7406184eb06c9015602a8021004a044c01087032c0221d41ec824b02ba2f220eac3d902bb37042a24153968612a4aa740558042054c02a85870a410156010805502a615b4012839d0e8a02841de805701872d0c27e8b3a80ab060c01080250b3601542ab87392a5e030c2c381d502ba092c61a41d58b361ce42dc8025062e448a061c0c302cb0e540ea415d92b212ec43594091825015601280390b361ce40ae96a30b0e15b4277835f00a905760c1859b0e7254bc01081538e060e6c0ea40c3978612ec5dd40558b0e15b45a489c30186348201cc0550ad60cd402a856b0042161401c859e82272ef43908bb4815b1b3c3b340558236008401281130d2202b418580550496350202ac56d02ba0152089c153004a166c2dc81650226345c6c08d890bb61b5433881d18e7247e2089c02503a201540c1859b0e72257408941d19a3634544ac886b102213ec67b4165804200945dd8be504e62f9a0a9c021004a15b40b2815303b207441a28bec83a315b42c182ef045a2f220a9c025004205942b6815315fe1ebc5ba4153804a00840b2815304962d4a0a9c025004207440b286910ada046c0a9815d899e160c36983c12c4e1ba4404887d10fe0574405928109ca583c27c817b1001054e2c1802102a505962b6816507360b2415d8bbd06cb26d41e0848c85932efc2c382c885df243c2cf42bb8b0613aa0b2c16515e90746012856d0306008415d81d10b0e0bbc192c59f24ba209a177c32516f213045898b67116e203c1778b34864b00840c1802505760c940e8c59b06ca07445c7436583b22c041168af6857715b415d858706ca0e6c2cf88272436553c91c8d2086cb15b40b2cb43168a0e740b242bb97862efc5de865f0d9e160c15d40ad99ee2eec68a80ad1a2d0d7e3aa8958861b2d0c5a280ad1675060e0c18025061a31cc6488021173a161c199c39909d50c361998183061a150c29584bd15a10cce186851d030600942cd970b11820ccc0528671063e44b43318743223e1ab4b3c43458b0e0c8a186c183004200942b683330ce20c7c888830d0a6a17a419ac58706690c360c183330ada008418683359292167a199c183004200945e98d031aba0c962c3839509d50c663449062861b160c2c38bd68307060c1868d39004a0e4c2c384eb18f1060e1868021174215ac2de802503062e62186c5e3004a00841868587071e34e42758d14861b2eec185c24b178d0b262758d1c857b14ac2978d76828315b40a042739c521a1a120c6d52ac64bbc2764233abc61dfa10ccbb72ce62f52104cbc30b96028209bd6252c561e0409b882a83cf13d401b41df831a118a0c1c38d0b0a0ed43c7417f82ea06fc9f940f785a626a2053c34b05e20d1202ac22d1a7d01261698054804303dc01092930036012425e824b1a7d0126314801a804303dc0bf80250b364a4c00d80a7006e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a040ff811f0c6e08e2122c7392a5e001c2fd864b223108fe2a38e10847b17841d581d3039e19f40b941d78756152c26981d7083905e60bc9118846707a4111c57d052255bc01b421999ba32dc11f8cc482f3431487c90d9222205e48924211956a2b4411f8ac08413001c18041e9800e19c468f873d2259076621880950a15072e00396c283931cecaee41c7869609d20b2c34b2bbd05460338bf08283162c0dc857306e504b6003828c82270e641e88e7b0a7e09fa082c3b50ef103ce1c980670fc60d3467c40e5a1ae1c9a002c007000903560038ae6819b0d2cb2f40c595c22b1c2bb83492d6103060038740815f162414240ad8aee1eba050c007297101f626785230c4d01760039642804313942498722800f001c144802080af4944000403dac620fdc0c580c080731ba4ba6402985ba0b8c5fc40258b7e57f4013401f8d121ee40848ae48017486c3c0839f1b72072c32b80bf2905001e00587f7000d006e00f82ba800f002c003801b01420ef401c856f00421f1401481830516389c00880ed005a09ec3758cfa8037008402b80070036009425d8bbb04222e32012cbc304222e52003c00b000e161c01c856f0782389c40780ed017e07949c981c8800f0094010800700ae002c0c18735051600440168be709762fd2012c03900ae046c29280cd000e00941df83bb0e6a2eaa012c0070072015cacb887d10161a3c39a8bf109762f92003c057007215bc01e80070142017401488331a16097c122400780ae00f41e080070072076466a87b71ad1001e01c83970b0e046c365834f004a1f6c3ee85c70f02001a02ec3c100b9015e00580a5007215bc02b8587027e04f405f80ed00fa02841de81c680fb08cc0e4405d86d200e202bc00b0042029401c803d027e02fc06d80d500ae006c072828b176a00b40a18bbe80af15bc156403d807215bc0108057003608f401e4057804200e42b782fb027208f410c403d81422edc1df82c2804b161c1d9803c801700842cd805d001659f401280210016041401c856f00ae01f407588c12c69015e2b780c48017002c02e859b00ae1ce4a9790dd0c961dc202bc02500ba00e42b78d3d0e5a58d2005c00b004b0084012805d0b3659f4012805d098214bc2c28021020a00e42b7859f104e486c05680af0782015a057c23d17b50096057805d0072046c2cd852f0e6a03342608739004a0f9c1a98bc2819b16142b783c12e3621a4b1a859f0f8a209441380290f02001c050824519fd02be02e80390ade008429780f30036028406683bf00ad001e90992170ade06dc1cb81c92a4207e4057803302a2001a066c5850b3e20bc3ae882524260334b3d88fb0baa0822066cbdb048a2eb202ec11300b901f611e8d2880bb050402e955f0b0a00e42b787c5005203345dc89af19ea0e7c27586eb00f9033601c955f0ade1f14066824b139a049a066c24b1789017639a805c818b08f45e8405d8282002e096803919a215bc3e2802900ba002c68080a107220fc429581648017017466881d91aaa002c6b8405d99a215bc3e28029177207645ef400b81d615bc3e283910b0a06dc1a7967b11ea241c2e396f10fb60314066815100ba4f4c0fc800a8283044c0108139028200e429780a10ade58d41df87c50052015c5da4141807203ce297856f0b0a0c92003c0f3000d02b6927803980421ffc01c403d869e5bc201cc2af0042029409f80db01aa0a2c01681391c4e03b401c8afd25422dba01cc56b055e008401e80a5027e036c06a828b005a044c09c8e2701da00e40a080a103d202b4072830c815b15ac5af945510fa220c40580ad16b907a657a8af901cb039473e4141804200f415780a5027e036c71381410c8207a411192950946544cb9f41e9804200f409c82af014a389c0768113027e036c06a828b005a15ac01c8141057a19042cd8b5f128219dc0f48b4a82830abc0528021027204fc06d80d5051600b45778b150782565c43f87cb14222c2a01cc021059200e457a86e715dd00e6b14814100710b261da8585071a0d3cb788b01050a2bfa15ec24b15ed0aee1aa87d10d3d0abe010803d0272044c1578afb16ca557c2b58b0f2d2203b4ac98868855f008401e8139096a5d6457e8b1101465a4407682af16b654bc5a780e504962d02157c56d2c51044e34481092d2253f201ec021007a0e8c157803d022614ec2cd873907ce092c1a98b48822700f401083a302260abe21380dd039e17643fd427d83061fe2089c27d055e0aec59881132c010aee12582af807a166c39c952f07ce0d4c584427d80421d1c01e402d89a600b20a0c525005100f601e87ff004100f601e8b6309762d6a01ec2bb007a050469c8b04828300f415d96cf0a7609f45be403d82820abc0108139007a2bca157c021020a0aba15dc2bb0b0e0af418442c38f8a00a215ec2bb02830e4c0a042bb8042006c58282af89762bf2145c80f01220202143c5bf0a2909062b98240850b148c4474273869e1e2a136c57309d108fe2b995aa845b1624b07420b814232fa014c2fb0051060e06a826c82bb06f434b41378b2a19fa096c1390041006e082801a824f55440934039a5422d12012c24b179d008601c8021004a31e41258c86804300e42b480210b0e14ac19980252c6a31c2089d2610b95008601c8021004a2e641cc874e807300940c18113025a) (q (ReplayFast.packedGroup 6 0x362a177c00716fd0b760038d908593001c6a842c5800e35ca161c00715b90af60038d108577001c66f42ad800e3272153c2a71a4a0ab45a4952d1a410abeb9681b0854f0ab41538b48855b0ab41488d24855b001cb098d26854f001c693858f1a4255344358533054b386c2a5956e851b4a4c66083eb1a3501fe0399270804300845a5807f16a6019c5a84021800e01fc5aa87372c0a001c37c8b530dd23f242c4828d101a2d5428e86df0ace2d3c5a88269099e00844bb886a80ff001c5aa8533000e01fc9668b5482c7058c3428dd480ff001c5aa807f169614ccb02407f800e2d5413485670a960ed47df886b242601fc5a687ab0a624a8c9ab407f84d22d445a7852d054e001c5aa8591051a1d5c3fe871d0e2a0d1c3708533169e0ab42a5851126ae10645a683fd08c201fc15242ad800e55bc5aa42a796a22a4443592130ae614b413483b5051a20341fe84e50a82572c38496f4854b001c146880d16aa14cc0d98b4f029e2752146c871051a0a945a5428d800e0a3457b887110fe2d54153853b0e6e57bc33b8b5104d215cc44a8722854f21c45a882690ae61c8c32e8b4e851b0a9c5a58735051a295a153c871054b2a445a8428d851a14ec25f8b4e851b001c5aa929316621ec43c98b4f061e2c7a02cc58d07b9015e02b805885131ceca9e8738850b02cc099966684ff09acb4c925484f315f4917823282c3163c440810702c216a213ac6b30d62121c3a4425f8b261e9c47042498a6e56ca11ed623232508961128b0701962c42112c0c70192300a107c06f0869047608e8181874e0d54b38831505fe18dc17a80b0823b06041bb811c83034ccc922401d823600641488355003a05bc01b82f32bd2178406b81810b7e024c0d441d580f6054e24f94e88227001c0568b611ad6001c684924f0fd621c207bd56303aa21d2056c007015a03dc0898d2316f60d3c927886b10ee1f243ae8dab08be2fcc677886f1a9a0284410411381ee044ca9880ad02a654c4112834f0b5e0e3c10782d308be1f6c0668e651a8d0896a9885af19f632f41a682d30af60fa473d4153968a2d4c1398b36822702b407b81532c820d3c1da838f1602163436881b916a61f5c08982790f85054e5a28e191a2d03de07980ad000e03dc1128589050a2dda07bc007076a2d1c124959681e7054c05680f3044a54c407b80af166903ce0a980ad2a6203cc03382d31975054e0568e9f071e08f41c78af50dd2054a125c83111ae0002122c0a50c9509065938189163d045604b81d8815b02b408a8b4518f6090409c8bbe848303ac67d41158dd204541208af50726054a120c391047b0ed4acb887d036e270444187910f021624374857b00ce2ef432c827a822b04e40338c78815b02b41da81152c7e2ca208ac589050a089459340ad815a04e4b208114815b04e41da959710fa486c2c48285044a0a9c0568b6c844b0ed4adf420f99d20d8c66541d9810204fa0ebc6d1041d071ebae90d083333fbc88c91111d224312062c52d15760314556417982ca154c71591a50e1647ca0b2c6c9105a38ac8f38711234d016688880592231047e003860280c3001c62340598e0e0002029c6bd102a117422891c0804b001c3388812803308cc2ec8291006e0eac012826b078657e420e84e301ae16fc1c38233004a55f492d83ab2bf20f0c13585d9052200dc0dd85330a6a069404581d30e720e242a6805305f20064a57835d0631014e2dd85c30609009611985d9052200dc01285330b1e15f402c85a700a60634ac287370ce219e4208864b086255ac8489381096601a419e8e8902f1009600382330bb20a4401b811f02ca066401284110ce2347c0f8909100e608940308291006e02ac1208167030e06aa030d447031a014c2ca843102c61a140bc4025800e06640b2811f046617641488037075601cc20b82251a3e07c4030966106ea0ddc14f80d703b20092030c23d068e17641d583db038e075c1208167030e4f940718061054109061d583f903020a7a11ec5d90756187c7b3861106ee18e20f8c0071031071e003818d012a06ac0a78c4f1866309c2bb95a08333059408f8233052200dc1ab952f0cb6591430f818129061ce4356864c82cb001c08f86e104660a4401b8e1d0a3a066468f8165068e2e4c1e0858d2bbd05960038f67075a2e4c6198c270b1a05920ccc291006e047c28385050466176470e8e0906ae54bc1ba8199004a035ca418e3b269d0666003811f0466591414880370a3a38740498d1f033204be7f7812f21b106660038abd14ee2b2c2c681c6823f08cc2ec8291006e0eac338811f047a059c0cc81f103020fe493f8173032e5634a4141f1823e0a44ab4803683330a4401b823d02ce38241ab952f06ea1ce4340865b030249fca41854b0a9202c42178510823f001c08f82330ce2347c14880370a6a09142ec8e1d0756066405581f1068e06940e981cf0ace4d0c7ea8007157a2abcb588aca83e3001c08f82330bb20a4401b853501563d9c1ba802501ae522454641998b2a1764704835706ea009434080d72eee49fca4181990a965b24058411f84660a4401b85d9023e07c211cc18d034601bc0e9854b1efd07fe35682a483e3001c00b85350a3a07c42a59445029e313c6138c55188e0ff4120411f800e0a4401b82330ce2347c29a82451c120d5c04982c506ea) (ReplayFast.packedGroup 6 0x2ca43748589294e05dc700887f2502574c593413780b23874578411586962c7a02ccb27066a04dc5908573022a2c7c37594572a9200045948b1d00e6532c299805906a649c43264137822a2cb42c683c1026e294c1728b1f069a1bac7dd4115822a2c9a09bcb27026e2cb408ac11516421e5c58f413782d22c8409b858d07322c74af28b1b1d7e21f490d8b250cba15dc366872282d30e4c09bc137164a16340528db3272a2c6a09cc13301b104de59184b7164901661e08058822b2c9c19a873714422c8c296811506a64dca08acb270d9e15cc19a8b1d0ce21ebc8f585331651044e00086e9006d044607783488203197432f8ba0801b1cac5f5400986e20f0c1ef810906ae03d432b838306e206ec004800d05424d340d78a7b1e6619146f4400d86ae0d4c1098220801303d432b800d1c6e002207bc0d50ae60f3c26c80ef2a920fb2077ce1d0e6a1d82070c11b0ec1024604884eb069a001426c409189d600142604063867a0d741708308806717bc2fa86b4804321f4441827b0f02486c3c8954d01dd006e1cf83391432377c4358033242e07e40f184d103c9002e00580210ffe044c03181010122038477a87bd060618743218181027a023c00d827c81c31ffc09c8021001607ea048c3a70272002c08081831c4e0244145880f02121f4400982f3065a0ca498685b505262a82040d403283251aa031c0a5014602340c1800b084e008408981dd074e040404b8683065a4c3429c96fd086a1924360846107c612a40c484a28043060c01085df11521462010c1830202008400581a9027a040c3e881e88043060c010400b8306018c0058021831a16fc0c381148017018c1d1810107be0dd40c1800b2bf6177c0d4400b8ffe060c03181010afe0e8c1ef8377022203841f387390b2a0dec1bc932b029e05a40d8813d027e147408180db01021f440bf84d309ee19c424f84a1026e1b849a081f104c218b400580210696453411e915f04320acc8d64021804203dc237400b86460f5438a85790016217a0f8c1ff00c23aec1a2834b06c905a60c1808d03ba1462031c7ff0e6a018c1fc834509ce4acc3d780a3011e12cc00d81d880c7046c08083cb07460f7c1bb80a10df20f9c39c869103e20dd43ff873503060d2c0b4813d01da040c0ec80630692006c1fb40638696163403183cd0f5254e2031c01b0fa20da4031830c82d3028c2ef836906920c341b2816900c74acc1cf957900c507c613b916105da1f0440384bd086e03848ca8451089e10e480391a7285e4672080c1390ffe04041a983570a150696b7e936682031ffc0d2811306aa04e40fd405d8702069402e80a306ae5b7c089405d834a04e41c081f102021ce402e80ad07ea0ccc22f8e81077d07c60f882cc88531a8434d86a323dd0b363a182cd03950c1617f865d06090e0609c81a518ca0d541a981fa85ef18747c8813c83f70da41868349068a07ec19e42038e7a1ad20d2c1a5031a066c0c381d8834b146c2ca8347027e04f417b80db01ba042408181d9002622a426984290a3a0694afd84f70afe0e0435c8137090e12849a082030d5e148412995e684071b8406e86690536080c12e95e1061910a628d813d02060bdc0ec84d3002604fc06e81ab08521494217850285ef146c0c1813f027a036c06e8103004e004c454802d0a3e289429295fb0a420bdc26a83570e865b0427b912c8a4b134c0d2857f0d19148626995fb01c60db4150451f8a3604fc06d8183027a040c013802d021210ac14d851f253e4afc12e451f8a3604f409f80db0306040c013802d09a9146e0c185df0342134c2ca81a70a2a57ec17b8429085e1bda28cc427014604e4285c30d06920d94aa8834489ab0c24ba98060877b066c2e942eb89aa5c1a153d6f506290a36039841484570a9c5e183bd05d62afc1158b490a160a34685422b845609e2175cd210a16342c1538bc319fe14645a482eb0312349228cc50b1a160a9c5e181c32d9e02b2285c2a717860ef470e94a7045634940bb8b490f5a3482003c00726390b3600382cc8a0f001c3b24505800e4b6a123c007048d13fe0038a1489fb001c52344f9800e50da27bc0071a3d13d600396b289db001c95a44eb800e591a274c00726a5139e0038d4c89c7001c4ee44e1800e22e226cc007159513360038aae8997001c63644c9800e2eca263c0071491130e0038aec8983001c56944bd800e133225dc007199912d60038b548967001c67e44b1800e350a254c0071a75129e0038d308947001c6bc448d800e360a245c00717dd11be0038d4888c7001c6754461800e35f222fc0071ad5115e0038d92885b001c5f0440b800e2c0a200c00717d10fe60038bcc87ef001c5e043f5800e2f621f8c00717ed0fb60038a7687d7001c6b043e3800e35621eec0071add0f5e0038c7c87ab001c68c43cf800e2af21e6c0071a450efe0038d08877b001c69343a9800e2a7a1cdc00719150e5e0038ba4871b001c6524387800e32521bfc00719650dce0038caa86d3001c62c4365800e309a1afc00718310d760038c088693001c5c94345800e30ca19ec007187d0cd60038b2a8667001c5b04325800e2daa191c007168d0c660038b76862f001c5304315800e3152186c007162d0c2e0038c4e8613001c62e4305800e3392180c00716710bfe0038cf285fb001c66c42f9800e))) (q (ReplayFast.packedGroup 6 0xf740f983f1059203ac17741b982c2033c17f82c9005a0fc4002822b01820f0c7b396a505dd033e0f880cf02c203c40fa40cf83e203b40fd800b06fe0e74133963107e206e416480f309da4b14439886b0f6654dc147822b019e19b417741fb80160dfc16983dd056a38741f895ef10fa486c005837f258a03ca0fcc00b06fd07d601683f083e300b41f8906d05910306060816083d70b9c13581ea83c310140f041b784ae192a0d7c08d077906360d7818d036e40620f5c3c302120e120f2cb95047e315a0f1c537101e029409cc139027907761eb92c507a907163b890dc82c7058c32f865d1805058e0798663181505761eb83231c320f52085c277021637140638b64821b183c9f8410b818a3712026c6370099032e2d686de81931b4415e40c58192032c02c408785aa0d7201ed293099900b670e802d0a6607a401e802d0a66001201ece1d2d9e00b428e85330122130427e811701a900b60c581dd007a00b4a658150807b077470e95b2805b04342fe810b03ba00b40f9818b2c6258bc1bb836b007a021cb678e1d0b2e05440b18073085e1bdc2e480c4821b17f4085962f06ea58c40c581ab2bf6078a062c5ab259a159c0a781fd021a06c41a380c504320e4c0ae81c505b22d3459f958116cd057655b87bf1585031602982530d5a0a840739489261e031432a410d850a068408681f50c990436348829f0ce604340ae9567232644ec27c91aa82bb0794368815c83cb464c22691a082bb05745518ab908662a4a0aec4b9082643a2086c6ff069e0d3455984b919ed042e0ee803d2c625b3c0c58e1d0b2e0544ad9816300e64a3408581fd06b20aba085d62f06d60dd40c58e1d035624c4b8e833106b100b60c59631021a58bc1ba80871c3a00b40d595fb021608c404e8041986e30e44cd8c3a805b062c0ee9631007a021cb678e1d029e07f4016877503620d1c020810b008e07ac0ae8b3d156a34046818d0501920ff40f241eb9a5634a4696805b16962b0406481e58a5a416a0aec2f1259a159c18f958880833874b1881fd031600b40d88347029e00f4b67967f29120842016d631021a07f4b17837b007a021cb67818b1c3a0a140d0804102ba042c0b9802d2c8a0c7c0f290e906962ad468084b91a050796695805b16962b04064905e83c7027408541dd9c3a07a40ee818b2c6207f40d541ddac6222a4b67810b013a13fa0e4c31709b20f3c31080d4810f062c0439631021a042c016828d0c69071672a841a810b0e9c15182c7053d006e1cf80850b1a006a0dbc1af0886408a0d7c18d08b2110480d418d88ba116c18d41899fb2113c7ee41878dd213720c0c0251b1d05ee07c943482d302b418f41558a9a50e20a8c1732add0506299813596c600945be40f3826a351417c81410456582c5b980f31b0904d609a8d891ac60be40a0822b2c162dcc1c885890dd204141a68d44826b0be40a0822b2c162dcc6b185331a8a0d343758d85000215d4628890700e60d5409a414185f605046b181511c3a2fac6c285732a9235120a8cd631a8a36240a880ef17d5054650887cd102e13ec6c2414184560be40a8814116e615f4012956f1b11054617c83cb04f22dccb3d87dd0f02566c6c241418456070c056963f075a0eccb178bea826b053c87181b309be4c7c86f40f38af60e7caa686cf10d603949098d892b4e38745f5402581e60094079858b07660e440a086e92b2e041413d887d11060d1c07687810f22315c6f880a302ee06a40e28134828305a42ba80f30b160ecc0dc86e902aa107c13d8419090203b498a411990d621d490b83d90eee3c52079c16902a205046a586ef069a04645bc83912a6233b41da83cb09de03cc12495970fc635ec43f8c5705a6149c3ab80a306aa32b43b7871a828305441da814082ab148c267846a8283565c43f9281093208b208cc1690232070caca960b045605045f88cad2a6214ec1398cec8283582c057822a8233070c012c02500ce2de2012c0252c16565411580671b0a32b4330853a804b0ecc177802518ca0be408c837e804b0e4c1e58743098e08ac1a786d105ba009433884cf0a4601f46d48573152205540a091eb0dca1bb4438819f101a0be485584e5090a120c0bd83fe82d3019c16e416182d2058456a84c315d22b340c483ef0a6616aa0b4c73b02c305840778a7882c3058457485732a922b320b0c22b09860584b058a6282c32ba41cf954f10d6484cad38acc822b04541c382db0995045616b82e105f903fe8c2869d230102f605e87350d221cec08a825e817b02f494982ba817b12a41db8161064a03bc1f182db017a0ab4133865f03d603fc15e40bd82c202f419241618e6a15ec25483b707c6002cb4082ac826f3a6437a411582c216aa083c6910391006e0db865d00350166083805915e22c7c08a81f316362c942bb87be822b2ca4083805915e20cd458f82f105f6164c08a963b02ee529c0f78b21078e02b44d4923d14a5041e083813716420cd49668b1f0a3a0d343758b27022f1b3c2b99688820f041c09b8b21163a016457883350ace168c9498b2700ce05a4594923d100a294a083c137164201645788335022e294c36f810711020904a0285ab0a122ca208bc11b026e01645788b2501ce045c2bb8b2702d304dc59083b50d9e39ec1a68b1e822f045c91e4137963e0cd402c8af1026e) (q (ReplayFast.packedGroup 6 0x4c400d8019073e041c6ab8d550aea039408c410780360064083802d17a1039636780e4820f006c00c8d550232018409886eb01933844b06887c817b01cca23401b803639f400d86712ace44b200dc0610262006c39b80c91c320b1200dc01b1c3a02f408c806102620e7c2bd8107294e05dc1dd80e50f5a042c64d956706a60e8436494a7030a0f14b438e450b2638740de808b2cd24f64325819302be059405d83890b460caa05ec037017a35fa085c0610262565c3d6887d243648e46bd410780c204c470e81190092032423090d72471006e00d811900c204c45ee95a710fa58346b840c981ae0ab200dc061026238641cf811900362e7c5f1955d1e1229c443581eb24262eba00dc0610262569cab983c12aba006a030c21900c200641f182c5009203bc216810705760f0c064820d055a04641ce8786819300641f1810705760f0c077842d058a091c2bb80c908e60ab2064c2c3000a03240dd8e56820f00641f182c501ae0ab413382ad073a198c2bb801907c603bc216811902d60782030c10700320f8c03082bb01ae0b1432e8691055a16e41be4061820e00641f18061074a57e2083c10b0386582c083811d258a59d455b959518e9041e435960b0386041c077810b0d22063c5388bb92b2a1b442dc855483c34b1439186cf1935070e25f810b020e03bc5ee81bb023b047439186cf1ae106ee435818fa426070a085c08b0376042caca818f01de54f432e8ad717ba4c1c1098cda831f006432e8d528217197432f8c98803300640fa81308033042c00c81e115320854538818f15ad08560f0801915324a4c55483b115ad07d611081e1079609e208ec5730aee35c200cc2210796006408e813080330064085c1190af622b43ee8781021500660fa82fb03c20ed400c963f026107d608c834d03c20854538811904422adcb0581310b021f6c9098e0103e9085608c822103c22adcb0580eb026107860f0821d042a5a4407687df04f61e34374921b152235da10ec2212c26087409841e1876a0784b678bdf2dea0d3408c422990d65532110c119069a0ebcb7a84a2843b03ac08c41c3ab4e0462085c11b03865dac05f810b06ce08743ee921b152235c210ec3b507220f4c1a38c41043a04643238d0c820b0e4c08242159886019c622418f8ca20462092c1250e3e29ca0c4c18908a2117484a410b82162122098c21515f604c45ac8325294e05dc0c78b6902321ba4700858910fe4a04ae98b66842b063c5b494570231063e192853316ca15dc0c78afb042a21ac9628b2302622d6493a8b3f0f322c3a10ac3250b1e0a920c7c1311c3a2d62098c3b5023211a45b3411dab2a09e208cc11d1a5204641108bc4823304746948119095254c466281e1031e34d41d88c82823b12a408e87370b5614cc0f0411d9a6a0464254811b1a7a02f45e288570aee197400d8b4d2b2a320c2dc839d1ec61a6c86a4119823234a4254811d169a04c4ab08d3c826304c408c8d29095204745a680ef178a54f40dd8ac3260e331404582138786496c1358311003104c608e8b4d1586320c0988d3d0cbe0b8c2dc90d4826304646949561095104761cf81191a522b0c2548d3512aa1dfc3c28789242e1ecc43b83391a7a1cdc08e8cc50786085492792c5112233d4641865704d60f8208ec1191a522b0c254830f19061e4c0988bc482330f2c5618d351f12320c1148d3d076a04645e2822d2c2a084c615811d2c620782116d6f51a6d08a67c48c8309520c84aae83b324562d341178bc4844334d408cc4a902320866b0981e0842709e42544119969a15e41c883b302322b0c1b08367140e1e2443b87050e4d04662c681192a9a34da104c35503d107e635191f083e72b045688a5906c62ad20f0c4950dd255d20e4c2fb03d203bc2648463290212ea06bc0d7001600f20bec3a32bea516c2f581e082df035c0058005004104e609c813e81af002c2ec83a300320a440b795e9245e0d4c01b80d70a9a22a42df80270bba06a411c80690d760bd493182d0807b03040108005007a102c25a832303e60f043bd82f10696384413d833310fe03c43e5830106860f0cacf8229072a4a9402c40cd8dd60eec1a582f124261f24066877d0e5e0d0c26482652c0500f6010803d07f200141fb8621091500f601e802109c6001409384b2807b41b401080f1000a5464927820b01d60824aed81dc8043138418b803d07da13640e482fb0af60e7c27e80212b4d049e7408126807b0c5c01e84c1072202440be405d83f221f201ed4cf079e0c5c2bd927510d6484c01e945500b9084639b8a2083ff1b4411541fd8a6606aa0fdc6eb094d07e690d8a9101a907d6016803683e71bac25a41f18dd611ba0dcc1b905aa0e6c1a583d6837312ec1a5820a82fb130427e8105019f162402e40c1805a04b202ec02d07dd012606781b90182033c024822b06aa0c22024c2dd03e205f417f80cf00ba0f7416483b70ae601241bf417d85920bc40be41f1819e06e61ab830882fb033c1a382c90372115cb1d82c902ee05f443783f08373033c16481f307e206e41a983c30e7208ac947955105dd06e60f983f105920f743cb82dc819f0b2406784570372058470088850eba0b0416483dd000a191c11541b983f20b2406784570f3e03ca067c2c9019e0bfc0dc81f307e20b040f8866d04565464ab182dc83e3) (ReplayFast.packedGroup 6 0x70e87c9107041a44620e0c53324f106f608d802d006e13bc07040298052306c16a8c0a834b0724105419b845a06ec7fb405f8c9e017c30782bf278d05d6b3f8174832302a401c4189847a44420abd0f3037644320a7c1a7033a0baa08bc4b1069a0ebcb7a848c815f32847cf80af15360f2c1c681bd02ae559464240af822e31dc1a780af0719045e642838d2c1601641a680eb0dd62e846508067022e20e465140af829e584c057414f98ee01642068ca0815f328c0578ca08203565c080887d029e486ca9e80f12a9d0616a0686de82ef05dca534173aa8a21f4ad3416b884a1e6a0b4c401072e10cc2644127abe20fd207cc4e9067903c61cf839d00b1010629980ac8073044401c80410422066ca5380f101f2049c0a886e103c9049e0888039008203e437c80a504220d4c0cd81a7006e07fc3388127030a11b402b4127832239848f440f981e2068408880392a7a066ca5380f915de2c2c1dc858d0dd61cc443e921b2cea2c4207cc0f10336044401c94a7068e03e45c382f12afe2e3a07cc0f12aa2253c09340f1822200e40208211014a0d4c0d0953d045629fc584955d18450106020819b022200e41a981a12a7a529c1a392f3038603e42c68ee9161603c460e40f995de2e14078d24f0da221c43ab87170e3a1bac11e8c2e8083066c088803900820d4c0d0953d294e08ac5ca8c352aa22c62020c0390222069cb024039807250c401c804104f203c407c81110336069c0d08169011a16acab881af03de177c0b5956f02e64ffc3dc80fd03064ba4b6986ab21a505ae1a38265020a06940ef8aff17aa24d45f641698342069c07c80f1008200e4088819b068e07040ef81a529965bf40828151041d00e602080f101f204440cd81a703420d1c05281692ae207bc118818902d609c40f6821d0a9e07040ef86c929960c4c18e800102a20e240da8039075a188a10ec48f022107b633881df171d06260d38111014a066c2338273031105ae05280f1008206840d380f917060d1c0b581c195fe2f540e08bc883bf1e7417441c1875e0e4445687dd2436037c50386be82d307040df8230801b039c0064143850a12ba082c21d220244340fa90f281e303c40a1864b034e50c40b48104835f08bc0f090f082d303c439d4105a22a43f4120911c81e304140a180f90222066c0d392cd0a9615340f7816901e202342ef826503d905a608881a703364b342a581ef0b2204140a180f9068e05cc0ef86e127fe05a4055803f04ee08a452c41698b561644a1892cd0a96177c07e92e90d5604ecb6a80bf035e281470d877e820b04440cd81a7068e4b340b481730dc216340824169834e050c0b4806f24d210d49b596fd00ad05a608881a70b56050ca1880f903364cf410e827d0d56097c0b4421d8506087412090ee850743fc10690f084fb069c0cd8189806e1be40c44277aca23df20a1c0f90222069c1a380a504ee00dc2c5827901e20e4cba094f70fb619dc90b96071e2903c601b827d01e254b456840f182864a8407680f125d21a24661427d94b21ba413d80ed01e22ccc34492e884f3069cad9811084ef04440cd81a704ed08a615c8ad11c3608a213bc403259909ce2c784672ae2144a136c26d042a07ac8e3426da3ae06ec8dd41ed8b2207b2132d41904c905a60b48671239e47940fa91dc84cb03f4974425f811a029496695712e0e177c07e87a283df5c1c1ac41af847a2d720c8c4f309e242a207cc11104f206842be81d306da4d940d380d32ae206ba020c1a1034e066c0888191034e011404f80410342069c0cd811101f2164c0f783c7007e010c1d6837706d60dd414f8a7d06b20cc43648347259a159c73d40f98b2607bc1ba9435012e03e4ab8814c8323164c0f78375259a5b740c8424b823600f2088c111068e0cf41a283af054d0446125803d06a60d941a281a1288a04442b3954884970d4c1b281a7014a025c3688411061619c418a8021047a471a124d15d21560d048fe4247886e12f2044c4370111006622a80188483114c00c423f8972006211ec52d003108e626280188467114400c422f889e0062116c45b003108862248018843b111c00c421b888a006210cc443003108562208018842710fc00c420d887a00620fac43b003107ae21c801883cf117400c41e188b200620e1c63100310406291810082a314cc0a84137a9fe04da086c1331039017e02f810c837b046c13c41bb889a00620c9c50706b9063e9548060831b0a0c10d40cd87ee0fe439e80d7072e0e54066886b2a9e122a066c3bb0dd6484c7d480cc8313092c4f54185a3c2475c852851703cd049613583a307860e22080c6dd04da1b3c2b9835b101a561a006c5b9024a411c080800c8303018425286b282df186c0a9c153086905ae3b990cc82cb1a8434d91a882bf036409f405380a611fc00c413182a6135a03cc4b7003100960da802500f104760c08d6882331d8c380410b84aa192a083c08301e6041c86a86a3222d041e34e8106804710a401190d4810302040a64107a1e6434c350849301e503de046932881cb00640c4926918fd035654480671505033e23e818d0031018623d844b00310176002801a80430ff400c401b80ba035400d84d92a7221f490d802116e205bc1d4405d80361364260805d2a71006e2c6801a804303dc11980208037033c1f6401980c2)))) (q (q (ReplayFast.packedGroup 6 0x406025813e80b32a7402c8a97076a11a454a405982020fbc54e8e1d14ce2a54ad392610036558caa68a932c160162080c139152e2a7400d810106b60f043dd817714cd04e60338a9c823f2a0453f955114a1017602e811e821f03741d58281021e39dc0e7412f8fe20602091d309000650f2069d60b00350346185835d08660d7a059c133094a1abc083409b813608bc0f591da8137472c10c91b8811f08e411f80f281071c448834029810601da00cc02900320884877400d83fe048a001c5eb0c7a18fc2db808b001a0124079823f02c2000c0dd8493046607ac75991030136095c81290330b4604f4047816e8137012411f8161092607ac88180a31d6608cc0dd808b204a40cc18385a303aa04f2001c63f0bde02cc00182570189000e31f85ef0166000c12780c48007003431e863f01e608fc2f885eb0bde02cc00185ef0bd6020a001d0f5217a058412c8133219a43bc857906b0c2a0ac404d8003056d02ce006863d0c7e03cc11f81610146003431e863f01e608fc0b080490bde17ac2f680b3045a04f407e825b0a6603448e340b3847e05848099011092e3f4409e80b304b60346024853302e607fa062cfe5043643ba057c2331fd901f6350869301a5003631f8079001a01540bf863f0bde17ac03e80a3027a0204252825b0a6604bc086869b206101f6006817f0c7e01e42f785eb0bda197c3508077015e56545ad80a318ce04346818d5d0a66056c03e8d5e815f56540518c670082043203bc0af191d00360bf863f00f217c42f585ed0c7a1cd4006807706ae028c299813880ef100403b80d1018a035c27640c59b7221ac90995a7096101de1d280c509da123436781d0801b05fc31f85f10bde17b431e8077011e49a40518357001a0fa409140778b6e16ec03b417f8c7e01e411c862d02fe2974570823d0d9e553443887570e2a1bac562417f8446006a0b6c0810d421a4c8b682331ff9034e8b681eb22ed020604081eb04364042040d1b904664072034c0690afa577407b873b0512094493f4069ac1615f4729808102ce05b41f4867100d2034c12885df027a05fc03a85370dc502062be81d306da4d94069960b07d219c40c481330bbe0294046933b033a02020c4c57d1ca6123c0bfc13d0222048c03a84a5105101a60b3813f101e04ec03485df03460994088826c82fb4024119919682eb30ec61e8b0d0fea307a0b9d5d506aa56f43e84157987a2c3460f8e81171105167f990fd0426442a097c233045a470a094c1b30e96014a092c07501fa127c3e8802702ce05fa091c1232376086c8094123846607ba08bc117239208cc8144117837608b480b4111a9fe50c409f410d8336459c1198ff881e306bc0ab40e181c243cc0f5910081c308bc10c90ee818f064c19e40918fbe57bc0768677046900f601e809100160162048c4b501a20ccc048840b0f2e0c62048c0910036076c18640918236034419982df075e0e3c04883d10fba486c06340d181a20c0407095e50645038625a80d106024a4c20583c301ae03c4acf40d1896a034419182f101ae01641db80e109ea05cc20540e184961cd400d40d181a2102c06b805904ce03c425a833f10d6031a068c3c5241e0c32063cb710631031606e85f8810f01d40b7406d8d4207e202ac11707d500ae3678c3a80533f9c0fa8fe4803b011c999400da41a12ac536400980ba0794014800906ae06f4036800d00aa0002006c56127021be400687ab00fd00361ab86f90cb64d0403986e10ac2046c9c78261005602a420a8105108a18940d686f70b921b0c335801d2c16483475587d106ee003407396512bd500761ab811b044e00740ba948280db01b4a65800080db0174014800903ca1b84114806d06ae00d2036c3570ac2196c33896fd09564a7c0549203064e0962014c00903ca00a4000808700da031401a944b00a903160f281bd02360d4c01c867125e63fbc091812902424122036c02900da0872043c05d03ca5812014c05d03ca581400481e500e6087c94680290c9a0d4c1ed92f3225900a601483a3241a0f7c9798039025d015692990e90e16444201ac00113de1c2c384910c801301741e1800924b6021c90681e5023619c401a80d1240601540dc80e701890156338937300aa0b8c06381ff03122de202ad25b00a9034602e83c3241a19c41ef925b26e6021c0f2811b039a4c0c0ff82e300aa031682087112089015606280d0806b0f0c906867100120f7c1b7925b010e079408d92f3006a07341129048806b43a402a90b5035a06cca71810d211206348244009810e01741e1920d055607941ab803902220e8c135840902fa03842c7841d0ce200240d5803525e606648444009874609ac1e1841d06ae065cb668515295e05142108009024904461ab8039010e0f0c90686710222046c7f781290373039c824411186ae4834979408780ba046c111405d8236072402e80870786092c1d28f6709ee19c4afc8111025d021e0e481b901ae0d5c1a98087034907960f281e9046206e608d805d0ce213dc06b81bd07ce43a406681b907864cac7b3838b06de4accb4f87268463079408d805d03d206f41ab834906ca0d14a40831484531ba410ec11b006d083680a81eb2041082e12682530fdd07be0f5901e83db1bec93841e98392079629980e0831f0984131807b031d072608d805d03d1) (q (ReplayFast.packedGroup 6 0x34c0668031008a440438980d3019a00c40228e2123aa157438791d6808b01140378467015500ae1518064802f145c30c8204801f003c00b80aa8033000c21280188007006430d80cd000e000c100864906aa00ac0ad80f9014a06cc0d885510d5605c428785bf01ae013405c81f7080e0f24154402b8032186c0018649115200d40aa8e210cde027404980a3004e02d415180288007006406680d3000600ac01c806f2a1200c4afb402b8032186c003807300960d1c06685ed0bde01a400185f1006a055407c80a50282159c3558197021a554cb869727206e1a64607813f017e00ac0ef88f51625012e00192890be217b42f780cd25a629b405286ab0606043416580d702be303a00cc035019a034c0978511131a006471094f90db2017402580512912300402c401981a60334097851100e6034c066812f0a22263430c8019006a1bdc36180ef0c9211e401c832f065a0e9ca8e40ef86aa3c341214019819a034c0b8812f0a26065436c84790031037e04280070ab61672042c0d3000e01fc11b4079823e299203bc671063e01a607790270466471a01ac0cd014a01a40bf803502f605f2034c03502f6033402981a1032a05049f680cd0c9900d606680a5010a05fc03480cd010a037c9f6803480d3021406f80cd035a01e4052817f02f211dc13680770e2201a20bfc6ad08565144054800682f3143c0bc40df80f2033401c819104ae03c2042c0cd02fe3a64b3c817f255601742fa87f11d3253e406681b3068e06ac0c580a5025e0554069862d08ca1ab428885b90dc24e840428357291217e40f9930f07161c5c42f886524361d74b2e80de82ff0334052805302fb1ab42f5842b195e190a0bdc04f255502d607380b5241505ce063803080ef05cc10a807682ef43c40f590fe82e746640f5918e80d301a48da8219238101a60f5822f23a90016034800482d705ac002416f83fa0012020c041000905a62b0800482c30844002415d830a00120adc1c100090556b09800482a3078c00240cb819600120a0c151000904e60bd8004825f55c4002412d82aa0012093d5b30009045e0a08004822b1eac002410f8eea001207fd605000903e6ab7800481db4dcc00240dda79a001206bd2e90009034e2c7800481a3168400240cd8a660012063c5910009030e29b800481831cdc00240a58b560012050c5a9000902462d18004811f15f4002407783764632018c031014a01dc87f811103d643c203bc031014a0444036c215037643ba018c005014a025c051806d285e186c2d5957100621aac32492e900e603f41434031806201b6052811101e1018e03680fe809308b48f1403d807a08cc117902c807b47440f3901480670d4439d401ba59a0012005c08f00ee034a002c00500c6012439c81c4800f192c0018642800b0334002801b0016001c302952f05ed00c60518244800f030c003835700c6012418580910cba0d4c03183652b523d1a003c03300c6012439e8031018600cc1a38063009203040508657018e00f46dc886b2426001c09382fc800f030400385d6818f17ac002801b0756037406894d9039d028639e80c700c6012489190dd05b60282063c06300923d441f540338066030c03180c706ae1d0a063d52f041100ce060834901860d1c31680630092035caf7887d2436033406386a51b7200f44ae803281af0014399801a8187030c00540d180c6001400d866b04de2262066c0630e71031e03180490cba0c2a00cc0191fd243fc10990f08187018c16040a180c60c12048c06308565142044c56304b9018e00580050036035c09685950112018c1d0920d06a60dd4336803d1c1a21f43c6809080c702240058063014200f400580d702ba59cc0f840a1800a006c09680c3022207c427b867121f2008437584b080c7001400d80d71c2209ec43e80ed24365a440314089801604b406083f90dd60004039808907ee033437e969c8113035c0608397000a006c1a9866d007a3864200406383ba542c18540558d6a04f4097813e8067001400d873f00c60eac06e810f04fe46ba018c11521b9002e002801b00161cf401880490b7213b4050918505c2031a018c0050036002c018874501f20344050403181121654002873d0036002c01980310dc2028402a80c7258a21ac9098e11018214140b440c781820e5c1cd879706e5028606084a707ea0facb5783868063001400d800b0e7a02242ca8033014200c40fd4033800a006c34482752bad00c635380050036028c00580c704061acc0188673006617dc03084310845031e002801b0146002c95c8117028a4d8494880c706aa069427b867103960b4c124839a818f001400d80a3028a10c408b808b02fa096427583f3042e22a433680270afe1224a7440a18d4e001400d80a3206a08cc0f391d3020247d2044c0050e7a006c00580a10df2462c09c8691018e028c81a8089045a14e48f640c7800a006c3a280c68113091ca6d808882730284002801b0df2002c2dc84ed2241040602e941e814f4af40ce888080bb01140804005800a017203cc5f5263d01de03c808f02c101c613d81d6805330040144065814e019403b404d82461ab4038804c81df08b40dd901281a703bc539858d02722ae40698a5d158a54e443e921b2a9a2b8209ccae1158a03bca408a7281df04e40778ace827300b401b806715c1) (ReplayFast.packedGroup 6 0x125c82e821920b1008e06180cd00260084059800d81860334009808d01c25064006815c804310ac10780e08027004c06180cd031e00bc37c81870079006e02581010075004e0148023018604440d3813d019a004c325806100ea10d42158625004e009401e40138052008c0618111034e04fc05f813d019a0d5400d806100f6129404480c7001a004c0198020803700a401180c30222069c066804b03da001c00d842b00260092014c0c3034e04440668029009600ee00880c4805304f40308055094a007e00f86ae8047030c08881a7027a03341ab83530046030402081808047030c088813d019a192c0308075086a10ac312801300bd008606680ad023a045c11587f51ad9004606180cd007e004411781eb2202008406181eb007e03340088029033a425c0d381a3004617b4842910700764382011c0c3034e028c06e80cd0c92511c30e802300920cec19b915480933c2c8a4402380b634fc0338d408043030c066803f002207ac2499102802308bc025807b01ee506421a86af0046170c2db80f302560044249802122b214f48f74047a85e5064359403f8186007c117823307f6033401f902f0083012c0a2403f8186007c066803f0082083c3ad842a808308bc0f591de807f030c00f80a3019a012c3f480ca8067023c050402984663f9a013c0290d3a1a840118ffb04364c2c8b94013804e004c011813d094a0184017c0c30221004e06180270d22004c003861b020205b2013c027005e3acc06180330136008c037941900c60244045849c8067009c0178691018606dc03f8013000e448430d9633006645d40f5916a80671a6c0b2870523ed00be01380c3005e008c350869d1e6245a40318f2f03d602448b9806f093a5062017c6910026001c30d807c805300bc01492b9010100be014802f203a0864815402f83ce086c8ed4029815e43d4019802f00524ae40244033805e404495c902a805f079c808802903c24092014c0cd0921009e238943080370834119821b2379005608880f1008a005430d8006802b03c405286ab0182011420c804b003600542b3808f0ed2503408480290006057c034813f00ee1a641a381d7017e23d436882690f2e2d0a00ac0a50182000c33840138c2e001a008c493045e45f2006c00d095a04f403780d1095e04ec05b803f004e51ac00f801101d203340d180a3033a10d40a6970701c616dc1b68f7a8023003409e81a30511003600980fd001a004400f8111002a028c325816301350056088801f027e01840b6864b008212ac144896501d1004600680fd02060344048808b093e00449e781bf01ea0fcc01380cd00f61e5404c81628023004c00680fd0122007c045855f010e01642db80150022105414480e9016604fa00ac0910116157c0818130802700340d180fd020604fc023802702ce03a2006c0fd0206024400f808b002600bc0138033002a1d2c0a393cf00c2001c0b687d12dfa003200ac01f020600bc00a80fd004e007c019802f0026024404580cd03521044072804d1b9201440118061279e143402fc83b0079014632592950e75013602682530c95013609f829705261ffc048801f0116008c03080f300f64f3c0a5838907b604d408e8159004201340f38fe4809b046c80791cd22a63c748b4403382660a8ca7c810b020d00be00887a0802b040c00980fd0122007c0458015004e05249e7819d005e192ca0f803302da0102019c0330d3d0106936800c805f04dc030401f80a2195c07a86ad0182007c0268091011600d40ce819f1d32018403d936304c214049e7813d006e3f5406a401f806a1d840268051006a195c07a86ad01820344048808b005e01ec053801f01ee10d42e096fd0ffe060c02f813f027a076405f80db053a0a6c092825d2e4601040ba405f8ffe069c0d180a3012e0f2402f804102ad017e1d38118805f013402880351d321aa435680c100c2069c0d180a3012e017c0e18065063e0cbc14c832d0df20bd40174065806a1be405181a3034e1aa435680d101220194979802f812e028c046832f2e6e0a6405893770c560dd401780fb04750196046803529ea53bc3ff85df07ca02b405d832b2e5d017e04b80a30346069c32b80f5018217cc972867126f21b5c14a83a71ee2053c3a28139079101768b4821922c9014674c80510856001c07040518856014202cc07502a5014620c804d0122195c045800b00a203d402e805902790176081815280b300a4107404d9d320134078405180ba504a026c6ad0856001a025d42f04b604f2022c06d02ed010e0b08031013e003c20c80cd0073034c0978477082e01cc28840318152003c20c80cd01a604bc304400f8052003c054809d082100ae06681048053003c01580a9006200a41278257019a0294097802d006a021409180190d2219c486f90f5217a43dc87c805f0e0a01c2018c0cd015203c2015c0cd001e02a407880cd014a034c018812d006a003c054800b02d206ec0aa82550d56050c0154029819a04bc0b48084801f03340698045025e00e4007816b08da14444c690ff0106438200bc6ab0229003e0668017008a034c01880ab0086012c0788155019a00d40698031001e599c01c861b01be192407682070051012e09780d30a2202f40824017808a0334035806f012a005c08240458096034c0668031008a00e4870404b9c42))) (q (ReplayFast.packedGroup 4 0xc4066801a8013004c0048015001e10640154015808650c2004c009002e0d4c1ab8e1d02aa01e406680130029002600b835300125a4c00480cd038d005e0668129002703340219678800f054400a40058c2e001c97385ef021d000e001849b0026000c01b80190026000c0b08037101e02fc0a88347002e00145c8801d003e2d4c3cb8b5e803f15d423a81b5019100760028d651a8e03ac5ba4019818605cc95e40178026203c06181731c4e190400b8053094a1fc435740178026030c05487ce8027004400180150ec1000e0018013059e4ae4066840f00e6015a001c013019a000c02980190209000e06680ff01f205540098015000619c400b80a5008a048c20c850f281a003c0b78069021a00747e7930e802f033405280cd0026005407c854b01a6144420c800f0ce201a4987803502aa00b4091948901ae048407380d904164bca009c0c30026005c00dc1b3084a033c23c804f0db1005e06180a5013e003c20c80170071006620c800e80270644061967902c2190400c83588023004406686f8802300340668112800b001401b400d8186033400680110146136c000c1870001004606180cd0036003606181110026023406680c3001a0044a0c801f008d004606180e0801b004c00880cd0186008400681330046017404d86a101e6) (q (ReplayFast.packedGroup 1 0x3400080c30006002a000c0050df200140008007022500061ab8001000b00240018005019a037a002c0030012003c1ab8031000a0452007c0090006) (ReplayFast.packedGroup 0 0x4400181270002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38077 : (runProg 6 (evenMask 217) (s38077,get4 s38077 0) p38077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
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
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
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
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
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
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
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
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h40 h60 h62 h63 h64 h76 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38077 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,Z6829,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4538,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1730,(R Z5317 u20 20),Z1730,Z1730⟩,⟨Z2575,Z6082,Z2575,Z2575⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3884,(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R Z162 u12 12) u20 20)⟩,⟨Z1106,(R (R Z4787 u20 20) u91 91),Z1106,Z1106⟩,⟨Z1871,(R Z5443 u91 91),Z1871,Z1871⟩,⟨(R u103 Z2816 103),Z6272,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z332,Z4172,(R (R Z7455 u16 16) u80 80),Z332⟩,⟨Z1316,Z5067,Z1316,Z1316⟩,⟨Z2219,Z5598,Z2219,Z2219⟩,⟨(R u60 Z3054 60),Z6414,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4342 u106 106),(R (R Z7677 u64 64) u88 88),(R Z534 u12 12)⟩,⟨(R u93 Z1495 93),(R Z5193 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,(R (R Z5796 u102 102) u106 106),Z2382,Z2382⟩,⟨Z3452,Z6578,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,Z6854,(R u65 Z29 65)⟩,⟨Z930,(R (R Z4594 u102 102) u106 106),Z930,Z930⟩,⟨Z1789,(R Z5342 u20 20),Z1789,Z1789⟩,⟨(R u113 Z2613 113),Z6126,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z183,Z4007,Z7323,Z183⟩,⟨(R Z1143 u88 88),Z4809,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2019 103),(R (R Z5474 u102 102) u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u40 Z2856 40),(R (R Z6312 u16 16) u80 80),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u40 Z357 40),Z4210,(R (R Z7481 u16 16) u80 80),(R u40 Z357 40)⟩,⟨Z1348,Z5091,Z1348,Z1348⟩,⟨Z2244,(R Z5634 u106 106),Z2244,Z2244⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6452 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z605 76),Z4402,Z7715,(R u76 Z605 76)⟩,⟨(R u93 Z1527 93),(R Z5213 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2467,(R (R Z5972 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3500,Z6640,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R (R Z6935 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z986 u91 91),Z4675,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u40 Z1823 40),(R (R Z5373 u20 20) u102 102),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2673,Z6164,Z2673,Z2673⟩⟩,⟨⟨Z249,Z4033,(R (R Z7418 u16 16) u80 80),Z249⟩,⟨Z1169,(R Z4838 u91 91),Z1169,Z1169⟩,⟨(R u40 Z2047 40),Z5517,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u113 Z2933 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4236,Z7553,(R u1 Z408 1)⟩,⟨Z1380,(R Z5118 u102 102),Z1380,Z1380⟩,⟨(R u45 Z2302 45),(R (R Z5674 u91 91) u102 102),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z6488 u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4452,Z7748,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5242,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2511 113),Z6010,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3550,Z6696,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,Z7017,(R u1 Z101 1)⟩,⟨(R Z1040 u88 88),Z4763,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1842,(R Z5419 u91 91),Z1842,Z1842⟩,⟨(R u62 Z2751 62),Z6224,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z294,(R Z4144 u91 91),(R (R Z7435 u16 16) u80 80),Z294⟩,⟨Z1216,(R (R Z4869 u102 102) u106 106),Z1216,Z1216⟩,⟨Z2152,(R (R Z5552 u102 102) u106 106),Z2152,Z2152⟩,⟨Z2999,Z6378,Z2999,Z2999⟩⟩,⟨⟨(R Z482 u12 12),(R Z4292 u20 20),(R Z7641 u88 88),(R Z482 u12 12)⟩,⟨(R u29 Z1473 29),Z5143,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),(R Z5720 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3352,Z6542,Z3352,Z3352⟩⟩,⟨⟨(R Z746 u16 16),(R Z4495 u91 91),Z7794,(R Z746 u16 16)⟩,⟨(R Z1654 u88 88),Z5272,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2528 49),Z6046,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3618,Z6770,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3707,(R Z6838 u64 64),(R u1 Z8 1)⟩,⟨(R Z905 u20 20),(R Z4555 u102 102),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1736,(R Z5322 u20 20),Z1736,Z1736⟩,⟨(R u49 Z2579 49),Z6090,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3980,(R (R Z7199 u16 16) u80 80),(R (R Z166 u12 12) u20 20)⟩,⟨Z1114,(R (R Z4792 u20 20) u106 106),Z1114,Z1114⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5448 u91 91),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2823 103),Z6288,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4190 u20 20),(R (R Z7459 u16 16) u80 80),(R u103 Z336 103)⟩,⟨Z1327,(R Z5075 u20 20),Z1327,Z1327⟩,⟨Z2224,Z5603,Z2224,Z2224⟩,⟨(R u60 Z3061 60),Z6426,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z543 76),Z4370,(R (R Z7686 u64 64) u88 88),(R u76 Z543 76)⟩,⟨(R u93 Z1499 93),(R Z5197 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5803 u102 102),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3458,Z6586,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3760,(R Z6868 u64 64),Z35⟩,⟨Z936,(R Z4599 u102 102),Z936,Z936⟩,⟨(R u103 Z1798 103),(R (R Z5352 u20 20) u91 91),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2617 113),Z6134,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z187 76),(R Z4013 u102 102),Z7395,(R u76 Z187 76)⟩,⟨(R Z1147 u88 88),Z4816,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5488 u106 106),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2868,(R (R Z6321 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z365,Z4216,(R (R (R Z7485 u16 16) u64 64) u80 80),Z365⟩,⟨Z1354,Z5096,Z1354,Z1354⟩,⟨Z2253,(R Z5653 u91 91),Z2253,Z2253⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z6460 u88 88),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4408,Z7723,(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1532 93),Z5222,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z5980,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3506,Z6654,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R (R Z6943 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1019,Z4693,Z1019,Z1019⟩,⟨Z1827,(R Z5378 u20 20),Z1827,Z1827⟩,⟨(R Z2678 u124 124),Z6180,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z262,Z4122,(R (R (R Z7422 u16 16) u64 64) u80 80),Z262⟩,⟨(R Z1195 u88 88),(R Z4843 u91 91),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 (R Z2051 u39 39) 40),(R (R Z5525 u91 91) u106 106),(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,⟨Z2946,Z6350,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z447 65),(R Z4256 u20 20),Z7579,(R u65 Z447 65)⟩,⟨Z1414,Z5123,Z1414,Z1414⟩,⟨(R u109 Z2313 109),(R (R Z5688 u91 91) u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3319,Z6506,Z3319,Z3319⟩⟩,⟨⟨(R Z695 u16 16),(R Z4471 u91 91),(R Z7753 u64 64),(R Z695 u16 16)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5251 u91 91) u106 106),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2515 113),Z6018,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,(R Z6709 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R (R Z7071 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1065,Z4770,Z1065,Z1065⟩,⟨Z1852,(R Z5424 u106 106),Z1852,Z1852⟩,⟨Z2773,Z6240,Z2773,Z2773⟩⟩,⟨⟨(R Z298 u102 102),Z4152,(R (R Z7441 u16 16) u80 80),(R Z298 u102 102)⟩,⟨(R Z1224 u20 20),(R Z4885 u106 106),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2159,(R Z5566 u106 106),Z2159,Z2159⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6386,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u76 Z488 76),Z4314,(R Z7646 u88 88),(R u76 Z488 76)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5151,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2330 45),(R Z5734 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3359,Z6550,Z3359,Z3359⟩⟩,⟨⟨Z750,Z4515,Z7830,Z750⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5280 u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R Z6054 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3633,(R (R Z6786 u16 16) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,Z6843,(R u65 Z21 65)⟩,⟨Z920,(R Z4564 u106 106),Z920,Z920⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5330 u20 20),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2589 49),(R Z6098 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z174,(R Z3986 u20 20),(R Z7247 u64 64),Z174⟩,⟨Z1120,Z4799,Z1120,Z1120⟩,⟨(R u40 Z1935 40),(R Z5457 u106 106),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2840,(R (R Z6298 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z343,Z4198,(R (R Z7471 u16 16) u80 80),Z343⟩,⟨Z1336,(R (R Z5079 u20 20) u102 102),Z1336,Z1336⟩,⟨Z2236,Z5612,Z2236,Z2236⟩,⟨(R u60 Z3068 60),Z6434,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z556,Z4378,Z7691,Z556⟩,⟨(R u29 Z1503 29),(R Z5202 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5843 u106 106),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3465,Z6594,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,Z6874,(R u1 Z39 1)⟩,⟨(R Z960 u20 20),(R Z4604 u102 102),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z1809 103),(R (R Z5357 u20 20) u91 91),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 Z2645 60),Z6148,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4023 u106 106),(R (R Z7402 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1154,Z4822,Z1154,Z1154⟩,⟨(R (R u103 Z2028 103) u104 104),Z5495,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z6328 u16 16) u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4226 u106 106),Z7497,(R Z374 u16 16)⟩,⟨Z1358,(R Z5103 u91 91),Z1358,Z1358⟩,⟨Z2273,(R Z5658 u91 91),Z2273,Z2273⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6472 u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4430,Z7730,(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1555 29),(R Z5228 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2491 49),Z5988,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3530,Z6664,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,Z6956,(R u65 Z71 65)⟩,⟨Z1029,(R Z4752 u20 20),Z1029,Z1029⟩,⟨(R u40 Z1831 40),(R (R Z5386 u20 20) u102 102),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2688 49),Z6192,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z270,Z4130,(R (R (R Z7427 u16 16) u80 80) u88 88),Z270⟩,⟨(R Z1199 u88 88),(R Z4852 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),Z5532,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z6358,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z465,(R (R Z4266 u20 20) u91 91),Z7590,Z465⟩,⟨Z1450,(R (R Z5131 u91 91) u106 106),Z1450,Z1450⟩,⟨(R u109 Z2317 109),(R Z5698 u91 91),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3325,Z6518,Z3325,Z3325⟩⟩,⟨⟨(R Z719 u80 80),(R Z4476 u91 91),Z7757,(R Z719 u80 80)⟩,⟨(R Z1628 u64 64),Z5258,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2519 113),(R Z6026 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3591,Z6721,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R (R Z7076 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),Z4774,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1859,(R Z5431 u91 91),Z1859,Z1859⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z6248 u88 88),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z308,(R Z4162 u106 106),(R (R Z7446 u16 16) u80 80),Z308⟩,⟨(R u29 Z1255 29),Z5058,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,Z5573,Z2197,Z2197⟩,⟨(R u63 Z3012 63),Z6394,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4322 u91 91),(R (R Z7651 u64 64) u88 88),(R u76 Z499 76)⟩,⟨(R u93 Z1487 93),(R Z5160 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),(R (R Z5754 u102 102) u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3385,Z6558,Z3385,Z3385⟩⟩,⟨⟨(R Z774 u80 80),(R Z4526 u106 106),(R Z7836 u64 64),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5294 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6062,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3641,(R (R Z6791 u16 16) u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,Z6849,(R u65 Z25 65)⟩,⟨Z924,Z4572,Z924,Z924⟩,⟨Z1765,(R Z5335 u20 20),Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z6114,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z179,Z3996,(R (R Z7300 u16 16) u80 80),Z179⟩,⟨Z1139,Z4803,Z1139,Z1139⟩,⟨Z1943,(R Z5464 u102 102),Z1943,Z1943⟩,⟨Z2847,(R (R Z6306 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z347,Z4204,(R (R Z7476 u16 16) u80 80),Z347⟩,⟨Z1344,(R Z5084 u20 20),Z1344,Z1344⟩,⟨Z2240,(R Z5620 u102 102),Z2240,Z2240⟩,⟨(R (R u60 Z3075 60) u64 64),Z6442,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4386 u102 102),Z7698,(R u76 Z595 76)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5209,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5962,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3491,Z6630,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,Z6894,(R u1 Z43 1)⟩,⟨Z972,(R Z4652 u106 106),Z972,Z972⟩,⟨(R u40 Z1819 40),(R (R Z5364 u20 20) u102 102),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2664,Z6156,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z232 65),Z4029,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z232 65)⟩,⟨Z1161,(R Z4829 u102 102),Z1161,Z1161⟩,⟨(R u40 Z2043 40),(R Z5512 u102 102),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u49 Z2895 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4231,(R (R Z7511 u64 64) u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1369,Z5110,Z1369,Z1369⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5666 u91 91),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z6480 u88 88),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4444 u106 106),Z7736,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1565 29),Z5237,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),Z6002,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3540,Z6680,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,Z6992,(R u1 Z91 1)⟩,⟨(R Z1036 u88 88),Z4757,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u40 Z1835 40),(R Z5403 u20 20),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u62 Z2736 62),Z6210,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z284,Z4138,(R (R (R Z7431 u16 16) u80 80) u88 88),Z284⟩,⟨Z1209,(R Z4861 u106 106),Z1209,Z1209⟩,⟨Z2138,Z5537,Z2138,Z2138⟩,⟨(R (R Z2994 u124 124) u126 126),Z6366,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z477,(R (R Z4277 u20 20) u102 102),Z7618,Z477⟩,⟨(R (R Z1461 u91 91) u124 124),Z5138,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2321 109),Z5712,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3335,(R Z6530 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z724,(R Z4491 u91 91),(R Z7781 u64 64),Z724⟩,⟨(R (R Z1632 u16 16) u64 64),Z5263,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),Z6036,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3613,Z6754,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R (R Z7080 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1096,Z4780,Z1096,Z1096⟩,⟨(R Z1866 u104 104),(R Z5436 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u63 Z2789 63),Z6258,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z328,Z4167,(R (R Z7450 u16 16) u80 80),Z328⟩,⟨(R Z1304 u91 91),Z5062,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2210,(R (R Z5591 u91 91) u106 106),Z2210,Z2210⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R Z6404 u88 88),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z524,Z4331,(R Z7668 u88 88),Z524⟩,⟨(R u93 Z1491 93),(R Z5174 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),(R Z5769 u106 106),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3422,(R Z6566 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4532,(R Z7847 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5313 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),Z6074,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3649,(R Z6822 u88 88),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,Z6830,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4539,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1733,(R (R Z5318 u20 20) u102 102),Z1733,Z1733⟩,⟨(R u49 Z2576 49),Z6084,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3885,(R (R Z7192 u16 16) u80 80),(R Z163 u12 12)⟩,⟨Z1107,(R Z4788 u20 20),Z1107,Z1107⟩,⟨(R u45 Z1879 45),(R Z5444 u91 91),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2817,Z6276,Z2817,Z2817⟩⟩,⟨⟨(R u103 Z333 103),Z4174,(R (R Z7456 u16 16) u80 80),(R u103 Z333 103)⟩,⟨Z1321,Z5068,Z1321,Z1321⟩,⟨Z2220,(R Z5599 u102 102),Z2220,Z2220⟩,⟨(R u60 Z3055 60),Z6416,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z536 u12 12),Z4346,(R Z7679 u88 88),(R Z536 u12 12)⟩,⟨(R u93 Z1496 93),(R Z5194 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),(R (R Z5797 u102 102) u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3454,Z6580,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z6863,(R u65 Z30 65)⟩,⟨Z932,(R (R Z4595 u102 102) u106 106),Z932,Z932⟩,⟨(R Z1791 u39 39),(R (R Z5343 u20 20) u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2614 113),Z6128,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u76 Z184 76),Z4010,(R (R Z7342 u64 64) u88 88),(R u76 Z184 76)⟩,⟨(R Z1144 u88 88),Z4813,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2021 103),(R Z5475 u102 102),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u40 Z2859 40),(R (R Z6313 u16 16) u80 80),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z359,Z4211,(R (R (R Z7482 u16 16) u64 64) u80 80),Z359⟩,⟨Z1349,Z5092,Z1349,Z1349⟩,⟨(R u60 Z2245 60),Z5638,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z6454 u88 88),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z606 76),Z4403,Z7716,(R u76 Z606 76)⟩,⟨(R u93 Z1528 93),(R Z5215 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2473,Z5974,Z2473,Z2473⟩,⟨Z3501,Z6644,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R (R Z6936 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z988 u91 91),Z4676,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u40 Z1824 40),(R (R Z5375 u20 20) u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2675 u124 124),(R (R Z6173 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z255,Z4034,(R (R Z7419 u16 16) u80 80),Z255⟩,⟨Z1170,(R Z4839 u91 91),Z1170,Z1170⟩,⟨(R u40 Z2048 40),(R Z5521 u91 91),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u113 Z2934 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4239,(R Z7565 u64 64),(R u65 Z434 65)⟩,⟨Z1382,(R Z5120 u106 106),Z1382,Z1382⟩,⟨(R u45 Z2305 45),(R (R Z5675 u91 91) u102 102),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3316 u124 124) u126 126),Z6494,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z671,Z4453,Z7749,Z671⟩,⟨(R u93 Z1581 93),Z5243,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),Z6012,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3563,Z6704,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R (R Z7053 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z1041 u88 88),Z4764,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1846,Z5420,Z1846,Z1846⟩,⟨(R u62 Z2754 62),(R Z6230 u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z295 u102 102),Z4146,(R (R Z7437 u16 16) u80 80),(R Z295 u102 102)⟩,⟨Z1217,(R Z4872 u102 102),Z1217,Z1217⟩,⟨Z2156,(R Z5553 u102 102),Z2156,Z2156⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6380,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4294 u20 20),(R (R Z7642 u64 64) u88 88),(R Z483 u12 12)⟩,⟨(R u29 Z1474 29),Z5144,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),(R Z5721 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3353,Z6544,Z3353,Z3353⟩⟩,⟨⟨(R Z747 u16 16),(R Z4496 u91 91),Z7818,(R Z747 u16 16)⟩,⟨(R Z1655 u80 80),Z5273,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2529 49),Z6048,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3619,(R (R (R Z6781 u16 16) u80 80) u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,Z6839,(R u1 Z18 1)⟩,⟨(R Z906 u20 20),(R Z4556 u102 102),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1737,(R Z5323 u20 20),Z1737,Z1737⟩,⟨(R u49 Z2586 49),Z6092,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3982,(R (R Z7200 u16 16) u80 80),(R (R Z167 u12 12) u20 20)⟩,⟨Z1116,(R Z4793 u20 20),Z1116,Z1116⟩,⟨(R u109 Z1917 109),(R Z5449 u91 91),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u103 Z2829 103),(R (R Z6293 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z340,Z4194,(R (R (R Z7460 u16 16) u64 64) u80 80),Z340⟩,⟨Z1329,(R (R Z5076 u20 20) u91 91),Z1329,Z1329⟩,⟨Z2225,Z5604,Z2225,Z2225⟩,⟨(R u60 Z3062 60),Z6428,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4374 u91 91),(R (R Z7687 u64 64) u88 88),(R u76 Z545 76)⟩,⟨Z1500,(R Z5198 u20 20),Z1500,Z1500⟩,⟨(R u45 Z2395 45),(R Z5807 u102 102),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3460,Z6588,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,Z6869,(R u1 Z36 1)⟩,⟨(R Z957 u20 20),(R Z4600 u102 102),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1799,(R (R Z5353 u20 20) u91 91),Z1799,Z1799⟩,⟨Z2626,Z6142,Z2626,Z2626⟩⟩,⟨⟨Z190,(R Z4014 u102 102),(R Z7396 u64 64),Z190⟩,⟨Z1148,(R Z4817 u102 102),Z1148,Z1148⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5489 u106 106),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2871,(R (R Z6322 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u40 Z366 40),(R Z4218 u102 102),(R (R Z7486 u16 16) u80 80),(R u40 Z366 40)⟩,⟨Z1355,Z5097,Z1355,Z1355⟩,⟨(R u60 Z2254 60),(R (R Z5654 u91 91) u102 102),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z6466 u88 88),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4422 u91 91),Z7724,(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1534 93),(R Z5223 u91 91),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z5982 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3525,Z6656,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R (R Z6944 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1023,Z4694,Z1023,Z1023⟩,⟨Z1828,(R (R (R Z5383 u20 20) u102 102) u106 106),Z1828,Z1828⟩,⟨(R Z2679 u124 124),Z6182,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z263,Z4123,(R (R (R Z7423 u16 16) u80 80) u88 88),Z263⟩,⟨(R Z1196 u88 88),(R Z4844 u91 91),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 (R Z2053 u39 39) 40),(R Z5526 u91 91),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨(R u62 Z2952 62),Z6352,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4258 u20 20),Z7581,(R u65 Z452 65)⟩,⟨(R u60 Z1417 60),(R Z5127 u91 91),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2314 109),(R (R Z5689 u91 91) u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3320,Z6508,Z3320,Z3320⟩⟩,⟨⟨Z696,(R Z4472 u91 91),Z7754,Z696⟩,⟨Z1606,(R Z5252 u91 91),Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z6020,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3575,(R Z6710 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R (R Z7072 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),Z4771,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1853,Z5425,Z1853,Z1853⟩,⟨(R (R Z2781 u102 102) u126 126),Z6242,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4154 u102 102),(R (R Z7442 u16 16) u80 80),(R Z299 u102 102)⟩,⟨(R Z1226 u20 20),Z4890,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2161,(R Z5567 u106 106),Z2161,Z2161⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6388,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z491,Z4316,(R Z7647 u88 88),Z491⟩,⟨(R u93 Z1484 93),Z5152,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z5738,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3373,Z6552,Z3373,Z3373⟩⟩,⟨⟨(R Z771 u80 80),Z4516,(R Z7831 u64 64),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5281 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6056 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3635,(R (R Z6787 u16 16) u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,Z6845,(R u65 Z22 65)⟩,⟨Z921,Z4567,Z921,Z921⟩,⟨(R Z1761 u102 102),(R (R Z5331 u20 20) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2590 49),Z6106,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3990,Z7248,(R u76 Z175 76)⟩,⟨Z1127,Z4800,Z1127,Z1127⟩,⟨(R u40 Z1936 40),Z5458,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u40 Z2843 40),(R (R Z6300 u16 16) u80 80),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u103 Z344 103),Z4200,(R (R Z7472 u16 16) u80 80),(R u103 Z344 103)⟩,⟨Z1337,(R (R Z5081 u20 20) u106 106),Z1337,Z1337⟩,⟨Z2237,Z5613,Z2237,Z2237⟩,⟨(R u60 Z3072 60),Z6436,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z564 u91 91),Z4379,Z7694,(R Z564 u91 91)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5203 u20 20),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2412 109),Z5853,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3467,Z6596,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,(R Z6877 u64 64),(R u1 Z40 1)⟩,⟨Z962,(R Z4607 u102 102),Z962,Z962⟩,⟨Z1811,(R (R Z5358 u20 20) u91 91),Z1811,Z1811⟩,⟨(R Z2651 u20 20),Z6150,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4024 u106 106),(R (R Z7406 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1155,(R Z4826 u91 91),Z1155,Z1155⟩,⟨(R u103 Z2029 103),Z5499,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z6330 u16 16) u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z380,(R Z4227 u106 106),(R Z7500 u64 64),Z380⟩,⟨Z1359,Z5104,Z1359,Z1359⟩,⟨(R u76 Z2275 76),(R Z5659 u91 91),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6474 u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4434 u102 102),(R Z7731 u64 64),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1556 29),Z5230,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2497 49),Z5990,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3531,Z6668,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3824,(R Z6975 u88 88),Z88⟩,⟨Z1030,Z4753,Z1030,Z1030⟩,⟨Z1832,(R (R Z5397 u20 20) u106 106),Z1832,Z1832⟩,⟨(R u113 Z2708 113),Z6194,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z275,Z4134,(R (R (R Z7428 u16 16) u80 80) u88 88),Z275⟩,⟨Z1203,Z4854,Z1203,Z1203⟩,⟨(R u109 Z2122 109),(R Z5533 u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2962 60),Z6360,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z466,(R Z4270 u20 20),Z7591,Z466⟩,⟨(R u76 Z1451 76),(R Z5132 u91 91),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2318 109),(R Z5708 u102 102),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3328,Z6520,Z3328,Z3328⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4487 u91 91) u106 106),(R Z7768 u64 64),(R Z720 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5259 u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6028 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3594,Z6724,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R (R Z7077 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u93 Z1088 93),(R Z4775 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1860,Z5432,Z1860,Z1860⟩,⟨(R (R Z2785 u102 102) u126 126),Z6252,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z317,(R Z4163 u106 106),(R (R Z7447 u16 16) u80 80),Z317⟩,⟨(R u93 Z1286 93),Z5059,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,Z5577,Z2198,Z2198⟩,⟨(R u63 Z3018 63),Z6396,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z502,Z4326,(R Z7654 u88 88),Z502⟩,⟨(R u93 Z1488 93),(R Z5161 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z5756 u102 102),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3395,Z6560,Z3395,Z3395⟩⟩,⟨⟨Z776,(R Z4527 u106 106),Z7840,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5298,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z6064,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3642,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,Z6850,(R u65 Z26 65)⟩,⟨Z925,Z4574,Z925,Z925⟩,⟨(R Z1786 u39 39),(R Z5336 u20 20),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2604 113),Z6118,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z180,Z3998,(R (R Z7304 u16 16) u80 80),Z180⟩,⟨Z1140,(R Z4804 u102 102),Z1140,Z1140⟩,⟨Z1949,(R Z5466 u106 106),Z1949,Z1949⟩,⟨(R u40 Z2850 40),(R (R Z6308 u16 16) u80 80),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z353,(R Z4206 u91 91),(R (R Z7477 u16 16) u80 80),Z353⟩,⟨Z1345,Z5088,Z1345,Z1345⟩,⟨Z2241,(R Z5621 u102 102),Z2241,Z2241⟩,⟨(R (R u60 Z3077 60) u64 64),Z6444,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4388 u102 102),Z7699,(R u76 Z599 76)⟩,⟨(R u29 Z1508 29),(R Z5210 u91 91),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,Z5964,Z2435,Z2435⟩,⟨Z3495,Z6632,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R Z6900 u64 64),(R u1 Z44 1)⟩,⟨(R Z983 u91 91),(R Z4655 u106 106),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1820,(R (R Z5366 u20 20) u106 106),Z1820,Z1820⟩,⟨Z2666,Z6158,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z233 65),Z4030,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z233 65)⟩,⟨Z1164,(R Z4831 u106 106),Z1164,Z1164⟩,⟨(R u40 Z2044 40),(R Z5514 u106 106),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u113 Z2921 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4232,Z7519,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1370,(R Z5115 u91 91),Z1370,Z1370⟩,⟨(R u45 Z2297 45),(R Z5667 u91 91),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z6482 u88 88),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4446,Z7738,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5238 u102 102),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2508 113),Z6004,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3545,Z6690,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,Z6994,(R u1 Z92 1)⟩,⟨(R Z1037 u88 88),Z4758,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u40 Z1836 40),(R Z5404 u20 20),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u62 Z2742 62),Z6216,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z285,Z4139,(R (R (R Z7432 u16 16) u80 80) u88 88),Z285⟩,⟨Z1210,Z4862,Z1210,Z1210⟩,⟨Z2146,(R Z5542 u102 102),Z2146,Z2146⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6368,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z478,(R (R Z4278 u20 20) u102 102),Z7630,Z478⟩,⟨(R u29 Z1468 29),(R Z5139 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z5713,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3337,(R Z6532 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z741,(R Z4492 u91 91),Z7782,Z741⟩,⟨Z1639,Z5264,Z1639,Z1639⟩,⟨(R u49 Z2525 49),Z6038,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3614,Z6755,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z1098,(R Z4784 u20 20),Z1098,Z1098⟩,⟨(R Z1867 u104 104),Z5437,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z2796 63),Z6260,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z329,Z4168,(R (R Z7451 u16 16) u80 80),Z329⟩,⟨Z1307,Z5063,Z1307,Z1307⟩,⟨Z2212,(R Z5592 u91 91),Z2212,Z2212⟩,⟨(R (R Z3049 u91 91) u124 124),Z6408,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z530,Z4332,(R Z7670 u88 88),Z530⟩,⟨(R u93 Z1492 93),Z5178,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z5770 u106 106),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3424,(R Z6568 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4534,Z7849,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,(R Z5314 u20 20),Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z6076,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3651,(R Z6823 u88 88),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,Z6833,(R u1 Z5 1)⟩,⟨Z883,(R Z4553 u102 102),Z883,Z883⟩,⟨Z1734,(R (R Z5320 u20 20) u106 106),Z1734,Z1734⟩,⟨(R u49 Z2577 49),Z6086,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3886,(R (R Z7193 u16 16) u80 80),(R Z164 u20 20)⟩,⟨Z1108,(R Z4789 u20 20),Z1108,Z1108⟩,⟨(R u45 Z1880 45),(R (R Z5445 u91 91) u102 102),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u103 Z2819 103),Z6280,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z334,Z4175,(R (R Z7457 u16 16) u80 80),Z334⟩,⟨Z1322,Z5069,Z1322,Z1322⟩,⟨Z2221,(R Z5601 u106 106),Z2221,Z2221⟩,⟨(R u60 Z3056 60),Z6422,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z539 76),Z4350,(R (R Z7681 u64 64) u88 88),(R u76 Z539 76)⟩,⟨(R u93 Z1497 93),(R Z5195 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z5798 u102 102) u106 106),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3455,Z6582,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,Z6864,(R u65 Z31 65)⟩,⟨Z933,(R (R Z4596 u102 102) u106 106),Z933,Z933⟩,⟨(R u103 Z1796 103),(R (R Z5345 u20 20) u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2615 113),Z6130,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u76 Z185 76),Z4011,Z7367,(R u76 Z185 76)⟩,⟨(R Z1145 u88 88),(R Z4814 u91 91),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2022 103),(R Z5476 u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2862 u64 64),(R (R Z6314 u16 16) u80 80),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u40 Z360 40),Z4212,(R (R Z7483 u16 16) u80 80),(R u40 Z360 40)⟩,⟨Z1352,(R Z5093 u102 102),Z1352,Z1352⟩,⟨(R u60 Z2248 60),Z5639,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z6456 u88 88),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z607 76),Z4404,Z7720,(R u76 Z607 76)⟩,⟨(R u93 Z1529 93),Z5217,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z5976,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3503,Z6648,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,(R (R Z6939 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1017,Z4679,Z1017,Z1017⟩,⟨(R u40 Z1825 40),(R Z5376 u20 20),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2676 u124 124),(R (R Z6174 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z256,Z4035,(R (R Z7420 u16 16) u80 80),Z256⟩,⟨Z1172,(R (R Z4840 u91 91) u102 102),Z1172,Z1172⟩,⟨(R u40 Z2049 40),(R Z5522 u91 91),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2939 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4240,(R Z7566 u64 64),(R u65 Z440 65)⟩,⟨Z1383,Z5121,Z1383,Z1383⟩,⟨(R u45 Z2306 45),(R (R Z5676 u91 91) u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3317,Z6496,Z3317,Z3317⟩⟩,⟨⟨(R Z692 u16 16),Z4454,Z7750,(R Z692 u16 16)⟩,⟨(R u93 Z1582 93),(R Z5248 u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2513 113),Z6014,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3564,(R Z6706 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3864,(R (R Z7069 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1042,(R Z4768 u20 20),Z1042,Z1042⟩,⟨Z1847,Z5421,Z1847,Z1847⟩,⟨Z2757,(R (R Z6234 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R Z296 u102 102),Z4147,(R (R Z7438 u16 16) u80 80),(R Z296 u102 102)⟩,⟨Z1221,(R Z4883 u106 106),Z1221,Z1221⟩,⟨Z2157,(R Z5554 u102 102),Z2157,Z2157⟩,⟨(R u60 Z3002 60),Z6382,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4296 u20 20),(R Z7643 u88 88),(R Z485 u12 12)⟩,⟨(R u29 Z1475 29),(R Z5148 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2328 109),(R Z5732 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3355,Z6546,Z3355,Z3355⟩⟩,⟨⟨(R Z748 u16 16),(R Z4498 u91 91),Z7820,(R Z748 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5278 u102 102) u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),Z6050,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3620,(R (R Z6783 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,Z6841,(R u65 Z19 65)⟩,⟨(R Z907 u20 20),(R Z4561 u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1754,(R (R Z5328 u20 20) u91 91),Z1754,Z1754⟩,⟨(R u49 Z2587 49),Z6094,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3983,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u76 Z172 76)⟩,⟨Z1117,(R Z4794 u20 20),Z1117,Z1117⟩,⟨(R u40 Z1925 40),(R Z5450 u91 91),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u103 Z2832 103),(R (R Z6294 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z341 103),Z4195,(R (R Z7468 u16 16) u80 80),(R u103 Z341 103)⟩,⟨Z1330,(R Z5077 u20 20),Z1330,Z1330⟩,⟨Z2229,(R Z5608 u102 102),Z2229,Z2229⟩,⟨(R u60 Z3066 60),Z6430,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4375 u91 91),Z7688,(R u76 Z547 76)⟩,⟨(R u29 Z1501 29),(R (R Z5199 u20 20) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z5838 u106 106),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3462,Z6590,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,Z6872,(R u1 Z37 1)⟩,⟨(R Z958 u20 20),(R Z4602 u102 102),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1800,(R (R (R Z5354 u20 20) u91 91) u102 102),Z1800,Z1800⟩,⟨Z2628,Z6144,Z2628,Z2628⟩⟩,⟨⟨Z194,(R Z4016 u102 102),(R (R (R Z7399 u16 16) u80 80) u88 88),Z194⟩,⟨Z1149,(R Z4819 u106 106),Z1149,Z1149⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5490 u106 106),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2877,(R (R Z6324 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u40 Z369 40),(R Z4219 u102 102),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u40 Z369 40)⟩,⟨Z1356,Z5098,Z1356,Z1356⟩,⟨(R u60 Z2256 60),(R (R Z5656 u91 91) u106 106),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6468 u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4426,Z7727,(R (R u76 Z614 76) u80 80)⟩,⟨Z1553,Z5224,Z1553,Z1553⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z5984 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3527,Z6658,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨Z1024,Z4696,Z1024,Z1024⟩,⟨(R u40 Z1829 40),(R (R Z5384 u20 20) u102 102),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2680 u124 124),Z6184,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z265,Z4124,(R (R (R Z7424 u16 16) u80 80) u88 88),Z265⟩,⟨(R Z1197 u88 88),(R Z4845 u91 91),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 (R Z2055 u39 39) 40),(R Z5527 u91 91),(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨(R u62 (R u60 Z2957 60) 62),(R Z6354 u88 88),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z455,(R Z4262 u20 20),Z7585,Z455⟩,⟨(R u60 Z1420 60),(R Z5128 u91 91),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2315 109),(R Z5693 u91 91),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3321,Z6512,Z3321,Z3321⟩⟩,⟨⟨Z714,(R Z4473 u91 91),Z7755,Z714⟩,⟨Z1611,(R Z5253 u91 91),Z1611,Z1611⟩,⟨(R u113 Z2517 113),Z6022,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3578,(R Z6712 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R (R Z7073 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),(R Z4772 u91 91),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,Z5426,Z1854,Z1854⟩,⟨(R Z2782 u126 126),Z6244,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z300,(R Z4155 u102 102),(R (R (R Z7443 u16 16) u64 64) u80 80),Z300⟩,⟨(R Z1227 u20 20),Z4894,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2162,(R Z5568 u106 106),Z2162,Z2162⟩,⟨(R u60 Z3007 60),Z6390,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u76 Z496 76),Z4318,(R Z7648 u88 88),(R u76 Z496 76)⟩,⟨(R u93 Z1485 93),(R (R Z5158 u102 102) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5739,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3375,Z6554,Z3375,Z3375⟩⟩,⟨⟨(R Z772 u80 80),(R Z4518 u102 102),(R Z7832 u64 64),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5292 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),Z6058,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3637,(R (R Z6788 u16 16) u80 80),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,Z6846,(R u65 Z23 65)⟩,⟨Z922,Z4568,Z922,Z922⟩,⟨(R Z1762 u106 106),(R (R Z5333 u20 20) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2591 49),Z6108,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3992,Z7251,(R u76 Z176 76)⟩,⟨Z1128,(R Z4801 u91 91),Z1128,Z1128⟩,⟨(R u40 Z1937 40),Z5459,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2844,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u103 Z345 103),Z4202,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u103 Z345 103)⟩,⟨Z1342,(R Z5082 u20 20),Z1342,Z1342⟩,⟨Z2238,(R (R Z5618 u102 102) u106 106),Z2238,Z2238⟩,⟨(R (R u60 Z3073 60) u64 64),Z6438,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4382,Z7695,(R u76 Z593 76)⟩,⟨(R u29 Z1505 29),(R Z5204 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5954,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3488,(R Z6598 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3769,(R Z6883 u64 64),(R u1 Z41 1)⟩,⟨Z968,(R Z4608 u102 102),Z968,Z968⟩,⟨Z1815,(R (R Z5359 u20 20) u91 91),Z1815,Z1815⟩,⟨Z2660,Z6152,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z226 65),Z4027,(R (R Z7408 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1158,Z4827,Z1158,Z1158⟩,⟨(R u40 Z2041 40),(R Z5509 u91 91),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6332 u16 16) u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4228 u106 106),(R Z7505 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1363,(R Z5108 u106 106),Z1363,Z1363⟩,⟨(R u76 Z2277 76),(R (R Z5663 u91 91) u102 102),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6476 u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z618,(R Z4441 u106 106),Z7734,Z618⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5235 u91 91),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2505 49),Z5992,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3536,Z6674,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R Z6979 u88 88),(R u1 Z89 1)⟩,⟨Z1031,Z4755,Z1031,Z1031⟩,⟨Z1833,(R (R Z5398 u20 20) u106 106),Z1833,Z1833⟩,⟨Z2731,Z6196,Z2731,Z2731⟩⟩,⟨⟨Z276,Z4135,(R (R (R Z7429 u16 16) u80 80) u88 88),Z276⟩,⟨Z1204,Z4855,Z1204,Z1204⟩,⟨(R u109 Z2128 109),(R Z5535 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u62 Z2965 62),Z6362,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z469,(R Z4274 u20 20),Z7603,Z469⟩,⟨(R u76 Z1453 76),(R Z5133 u91 91),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2319 109),(R Z5710 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3331,Z6524,Z3331,Z3331⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4488 u91 91) u106 106),Z7776,(R Z721 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5261 u106 106),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2522,Z6030,Z2522,Z2522⟩,⟨Z3595,(R (R Z6733 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R (R Z7078 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1091,(R Z4777 u106 106),Z1091,Z1091⟩,⟨Z1864,Z5433,Z1864,Z1864⟩,⟨(R (R Z2786 u102 102) u126 126),Z6254,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z321,(R Z4164 u106 106),(R (R Z7448 u16 16) u80 80),Z321⟩,⟨(R u93 Z1287 93),Z5060,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,(R Z5588 u91 91),Z2199,Z2199⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6398 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4327,(R Z7655 u88 88),(R Z510 u106 106)⟩,⟨(R u93 Z1489 93),(R Z5172 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),(R Z5757 u102 102),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3413,Z6562,Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4528 u106 106),(R Z7842 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5299,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z6066,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3644,Z6809,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,Z6851,(R u65 Z27 65)⟩,⟨Z926,Z4575,Z926,Z926⟩,⟨(R Z1787 u39 39),(R (R Z5340 u20 20) u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2605 113),(R Z6122 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z181 76),(R Z4002 u91 91),(R (R Z7305 u16 16) u80 80),(R u76 Z181 76)⟩,⟨Z1141,(R Z4806 u106 106),Z1141,Z1141⟩,⟨(R u103 Z2015 103),Z5468,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u40 Z2852 40),(R (R Z6309 u16 16) u80 80),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z354,(R Z4207 u91 91),(R (R (R Z7478 u16 16) u64 64) u80 80),Z354⟩,⟨Z1346,Z5089,Z1346,Z1346⟩,⟨Z2242,(R Z5632 u106 106),Z2242,Z2242⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6446 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4396 u106 106),Z7703,(R u76 Z600 76)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5211,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u40 Z2440 40),Z5966,(R u40 Z2440 40),(R u40 Z2440 40)⟩,⟨Z3496,Z6636,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R (R Z6932 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z984 u91 91),(R Z4656 u106 106),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1821,(R Z5367 u20 20),Z1821,Z1821⟩,⟨Z2667,Z6160,Z2667,Z2667⟩⟩,⟨⟨Z244,Z4031,(R (R Z7413 u16 16) u80 80),Z244⟩,⟨Z1165,Z4833,Z1165,Z1165⟩,⟨(R u40 Z2045 40),Z5515,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u113 Z2927 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4234,Z7547,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1374,Z5116,Z1374,Z1374⟩,⟨(R u45 Z2299 45),(R Z5668 u91 91),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z6484 u88 88),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4450,Z7739,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),(R Z5240 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2509 113),Z6006,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3546,Z6692,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3858,Z6995,(R u1 Z99 1)⟩,⟨(R Z1038 u88 88),(R Z4759 u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u40 Z1837 40),(R Z5408 u20 20),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u62 Z2748 62),Z6218,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z287,(R Z4142 u91 91),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z287⟩,⟨Z1211,Z4863,Z1211,Z1211⟩,⟨Z2150,(R Z5544 u106 106),Z2150,Z2150⟩,⟨(R (R Z2996 u106 106) u124 124),Z6374,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z479,(R (R Z4280 u20 20) u102 102),(R Z7631 u64 64),Z479⟩,⟨(R u29 Z1470 29),(R Z5141 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),(R (R Z5718 u102 102) u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3339,Z6534,Z3339,Z3339⟩⟩,⟨⟨Z742,(R Z4493 u91 91),Z7784,Z742⟩,⟨Z1645,(R Z5268 u102 102),Z1645,Z1645⟩,⟨(R u49 Z2526 49),(R (R Z6042 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3615,Z6758,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z139,Z3882,(R Z7111 u88 88),Z139⟩,⟨Z1099,(R Z4785 u20 20),Z1099,Z1099⟩,⟨(R Z1869 u104 104),Z5438,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u63 Z2805 63),Z6268,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u103 Z330 103),Z4170,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u103 Z330 103)⟩,⟨Z1309,(R Z5064 u102 102),Z1309,Z1309⟩,⟨Z2215,(R Z5593 u91 91),Z2215,Z2215⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6410,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z531,(R Z4334 u102 102),(R Z7673 u88 88),Z531⟩,⟨(R u93 Z1493 93),Z5179,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),Z5774,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3427,Z6574,Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4535,(R Z7852 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,(R (R Z5315 u20 20) u91 91),Z1723,Z1723⟩,⟨(R u113 Z2558 113),Z6078,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3654,(R Z6825 u88 88),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3694,Z6837,(R u1 Z6 1)⟩,⟨(R Z904 u20 20),(R Z4554 u102 102),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1735,(R Z5321 u20 20),Z1735,Z1735⟩,⟨(R u49 Z2578 49),Z6088,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3979,(R (R Z7195 u16 16) u80 80),(R (R Z165 u12 12) u20 20)⟩,⟨Z1111,(R (R Z4790 u20 20) u102 102),Z1111,Z1111⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5447 u91 91) u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2820,Z6284,Z2820,Z2820⟩⟩,⟨⟨(R u103 Z335 103),Z4176,(R (R Z7458 u16 16) u80 80),(R u103 Z335 103)⟩,⟨Z1323,(R Z5073 u20 20),Z1323,Z1323⟩,⟨Z2223,Z5602,Z2223,Z2223⟩,⟨(R u60 Z3060 60),Z6424,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u76 Z542 76),Z4354,(R Z7685 u88 88),(R u76 Z542 76)⟩,⟨(R u93 Z1498 93),(R (R Z5196 u20 20) u91 91),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),(R Z5802 u102 102),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3456,Z6584,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,Z6866,(R u65 Z34 65)⟩,⟨Z934,(R Z4598 u102 102),Z934,Z934⟩,⟨(R u103 Z1797 103),(R Z5347 u20 20),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2616 113),Z6132,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z186,Z4012,Z7380,Z186⟩,⟨Z1146,Z4815,Z1146,Z1146⟩,⟨(R u103 Z2023 103),(R Z5477 u102 102),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2867,(R (R Z6316 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u40 Z363 40),Z4215,(R (R Z7484 u16 16) u80 80),(R u40 Z363 40)⟩,⟨Z1353,(R Z5095 u106 106),Z1353,Z1353⟩,⟨(R u60 Z2250 60),Z5643,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z6458 u88 88),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z611 76),Z4406,Z7721,(R u76 Z611 76)⟩,⟨(R u93 Z1531 93),Z5218,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2484 u80 80),Z5978,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3505,(R Z6650 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R (R Z6941 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1018,Z4680,Z1018,Z1018⟩,⟨Z1826,(R Z5377 u20 20),Z1826,Z1826⟩,⟨Z2677,Z6178,Z2677,Z2677⟩⟩,⟨⟨Z261,Z4036,(R (R Z7421 u16 16) u80 80),Z261⟩,⟨Z1193,(R (R Z4842 u91 91) u106 106),Z1193,Z1193⟩,⟨(R u40 Z2050 40),(R (R Z5523 u91 91) u102 102),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2942,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z441 65),(R Z4254 u20 20),(R (R Z7577 u64 64) u88 88),(R u65 Z441 65)⟩,⟨Z1413,Z5122,Z1413,Z1413⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z5687 u91 91) u106 106),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3318,Z6500,Z3318,Z3318⟩⟩,⟨⟨(R Z694 u16 16),(R Z4470 u91 91),Z7751,(R Z694 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5249 u91 91) u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),Z6016,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,(R Z6708 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R (R (R Z7070 u16 16) u80 80) u88 88),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),Z4769,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,(R Z5422 u102 102),Z1848,Z1848⟩,⟨Z2764,(R (R Z6236 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R Z297 u102 102),Z4151,(R (R Z7439 u16 16) u80 80),(R Z297 u102 102)⟩,⟨(R Z1223 u20 20),(R Z4884 u106 106),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2158,(R Z5555 u102 102),Z2158,Z2158⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6384,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4298 u20 20),(R Z7645 u88 88),(R u76 Z486 76)⟩,⟨(R u29 Z1477 29),(R Z5150 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,(R Z5733 u106 106),Z2329,Z2329⟩,⟨Z3357,Z6548,Z3357,Z3357⟩⟩,⟨⟨(R Z749 u16 16),Z4514,Z7821,(R Z749 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5279 u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z6052,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3632,(R (R Z6784 u16 16) u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,Z6842,(R u65 Z20 65)⟩,⟨Z908,(R Z4563 u106 106),Z908,Z908⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5329 u20 20),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2588 49),Z6096,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z173,Z3984,(R (R Z7237 u64 64) u88 88),Z173⟩,⟨Z1119,(R Z4795 u20 20),Z1119,Z1119⟩,⟨Z1934,(R Z5455 u102 102),Z1934,Z1934⟩,⟨(R Z2835 u127 127),(R (R Z6296 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u103 Z342 103),Z4196,(R (R Z7469 u16 16) u80 80),(R u103 Z342 103)⟩,⟨Z1335,(R Z5078 u20 20),Z1335,Z1335⟩,⟨Z2235,(R Z5610 u106 106),Z2235,Z2235⟩,⟨(R u60 Z3067 60),Z6432,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z551,(R Z4376 u91 91),Z7690,Z551⟩,⟨(R u29 Z1502 29),(R (R Z5201 u20 20) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),(R Z5839 u106 106),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3463,Z6592,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R Z6873 u64 64),(R u1 Z38 1)⟩,⟨(R Z959 u20 20),(R Z4603 u102 102),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1808 103),(R (R (R Z5356 u20 20) u91 91) u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u60 Z2633 60),Z6146,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4022 u106 106),(R (R Z7401 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1152,Z4821,Z1152,Z1152⟩,⟨(R (R u103 Z2027 103) u104 104),Z5494,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6326 u16 16) u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u40 Z372 40),(R Z4220 u102 102),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u40 Z372 40)⟩,⟨Z1357,Z5102,Z1357,Z1357⟩,⟨(R u60 Z2259 60),(R Z5657 u91 91),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6470 u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z615 76),Z4429,(R Z7729 u64 64),(R u76 Z615 76)⟩,⟨(R u29 Z1554 29),Z5225,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),Z5986,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3528,Z6660,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,Z6952,(R u65 Z70 65)⟩,⟨Z1025,Z4751,Z1025,Z1025⟩,⟨(R u40 Z1830 40),(R (R Z5385 u20 20) u102 102),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2682 49),(R Z6188 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z267,(R Z4126 u20 20),(R (R (R Z7425 u16 16) u80 80) u88 88),Z267⟩,⟨(R Z1198 u88 88),(R Z4850 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5528 u91 91),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z6356 u88 88),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z459,(R (R Z4265 u20 20) u91 91),Z7586,Z459⟩,⟨(R u60 Z1426 60),(R (R Z5129 u91 91) u102 102),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2316 109),(R Z5694 u91 91),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3323,Z6516,Z3323,Z3323⟩⟩,⟨⟨(R Z718 u80 80),(R Z4475 u91 91),Z7756,(R Z718 u80 80)⟩,⟨(R Z1627 u16 16),(R Z5254 u91 91),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2518 113),Z6024,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3589,(R (R Z6716 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R (R Z7075 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),Z4773,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1858,Z5427,Z1858,Z1858⟩,⟨(R Z2783 u102 102),(R Z6246 u88 88),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z302,(R Z4156 u102 102),(R (R Z7444 u16 16) u80 80),Z302⟩,⟨Z1254,(R Z5057 u20 20),Z1254,Z1254⟩,⟨Z2189,Z5572,Z2189,Z2189⟩,⟨(R u60 Z3009 60),Z6392,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u76 Z497 76),Z4319,(R Z7649 u88 88),(R u76 Z497 76)⟩,⟨(R u93 Z1486 93),(R Z5159 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z5743,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3382,Z6556,Z3382,Z3382⟩⟩,⟨⟨(R Z773 u80 80),(R Z4520 u102 102),Z7833,(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5293 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z6060,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3639,(R (R Z6790 u16 16) u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R Z6847 u64 64),(R u65 Z24 65)⟩,⟨Z923,Z4571,Z923,Z923⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5334 u20 20),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2602 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3994,(R (R Z7298 u16 16) u80 80),(R u76 Z178 76)⟩,⟨Z1138,Z4802,Z1138,Z1138⟩,⟨(R u40 Z1940 40),Z5460,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u40 Z2846 40),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u103 Z346 103),Z4203,(R (R Z7474 u16 16) u80 80),(R u103 Z346 103)⟩,⟨Z1343,(R Z5083 u20 20),Z1343,Z1343⟩,⟨Z2239,(R Z5619 u102 102),Z2239,Z2239⟩,⟨(R (R u60 Z3074 60) u64 64),Z6440,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4384,(R Z7696 u64 64),(R u76 Z594 76)⟩,⟨(R u29 Z1506 29),Z5208,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),Z5956,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3489,(R Z6600 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R (R Z6886 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z969,(R Z4651 u106 106),Z969,Z969⟩,⟨Z1818,(R Z5363 u20 20),Z1818,Z1818⟩,⟨Z2661,Z6154,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z227 65),Z4028,(R (R Z7409 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1160,Z4828,Z1160,Z1160⟩,⟨(R u40 Z2042 40),Z5511,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2893,(R (R Z6334 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4230,(R Z7509 u88 88),(R (R Z401 u80 80) u104 104)⟩,⟨Z1368,Z5109,Z1368,Z1368⟩,⟨(R u76 Z2286 76),(R (R Z5665 u91 91) u106 106),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3310,(R Z6478 u88 88),Z3310,Z3310⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4442 u106 106),Z7735,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1564 29),Z5236,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),Z5996,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3538,Z6676,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3829,(R (R Z6981 u64 64) u88 88),(R u1 Z90 1)⟩,⟨Z1035,(R Z4756 u91 91),Z1035,Z1035⟩,⟨Z1834,(R (R Z5399 u20 20) u106 106),Z1834,Z1834⟩,⟨Z2734,Z6198,Z2734,Z2734⟩⟩,⟨⟨Z281,Z4136,(R (R (R Z7430 u16 16) u80 80) u88 88),Z281⟩,⟨Z1205,(R Z4859 u102 102),Z1205,Z1205⟩,⟨(R Z2133 u106 106),Z5536,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6364,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z476,(R Z4276 u20 20),Z7616,Z476⟩,⟨(R u76 Z1456 76),(R Z5134 u91 91),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2320 109),Z5711,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3333,Z6528,Z3333,Z3333⟩⟩,⟨⟨Z722,(R Z4490 u91 91),Z7779,Z722⟩,⟨(R (R Z1631 u16 16) u64 64),Z5262,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),Z6034,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3596,Z6741,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R (R Z7079 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1095,Z4779,Z1095,Z1095⟩,⟨(R Z1865 u104 104),(R Z5434 u102 102),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2787,Z6256,Z2787,Z2787⟩⟩,⟨⟨(R Z323 u39 39),Z4165,(R (R Z7449 u16 16) u80 80),(R Z323 u39 39)⟩,⟨(R u93 Z1299 93),(R Z5061 u91 91),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2209,(R (R Z5589 u91 91) u102 102),Z2209,Z2209⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R Z6402 u88 88),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z512,Z4330,(R Z7656 u88 88),Z512⟩,⟨(R u93 Z1490 93),(R Z5173 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z5768 u106 106),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3417,Z6564,Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4531,Z7843,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5303,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6068,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3645,(R Z6819 u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,Z6853,(R u65 Z28 65)⟩,⟨Z927,Z4576,Z927,Z927⟩,⟨(R Z1788 u39 39),(R Z5341 u20 20),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2612 113),(R Z6124 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u76 Z182 76),Z4006,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u76 Z182 76)⟩,⟨(R Z1142 u88 88),Z4808,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2016 103),Z5469,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2853,(R (R Z6310 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z356,(R Z4208 u91 91),(R (R Z7480 u16 16) u80 80),Z356⟩,⟨Z1347,(R Z5090 u91 91),Z1347,Z1347⟩,⟨Z2243,(R Z5633 u106 106),Z2243,Z2243⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6448 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z601 76),Z4398,Z7712,(R u76 Z601 76)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5212,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5970 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3498,Z6638,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3795,(R (R (R Z6934 u16 16) u80 80) u88 88),(R u65 Z62 65)⟩,⟨Z985,(R Z4659 u106 106),Z985,Z985⟩,⟨Z1822,(R Z5368 u20 20),Z1822,Z1822⟩,⟨Z2670,Z6162,Z2670,Z2670⟩⟩,⟨⟨Z247,Z4032,(R (R Z7416 u16 16) u80 80),Z247⟩,⟨Z1167,Z4834,Z1167,Z1167⟩,⟨(R u40 Z2046 40),Z5516,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u113 Z2928 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4235,Z7552,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1376,Z5117,Z1376,Z1376⟩,⟨(R u45 Z2301 45),(R (R (R Z5673 u91 91) u102 102) u106 106),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z6486 u88 88),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4451,(R Z7740 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5241,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2510 113),Z6008,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3547,Z6694,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3859,Z6998,(R u1 Z100 1)⟩,⟨Z1039,(R Z4761 u106 106),Z1039,Z1039⟩,⟨Z1838,Z5418,Z1838,Z1838⟩,⟨(R u62 Z2749 62),Z6220,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z290,(R Z4143 u91 91),(R (R Z7434 u16 16) u80 80),Z290⟩,⟨Z1215,Z4864,Z1215,Z1215⟩,⟨Z2151,Z5546,Z2151,Z2151⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6376,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4288 u20 20) u106 106),(R Z7640 u88 88),(R Z480 u12 12)⟩,⟨(R u29 Z1471 29),Z5142,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2324 109),(R Z5719 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3351,Z6536,Z3351,Z3351⟩⟩,⟨⟨(R Z745 u16 16),(R Z4494 u91 91),(R Z7786 u64 64),(R Z745 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5270 u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),(R (R Z6044 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3617,Z6766,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z141,Z3883,(R (R Z7117 u64 64) u88 88),Z141⟩,⟨Z1102,(R Z4786 u20 20),Z1102,Z1102⟩,⟨(R Z1870 u104 104),Z5439,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2810 u39 39),Z6270,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z331,Z4171,(R (R Z7454 u16 16) u80 80),Z331⟩,⟨Z1310,(R Z5066 u106 106),Z1310,Z1310⟩,⟨Z2217,(R Z5594 u91 91),Z2217,Z2217⟩,⟨(R (R Z3051 u91 91) u127 127),Z6412,(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4336 u102 102),(R Z7674 u88 88),(R Z533 u12 12)⟩,⟨(R u93 Z1494 93),Z5183,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2381 u102 102) u106 106) u126 126),Z5775,(R (R (R Z2381 u102 102) u106 106) u126 126),(R (R (R Z2381 u102 102) u106 106) u126 126)⟩,⟨Z3451,Z6576,Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4536,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1729,(R Z5316 u20 20),Z1729,Z1729⟩,⟨Z2574,Z6080,Z2574,Z2574⟩,⟨Z3675,(R (R Z6828 u64 64) u88 88),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38077 ok38077)
