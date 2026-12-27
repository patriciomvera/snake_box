import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s30456 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 1026919682161262724) (lf 6420241640352802766872) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638143175) (lf 9298113876334496874550) (lf 15638143175) (lf 15638143175)) (node (lf 132507057823917) (lf 7969732108252646506510) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9739988966106397196292) (lf 954870333587488792) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1071961176664227982) (lf 112161729380396) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 1130534357481406472) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461525) (lf 738672805482364950) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 26939175837705) (lf 105564055650368) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407855654) (lf 7527091331768779194412) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056403) (lf 1130537659237564472) (lf 2056403) (lf 2056403)) (node (lf 141304157569216) (lf 1153029267752779812) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1677910025) (lf 95667175669776) (lf 1677910025) (lf 1677910025)) (node (lf 8389107757) (lf 1135002771931119662) (lf 8389107757) (lf 8389107757)) (node (lf 7852564517) (lf 8707691939896383438856) (lf 7852564517) (lf 7852564517)) (node (lf 3359031) (lf 9076680890955053170744) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 783709903817916440) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 954868679890862144) (lf 15772262603) (lf 15772262603)) (node (lf 7449731119) (lf 9076770939857856561166) (lf 7449731119) (lf 7449731119))) (node (node (lf 9597722763) (lf 13691543628) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 116560312827956) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 1130511268139532302) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986667575) (lf 7969822184643240591382) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 1135012667535679552) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 9298077842039919706156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980353237) (lf 1130538759688732742) (lf 16980353237) (lf 16980353237)) (node (lf 3178761) (lf 9003056033251550101540) (lf 3178761) (lf 3178761))) (node (node (lf 101715094462613) (lf 9297933711458680799248) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575599) (lf 9297978767246163886132) (lf 12953575599) (lf 12953575599)) (node (lf 7449927751) (lf 9076897037348888281096) (lf 7449927751) (lf 7449927751)) (node (lf 3227973) (lf 9076870042139403075640) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 819744752043212816) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307651596) (lf 8264961083723387158552) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097464460) (lf 8855392030659290234956) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584210993) (lf 8560027921910960783380) (lf 7584210993) (lf 7584210993))) (node (node (lf 112709673787525) (lf 864785697394393132) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638464533) (lf 116561923440716) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 1130538756467507222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7047159865) (lf 7231871364596804927524) (lf 7047159865) (lf 7047159865))) (node (node (lf 83418980840614172431630340) (lf 138549404860494) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565532897460) (lf 7527082325669036064814) (lf 105565532897460) (lf 105565532897460)) (node (lf 1153045214564942040) (lf 1130537662861443182) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375389) (lf 891813885987192880) (lf 3375389) (lf 3375389))) (node (node (lf 761877) (lf 9297978747454954586128) (lf 761877) (lf 761877)) (node (lf 140750441922744) (lf 1008905279020580916) (lf 140750441922744) (lf 140750441922744)) (node (lf 1908841) (lf 1071933684510490636) (lf 1908841) (lf 1908841)) (node (lf 3375445) (lf 9076870049835984470086) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2617368583) (lf 1134996725959720976) (lf 2617368583) (lf 2617368583)) (node (lf 26941189316623) (lf 83568655712280) (lf 26941189316623) (lf 26941189316623)) (node (lf 7584096333) (lf 1080980466318360660) (lf 7584096333) (lf 7584096333)) (node (lf 16443662515) (lf 9002893894868871446548) (lf 16443662515) (lf 16443662515))) (node (node (lf 96216999387275) (lf 864790095440904244) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702859460773) (lf 16912449622) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564368537) (lf 138001057775664) (lf 14564368537) (lf 14564368537)) (node (lf 141304224653533) (lf 1107975676205858852) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 47832446984199) (lf 1135039058432458864) (lf 47832446984199) (lf 47832446984199)) (node (lf 1564851) (lf 864786791201767470) (lf 1564851) (lf 1564851)) (node (lf 1892515) (lf 6789077433839769534472) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 1062977062656868400) (lf 3326247) (lf 3326247))) (node (node (lf 303139) (lf 8855391997673941401616) (lf 303139) (lf 303139)) (node (lf 13758931077) (lf 8855301946572114755638) (lf 13758931077) (lf 13758931077)) (node (lf 68727060930667) (lf 1153051256375050252) (lf 68727060930667) (lf 68727060930667)) (node (lf 3318163) (lf 1153052362060709992) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 10846928735012479320070) (lf 7527046284777389129752) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14564237449) (lf 8855446061760190873654) (lf 14564237449) (lf 14564237449)) (node (lf 139104127590573) (lf 9002749776382260445198) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1188963496839159814) (lf 1008895936929988632) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 35737416622097) (lf 138550008840236) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327403610133) (lf 1130493675819008012) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513980596) (lf 7969732112650693017622) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3288473613) (lf 954868679756505152) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730988573316399126) (lf 8264961094718503436332) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389402717) (lf 1130522266879852612) (lf 8389402717) (lf 8389402717)) (node (lf 1157563658807279808) (lf 8781541981979301953572) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 48929945346057) (lf 112159850332176) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980123837) (lf 9298113871936450363438) (lf 16980123837) (lf 16980123837)) (node (lf 15638241477) (lf 8707745983091911983112) (lf 15638241477) (lf 15638241477)) (node (lf 3391803) (lf 9002902921859335503928) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 6715425574329711493144) (lf 15772000427) (lf 15772000427)) (node (lf 5167996997) (lf 1008911876090413120) (lf 5167996997) (lf 5167996997)) (node (lf 131957436268774) (lf 1153051256509267982) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 13624270987) (lf 14228414548) (lf 13624270987) (lf 13624270987)) (node (lf 7717969971) (lf 105565330604086) (lf 7717969971) (lf 7717969971)) (node (lf 8117540287063797563540) (lf 1130494775867523092) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805928259766) (lf 1153029266813255702) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14161191059) (lf 954875276826345539) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558581) (lf 1080958476085739564) (lf 35737953558581) (lf 35737953558581)) (node (lf 794719) (lf 1130534362850115672) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 9076870031144286797860) (lf 3326217) (lf 3326217))) (node (node (lf 119309428007063) (lf 783705505234534416) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564847) (lf 864790090273521716) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 6789068428839538032652) (lf 6912794663) (lf 6912794663)) (node (lf 3211591) (lf 1153030369411907652) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 878307490117713936) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 864774696573861912) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 8855446073854818779212) (lf 6375989319) (lf 6375989319)) (node (lf 7584161841) (lf 1044916484390125588) (lf 7584161841) (lf 7584161841))) (node (node (lf 918813498284261508) (lf 1008913530458210348) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593337364) (lf 138552156323916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401685) (lf 1130537657895387172) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338057388088) (lf 8707610890496253411364) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 99516071190661) (lf 116561319477332) (lf 99516071190661) (lf 99516071190661)) (node (lf 105565532881048) (lf 8264952088618760306734) (lf 105565532881048) (lf 105565532881048)) (node (lf 843877) (lf 630578717843881992) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 1071957873766367280) (lf 3490077) (lf 3490077))) (node (node (lf 14899396750) (lf 8265006115321614434320) (lf 14899396750) (lf 14899396750)) (node (lf 614467) (lf 8855392017465150701620) (lf 614467) (lf 614467)) (node (lf 16175145189) (lf 7969822179145682452492) (lf 16175145189) (lf 16175145189)) (node (lf 3359063) (lf 1153056757825585222) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4765048839) (lf 13087473688) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810471) (lf 954846689658306584) (lf 61026049810471) (lf 61026049810471)) (node (lf 1513271053890732108) (lf 1080987063388209238) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 2007157) (lf 9002983966861419020308) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 1008905283517022260) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 6641611587432091074604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761931) (lf 138004279394352) (lf 761931) (lf 761931)) (node (lf 9445872513899808129212) (lf 7969822192339821985828) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10268893331) (lf 6346364587667236257808) (lf 10268893331) (lf 10268893331)) (node (lf 2056371) (lf 8855301942174068244526) (lf 2056371) (lf 2056371)) (node (lf 1990851) (lf 1153003977105915912) (lf 1990851) (lf 1990851)) (node (lf 3408175) (lf 1071986461069115440) (lf 3408175) (lf 3408175))) (node (node (lf 1351843) (lf 94568200896536) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 918834385313693750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68727060930637) (lf 1153055654421626892) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309923) (lf 1153055660864077932) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 8264916047727113371672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118760544960648) (lf 918839882871832640) (lf 118760544960648) (lf 118760544960648)) (node (lf 8855504637150434525356) (lf 140747018207246) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268778631) (lf 1135014318682636312) (lf 10268778631) (lf 10268778631)) (node (lf 62126769446957) (lf 11677581358) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632900) (lf 1130511268005314572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 1153011674626949142) (lf 2023543) (lf 2023543))) (node (node (lf 401425) (lf 107215269314624) (lf 401425) (lf 401425)) (node (lf 105015777091735) (lf 864785692227010604) (lf 105015777091735) (lf 105015777091735)) (node (lf 761941) (lf 1130537660042870852) (lf 761941) (lf 761941)) (node (lf 3260675) (lf 8560262117887677497380) (lf 3260675) (lf 3260675))) (node (node (lf 31337759285257) (lf 123154966773776) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 8855446057362144362542) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 8707836055084459556872) (lf 15906676901) (lf 15906676901)) (node (lf 3522875) (lf 9076770962947600744504) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 734170311808974864) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 7822230218754297856024) (lf 1417261) (lf 1417261)) (node (lf 7315496973) (lf 9298167925027583557696) (lf 7315496973) (lf 7315496973)) (node (lf 131957436235950) (lf 675621311187435540) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3020038157) (lf 15033720928) (lf 3020038157) (lf 3020038157)) (node (lf 12282388627) (lf 112163071557696) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834291348) (lf 1130531059751780372) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986913369) (lf 9003074039953478221846) (lf 7986913369) (lf 7986913369))) (node (node (lf 945853788350218387) (lf 1080976073842098252) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3825655833) (lf 9298113870836938735660) (lf 3825655833) (lf 3825655833)) (node (lf 1843423) (lf 1130533264412213352) (lf 1843423) (lf 1843423)) (node (lf 3211535) (lf 140748628820006) (lf 3211535) (lf 3211535))) (node (node (lf 119309428007049) (lf 810727102998806544) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543153) (lf 918833285265195060) (lf 4362543153) (lf 4362543153)) (node (lf 15638257831) (lf 738667307924226060) (lf 15638257831) (lf 15638257831)) (node (lf 3342663) (lf 9076861041537218084932) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 954852740864573456) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884109) (lf 8855301930079440338968) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197523471) (lf 1135023662652096590) (lf 61028197523471) (lf 61028197523471)) (node (lf 141303419347177) (lf 140747420860436) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 918828891648401540) (lf 864786796906020910) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322573477) (lf 16107044942) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401625) (lf 1130511269750145062) (lf 5973401625) (lf 5973401625)) (node (lf 2056427) (lf 828752495148138532) (lf 2056427) (lf 2056427))) (node (node (lf 810731505810817156) (lf 1135023662652096579) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516147) (lf 7527091332868290822190) (lf 516147) (lf 516147)) (node (lf 1892581) (lf 6051198663690790535176) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 140750642249776) (lf 3195173) (lf 3195173))) (node (node (lf 532505) (lf 8265060158517142978576) (lf 532505) (lf 532505)) (node (lf 1663171) (lf 1135006070466068532) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 7969876222341210996748) (lf 16040960235) (lf 16040960235)) (node (lf 3178841) (lf 9076870059731589120088) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13355786375) (lf 810737553325326360) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943849737030778894) (lf 1008889885857857560) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1513271053890715664) (lf 1130484879457419272) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 8389566517) (lf 1153051256911921172) (lf 8389566517) (lf 8389566517))) (node (node (lf 9346855575561) (lf 864791194952532022) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 8264925065921484406828) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 138005219033136) (lf 1827037) (lf 1827037)) (node (lf 210014640521278) (lf 9002839860469435924516) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 100615582834823) (lf 7084234350616960499728) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575925) (lf 918829987267182638) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 8707610875103090622472) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 1108016358136594480) (lf 3211569) (lf 3211569))) (node (node (lf 1351717) (lf 105563317338136) (lf 1351717) (lf 1351717)) (node (lf 12027736550504854511682) (lf 954863182198456374) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 110016382146554406048989228) (lf 1153002877996924942) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3309929) (lf 1153056760509939822) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 7084333434206809341976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 105558888267840) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 9002839848374808018958) (lf 1957999) (lf 1957999))) (node (node (lf 10268844169) (lf 12215148598) (lf 10268844169) (lf 10268844169)) (node (lf 11216124826914795126800) (lf 100067638165556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307530437) (lf 1130534357749841932) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798679) (lf 1098960780235505686) (lf 7986798679) (lf 7986798679))) (node (node (lf 79724123619464) (lf 1080969474624847936) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968320663) (lf 7822338316140471222316) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305045) (lf 1130531063107223622) (lf 15101305045) (lf 15101305045)) (node (lf 3482023) (lf 9076770951952484466724) (lf 3482023) (lf 3482023))) (node (node (lf 5973155865) (lf 7527046280379342618640) (lf 5973155865) (lf 5973155865)) (node (lf 4228309039) (lf 7822239241346715402292) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 9076861008551869251592) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 1153049060304551992) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 774708755769425936) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416781) (lf 9297969744653746339864) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886822541) (lf 1080976068271784012) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211053) (lf 1153003977911222292) (lf 7584211053) (lf 7584211053))) (node (node (lf 81000834017446539126980612) (lf 16107724912) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579221) (lf 123158187999296) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254295) (lf 1130538756333289492) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986683961) (lf 1153052356557783062) (lf 7986683961) (lf 7986683961))) (node (node (lf 46732801155093) (lf 116553870327875) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288719541) (lf 8855446056262632734764) (lf 106115288719541) (lf 106115288719541)) (node (lf 141302345490649) (lf 140754334580840) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277077) (lf 1153049059096592422) (lf 3277077) (lf 3277077))) (node (node (lf 7969822186296669536392) (lf 7084369458605781860368) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115624304824) (lf 8855355988668131672116) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781959) (lf 1153012773467504652) (lf 16577781959) (lf 16577781959)) (node (lf 3211601) (lf 1153049061244076102) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1543577607) (lf 79170609111056) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674252) (lf 918817892639277080) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5302231057) (lf 1080987063388209230) (lf 5302231057) (lf 5302231057)) (node (lf 140753663525096) (lf 8707691946493453205524) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9961593089371192508422) (lf 1008901984982138926) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 101716973625493) (lf 131955623329876) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288921) (lf 1130533259983028262) (lf 6510288921) (lf 6510288921)) (node (lf 1711436585662906428) (lf 1044925280483147812) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 954862087049461892) (lf 131948912230467) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564861) (lf 8264961095818015064110) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 8707529810309797806088) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 1107994367903711280) (lf 3211559) (lf 3211559))) (node (node (lf 794689) (lf 79170609201168) (lf 794689) (lf 794689)) (node (lf 11953868503918561476612) (lf 864791189248278582) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040943787) (lf 8707836057283482812428) (lf 16040943787) (lf 16040943787)) (node (lf 3391835) (lf 9003074085033454960744) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208417415) (lf 918841536568459288) (lf 11208417415) (lf 11208417415)) (node (lf 855780147877691534) (lf 9298167903037351002136) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916691) (lf 1130511267736879112) (lf 14295916691) (lf 14295916691)) (node (lf 112434676543674628493180980) (lf 9076897043945958047764) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1140973577) (lf 1135007172595253302) (lf 1140973577) (lf 1140973577)) (node (lf 30239992635415) (lf 8264952087519248678956) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827027) (lf 1130522266074546232) (lf 1827027) (lf 1827027)) (node (lf 141304224686273) (lf 8560172045895129923620) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1253401) (lf 8264825971336519286800) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 954858784151945262) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 1107960283043069960) (lf 7047258149) (lf 7047258149)) (node (lf 3375413) (lf 7305793459875714990136) (lf 3375413) (lf 3375413))) (node (node (lf 125906229502117) (lf 10201251864) (lf 125906229502117) (lf 125906229502117)) (node (lf 126457193447558) (lf 1135007169977630774) (lf 126457193447558) (lf 126457193447558)) (node (lf 139104127639757) (lf 738668407435853838) (lf 139104127639757) (lf 139104127639757)) (lf 3162479))))) (node (node (node (node (node (lf 90117) (lf 3277173) (lf 90117) (lf 90117)) (node (lf 8412526040113556504708) (lf 6641602569237720039448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564253833) (lf 1008906378532274230) (lf 14564253833) (lf 14564253833)) (node (lf 139104396091597) (lf 8560027918612425900046) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9739988966106397196292) (lf 89620398915608) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 35737416622125) (lf 11543429164) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135158293) (lf 1130537656016338952) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461493) (lf 6789140491931134230550) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1140957193) (lf 105558351306816) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 819749695416352812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056395) (lf 1130538758749208632) (lf 2056395) (lf 2056395)) (node (lf 141304157438144) (lf 7969885242734605287460) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 3825410071) (lf 98965710602256) (lf 3825410071) (lf 3825410071)) (node (lf 1024061) (lf 954858784286212142) (lf 1024061) (lf 1024061)) (node (lf 6778560549) (lf 8781478916191355863048) (lf 6778560549) (lf 6778560549)) (node (lf 3408183) (lf 1153029269094957112) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 3154468875) (lf 8264925054926368129048) (lf 3154468875) (lf 3154468875)) (node (lf 13758980235) (lf 8265096213702441074752) (lf 13758980235) (lf 13758980235)) (node (lf 110620845065368920025317422) (lf 1153049057485979662) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11476770955) (lf 13691805772) (lf 11476770955) (lf 11476770955)) (node (lf 3557187603) (lf 123157382692916) (lf 3557187603) (lf 3557187603)) (node (lf 134704738771093) (lf 1130512367651176462) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577872102) (lf 8707691947592964833302) (lf 16577872102) (lf 16577872102))) (node (node (lf 1543675923) (lf 1135014321366990912) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 954857684640317484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353229) (lf 140754334302278) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 9076843009546522525732) (lf 3211529) (lf 3211529))) (node (node (lf 119307280507029) (lf 6641611572038928285712) (lf 119307280507029) (lf 119307280507029)) (node (lf 1581247) (lf 7527136372163099492404) (lf 1581247) (lf 1581247)) (node (lf 7449927719) (lf 1153056753664835592) (lf 7449927719) (lf 7449927719)) (node (lf 3293509) (lf 9076897063737167347768) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074084997) (lf 878301992559493136) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238057828838834188) (lf 8855256894083166552088) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 1008918473160179788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194665) (lf 1153011674492731412) (lf 7584194665) (lf 7584194665))) (node (node (lf 112711552868493) (lf 918841537910636588) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864357) (lf 13690912844) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215052822) (lf 137999715532836) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1693418338862825560) (lf 7305658340891777351716) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 99516071190675) (lf 138546787237955) (lf 99516071190675) (lf 99516071190675)) (node (lf 864792845495992472) (lf 810743595673223214) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 140752589668572) (lf 1130538762373087342) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391773) (lf 972878680487821360) (lf 3391773) (lf 3391773))) (node (node (lf 1279072875734794252) (lf 7527136352371890192400) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 140750441906360) (lf 1135006070466002996) (lf 140750441906360) (lf 140750441906360)) (node (lf 7584161893) (lf 1107962482066325516) (lf 7584161893) (lf 7584161893)) (node (lf 3391829) (lf 1153052359779008582) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4764852231) (lf 1134986279256612880) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060967) (lf 1008889885857792024) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510190609) (lf 1135023662652112980) (lf 6510190609) (lf 6510190609)) (node (lf 16577880275) (lf 1153029266679037972) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956871) (lf 954862087988478004) (lf 9731956871) (lf 9731956871)) (node (lf 134702322458773) (lf 131956428636256) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272217) (lf 138001863180336) (lf 15101272217) (lf 15101272217)) (node (lf 141304224653501) (lf 140748494602276) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10256632912558071889926) (lf 1135039055815114819) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1564843) (lf 7822284274044454305838) (lf 1564843) (lf 1564843)) (node (lf 1990891) (lf 7969669054559328321544) (lf 1990891) (lf 1990891)) (node (lf 3391789) (lf 1071984262045827120) (lf 3391789) (lf 3391789))) (node (node (lf 319523) (lf 9298113855443775946768) (lf 319523) (lf 319523)) (node (lf 15369674949) (lf 9298023804341949300790) (lf 15369674949) (lf 15369674949)) (node (lf 62129722712109) (lf 9003083041655174840332) (lf 62129722712109) (lf 62129722712109)) (node (lf 3514795) (lf 9076870070726705397868) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912193109418018) (lf 774702704026288152) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15637979273) (lf 9298167919530025418806) (lf 15637979273) (lf 15637979273)) (node (lf 139104127393965) (lf 9076536752677232869390) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1188963496839159812) (lf 1008913529116033048) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 62126769446959) (lf 100067235512366) (lf 62126769446959) (lf 62126769446959)) (node (lf 51132995510293) (lf 1130494775330652172) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135041812513849524) (lf 8560027923010472411158) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 3288473609) (lf 954870336271843392) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957927) (lf 7527136367765052981292) (lf 101717107957927) (lf 101717107957927)) (node (lf 794717) (lf 1130531062973005892) (lf 794717) (lf 794717)) (node (lf 3187075) (lf 9002902910864219226148) (lf 3187075) (lf 3187075))) (node (node (lf 1677893641) (lf 9664315408) (lf 1677893641) (lf 1677893641)) (node (lf 12685058221) (lf 1008901980485763118) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 9002893888271801679880) (lf 15638241445) (lf 15638241445)) (node (lf 3440955) (lf 1153030368606601272) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 7084360455804573614104) (lf 11745452171) (lf 11745452171)) (node (lf 6241755205) (lf 1080969471202082880) (lf 6241755205) (lf 6241755205)) (node (lf 1080995317913796782) (lf 1153052356020912142) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 13624500363) (lf 14228676692) (lf 13624500363) (lf 13624500363)) (node (lf 12282405043) (lf 112162400469046) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406036) (lf 137998641790996) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577773750) (lf 1153030366324899862) (lf 16577773750) (lf 16577773750))) (node (node (lf 12013723795) (lf 954875284275494988) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813337) (lf 1135001672419491884) (lf 31339772813337) (lf 31339772813337)) (node (lf 6376054863) (lf 1130537661385048152) (lf 6376054863) (lf 6376054863)) (node (lf 3195149) (lf 9076897052742051069988) (lf 3195149) (lf 3195149))) (node (node (lf 101715094446217) (lf 9297942718657935556624) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581121) (lf 8265006135112823734324) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 1153002877862707212) (lf 16040927463) (lf 16040927463)) (node (lf 3227975) (lf 8707836088069808390212) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 918841536031588368) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 7822284261949826400280) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 9298167931624653324364) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107241) (lf 1062930883168043028) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7527046280383705464964) (lf 1080958479508570156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593222676) (lf 14227767374) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106603545) (lf 140754334023716) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693417238545760312) (lf 8781397866791225835556) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 117108257235077) (lf 1008922877850550356) (lf 117108257235077) (lf 117108257235077)) (node (lf 516157) (lf 8855247898978539700270) (lf 516157) (lf 516157)) (node (lf 876645) (lf 9076428662987640897544) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 1098979471933243440) (lf 3522845) (lf 3522845))) (node (node (lf 14899724438) (lf 8855301925681393827856) (lf 14899724438) (lf 14899724438)) (node (lf 680003) (lf 9298113875234985246772) (lf 680003) (lf 680003)) (node (lf 131957033582820) (lf 8707691942095406694412) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408215) (lf 9076843038133824847960) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9597689991) (lf 774708756306296856) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 8265096191712208519192) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513262256589733904) (lf 1135030259721961558) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 8389566579) (lf 1153049057888632852) (lf 8389566579) (lf 8389566579))) (node (node (lf 11745222791) (lf 1080962877555081268) (lf 11745222791) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 7084333445201925619756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778323) (lf 138004547862576) (lf 778323) (lf 778323)) (node (lf 9335178535360133824700) (lf 8560118002699601379364) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100615582834835) (lf 6420151563962208682000) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056363) (lf 9298023799943902789678) (lf 2056363) (lf 2056363)) (node (lf 1990819) (lf 738665108900970504) (lf 1990819) (lf 1990819)) (node (lf 3457327) (lf 1099008059235991600) (lf 3457327) (lf 3457327))) (node (node (lf 1368227) (lf 95667712540696) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 8265060179407863906358) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 1153056753933271052) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178857) (lf 1153056760375722092) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 100617059360903) (lf 8855211858086892765208) (lf 100617059360903) (lf 100617059360903)) (node (lf 127556637982856) (lf 8265060184905422045248) (lf 127556637982856) (lf 127556637982856)) (node (lf 9298240007368015970476) (lf 7305739393590442262542) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 84122371432581) (lf 11544059948) (lf 84122371432581) (lf 84122371432581)) (node (lf 62125695672337) (lf 11677646894) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762089264516544363790356) (lf 1130512367516958732) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974963) (lf 1153012774138593302) (lf 974963) (lf 974963))) (node (node (lf 79724190736521) (lf 1008911876090232867) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107859607) (lf 8265006130714777223212) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369933) (lf 1130538759554515012) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 8707836070477622345764) (lf 3293443) (lf 3293443))) (node (node (lf 48929945329673) (lf 131951059927056) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592311) (lf 9298167915131978907694) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 8707908112678497615880) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 8707908139066776682552) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 878285499884830736) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 810731501582188568) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 954875276826361932) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 6789077440436839301140) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5167521805) (lf 15033172035) (lf 5167521805) (lf 5167521805)) (node (lf 8929043885775664726162) (lf 12885540928) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106587207) (lf 1130533258775068692) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986913337) (lf 9076861016248450646038) (lf 7986913337) (lf 7986913337))) (node (node (lf 1220629) (lf 1135019267223158860) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 1008900880974135340) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 1130534363923857512) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 9002839861568947552294) (lf 3244303) (lf 3244303))) (node (node (lf 828746454143238280) (lf 7822230214356251344912) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11806208975238779568176) (lf 7822338320538517733428) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577847527) (lf 7305649320498383061004) (lf 16577847527) (lf 16577847527)) (node (lf 3359055) (lf 1153051260133146692) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7231862348606289805445) (lf 954842291477438480) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 846771849111306380) (lf 9298023787849274884120) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644899552838074382) (lf 123151745466446) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507124990184) (lf 7231952420594004721684) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1171471) (lf 864786790463569966) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 16912449614) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288981) (lf 1130512369261789222) (lf 6510288981) (lf 6510288981)) (node (lf 2072701) (lf 882795691481890852) (lf 2072701) (lf 2072701))) (node (node (lf 954846693886673028) (lf 1135023667417153620) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 516139) (lf 819750794927980590) (lf 516139) (lf 516139)) (node (lf 1925349) (lf 666607514862911496) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 972886377069330480) (lf 3309861) (lf 3309861))) (node (node (lf 794649) (lf 8855355968876922372112) (lf 794649) (lf 794649)) (node (lf 1728707) (lf 9298167918430513791028) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 9076680866765797359628) (lf 15906726091) (lf 15906726091)) (node (lf 3211609) (lf 1153055659521900632) (lf 3211609) (lf 3211609)))) (node (node (node (lf 10134610055) (lf 819744752580083736) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971431) (lf 1080947480969527320) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 1130494775062216712) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 9003083046053221351444) (lf 7852433461) (lf 7852433461))) (node (node (lf 26939175854093) (lf 100066497577014) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772796967) (lf 7527082324569524437036) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810643) (lf 17181925424) (lf 1810643) (lf 1810643)) (node (lf 210014103650366) (lf 9076626836764408348708) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12282159251) (lf 7526956208386795044880) (lf 12282159251) (lf 12282159251)) (node (lf 4362575917) (lf 8265060175009817395246) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 828737101985349640) (lf 7315726437) (lf 7315726437)) (node (lf 3244337) (lf 140753461166128) (lf 3244337) (lf 3244337))) (node (node (lf 10773348923200854310916) (lf 112160387203096) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027664488512300269574) (lf 100061330128950) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104396091627) (lf 6051207674188580175886) (lf 139104396091627) (lf 139104396091627)) (lf 3342697)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 7527055291976643887128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302231115) (lf 1008911876090347584) (lf 5302231115) (lf 5302231115)) (node (lf 7584211023) (lf 1153022669206519822) (lf 7584211023) (lf 7584211023))) (node (node (lf 684626317392527492) (lf 12886237248) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11216124835161333678096) (lf 105565196386356) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311307530389) (lf 1130537656284774412) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 1107967979624464406) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731948684) (lf 1080969471201927232) (lf 9731948684) (lf 9731948684)) (node (lf 7010591510958326464662) (lf 918828887755554860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305037) (lf 1130533262130511942) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 1153040262869221412) (lf 3514795) (lf 3514795))) (node (node (lf 48932092846089) (lf 774698305979777040) (lf 48932092846089) (lf 48932092846089)) (node (lf 516151) (lf 819754093999734836) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 1153051256106614792) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 9003074058645175894072) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 878296495001272336) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 7084369463003828371480) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464516) (lf 1135019264605536332) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856946225) (lf 6125057704176870785044) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 95117487743115) (lf 16912769148) (lf 95117487743115) (lf 95117487743115)) (node (lf 29140480991253) (lf 131954281152576) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 140754333892628) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852597337) (lf 1153056754604359702) (lf 7852597337) (lf 7852597337))) (node (node (lf 3556941829) (lf 10939449422) (lf 3556941829) (lf 3556941829)) (node (lf 101717107974297) (lf 9298167914032467279916) (lf 101717107974297) (lf 101717107974297)) (node (lf 141302345474265) (lf 1130534364192292972) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162391) (lf 9076861025044543668262) (lf 3162391) (lf 3162391))) (node (node (lf 972878684850667656) (lf 7527091316375616405520) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1153027620231151800) (lf 9298077846437966217268) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781927) (lf 882782497342357516) (lf 16577781927) (lf 16577781927)) (node (lf 3244369) (lf 9003074066341757288518) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2617319431) (lf 107212048089104) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763625100) (lf 8855355973274968883224) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7584096335) (lf 1135030259721961550) (lf 7584096335) (lf 7584096335)) (node (lf 7986913395) (lf 8781478922788425629716) (lf 7986913395) (lf 7986913395))) (node (node (lf 81605370723237347941498886) (lf 1080959575597277230) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702591025317) (lf 138552693194836) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691792317210438565912) (lf 1130534359494672422) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1711436585126035516) (lf 1062939679261065252) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 954862087250813060) (lf 138549404860502) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1548467) (lf 8855256906177794457646) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 9002677715489687502856) (lf 1925351) (lf 1925351)) (node (lf 3227943) (lf 140750776483888) (lf 3227943) (lf 3227943))) (node (node (lf 6510092313) (lf 1008885487811280912) (lf 6510092313) (lf 6510092313)) (node (lf 11953940561512599404548) (lf 7822284278442500816950) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15772246187) (lf 1153049057351761932) (lf 15772246187) (lf 15772246187)) (node (lf 3440987) (lf 9076861061328427384936) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13355901063) (lf 107212584894488) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260774) (lf 9298239960631389061144) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309182611) (lf 1130512367248523272) (lf 16309182611) (lf 16309182611)) (node (lf 139104664576213) (lf 1153055654958497812) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 139279) (lf 1135007169977540662) (lf 139279) (lf 139279)) (node (lf 65424633258023) (lf 8855247897879028072492) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827019) (lf 1130531062167699512) (lf 1827019) (lf 1827019)) (node (lf 141304224555201) (lf 8781532974780047196196) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1677910037) (lf 8855121781696298680336) (lf 1677910037) (lf 1677910037)) (node (lf 499765) (lf 95663283617838) (lf 499765) (lf 499765)) (node (lf 7852630117) (lf 7231952413996934955016) (lf 7852630117) (lf 7852630117)) (node (lf 3391797) (lf 7969876246530466807864) (lf 3391797) (lf 3391797))) (node (node (lf 810742502000967812) (lf 123155503644696) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14564253893) (lf 954863182332723254) (lf 14564253893) (lf 14564253893)) (node (lf 139104127639725) (lf 6789140487533087719438) (lf 139104127639725) (lf 139104127639725)) (lf 3244399))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 6715389545532692463640) (lf 1368103) (lf 1368103)) (node (lf 15637995657) (lf 1080963973643943990) (lf 15637995657) (lf 15637995657)) (node (lf 139104396091565) (lf 8707601871202370748430) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1188959098322862084) (lf 83568655622168) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941189365777) (lf 123156845821996) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327403610181) (lf 1130538755527983112) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664330421) (lf 7231862349700968775702) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3288473613) (lf 107215269249088) (lf 3288473613) (lf 3288473613)) (node (lf 93696104703966975552176150) (lf 7822239236948668891180) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1126021967398977738) (lf 140754334187576) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1157563658807279808) (lf 8560181053094384680996) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 5972893719) (lf 100065222246416) (lf 5972893719) (lf 5972893719)) (node (lf 12953559221) (lf 8265096203806836424750) (lf 12953559221) (lf 12953559221)) (node (lf 15906709733) (lf 9002839845076273135624) (lf 15906709733) (lf 15906709733)) (node (lf 3424567) (lf 8707755016679445807160) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 8855220865286147522584) (lf 11745468587) (lf 11745468587)) (node (lf 1053954476615417994) (lf 8855392024062220468288) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507192090799) (lf 9003074035555431710734) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13624254603) (lf 1335374) (lf 13624254603) (lf 13624254603)) (node (lf 7717953587) (lf 131953475846196) (lf 7717953587) (lf 7717953587)) (node (lf 134704470204565) (lf 1130531059349127182) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928259766) (lf 8781478923887937257494) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10134659219) (lf 112155421147203) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 94563771990060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1130531064315183192) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 1153049058962374692) (lf 3227913) (lf 3227913))) (node (node (lf 101715094462601) (lf 6715398548333900709904) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292335) (lf 864790089736650804) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 639588116121894924) (lf 7986798663) (lf 7986798663)) (node (lf 3342661) (lf 1153056756886061112) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221568645) (lf 864780748316999696) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 9297978751853001097240) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097415308) (lf 1080976068271849548) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129722695729) (lf 828743699055116308) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 112711552835717) (lf 107213927071788) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 123158993305676) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 1130531060825522212) (lf 1777753) (lf 1777753)) (node (lf 1693418338862825528) (lf 7969741127546529169444) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 117108257235091) (lf 138551552344142) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717040857240) (lf 7822230230848925761582) (lf 101717040857240) (lf 101717040857240)) (node (lf 140752589668568) (lf 1130538762775740532) (lf 140752589668568) (lf 140752589668568)) (node (lf 3440925) (lf 1044936275599491120) (lf 3440925) (lf 3440925))) (node (node (lf 12819030159) (lf 864770298527350800) (lf 12819030159) (lf 12819030159)) (node (lf 565315) (lf 954862082821095476) (lf 565315) (lf 565315)) (node (lf 1621357445551800420) (lf 140746883989516) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3424597) (lf 9076897071433748742214) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617434119) (lf 1135014318145765392) (lf 2617434119) (lf 2617434119)) (node (lf 61026184060943) (lf 1080947480969461784) (lf 61026184060943) (lf 61026184060943)) (node (lf 7583932433) (lf 9298167936022699835476) (lf 7583932433) (lf 7583932433)) (node (lf 16577880243) (lf 9002902902068126203924) (lf 16577880243) (lf 16577880243))) (node (node (lf 96216999387271) (lf 954870335466537012) (lf 96216999387271) (lf 96216999387271)) (node (lf 6936804533563976614036) (lf 138553498501216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159866671256) (lf 138001997414448) (lf 123159866671256) (lf 123159866671256)) (node (lf 9445872513900345131196) (lf 7231952429390097743908) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10256777027746147745798) (lf 1135039060579942512) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 2056383) (lf 864786791738638382) (lf 2056383) (lf 2056383)) (node (lf 1925315) (lf 8707538817509052563464) (lf 1925315) (lf 1925315)) (node (lf 3457325) (lf 1099005860212703280) (lf 3457325) (lf 3457325))) (node (node (lf 352291) (lf 8855446040869469945872) (lf 352291) (lf 352291)) (node (lf 14295801989) (lf 918834384776822838) (lf 14295801989) (lf 14295801989)) (node (lf 68726792478797) (lf 9076870017950147264524) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162467) (lf 1153052362329145452) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 7822194189957278826520) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638143113) (lf 918839882334961728) (lf 15638143113) (lf 15638143113)) (node (lf 9298240007368016167116) (lf 1153012773601722382) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 84122371432583) (lf 1134996726496591896) (lf 84122371432583) (lf 84122371432583)) (node (lf 62125695688721) (lf 105564793733166) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327672045589) (lf 137998104920076) (lf 64327672045589) (lf 64327672045589)) (node (lf 1103514964915290292) (lf 9002749780780306956310) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 139273) (lf 105564055715904) (lf 139273) (lf 139273)) (node (lf 101717107957911) (lf 864785691690139692) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820749) (lf 1130533261996294212) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 9076689887159191650340) (lf 3195139) (lf 3195139))) (node (node (lf 3825410069) (lf 116557896908816) (lf 3825410069) (lf 3825410069)) (node (lf 16980091061) (lf 1080959575597432878) (lf 16980091061) (lf 16980091061)) (node (lf 16443613413) (lf 8707754990291166740488) (lf 16443613413) (lf 16443613413)) (node (lf 3473723) (lf 8560262128882793775160) (lf 3473723) (lf 3473723)))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 7527082313574408159256) (lf 15772016811) (lf 15772016811)) (node (lf 7315497029) (lf 1135012667535835200) (lf 7315497029) (lf 7315497029)) (node (lf 1080995317913796782) (lf 1153056754067488782) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 909820592747806859) (lf 1335382) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12148170899) (lf 12214517814) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 1130511268542185492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135805928259766) (lf 1153040261929697302) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14161207443) (lf 1008918479804039244) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 8265096202707324796972) (lf 3825655861) (lf 3825655861)) (node (lf 778327) (lf 1130538760896692312) (lf 778327) (lf 778327)) (node (lf 3244301) (lf 1153055656032239652) (lf 3244301) (lf 3244301))) (node (node (lf 119307280490633) (lf 6715425569931664982032) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592313) (lf 8855301945472603127860) (lf 4362592313) (lf 4362592313)) (node (lf 16577798375) (lf 675616913140924428) (lf 16577798375) (lf 16577798375)) (node (lf 3260743) (lf 1153049061109858372) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 89619861979152) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884133) (lf 864774697110732824) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302181903) (lf 116554004594766) (lf 5302181903) (lf 5302181903)) (node (lf 141303419363565) (lf 1071938082557001748) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 918828891648401546) (lf 1080971124496269356) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101716973740197) (lf 704590) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288983) (lf 137999849750566) (lf 6510288983) (lf 6510288983)) (node (lf 2072827) (lf 9002758795676143108132) (lf 2072827) (lf 2072827))) (node (node (lf 117110136316053) (lf 1080980466318344259) (lf 117110136316053) (lf 117110136316053)) (node (lf 499763) (lf 9297969756748374245422) (lf 499763) (lf 499763)) (node (lf 843811) (lf 9076437670186895654920) (lf 843811) (lf 843811)) (node (lf 3211553) (lf 1107986671322202160) (lf 3211553) (lf 3211553))) (node (node (lf 14899724430) (lf 9298023783451228373008) (lf 14899724430) (lf 14899724430)) (node (lf 1614019) (lf 1008905279020646452) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 9002839847275296391180) (lf 1925227) (lf 1925227)) (node (lf 3424599) (lf 8781713147352444665944) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10134560903) (lf 878296495538143256) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122169894) (lf 8855392002071987912728) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513271052682756112) (lf 9298240000213807661152) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 64329148440629) (lf 9003074038853966594068) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 783705509597364358) (lf 1135006073083625524) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857884217955877012) (lf 7822203208151649861676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 680011) (lf 138004682096688) (lf 680011) (lf 680011)) (node (lf 210014640652382) (lf 8707691955289546227748) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10268893319) (lf 6641512492847125954576) (lf 10268893319) (lf 10268893319)) (node (lf 1126004373065187498) (lf 918829986730311726) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1597603) (lf 8707601867903835865096) (lf 1597603) (lf 1597603)) (node (lf 3522863) (lf 1108015258624950320) (lf 3522863) (lf 3522863))) (node (node (lf 1400995) (lf 98966247473176) (lf 1400995) (lf 1400995)) (node (lf 56630687948871) (lf 8855355989767643299894) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129722466349) (lf 6051198666989325418510) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211625) (lf 9076897093423981297774) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 9297933715856727310360) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127557845958792) (lf 9298077853035035983936) (lf 127557845958792) (lf 127557845958792)) (node (lf 9298226494919463764140) (lf 8707691943194918322190) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731907717) (lf 11678277678) (lf 9731907717) (lf 9731907717)) (node (lf 62126769446929) (lf 123156980039726) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762974726248130400632852) (lf 1130531059214909452) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974935) (lf 891795194289455126) (lf 974935) (lf 974935))) (node (node (lf 79724123619464) (lf 1008911880586788928) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802102669479) (lf 8855301941074556616748) (lf 135802102669479) (lf 135802102669479)) (node (lf 761933) (lf 140754334285892) (lf 761933) (lf 761933)) (node (lf 3350935) (lf 8781623046772594769956) (lf 3350935) (lf 3350935))) (node (node (lf 3825410057) (lf 138548129792016) (lf 3825410057) (lf 3825410057)) (node (lf 4362592303) (lf 9298239972726016966702) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 8781713103371979554824) (lf 16443547813) (lf 16443547813)) (node (lf 3375425) (lf 8781695115361749106744) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 10939924496) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 8264952076524132401176) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 112155958034508) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 7969669061156398088212) (lf 1974385) (lf 1974385))) (node (node (lf 3020005381) (lf 15033983072) (lf 3020005381) (lf 3020005381)) (node (lf 1482805) (lf 116561118134336) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 1130534358286712852) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986815065) (lf 1153051257046138902) (lf 7986815065) (lf 7986815065))) (node (node (lf 3556974613) (lf 1135019264605519939) (lf 3556974613) (lf 3556974613)) (node (lf 3825639449) (lf 1080958476085805100) (lf 3825639449) (lf 3825639449)) (node (lf 794719) (lf 1130537662458789992) (lf 794719) (lf 794719)) (node (lf 3260687) (lf 1153030367398641702) (lf 3260687) (lf 3260687))) (node (node (lf 972861642219094152) (lf 8855247882485865283600) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 141300197744825) (lf 918833285802065972) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040911047) (lf 1153011673955860492) (lf 16040911047) (lf 16040911047)) (node (lf 3457359) (lf 8707836089169320017990) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1105927) (lf 954870333050617872) (lf 1105927) (lf 1105927)) (node (lf 1062952877763674276) (lf 918817892102406168) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510207053) (lf 131948912230478) (lf 6510207053) (lf 6510207053)) (node (lf 140753663541484) (lf 7305739396888977145876) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 43433863536651) (lf 954858784151855150) (lf 43433863536651) (lf 43433863536651)) (node (lf 103916265447589) (lf 14227783764) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287332377) (lf 1130522264866586662) (lf 53332287332377) (lf 53332287332377)) (node (lf 1711436585663037532) (lf 891802890870849572) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 954862087250813074) (lf 123156241842262) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 417835) (lf 7822239238048180518958) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 6789068426640514777096) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 1071965570347876400) (lf 3326245) (lf 3326245))) (node (node (lf 532497) (lf 9298077826646756917264) (lf 532497) (lf 532497)) (node (lf 1613893) (lf 9298239976024551850036) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 1153029266142167052) (lf 15906726059) (lf 15906726059)) (node (lf 3277145) (lf 1153056759033544792) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11208351879) (lf 864780748853870616) (lf 11208351879) (lf 11208351879)) (node (lf 131404458746023) (lf 1134990677303279640) (lf 131404458746023) (lf 131404458746023)) (node (lf 5839167571) (lf 137997836484616) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 9076870022348193775636) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1140973577) (lf 100061330038838) (lf 1140973577) (lf 1140973577)) (node (lf 31339772698647) (lf 810742496161595436) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810635) (lf 1130511270958104632) (lf 1810635) (lf 1810635)) (node (lf 1720439936224313406) (lf 7305793448880598712356) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 12282159239) (lf 684626313432203280) (lf 12282159239) (lf 12282159239)) (node (lf 532541) (lf 8855355985369596788782) (lf 532541) (lf 532541)) (node (lf 7852597349) (lf 1062924286098276360) (lf 7852597349) (lf 7852597349)) (node (lf 3260721) (lf 1108019656671526960) (lf 3260721) (lf 3260721))) (node (node (lf 10773348927598900822020) (lf 10201186328) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027736546106338197510) (lf 1008906378532208694) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507057873101) (lf 1153003977508569102) (lf 132507057873101) (lf 132507057873101)) (lf 3244397)))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 783709903281045528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167996939) (lf 1080969471202017344) (lf 5167996939) (lf 5167996939)) (node (lf 7584210991) (lf 1153029266276384782) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 13087801408) (lf 1138699) (lf 1138699)) (node (lf 11216124835161333661712) (lf 112162266251316) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 121510599237781) (lf 1130538755796418572) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986896951) (lf 140747555078166) (lf 7986896951) (lf 7986896951))) (node (node (lf 9731948680) (lf 1080971125838446656) (lf 9731948680) (lf 9731948680)) (node (lf 9076653869361651925158) (lf 8265060173910305767468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980386013) (lf 1130534361642156102) (lf 16980386013) (lf 16980386013)) (node (lf 3547567) (lf 8707908128071660404772) (lf 3547567) (lf 3547567))) (node (node (lf 84628054252196339615170568) (lf 8264916043329066860560) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516143) (lf 8264961099116549947444) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 9076870015751124008968) (lf 7047274567) (lf 7047274567)) (node (lf 3178821) (lf 9076861034940148318264) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 783715955024183312) (lf 4630814725) (lf 4630814725)) (node (lf 90671650296583557193433100) (lf 819738700300075032) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 990904631520952460) (lf 954875276960628812) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211049) (lf 738671705970737172) (lf 7584211049) (lf 7584211049))) (node (node (lf 112709673787531) (lf 16913031292) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987412517) (lf 138551351017536) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 1130494776001740822) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852597305) (lf 747687701318516772) (lf 7852597305) (lf 7852597305))) (node (node (lf 5704425477) (lf 5772001347) (lf 5704425477) (lf 5704425477)) (node (lf 106115288719513) (lf 6715425586424339398702) (lf 106115288719513) (lf 106115288719513)) (node (lf 1153045214564942040) (lf 1130537662727225452) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277079) (lf 1153052357631524902) (lf 3277079) (lf 3277079))) (node (node (lf 972878684850651272) (lf 819734302253563920) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1153027620231151800) (lf 954862082686828596) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15503777959) (lf 972854491231944716) (lf 15503777959) (lf 15503777959)) (node (lf 3260753) (lf 9076861042636729712710) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4764803079) (lf 1008895936393117712) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 9298077831044803428376) (lf 1433647) (lf 1433647)) (node (lf 6510206993) (lf 1135039055815114830) (lf 6510206993) (lf 6510206993)) (node (lf 16577896691) (lf 9002839851673342902292) (lf 16577896691) (lf 16577896691))) (node (node (lf 9961593105863934074886) (lf 1135002774548742190) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 134702591025301) (lf 15033172054) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272277) (lf 1130537658029604902) (lf 15101272277) (lf 15101272277)) (node (lf 14020088509751603462204) (lf 1071946878650023972) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1237015) (lf 138546787303491) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 9297978763947629002798) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 1153002877594271752) (lf 1990887) (lf 1990887)) (node (lf 3260711) (lf 1071975465952673840) (lf 3260711) (lf 3260711))) (node (node (lf 6510092305) (lf 1080943082922950672) (lf 6510092305) (lf 6510092305)) (node (lf 11953940565910645915652) (lf 864791189785149494) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9224444023324234301610) (lf 9003074034455920082956) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490139) (lf 1153051262549065832) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13356032135) (lf 954852741401444376) (lf 13356032135) (lf 13356032135)) (node (lf 1071952929991475342) (lf 95669054717996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1089987672217763986) (lf 1130531058946473992) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 139104664576181) (lf 1153056754470141972) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3288473615) (lf 918839882200670272) (lf 3288473615) (lf 3288473615)) (node (lf 34638307581975) (lf 9297969755648862617644) (lf 34638307581975) (lf 34638307581975)) (node (lf 2056415) (lf 1130533261190987832) (lf 2056415) (lf 2056415)) (node (lf 141303419248833) (lf 9002893903664964468772) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 13745439023113) (lf 9297843639466133225488) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 1008901980485697582) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 7305739390291907379208) (lf 7315693637) (lf 7315693637)) (node (lf 3424565) (lf 8707746009480191049784) (lf 3424565) (lf 3424565))) (node (node (lf 1026919682631049378) (lf 131951596797976) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15637995717) (lf 8265096208204882935862) (lf 15637995717) (lf 15637995717)) (node (lf 139104396091621) (lf 7231862345302922264590) (lf 139104396091621) (lf 139104396091621)) (lf 3285391))))) (node (node (node (node (node (lf 90119) (lf 3375481) (lf 90119) (lf 90119)) (node (lf 56628540203047) (lf 7084324427007554584600) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638143173) (lf 1135007169977696310) (lf 15638143173) (lf 15638143173)) (node (lf 132507057627309) (lf 8781388847497343172622) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1188963496369373188) (lf 1008889885857439768) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 62125695688749) (lf 131952938975276) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972254741) (lf 1130484879725854732) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980628) (lf 7305649325995941199894) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 139277) (lf 954868685058244672) (lf 139277) (lf 139277)) (node (lf 93696104730989123407757334) (lf 819749695953223724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 1130512371275055172) (lf 1810525) (lf 1810525)) (node (lf 141303352131776) (lf 8707755005684329529380) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 31337759301641) (lf 105562780467216) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559213) (lf 8855392014166615818286) (lf 12953559213) (lf 12953559213)) (node (lf 16443580645) (lf 9076626821371245559816) (lf 16443580645) (lf 16443580645)) (node (lf 3359035) (lf 8781541992974418231352) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 9297942723055982067736) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 9298113881832055013440) (lf 1679437) (lf 1679437)) (node (lf 132507192058031) (lf 9076861011850404134926) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11476787339) (lf 1597518) (lf 11476787339) (lf 11476787339)) (node (lf 3691405331) (lf 138550545711156) (lf 3691405331) (lf 3691405331)) (node (lf 9003002018649834406084) (lf 1130533258372415502) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577872054) (lf 9076626829067826954262) (lf 16577872054) (lf 16577872054))) (node (node (lf 12013707411) (lf 112163272900684) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 1008900880974069804) (lf 1515577) (lf 1515577)) (node (lf 6510338135) (lf 1130533263338471512) (lf 6510338135) (lf 6510338135)) (node (lf 3293449) (lf 9076861023945032040484) (lf 3293449) (lf 3293449))) (node (node (lf 119307280507017) (lf 7084333429808762830864) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564855) (lf 7822284277342989189172) (lf 1564855) (lf 1564855)) (node (lf 7986798631) (lf 666609713886167052) (lf 7986798631) (lf 7986798631)) (node (lf 3162439) (lf 8707755023276515573828) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 864770297789153296) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 7527136356769936703512) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302214727) (lf 1135019264605601868) (lf 5302214727) (lf 5302214727)) (node (lf 7584194609) (lf 882786895388868628) (lf 7584194609) (lf 7584194609))) (node (node (lf 774698310208405636) (lf 954870334929666092) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93089501971846011145191444) (lf 131955086458956) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287348821) (lf 1130533259848810532) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693418338862694456) (lf 8560036937906308562980) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 117110136283283) (lf 116554004594755) (lf 117110136283283) (lf 117110136283283)) (node (lf 105565532897432) (lf 810743596210094126) (lf 105565532897432) (lf 105565532897432)) (node (lf 140752589652184) (lf 140754334695542) (lf 140752589652184) (lf 140752589652184)) (node (lf 3473693) (lf 1062950674377408560) (lf 3473693) (lf 3473693))) (node (node (lf 12751913102) (lf 7822284257551779889168) (lf 12751913102) (lf 12751913102)) (node (lf 581699) (lf 8265096207105371308084) (lf 581699) (lf 581699)) (node (lf 16175145191) (lf 7231952416195958210572) (lf 16175145191) (lf 16175145191)) (node (lf 3539285) (lf 1153055658313941062) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4764917767) (lf 10939990040) (lf 4764917767) (lf 4764917767)) (node (lf 25841409253391) (lf 1134990677303214104) (lf 25841409253391) (lf 25841409253391)) (node (lf 7584096273) (lf 9298239993616737894484) (lf 7584096273) (lf 7584096273)) (node (lf 9224480056519836713138) (lf 1153030366190682132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745239183) (lf 107214464008244) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424759972) (lf 138554572243056) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761939) (lf 138003205521456) (lf 761939) (lf 761939)) (node (lf 9445872513900345000124) (lf 7305739405685070168100) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 84023517546404981246148614) (lf 83572547584016) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466539) (lf 8265006131814288850990) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 8781325793804024987656) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 140753058463792) (lf 3359023) (lf 3359023))) (node (node (lf 417827) (lf 9298239956233342550032) (lf 417827) (lf 417827)) (node (lf 117111747289221) (lf 7822338321638029361206) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129722662957) (lf 1153052355886694412) (lf 62129722662957) (lf 62129722662957)) (node (lf 3195235) (lf 9076897092324469669996) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 774702704563159064) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127557845958852) (lf 7822338327135587500096) (lf 127557845958852) (lf 127557845958852)) (node (lf 9298240007368016167084) (lf 1107963581577953294) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731907719) (lf 1134990677303123992) (lf 9731907719) (lf 9731907719)) (node (lf 35737416605713) (lf 112161863598126) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327135043605) (lf 1130504670935449612) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041811574325428) (lf 9076536757075279380502) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 3288473609) (lf 105558888177728) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 7822284272944942678060) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389369941) (lf 1130534361507938372) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 1153030367264423972) (lf 3219847) (lf 3219847))) (node (node (lf 5972893717) (lf 9664380944) (lf 5972893717) (lf 5972893717)) (node (lf 16980091053) (lf 1135002771931185198) (lf 16980091053) (lf 16980091053)) (node (lf 15906676933) (lf 1153030365385375752) (lf 15906676933) (lf 15906676933)) (node (lf 3506491) (lf 8707836081472738623544) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 810731501045317656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167947789) (lf 8855446067257749012544) (lf 5167947789) (lf 5167947789)) (node (lf 131957436268718) (lf 6051207677487115059220) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1155085) (lf 15033172003) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 123157516910646) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 1130512368053829652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913385) (lf 1153049058022850582) (lf 7986913385) (lf 7986913385))) (node (node (lf 14161436819) (lf 1080976071694614604) (lf 14161436819) (lf 14161436819)) (node (lf 4362543159) (lf 8855392013067104190508) (lf 4362543159) (lf 4362543159)) (node (lf 778319) (lf 140754334449752) (lf 778319) (lf 778319)) (node (lf 3162383) (lf 1153056755543883812) (lf 3162383) (lf 3162383))) (node (node (lf 119309428007061) (lf 7084360451406527102992) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575921) (lf 9298023803242437673012) (lf 4362575921) (lf 4362575921)) (node (lf 15638257863) (lf 1153003977374351372) (lf 15638257863) (lf 15638257863)) (node (lf 3293511) (lf 9003074065242245660740) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 107212048023568) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 8265006119719660945432) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731087) (lf 1080980466318344270) (lf 7449731087) (lf 7449731087)) (node (lf 141303419363561) (lf 1107966880112836628) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 918828891447050372) (lf 1135014320024813612) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025331) (lf 15033172046) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332287348761) (lf 1130504672680280102) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056435) (lf 9076545771971115532324) (lf 2056435) (lf 2056435))) (node (node (lf 117110136283269) (lf 1135023665269669972) (lf 117110136283269) (lf 117110136283269)) (node (lf 499755) (lf 7084369475098456277038) (lf 499755) (lf 499755)) (node (lf 106994141370981130044981282) (lf 5534689829625983565832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277089) (lf 891820483057057840) (lf 3277089) (lf 3277089))) (node (node (lf 204817) (lf 918813494055895056) (lf 204817) (lf 204817)) (node (lf 1630403) (lf 1080962874132316212) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 9076626823570268815372) (lf 7449976939) (lf 7449976939)) (node (lf 3490135) (lf 9076861052532334362712) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208302727) (lf 783715955561054232) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943850287122169870) (lf 9298113859841822457880) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513271053890732048) (lf 1130480481410842632) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 8389566549) (lf 9076861015148939018260) (lf 8389566549) (lf 8389566549))) (node (node (lf 1187857) (lf 1135014320561684532) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 783720898934194220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558297154291384394) (lf 138005084799024) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 210014640652350) (lf 8781478931584518651940) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12282175639) (lf 6715299469142098378768) (lf 12282175639) (lf 12282175639)) (node (lf 1548349) (lf 7822338317239982850094) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 9076536749378697986056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178801) (lf 140753326932016) (lf 3178801) (lf 3178801))) (node (node (lf 1466531) (lf 100065759117336) (lf 1466531) (lf 1466531)) (node (lf 47834057990151) (lf 9298077847537477845046) (lf 47834057990151) (lf 47834057990151)) (node (lf 68726792233005) (lf 6789068429939049660430) (lf 68726792233005) (lf 68726792233005)) (node (lf 3228009) (lf 1153055660998295662) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652258) (lf 6715398552731947221016) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127557845942408) (lf 954868679756595264) (lf 127557845942408) (lf 127557845942408)) (node (lf 9298240007367613317292) (lf 8781478919489890746382) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10268778629) (lf 12080930868) (lf 10268778629) (lf 10268778629)) (node (lf 11216124835161333678124) (lf 131953073193006) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 102762974726248130400518164) (lf 1130533258238197772) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974903) (lf 972859988790083606) (lf 974903) (lf 974903))) (node (node (lf 79724123619464) (lf 1008913531800387648) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802102669463) (lf 918828887218683948) (lf 135802102669463) (lf 135802102669463)) (node (lf 1024093) (lf 1130522267014070342) (lf 1024093) (lf 1024093)) (node (lf 3449251) (lf 9002983975657512042532) (lf 3449251) (lf 3449251))) (node (node (lf 5972893705) (lf 6715389541134645952528) (lf 5972893705) (lf 5972893705)) (node (lf 532543) (lf 7084369478396991160372) (lf 532543) (lf 532543)) (node (lf 15369543845) (lf 9003074032256896827400) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 9003056044246666379320) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 13087408144) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 8855247886883911794712) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629957) (lf 1008918473160114252) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946281) (lf 8707538824106122330132) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5167751181) (lf 16107462768) (lf 5167751181) (lf 5167751181)) (node (lf 31339638579237) (lf 12885606464) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 1130537656821645332) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986815033) (lf 9076870023447705403414) (lf 7986815033) (lf 7986815033))) (node (node (lf 5704458261) (lf 1135019269370642508) (lf 5704458261) (lf 5704458261)) (node (lf 4362543129) (lf 1135001672419557420) (lf 4362543129) (lf 4362543129)) (node (lf 794713) (lf 1130538761970434152) (lf 794713) (lf 794713)) (node (lf 3195157) (lf 9076770953051996094502) (lf 3195157) (lf 3195157))) (node (node (lf 972878684850667668) (lf 9297969740255699828752) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 141300197728441) (lf 8265060178308352278580) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911015) (lf 747674507178983436) (lf 16040911015) (lf 16040911015)) (node (lf 3178833) (lf 9076770970644182138950) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1006706695) (lf 89619862044688) (lf 1006706695) (lf 1006706695)) (node (lf 1062944631225090188) (lf 7822338305145354944536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7583948877) (lf 138546787303502) (lf 7583948877) (lf 7583948877)) (node (lf 140753663541480) (lf 8560117993903508357140) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9961448974183116652550) (lf 95663283527726) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702859493557) (lf 123159530176596) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973385241) (lf 1130531060959739942) (lf 5973385241) (lf 5973385241)) (node (lf 1711436585663037500) (lf 972867685371478052) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 7822230218758660702340) (lf 123158389325910) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1414164371881738282) (lf 819750795464851502) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1876163) (lf 7969660047360073564168) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 1098987168514752560) (lf 3162407) (lf 3162407))) (node (node (lf 794641) (lf 954842291477528592) (lf 794641) (lf 794641)) (node (lf 11953940565911115702338) (lf 7527136373262611120182) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16040943819) (lf 1153030365653811212) (lf 16040943819) (lf 16040943819)) (node (lf 3359067) (lf 8781713156148537688168) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355835527) (lf 878307490654584856) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 8855446045267516456984) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 1130504670667014152) (lf 16309199059) (lf 16309199059)) (node (lf 64328208916533) (lf 1153052356423565332) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 26939175854089) (lf 107214598225974) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424767508519) (lf 7822230229749414133804) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056413) (lf 1130512370469748792) (lf 2056413) (lf 2056413)) (node (lf 141304224686305) (lf 7969876235535350530084) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 819738705199775878) (lf 7822104113566684741648) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8389140541) (lf 9298077843139431333934) (lf 8389140541) (lf 8389140541)) (node (lf 7047258181) (lf 1071931485487235080) (lf 7047258181) (lf 7047258181)) (node (lf 3309873) (lf 140753863868464) (lf 3309873) (lf 3309873))) (node (node (lf 99517413499013) (lf 116558433779736) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504384708614) (lf 1080963973643878454) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507057873069) (lf 6125057700878335901710) (lf 132507057873069) (lf 132507057873069)) (lf 3309933)))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 7822203197156533583896) (lf 1400875) (lf 1400875)) (node (lf 7181295691) (lf 1135012667535769664) (lf 7181295691) (lf 7181295691)) (node (lf 62129856700463) (lf 1153030365788028942) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1006739467) (lf 13690830883) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 12080234548) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 140754333827084) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986798679) (lf 7231952421693516349462) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731932296) (lf 1135012670153392192) (lf 9731932296) (lf 9731932296)) (node (lf 9076653869361651925142) (lf 8855355984270085161004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832804045) (lf 1130537660177088582) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 8781695104366632828964) (lf 3383707) (lf 3383707))) (node (node (lf 84122774184073) (lf 8855211853688846254096) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575607) (lf 8855256909476329340980) (lf 12953575607) (lf 12953575607)) (node (lf 7047274535) (lf 1153052355618258952) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 9003083065844430651448) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 878300893047848976) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651620) (lf 819738700836945944) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062962225558880396) (lf 8265096220299510841420) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913457) (lf 7305649324896429572116) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95117487743109) (lf 783720904101576748) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987412501) (lf 13690847308) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215151174) (lf 1130512368188047382) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852466233) (lf 6789149506826970382372) (lf 7852466233) (lf 7852466233))) (node (node (lf 5704687637) (lf 131954482479182) (lf 5704687637) (lf 5704687637)) (node (lf 106115288703129) (lf 7084360467899201519662) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709958095064) (lf 1130538762238869612) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424537) (lf 9076897053841562697766) (lf 3424537) (lf 3424537))) (node (node (lf 172045) (lf 8855256889685120040976) (lf 172045) (lf 172045)) (node (lf 140750441922748) (lf 98961818501172) (lf 140750441922748) (lf 140750441922748)) (node (lf 9076870068535266164902) (lf 1062926485121531916) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342673) (lf 1153051260267364422) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1543626759) (lf 1080953530431176720) (lf 1543626759) (lf 1543626759)) (node (lf 26941189349415) (lf 954846689524039704) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583948817) (lf 1008922871206690900) (lf 7583948817) (lf 7583948817)) (node (lf 16443662547) (lf 9076626827968315326484) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956875) (lf 1135002771931029550) (lf 9731956875) (lf 9731956875)) (node (lf 103915996881045) (lf 16107044950) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622493337) (lf 1130538757541249062) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304224719085) (lf 1098968476816900132) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 47832447000599) (lf 1135030264486920288) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056381) (lf 7527136368864564609070) (lf 2056381) (lf 2056381)) (node (lf 1892547) (lf 675614714117668872) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 1108004263508508720) (lf 3309863) (lf 3309863))) (node (node (lf 1297089473536000016) (lf 1134986279256702992) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 14295867589) (lf 8265006136212335362102) (lf 14295867589) (lf 14295867589)) (node (lf 1941613) (lf 9076861010750892507148) (lf 1941613) (lf 1941613)) (node (lf 3539291) (lf 9076870068527682142312) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122313) (lf 954846689523949592) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260750) (lf 105564659515436) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 1130533257969762312) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 6125057705276382412822) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1140957193) (lf 918841539252813888) (lf 1140957193) (lf 1140957193)) (node (lf 65424633159703) (lf 7084369473998944649260) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 1130534360702631992) (lf 1728715) (lf 1728715)) (node (lf 141304157569248) (lf 9076680879959936892964) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 48929945346069) (lf 94567664025616) (lf 48929945346069) (lf 48929945346069)) (node (lf 499757) (lf 1080959575597367342) (lf 499757) (lf 499757)) (node (lf 7852564549) (lf 7969822176946659196936) (lf 7852564549) (lf 7852564549)) (node (lf 3522869) (lf 9002893914660080746552) (lf 3522869) (lf 3522869))) (node (node (lf 1026915284114751620) (lf 138548666662936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13356277897) (lf 8855392018564662329398) (lf 13356277897) (lf 13356277897)) (node (lf 132507057823949) (lf 7305649321597894688782) (lf 132507057823949) (lf 132507057823949)) (lf 3309935))))))
set_option maxRecDepth 524288 in
private def p30456 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd22045d11b222e078c04545f18b9e17c28aac5890821454e0238ffca2a30c341b6514f84ba03b217fc3c705fe44148959117a22e1eba8a6c05d2235452e0cb80888fcf204c3f3854ea29307ac10d5147a156020a3ffc7af0c461f843ff5145894a0b743465143814600a28a0c01f019d43260f1805b0117169c864408981120004045513f862a086a89ec3c500660f7289dc1a120d944e632585ab0c5944de3259066a26b443c30651338cba1b7c34350aba1561e7a898c033221944be2d783f8a25b1974351512b83c616a410751298b6241ea893c3190d4d42de0f1818705ea42dc044512584c20832891c64f0b9544860f185a9041e0bc4354511f8f5e445c106511d808e420288dc3c70b4a12d41fb5119a0961ea288bc7e10ebd445627d843a8d5b16cc35685630c65444e84487eaa223098c106510f8ac61a1a886c3c50afe12141ee510b8cba164c2b75109890e0f72883c2ff0e7905961e383f702ca0bbc3d651058b4a12f41fb43238fc21c9a190c32106c20c8a86ec03f0226437239ec1e30e791d6e3ad9103900a1cca880c1e3041a42d4043473d8b3e019410742ef8ffa1cf2175c2ef06b60baa3e4c07d0f9143fe0f4804903f543f609281508d1f1464345c4dd0a7d185e34785550d15184e30b85530c2543ee28e90f98dee150a400c81d0ecb20043b250f78ce219cc61350f5a1ea299422c8a5aa1eb119422f8a54a1e71c042a250f18b2e080a877c5d10c5543b605080c6a1d7197434450e98c66194a873c35921cb14c40e650e38a3a1c0210ec3a7075208723f9c7930fe543860928156a1bf028407650dd8142032a355c6cd0e051a9e353855d0d55436e30586fea03f407c28250d98742417a2a3c3cd0a32146c1f445458a8e13c42a250d7905e1e461ab879b0f21435618190d390521e164068784a1a3154431546e983ae1ba2867c5310a7d433605080c88ccf11dc3334da581f6041c0888da4a19707b41138028a147017485150c985ee083a863c3a10771431612e862ca18716a4860c3c707e907ce01881f2a17f16d431450bd878e01a41fb48038ffa200a85dc2e705da06bc0a950b983d616dc2b750b7841e42d63188720a16704b423e50b18b6e01bc10c50af84ba18ba4f1c9e3136e19bc4d949e38ce219cc4f141f383c2016c0f990ad810a1d463a890ab90261c8a3b9c8050ee542a62e2820d214f18c43f5509d90221dba848d091213a0212852d0890f6d428e1e383f52143021484fc7a7213b20443904823904620943e0509b844a09e284cc45b08ce262a84bc66f196d4256248909390361f1640687c48cc715bc36786630a0942461e381e30eae1e9c107869b07ed423e2d585caa11b0e541d9480b90361b1c38bc71710151b5628486d4a1170f141ed43f1878e0fc2844c8110f4d42160f081f29fff07540e78a509c67062c0c081951c650b3e167864d0b1a1b7c37f90351ffd197e367865e9fff137434342cf8c9a163436f860f0c1a1c0437f83870a36421429f824909fa18bc81a8fff20561a24167836ca10f0f142bb83daa10b1c041c3862f206a3ffc81582250d120b6c129465f8cbe1412841c6850dcd4206092815281a3072c1d4862e819b033400780d0a0130e9c804507f8a3e0f7c21e507d8d2a1bb2387c3810bde1b6a374c1cf03aa293a0adc5230dd105560aa801102b50f0e0f480430b2a0b6c10043c187860d641e0470d80161c3c386505b80f6416a39fc80d0e7d41ee0f58313043541e62bc81f2a0ef0c643aa50758b0e172a839c5b920e3197418b86a8a0df147c220506d824a05da835c3cd03d2014401444378b1e10dc1f4473790261cda3fcc8110ff11e8e3f087a2a0d3204c3a847558cba1aa238ac7150ea91f563fe87d4a0cf1744314506583d60872831c145029600a2830c5630d11417e112827ea0bb147c254505b8b720fe61e783f8a0b30f3c2de83f8a0af181c21f50558f421cb6402872ca0a70e241df47b3904a1eca39cc7fd0e711fd640287f4a0a31974343477f8a3610f238ec71d0efd413e28e838d209b1b34374504b90261e7a3e4c5bd04351ed641287c88e331c643da476390321d8a824c7c9104a20523e7c7e30f9d411e38b87cca08b1e8c3f08752a087148c2215041870e40923e9c79f10261f4a81fc77d101a1d1281ec79f10261fb2361c6cb05ee1b0a81dc67106fa1b6281cc22504f540de2a886a4a06b15742b18628a06715442a98628a00314bc80050318e36207a0a7c14f07ce12c280bc37f202d40be7fd8814a05b14bc30d86eca0570e1c1dc502186f64082814c33f1fed409e0f681ef06d940961128258a0471b341c7860b0dd51c7e38f87810605408628b86710db1403e1c9900e8e8720643a15011a0220eca80fc12d03951dee40c877aa03b0f441e98504a037132423a8494a03311d426050178a2e17ac36d50158556404e112838b06d9404640b8796a01f0a84181500d8a2e1b62805c14d037940260b781ca8c6320443ab462f8c5e156c3185007905e0ecc3ccc71d0f311db638e876ca00b187434b86ee8fcb186c29786970dd91c2e38587e50a9d400e379826f10561dae400876aa003186c3794fff87421c023b3c8250ecd3ff60928028902f206440b4ffb904a208a7fcc35b06393fde1c283b89feb0e2c12a4749904620943ca471b8e361d227f9c4210875) (ReplayFast.packedGroup 6 0x3b7c8dc85b90eaa1fac178873ca4371fac8dc52199dc63b6c1678edea42f018476a8edf101a480476e521580c23c348908ee0a42739fc76286b50d763b3c8398ecca38f167c7048ed71dee47068ca8649238d38262cf80610d6a1aec70485771e1e17143f687eb209618c44089195041e38f48e08e809e1f18f43248edd1dc2480476f4e099d0a3bfc8398efc8f5f480470447598eb21d7c318904b0f5e1fac8d98ef51c7e15dc8dc803b0d6e190c8cd8f0d0d7a3c3c783847f22663c2a908d05b22cd483e178906ca41b146c21d520b889e0fe42da8ecaa4131adc78c859f041e1af43188f170fd619748dc84810c7a3c52903c44f07f216d478f5205a14a11b28c1c0372305480e78592018cba12028ffc57f233547f6031918123c63b428fdd03d07ad4796743844d23c947e676b84b91dc147de0c189f4a3eb475c4fd51f389f6150a8f8c59f0b523c123adc0fd0eb547be1d481c6a3db3c0c8e9818523ae298a8f5c1c7074e0ea410a51e98746071a746c5890b0e3a14746803b2219479e74484b51d1d479673f80611d0e460474051e385ea46828f0c5ad2259477e158813093b7071c8eb83a313b607644e25119806e16748c1911907ed477628d843d23b713ec29f51d98f761e828ebc531039147563608ee6a3a714dc78151d1889e11347845167a2ce3bcc35a8eeaa39f11344c551cd885e422a8e5d08b0a9243028e4d03d2371471e85391b8a38b46e42bb803b0fda412c8cd51c39e0a37fc7618ed50b3e1d6a8e0c2f1227546fe8da90c2a37b1674860519580c246528ddc59f041946e62bb85c4a36f167432490c1236b4294237475b80c20984106875b01b946a632486411e3d46868619117a22e44aa8c1c42f210d46062d482612123424486151678d72459a8b9c6490c8e3c728b3c6c11e4538ee8d68e3d1bda38ec890d1b30b520984848511f8dfa0f02885c12502ee44161d390e4a20311342258e06a1231ec4245820ca10716dc10c47399daa1924782400b8e72002a83ec0fb022237e283cc0692241169e2d39090a01f40748d0482580f246a20b2c06702c9206602d910087eb167c1fa48138ae6460a406c5a1223d20160349166859f174416747fd80ae46523f4c63b23011f8e02d91248fc30f3488542ff80d20bfa3efc3c722091f76034917283c3078483c47db8d9a420a3cdc52d20f9053e28f814e83eb07840fa43d7878a0f5a1ecc3c507b11e4e194900e8423078c10843f7878e0fda106c1e30419082e0f1820a87e70f1c1f9474b8f361d2a3c7c7e30f1d1ca63c987288e271f8438947af8fc21eba3bec80d0ef91e3640c878c8e23206438847d7904a1f5a3c0c8250f011d3e3fe874e8f7720143dd472b90261caa2a7c7e90a9d13be3ef84ee8fb31f6c27747d78fae13ba3c7c7dd09dd1e363ec84ee86af1e3c1ab478b8f160d5a3c4c78d06ad1c463c4835680171c4400547138e26002a8d9c5a900d246c622690c088a3018c228512b80d244aa878c1e921e142c60f590b08ccf1b3c33350b387a642ca861c0692185056e366815aa35f0e848154437879a10da117c1ed045d08660f58218842f07ac10b442587a21092101c1e9040508060f4820083fb07a40fe41ff83d207fa10ac1eb04290fa61e683e88bbb1b442ee46e78d9a1b9a372c6cd0dc90ace0f782b288fb0f4c23e41fb83d207ea375c6cd0dd540361c1900ca25301e489450238a46408a8d6c06300d237da8d5c0290abe08628d4c1eb01ce0852884c2770c5d096e0b4802884af095c1ae825aa15301c41fc501584a20db2408c03b22111f362e8860c8f4f0e9480a421b80de07ac85885b704e609d410d479f856a055a3b0c06f227d122e3c987608437086c185836c890316cc35143f583c6098c31f90a887bb429c2e243db80760f1c3f687eb102620443cf87a707b60f741fb83f509161204295841b09de1f34260421d83d608740e35113a22617128d3c315068d44fe0f5913e8f8720643e15109878a15dc8845199878e46628d2c5bb062a1d528d1c07b20b1468632f90b30a09467e03e9058a30f16348c3519d891e466e1e283dc841f078c107515b83c6167c8ad511f83c61144135911e81e303c404251338b1a44ca3e4c1eb0f91466625b83f6a223078c888519789de1f363e6880d0fb51f2618987c8a32b167c892519380ee0fe23abc5770b3618fc2e2473d90221d5c39e51918cba45162c99144a31f0bc4353513f8b7644fa8c6c65d231716ec351518987be13928c3c6df0c191fce39487f30b8946163f98728a30719142e24777a16a0202393c72705321f843bb449b89361412397c8110e5d1fee40287faa30308e42be84330be145fe84e8298a2fb097414c517b81be00a2004c00902c51e1e412878706ad08260f180f704c2022485a82088e6706143995179824605fc243803b028145de1c582eca24b078c8925167896e459a8bac5850ba2192c30844518b4211448605167878e16a48b3917385ea44aa8b8c2f10ea945be21390cca2db07ac3e444b18082026a256c4ad09e612c2045c069011545ae1c38252a2d3161c327908e8e67018c1e384b707ee05943d58009100a1ccc06b5167a22e0fda8b2d0c101b6458e88187aaa2c3161c8afc5ad0b95427684e8756a2bb0e7c18d835b07711cee408873aa2b70bd4107515985ba128c346515785ba)) (q (ReplayFast.packedGroup 6 0x876105806f05fe255c90d87af1b66381471d91490626087271fc2d7076e0d2271dc2ff12ae486c3d78db3041615dc70287611e1a1abc78583d50b82103c32480fd00de15742a885b722b2474471f803b23d638260d8806f062608540bb83470742007c00881cd21b2026c298811b09ca033c23f8427248e466a702cee70d6e1af4786918d1e1537de051822e9b67192407e820b00de100c2de922b1b663ba43e487611d1245b410c8f19061e097435789551e2e3c6c39787b708da109c2168f13059e163436f827f045a089430a4db38d6e1af478c912d1e2d255e10589570d5a3c146fb8db31dcd37de2d8806f225208726d9c6bf0d723c2c8f08f0c92af082c2e086ad23aa1ad43b08f0c92ab017c06e47af8f5e3c142068f028f5f100c2028f1085ff082c03782fe8eb71b0435a8ed10ec23b82356c20b062301bc82c42ffa0b23b52105d07d05fe37dc1058dff235a0c44700820b1bfe37e42068e030c9210246fe85a923721fac8448631041a097410782f107ee15dc1fa8e070d361ab4705475987460efa188c2ff1bee37e41058dff062216a48d68537237e44043ac8e03081637f489b8e05085a15f423887b90f6e412c84483d709920fda3acc6b50d761eba188c6490c8e19047018e05226e381a105cdf90806101403883ff1c02380c6fe859f0c9246e43f687eb209618c44088ded07f216e42da8e0b1c0e441c1318df30416067c90742ff8622018c226875901f60bfc75e875b1d8e10342058ec51d8214dc4aa846f0f721edc8259089218211441f985491d96132489b83d7085a3b224aac6470c823b2489b8eca8eb7018c226859d0c9243043d487ab2096440c3dd846f0a6614dc76284091d8215dc4aa42ff81f60c44031844d23661eac88182ff081a102c746875a901b14dc237475ba3661eac3dd910301f6113476b8ed30a6e48f4237842d0c6a3b6c03180dd04ba09ac76e85ab21dd0bfe188921f062203ec1f587591db21d6c76b84091da60bfc8f2806d0aee46cc3d587bb22061ea48258063089a03741358edd101a11bc299895589ca11fc8cd80d980060362406c5770c6a190c76d8ee32342174440682f120da38ea406c03b2116466c213848f230e3b7a3adced9062246cc3d587bb01f611341f584c50a6e103c91e846f084e18d4321863d1db63b74771858f0ba2183436f86bb1dbd1ce62be809f006e08e405c905521150c4607d83111d7a3b0c90e853708061014038920b1d8e192423787b70e5e48fc35a86bb24263b3c766805f240203741328eca86231d6439c840d080a474c7818ed504c20c44743818523ae36ca188c7590e721034202875b1daa098478191d3081603ec0368e0909a2063c71f80410622442c092895512ae2e2c1d4880c9c133bd478191d31c12474489b8f07085a191c2be84710f72412c1eb84c9090e29c48858e3e9c13474c91b8ef51e06474c71f848714c6297c28c868f09f212a26d9d1ef144520368a182788eb73b5478191d31dce06641d889fb13ea27c42a286fd23a21cf6819908e8e731cf490d875b1e0a3b5439c91f12372429c8ca475b880601c49158ed722423c4239ec759098a20346d991ed081e01c490392270b3e1ad435d8e091e1e1d6c39e4db3901a03ec6d98f0523861ad435d91d1240648526d9c06d0eb20ffc903815d098a471c9118e41031e27d2406c7590a6e47549039211101a3a0c0c291f4901b1b048fb8e8a8eb3026407d8759101a10342028ec51d8611344ec84b7096a39fc76781a51d7e1afc8f08ecc901b03ec04c91cf0eb23b0c90e83ff24863b023acc0fb013201843ac81b1034a06ac4068405230211348d987ab220649048d987ab0f761ea4825844d1b65460607d91d3230144de2d59136a303475c4c8480d813249143ac81b1101a3b5c788924b2243167c3ad480d8eb206940d880fb013247b4207920713151d663ac840d080a44823acc0610eb20fac22691fd2302479490b880c8eb3018407d8099249e486c406920907aa100c0d68ed523e23b9c7828759224948269048e88a49f262c90391d4a4833b5c746c26101b938be35b86bd0f5f1ebc7054db3a48211bc31a89d9096e479c71785ad1d1a172a188cef51b6610bc885913b06220c5c0e68f0d09e213ec21e86951885493623f853309c9492e78180712455481e0389206a47f3b1c91f8ec4a3ab47547825249885a421a904cf111dd20bd49045247a3b211b290ecec308063b1290dd21b0806487290dcf0307fe3bda406c1a7034a3c447628ee90d7a167c03086b71e2e3c649008f15101a09ac31e8f03041a0ffc318921b1ded490e26283d5081e01c49219207889e481c1fc86b50b72491a921c0992485491e2da8f28a48b1134921c0fb1315490626689d8a47f1b0475f51ed898a0ffc7828e870d6a1aec07d8f0d1e1648048e891ed0132276a91ed0c3214a11aa91dc48707b148e623f8152a46f442c53152358b0a172a919c4b713b148c62b8908ea45f1eec238430d861a05da916c06522b548ae22783f90b6a3c52913d2271d1548a62da83f8a44f0614912c53723e9488e8858acf13ea133c566512180c2488c78191211dad488e90b921f1dce1afc35c8f0b23c2485290bced51da2022c35f92172429488628c84a8a43f0184890521d88123bd217fced5089a0bfc8d0918f24291cf62cf8ed31dc2) (ReplayFast.packedGroup 6 0x26c3dbc19f034a1eda4ecc40b1f61255e01e919b08fe121c737819f02ad1ede7ce82c11cdd1ec679387b11eda1e260158045008200fc3c48fb0877705947e7804307763f6c3d8c6c11bf63e721ddc04302ca0eec7de806d1f9e3db469f8e070b1637ec79d8f9d07621cc429b81111fc626444c385ab0a8a1bf42e543bb9f9e3db41dd802b008a010c020803f1f623c9c3c4ce6f1bbe121c11a8e08877705947e783bb1c4e0f3c0368f6d0f123cec1ff84051f623f6c2bb859f0c92171424e87ed1bbe412c05087b710223c9c73781e91ff91e263e48f9d080a255a1ddc1651f9e034c2028fdb1be63cec3e4878882cb0eec7de8165080a3f6a125c24b03f505961dd8fbd00e205946f989da891711544ba43bb82ca3f3c75989d91c4d05961dd8ddf007e3acc7e7806b013605e47178f3b00ca1ebc7de84b70b520fdc3d8848b0fba3e740d58e6f024605923d7c06b07fe10147d887af1fb538be03583bb1bbe00fc04d80a11f9e3db40f585cd1fc638bc7de83cf07fe10142de916d00523ec47ed865304320e94158863f063e06ac73781310222121c23c89e09c5f01ac2e68fe30776377c01f8eb31f9e34fc03384b70b420fdc3d4904b1c5e3f6c2058e071f623c9c2c1803d22de422a717cfe31eda170431f865315bd382e02182569c13160c842904523350eee0578e0907763ef41ff8fb1087e10bc4c443bb9f9e3acc1dd8e09820a3db2703c5b10b16452410c82010f4e07fa702c5970401380e1c383b91c030d8c12c4dffa1ae1bba6fec59703fd203607d880c9bf701b40d2809a9be70ffc3cf4ded808607ea005c03b078a048c0059178998b41a40fa49dba0b23cea4ecc0fb089a48ca4abc6c11fb51fee35e8fe68f6f00f42bc85c50fda412c834908b210a109c11890dc8f5f167c3fd87b70142044c04d89570f5e46e24abc7ed0fd6412c31886ad1f7a100c7e788111cde06ac0cf8f9d245a3aca3fdc03f0f6f377c24e87af8c923db23cfcfb11c4e1cd47b647898d823e723adc03d233607d423f879e8e6b167c8e047338d763f9a222c3fb1f6218f48dc443f887e13d422247318b5201a4131844b21211ace01d923a8d5b16a40348631229e083234cc6070ca51996092917a8b9b09dc841449da392460a24dc47b0cca04c216bc49d0935000e83e80028417019c8cc40038416000c03791ea80070b5c00186ad1bfe082c03791271c161734700840d1c061a642db914906261adc6fd46998006082c3568dff05ae1734700840d1c0610246fe8577224e382c0378e07220218f435b8dfb062644ec6f6803b1c1117368938e0b0b9a380c89486b91bf517368938e0b096a14dc2d2806f0b9a16dc8a483131bf606644fc45cd9c0e440431e91b507e10b5e04c80030d5a37fc16b85cd1c0210340d88e031bf638bc88089da8b9b000c16b8df301321ab46ff83bb896e263a177c33d07710b5e001820b034e06948938e011bf61ae47054249849217546fb421d873e0eea090c037085e048210dc7650f11048623687b90f6e412c84491ca81bb192431e8edc81b716ec10c4005845a15ba001c20b000a1d8410e8063089a000c206912901b61eac86083f30d32479c25b8f1881b701bc2d8821904ba03ec88180dc800703ec10580050ec20874031844d00de048420481b1043616dc858914904ba0c4c702800321820fcc2ce86991e45000e07d8063089a1ea43d5904b2206255406d8e8b1d0a000c8db8577249a466a10dc0fb00c6113416b8ee11e52114413287ab2206086c4aa8e8e85af03ec031844d0b4a43043d5910323d6086e189821504ba0372090c0fb043a018c226820b02423c4476b859d21821eac88180dd04ba09948588f14824303ec10580050ec20874031844d0a6e1d6c6628f2302421ac425a821b1e42276479282d7076e02641a441218f5e3b62002c20b00de001489391ea800b082c10e8005081a102c2d880fb00c61134090913705de3bdc78c8ed71e2616942168647240a4302177d1370a6e0bbc7798ed11dca3bb488d842d0c8e48bc3d542ef8d7e1ae47958f2f0b0e448a090c20b043a0014206806f0b62452410c83a501f6018c226827f06ba0ee40908ee91e323b5c1d881638d2a3062090c53702423bcc7688eef223619048da41218d72066477083b1138a0264524400581f60874031844d041601bc2e684090e663bac77c8ed90d663c8c2dd912704324524745825d05e2060c06e87310e6a440c82582ef0f56058c8608121000a048c2a48e41233601040d692388d67102477c80fb043a018c22685a50d6643047908f250f561eec3fd82cf22e63c74216846c8ff7087422680630b4a43043d5910301f63c7c13280dc8e67082c037821d0b9a10244ab87fb0e65255e22680630b3a43043d5910301f616ec893821904ba25543fd8e808e673b4435b8ee08b9b03ec22685cd22ce14dc2dd9127043209743998eeb1db20ec44ab47338b3a1b043998e828ff7018c226859d0c9243043d590890ff61fac8dc85c51dca152c2ba86b70c463bf477f92011df51736031844d07d607ac2078ee91e223b5c35b86bd0b3a192478c8f17218216ec3f092010f56173478a87fb0c451d6e8db875a9c0b018c7708e8112aa458c3ef4db3a14a4302311c2650c45255e745818312aa077c3a787348f5f113478f91a9236a114217fc55b0c19))) (q (q (ReplayFast.packedGroup 6 0x43c41718fe69d13066c7ed8fe30c7a3b147658e891dcb00e40868d989d970f6c7de80391b3200cc7d880311e4e00bc7378fe3089e389c050807720d604947598ee5021a3b2a772c0391b3200bc73780331f6200c479383db1f7a165c7f1844f1c4e028403b906b024e3b1407683a903363f6c31e802b0b3634fc2e285751fce1294171861704060e3c766c24506d93b2e01c8d9900663ec43f88323011206241fd8fce9d8b3f8c0cd8fdb07b63ef401c8d9900663ec40188f270c7a00bc737802b0b3603bc3d38fe70aea3b142e2844f0fe2389c19180a100ee022483581811d953b160cd8fdb005600e46cc80311e4e00cc7d8802f1cde1e9c7f3857501de0f6c7de8fe30b3618f42e287ef0f7611bc1fd85371f9d1e9e2cb84a505c60fa4061820287b700e46cc805d1fc6066c7ed859b0f4e00ac02580471f6239bc2bb8e3b0b8a47143f8848706460f6c0be80869c77066c7ed8e3b1fc53a3e8dd8f3a9d13194c4ee4e418b8a38ee31f8f6c9c0f02144aac10b1ed91e9e01c8d9900ba3f8c0cd8fdb0b3618f422586b30f4e043486085710aee15d401787ab1f623f9c73787bb094a11b421383e88f4f00e46cc8fe303363f6c2cd844b021a428a359c59b0c7a112c3d3419b807236647b6810b1fc61acc7de8f6d03361cc479d419b92aa3ec47f186b31f7a168401c8d99033634fc03a8e071e4e00c47444e0780a2381a4aacfe30d663ef42d080391b3200cc74446b383363f8c01c8d991a7e01dc4aa800100b2016c7598f3b1c76022439183fd20963ec47208f271c0e01240268ddf0d6639ba720c1eb00ee0f3c7478e411bbe39bc050915292ab3f8c7b680391b322554737802f1cfe020439086310b463cec391904b033601dc69f83fd1f621acc6ef8e411e4e01247034e418072366401785831c5e39024aac0391b32255401983fd1f6125567b68fe3033601dc01c8d99010a1c8c3908725209618c43b987bb0b463cec76289551bbd3b2e0928eb29d8b3b14026804f1e4e3a3c7d84ec59a7e0ff47d88e8f1c0e3c9a4aacfe31eda168c79d819b00ee16bc4aa82188b47168c8884955808e3db47f1819b0c82097414c82310142033c21384710a6e39020cdcf6d1fc600e46cc8e2704ca03dc0cd8f9d1d9618c43978ec51e7644a4759844f12a93b2e0cd8f9d1d9200e46cc8f6d01ee015c39080849d9300e46cc802b006200bc7938e6f101b162c228c2d90401066e01c8d991eda03dc7f1880d00663ec42038fcf03361144390808888a342242288ec787fa3ef2406c0391b323db407b8fe300ae3b0c390908908a220347de4ec58b461f8a75fc2c31d7d203601c8d9900ae3db407b8ec31fc63b1439287bb08023f3c320880c9d8b113c7f14ec3807202146cc4ec18b06422a75fc58103e93a3e2c191cc9d1b1684745c02d02063a2622590a28bbb10842ee4e87832e3f3a742c085216a0832741c2b506811ace01c8d990f5e1acc7de4e7f807236640c98e4188023f3a359c401085e1acc7e74e3b8072366489484011f3a066c7e74e09a33a3f9a6f9c5bd04311ebe2d0805d005a112c08187af21811f2601c81811b311ebe84f808284970b54125479f8c92171201cc79f00711e9e88990c08e67422c81e85c480733f6c01c84091f623db43d38649237212743f58ddf08063ef43998f3b0e6a389c356c06b0226028435647339eda192424e8ddf007e46e43f59089007201bc39990c100ce018c7598e27034e044c04d47a780721e7c7ed859d08063ef23cfc40d007100d601a823521091cce037844b089a3f8c2e68e2687771f143ec41e18b2a080201ccd3f1f9e07847938043007201c43e48fdb0f3e3cec8b683bb0b7a08643d3873287771f247ed81e11e4e010c7e783bb04011e7e01c83ff0f923f6c3d7879e93b316d43294957871640923e4c40500711ede061843e8f13162c0ff473383fe0eee2ca873280733ef41dd8fb10072026404781e11e4e010c7e78f6d1a7e103c703858b1e7608043c48f9d243e389c0898ddf087e066421789f28f130eec7d8803903c23c9c7e783c305b23f9c737857f007638bc3ce90892366389c08981648777102c7ed81e11e4e3f3c35d8fe70d820f0c7ce41e180723db41dd87890226377c01a823507fe3ef42058fdb0af219240f0859d0f6341a43f685c48f13389c1dd8fcf0a6e1e2403183ff1f791e2601c80ef1eda0ffc2058fbd1fb6017e22691b68013017c397873b0012035a1ddc03901320eea3a9c4f90a7d0eee1dd8eb31f9e06147e783bb00721d4c08992248ea73ec40f88f6d1bbe095c21f8235085e28221ddcfb1007203bc7e78f6d07761d4c6ef81131c4e14dc3c48f9d076206643d8874d03bd1c563d2871503e91ec601e8583209641a4717919b03ea39bc23f82b50f6e43823c4cfb10f123cec3e49129081d1e267b68735243e3f6c2028fbc8ea73db41dd803d0b063f3c11a90850ea61e8c717919b1cde11fc0cf9080877707c401c8fcf1eda010401f80931cde377c12b8235031e27a201ccfcf1eda0eec7938789007105960df8dde80733f3c0b283bb0f623f6c79380390b06276201cc7b11fb63c9c03680390816255c7d88125007a39bc6f98e2e80731ec47ed8f27056a38240cf8e6f007207d43a987a313b238be243919a9c1301b404d495780da102c7d8803d12ae37ce3d2871503ea) (ReplayFast.packedGroup 6 0x214391904b211641a407b804d008e3c9c6ef80b72109153601c8d991c4e015c06c8fb10066129404287210c62002479d8549023103d60fa82e31e4d03660048f3b01ea3f3c2038fdb0b3e00e46cc8e2700ae0fec7de91b3089a03e43d590a32206036207ac0391b32389c07a854d0072452c6cc454d80123cec01c8d991c4e1c84318854d0ea33f6c3fe8f6c8a9b1c8484480091e7615347134727835e05522c0c04903fd15368d98ec6823344947b640f79cde04647ed80f71ed912962528e2681ef002479d80391b3200bc713805701ee09d48ca411982323db2252c03901ea366208cc0391b3200bc0048f3b1c4e015c07b81191cfe3ef42d487e304eb12943af41199c4e002479d80391b3203dc017805701021c8c390904b0c6244942a485a91f7a10047e783fd1c5e3ec2004c0391b32389c02b80ff1eda03dc004854d1fb604647ce8ec922521c9c7598fe704ea39bc0be89db0b020b14040875103e909d62a68fdb02323e743f982751e4d1fce026880c84eb15347ed81191f3a3b2401c8d991c4e3db407b8057215a09d2252c323010909d607f80090a9a3f6c08c8f9d0e4e3f9c2c091291d663b2401c8d99210a060471d80091eda03fc4fe828713d609d42a68fdb02323e7489481c6823338ec2a68fdb007236647138f6d01ee015c3f98f2700623b0c391904b02323acc0c38e8714ee3ec415a82c10b0639bc7038154823300e46cc81950a9a3f6c01c8d991eda1fcc79380311c4e015c07b8ec30e4641a475f8fe7209638ec53b82b5058239bc09284a51bbe095c11a811912d1129625280471f621d6e2c1875a8fe715347ed80090fe603fa71dc54d1fb6002471d8e411f613a1e01c8d9901ee015c0188ec30e42101c8448fcf07fa3ef425b844d07e539062c4908f01fd38ee0bc854d1fb6002401c8d991c4e3db407b805701fe00cc71d8fe70afe39047ce87f31e4e0204391904b20d207d41628e6f035e44347e74e418072366401980ff1d861c8c8348ebf13b538ee2a68fdb00121c9c07f4e09a2820562703c0391b3200cc23f919a8cc3198415944a5808e12940ac4a778072366401880f700ae020439190690e4242240fa85490b063ec401c8d9900ae0ff48d88fbc93b73c9c3f9c58b211d1c9e2c3908e8c7f03fc339908f0b0e3f9a2a6ce27001200e46cc8f6d01ee04743248992861f15c42cb85951c123ec216fc07920f509ce02682df21f9092e026859505c6080210bca6508aa29da109c579006906462cb805107d100267138f6d01fe00247ed80f18c9e3faa004c6350072366407b80ff0b6e015c0048217043209740788f27006215e404287230e4a41a43b981f506660a6a078c0391b3203c40248051009a377c7d88e6f03220224391904b230503c607f85b70432097431a80391b32065401c8d99042603c210bc0391b32015c03e80791f7a3acc2ce818701121c8484491b084271674044872506461dcc3f882990b8a08c42b881fe801300e46cc863501ee03fc2db80571a7e3e74004821722da452413a82731f7a006400687f91e4e1fcc1b682cd0566155410040099f3a00e46cc863501ee03fc2db80571a7e0bc4189830f06163acc31f825d04e6084c1b680090056092c793804900a201346ef8fb11cde027c1e285770246021439183230e1a1fc42a685c4849700e46cc87f901e30fe47de40099f3a00e46cc80f700ae03c479380310af2021439187210e4a41a43b981f505360ad41d5834902f20022078c0391b3203dc12582d51bbe07ec07882310e4d1fce01c8d9900ae1fe4793824b0fe6377a3fcc59d0ff118fe185830f01fe16dc01c8d9900ae086400b800d00fa3ef42ce863f1e4e1fe601885790a9518fe69f863f0fe6377c1258ecc8fe7167401c8d99005a1e9e22690a28c7f07ec0ff82d50aa61116117836c87b700cc043419b8ac6154c34640ff9fc6066c7ed83db1bbe03fc7938f6d0af2166c31f87b1006903c6016805701e103fe3d38fcf01fe0c8c3f883db1bbe3f8c0cd8fdb0b3600e46cc8e8b088a3ef23d3ce3b01fe0c8c3f88fe303363f6c2cd91b90b8a3ec42b885750d8201447f387a71f3903fe1ed8ddf1fc6066c7ed859b007236643f980ff00ba02247de863d093a3ec41fd8e868fe700e46cc83db1bbe00b407f80848f4f0b6c100454b8fe602121edc19b1fb6152c79385791fc6166c1ed87a706461fc472043db87b63ef401c8d9900b2016c75991a31e751e9e74480391c0e36622a5ce89007236643d38e2700ae152c311c0f50109152e3d38e271fc6066c7ed859b0e420c8c3fc87f11eda18fc2e2854b089e188a3d3c7a71cde3a241ed8fbd03363f6c01c8d99014201dc7628ecb13b6021c39086311d1d276e01c89db1b313b2e01c818b1b313b161ed8fbd00ee1e9c01c8d9901de3db476289db80b6276a762cfe300723664737818b01121c8431885a313b51e9e02481e91d120f6c7de83cf1fc6066c7ed859b007236647628e27014201dc01481251d660164772808506461fc4765863d237217147d885750f4e3f9a765c0391b3201241ed8fbd079e07a47628e2700ee028401481251d6601647448ee5010a1c84318819b1fb63a3e03b80ed07f209742de8e8e9d8b01247448f6d0072366402b8fe303363f6c2cd863f04ca03dc042872506461dcc3f88299237217141188fb10aea)) (q (ReplayFast.packedGroup 6 0x18042fb856e9deb024c08f4ef3872e39be2968e6e9ddf0e5c3784eeb8b1a1832177c39f05dd3ba616884c09dcf14a42154ee58d2e1b1a766c47509921a5424a88230de120661c788189d97146c29f4ec7817e3b1a764c61d0de53b1e05d80289a7f030c3058d3e9d8b13ec2204ec387aa10f275fd0110db13ace38e87c68efb19d43be4e8f8a1e1b1c17086d89d17434c378477d86fa1df240cc51d10311e2e0f8878a9d1311e40984e878e961f1a40cc6f7103139fe37b85449cdf1a543784e41902a40ea71dc2530b2208023bec2c90efa38be40d86d89c4f0e0c28b8e078bbe1b6a6efc3870965366633986c69a7f476c2204a778a2617a44edc3830db525560a682e8905b01d401442098aaa082212fc25f06012066302904c901b1a5c402c75108551b56215866f104e205c36a47fd8c0e030c12c47fb8a1e40ea3f1c5312011152635082a10a910bf61d482fc8fbb188437947cf904e205c81d47c995a2188454b478f85da0d9c12a478b815e095a3b6c0af03851da6287866f0db11d7e337900c8eb70b4437a47518d8e1b2e38b88288c7f11d437a85cd8f1e20b22a6c7c50921152686b86f489670e841df44a58d421bc2246cffb0855120e297842b87361a5c378435789f2129a190c3790a1a02dc187c13f03850bf607390e485f314642a042f581ce09fa170c71710350b463e7882c84e7206c38b86ca84471094282420b8b1a1a24104c5630c1907d61cf83391fed07ce02681fa82cb17bc6f041198b1607f207fc39f067a0ef207ac05b0b52021c84f83f681e3162c06cc04303fd032e0398ffc807316a410640318142047a004cf6d0072366407f8009006a3cec02d80d91e4e00c4772808506461fc439190692096032c07a8fdb07fa3ec42c1919b03ea03c431f40f58b3e15e43cf40cb807236644aa80f51f7a032c07f8009006a3cec2d480391b320364793803100b6034c30c90a3010a1c8c390904b20d218c4844908503ea44ac10683f706f20a841cc82210a560d5c388876904de0a1c3fc8fdb080e3ec4223908b233610ac23a878e81eb3ef406580ff001200d479d85a90072366406c8f270062016c7e780f501de0214391872120d218c4844908503ea44ac106820b06f20a841cc82210f161e14196830281eb3f3c7de80cb01fe002401a8f3b0b5200e46cc80d91e4e00c402d8ee5214602140f98449088e1c8c39090690c6242240fa912b041a0fdc1bc82a107320884259853706ae26443c78507219d032e06c8f270af23f6c07f85710195036606c80ff01ea48a47de40f581fe03d47ed858b019503de24791fe81eb00e46cc80ff001200d479d805b01ee03d408c8e6f009a092c16c8fe7040215d42cb8fb10066021c39186bb20963f3c8cd81af0ce627b208cc0f501ee03fc00480351e7616a401c8d9900b600bc04387230e420c8c31887f1041a097408c82db1fce15d4104411980723664017904b061e080402880491f62460c6ef40f581ee03fc00480351e7600e46cc805b1f3a03d408c8e6f005e021c391904b061e1af47f382230aee3ec4028820103fe0b4417080091a7e07141b6824502c9088e07f8009006a3cec2d48f9d0072366407b805b023239bc017808706461fc440c825d041317140c3c6350c5d046612587fa81ef00e46cc80f7032a3e7207bc0391b3203dc16c818b1cdd03de0bc87c91d6603dc7658e6e81ef03640f48009009a0494139820103f6155c01490cb0142096206cc0391b3200240398eb30302002403980771f7a00e46cc80d91fb603d407f80351e7616a4759805b02320b64737802f010e1c84318820d024644ac1cc80391b32016c16c8e6f005e021c390908921861124391873705b63f9c15a8141090603da08cc039001201dc06c800d0402165c20940f7807236642d483c700b6078c00480d301fe186415a82d905b639bc7f3802f0aea021c391872106461cdc386863121121fc40a0820d21861e7c2468223088e09bc3b684ee81eb03fc00480351e7616a475980391b32016c7ce8321030e0bd48f18805216e27bc7e784e308ba2aba06cc58b01fe032e078908e806b01d42e6400981ea00e46cc8e2700ae03647d88033094a0214390863101ee002479d80351e4e01344068750806b00e46cc80d91f6200cc7138057094a0214391904b01ea03dc01a81af1f9e44342a681a11d6605e419390690266002479d908503ea0de47b6823304120be417e87870ef20b2201ac0391b32389c02b80d91f6200cc25280850e4218c40048f3b023203d401c8d991c4e015c06c8fb100661294042872320d2412c07b80091e7615242cf908b1fb6109c3f98f27210a08c47b680351bbe011c3ad801f023a032a07acf9d00723664713805700123cec0ca80f51d660bd43af40f580723664713805701b23ec401984a5010a1c8431880091e7603d47de85a9023103d607a87dd01ee049403d81768fbb00e46cc8f9d032a389c02b80091e760bc43afc2091ed903d67ce80391b32389c02b80d91f6200cc25280850e4218c40048f3b01ea3acc3ee915b1f7a3f6c20081ba81eb00e46cc8e2700ae03647d88033094a0214391904b01ee04940d18fcf221a3f9c2a680f51c0e03dc3af815881eb153401c8d991c4e015c06c8fb100661294042872320d203dc15a80f48ebf00e46cc80d91f6200cc7138057094a) (ReplayFast.packedGroup 6 0x1a8437a52698ab6183a0bac17502e600a2933d26500f209e2246c8150a5e12328d8c6cf2361499613f827924c716dc8a45261801a03b292fc4d718bd40de32e90370d0d497616884bea4b714b435084a5099611d40af8ee8a4b340bc6ff4581a4aa16041725257902a1da292ac2e50b2a0ba2929c3a70639461e1559186a4a30b9c2c891c6a49f46fc1b6524d8a46180c37542fb873a1d9c17d520387323fec3c092030f0d125e288849684df0e7430e826e892f04dc26b8496901f1d043a28ffb0f8a203c379524b8a3e10ea90dd21b04793fde1d18ff6a48f16e43525245874640a203ac075063d490e28084f7095149062978c1aa47f171c32951e5a3ca2ae290dc1f12435474e8e98ab8a00b0e64802523b826e10a291cc3e90322012c12952378abe159431452338d2a300a77fc39b1dfd452e8a58252a45f072c03981cca45b2054915cffb0949489e01f809aa44b1a1c173426785e6099a911c36704a501d62dd80750431487641384a4a43704cc17250df80d6437a6ffc39d1cdd31663108c5884cf0e6417b82671bfd485e37a8621183548560368176a4271e14182406f80de4522908c52d1d9107e630081f8a033132c80c520f82ba072a905c15f0d420c12904c2ad024a0b92903c3770db1481634b8b08a40709a437751ff8c0e095a0adc60302b51f7629787dca3fb012c25451f78352072a0a6c14d055a41ba8fac1ef2381381e40b8e069d8b13c476251f18da208a41b642fb85f609b212dc16d04b541be0b48e88860302bc837426986aa09a418051cd902e1b6a809c2ad202503ae07591cc9d1f19bc26b8e8ea3df1d943a351ed839a02848d551eb80f208628f3c68705d1479619b832f1481478e1978aaea32b147c8ca51d587be10fa8e9c33713f5474621191aaa39f0d9c1ae8004a39b03a401451cb828600a28e4c1cb203e05da8e3c2e705d201340ff51c38bd62c728e0c2ad0051411628f83df208a129a818d0310db546de13d91b704fd46fe2108423045d4626209918908290016813800506d946ee0248788a3670e548d9513f80ea44fa8dbc075229146ce1c98b58a3630abc1b651ad879a0f3c20751ab8396073403980eca343012c1f4519d803e05da854c4172152103a8ccc06f042946561ef843a814f029c117518f87be1384256518d859a0db28c3c3a706d946063b28240a08b13fc21d4f218bd23c82312cdfd03fe010c20b41f9871607e4112825481fb1894313856e80bf03f402f44e98b3e4112140c4e905011b5629486d49a7f147469f479f8b3a1e7a764c39d1d91459e29391668e7301748604081805e0202079c0f30e710c36095830c894b0e6c2524ec1807a3b0201cc069007103de01d80f6a2ff162c10047df80ce1f7a330c3a321c90b4e16986609bfb01446fe4f2387123c8a878c05121e145ee29884df0a81129629684a4a2f3146c29e42fb9ff61bbc17d8786a2e70a2c846516f8df2414a8b6c5310dfa150a8b3c4c7203113be20d850d09dd45960b783a7063520b613d827f014220b21a8c3770ed10c1e305815a860b0c1c1a883049c13011c7044661824e19828b1c05b2375456e0368125033e05da89ac58d2269456603486b2a2a7412c843420d87ba08328a7c3d508214316061860ca10b16a403486312189160e01e85832109452e30380c8a147112c851496d827e04dc4b6514380b60fd28a0c24f019d44ee024913a82431614090513b8b22093c0ff5139a3b2422a822c5730b89276e28b89da9be701f46f947b184c645fc2d141898c62463c89540f5831212dc07a472b885e00dc11a8583210a4114845446d842615e43d84007889610bc00341218ca2172a05cc5d12271001e01b846d02421ee4003872b017144be12986128eef016c3bb85a2a24b09d42d151238b62172a830d0610c1d428e2d090a2a1430174850914c8ff301743fc51218c9a16cc833511b80c64592862d0c50419444e2e890b8a22320dc0ea889c862b0c54352510d85e244aa885c5af0821441e2ad861482fb166c24e408180b205f4040409f813e03cc05c5103a156021239cc4330e711fde3fb87a32115440613280f3053143760f591aaa1b31bd417d826c8fb714841c687da8beb17d42ff856ea16f163c2c684a6a16b14a4285878ca16308ac13f50ad879a0f4421d45fd8bfa17cc2b750a78cfa1a0c2b750918aba15443465083882e44bc208507b874e05bc0e3506d873a18848015059874e05d40e3505583ae2112826c5d3084910a623a84cb092909061b9828304810a062768429092509f6140836304f9090611082409ffb180c21d4feb8de21b2c6ccc3331b313f9e34a8efc9fc71f2c40b875e9fb71a5423a841b0a1a17343784f238a3a3c8a7e7c59503fd3ef6284903a9f630e248264f9d87121bec1df4f6d870a0cfc1de4f3b80ea0852797c287044217b405b82409df33be440d4f2b8b2207fa793c3a120513c161bf83210cea1d2c4108f049e471bec8264f218a261b6a163c6970542435c378423384660b1a78fc38509653c763388f1b8d2a3c66405900c9e2f1b1c36586f083fb16440fe4f13a05e1da2788c2bb03853c3e782903103853c3638d81c29e170cfc1e04f058bde144c36e4eff9ff64002387c5130e1d3bf623a84c909813bee30c86f2901f13ac24a471d8e3a203a77cc7c509293bde1cb83b28bef)))) (q (q (q (ReplayFast.packedGroup 6 0x4d9e2ba86af19e216cc3598ceca30b17148c2932ea6cb167c36786cd0e420c8c84487f10fee18bc31a85c50d3615d46a292d185b64b42652ccd719d21b441b5836504f23294319921f0b6a34629b1c231268a016c67485b51a664d8c64a824f1a6218ee31d810f0f614d8e9a285b51a6608c402d8ce90202168a9b0c6cf0d454d7e34a8d46a22f445c3fb52ab8da21b3c1e792aaa6bb04940d18176a6b71b4428184fd09ee344c68383cf0cc54d66016802f190d4d5e9a28597079a1b4428184fd09ee07a433185b50d6e350c31b8008a6ab1a545ab48f78d2a23da401c35f06ca1b341dc87008ebb200c3ae5337a67233e699b8cf8a6a7165434353518d421fda9a7c6b71a411aae29f86aaa69b16d4319534b8c7a33b29a4c63d19ca16d467653478aa21a8a9a2c6d10d9e07a41e685970add4d0e2bd8485085a0f5a9a0c25d0c6542fe3689341199e33d42cf8757237233fc31a90bea6830f3c36885030d9e13f427b81e92682198c2b785b526861adc68953438eae1adc6a153418b2216549a0859f0d7a33729a0c813267f1af469e533d8b3a167c669533b8d6e337a99cc6c10d6a340a99bc6b71a594cd62bb85751a2144e6216857d227211c2992c38926490186030826104194cce99989e70bde274a999c5ed0bd62752998c42d0afa4304000908a841b167c106528f8a620e8c0e5509d85b64a3a2d1c6410f610a5e03482630b46427414b532f80b602123fbc5a921791fa621980370fee1fa2996c25d007135fe6bf81851ac114f627c853ca657147c253528580324a12994c0c304ad2a262f68a88a64f146c88a853ca64b1bec373532385424ad24aac2ab06762552903c80b240d4c861c382eea63f0a441d9531d87121be40ad45f98666401a2eec5f90bb90c1e3838306a1af088486b8ec89df31fec33a8ef8a6371a54261515d867a457202fc06300bd4afe29492bea0df051483747dd873a1f728bdc51922f54c6603d9228905b49c44164ecd8a5a3b322a4c39b0a910b1e1cd82c68ccb01cc33245a780d2169a7f5c3971fd54c5e1cd8b4ea6274c4c067531587021b62989c01f02a54c461ac831ea39b0ddc8e64017802e0034067530f8b260fa26a6c10d01f63532986c017001a031a985c5bd0add468621c91a0a6130e3437553038252054a33fc1e926050abe157867ea60f181493d5305832a259a981c1ed04a9471e2c88614a21f1a1c8e34e8b8b1a443c30a430987363a2c1844d49821a041c0888d48917f148c21d483d917e20f41418838917f0a3c14488bea603030401452ff8ab2159c30a51078aa2441a33fc67f0ccd4bf60ec81d7130d4bee067811aa397011c8e552f9819e047a3c7c38b0f1d46862c791a0a5ef0ab4176518d89b213342698a6885ab0b548c652f583ae26e24f7c9ef065e27c2979c53303b21ba40e98970a5e3166c2e252ef86ce0d7417652eb899a134c6104a7d850a2d924c0c98114f9470681391c106d929f654692eb14fd260653e8980a5db15742a88686a44b07a40f7856b0ab24892974c4d925d14bae1428986a5d3134c52552e3850627aa8f3d25523cd2606971898094fb0a3c1448a7ca5cf0cbc4b752e5866226e28cec01723394b8e141897e82b300640068158a00f0e5c8038e6e8983130481d52e19d9240bc79052df85420af296ec36d061609e2968c5950d114b1696892c517a54b4633892d08407164410152dba1e2080c2c8843aa5b3075448a5261801e498296bc1a503950c3e1bd8511061d47467fd879a9c83474472046cb8d961b223a3c74715c54b5691690168e8f117c567421b8e8e086c0e152d38a5a11d42778c1aa4d70e6c93552d18cde2f1a967c26b1e610b261b882c88f2705743c952cd86ee1b6a8e8c37d2529198e2dc8662a38713ec8e84b39827210a215ec22106f21c4211fc7630e220af411f44e789ce312c59d85ed18d9139e27385e92385139e2738b38860f0e3c18352cb871e0db2964c5910c194b1e1f380528d530cac181447788ee1aa2962c67318c94b0e1c7860b2522408a11ed2c3047a2eaa961c333065a2f7a314c3a90ac2159c3149270a58315842b38628a57f14b42978c52a57b1bfc6ef526b8a5a49aa95dcbf5252b0a849014c59827e4a525c8cc5917224ae630d8b7c98b3187462c52b7807e032295ac15f21a94ace1d192b1870e0efa901c69724054abe15090d514e14ab609f867305914aae2d7856ea55311d42494d998992366211ec32f1739086e16082b9043608f23a3c3790e8d4a9e1d1916e85770aec11e42b388f211dc15952a58732187429685488e8f1d043a387870eca0d52951c35d07710d561aa82b7047945760b7915ca1ab0e6c35090d5094941862c6906080eb41ec0b7807522c94a8612a917f809245fa94fc16b1d114a76810929ba05e39ba94cc5870b961574344477d8a2e04fc3be529780820542702c0511c094a5681f82c8a527004400c809aa523096412a928f80920782946d24d0e0d48ce34b9232a5170e848b75289872e4002943c373047d4a160068152a5070e3492886eaa5034204937527f8d4e3e9293ec023002a031a93dc38d0d0a14843755279a4de010c1724c49870a431a273c5ef1891130627384c0a4ef163430a52758ac6156c354527387be4172938c1ed03d609ea937c2e524aa07fa400c801048549b62c8860ea4d7) (ReplayFast.packedGroup 6 0x17a445c43d783d2001c2c5831522461a5c34a911719a10c5636886cf0b8e34542b7864f1a1e080622588a6800f27241e386d10d9e1b340f482010076001c2be83150b1610b456488a3113e422c2b7879d0b3216ac2d685c7158e18e42f08d430d261c2a18ac007040200ec09989c909ee140418a8595095e0f5c34ed249207a440a1ebcd35085a123c5604315800e15f4100803b13920f1c36886cf0d9a07a418a83d7085a2b24451889f21162b1c2f0856f0f3a18e42cc86311a661c2c85c85b319ae34dc34e912a87af0c5400389c9085a190c5634315800e15f4100803b0c6a0c542ce85c50fda412c92443158c6a001c2be85df040200ec4e483eb0da20dac367835f085a228c84584130f3a1e8402187f503fe08c42f88d332172096465286ad19ad001e0039385000e0fac18a85c1081d0c561008133000e490c4e483eb0fe6425c24788ab0822103c4098c86800f08044e4800707ae0c543f990970afe123c45588131a62321c64f48138da21b3c36681e92276164464a856f0b8e18323f9c42f1582123c69e8aab226e34d218ac9c9000e0f5c100859d062a10bc24e8ac10c92123c67743158402272400383d70b3a04cc1af86cd06d2425c07b848f0d5e1e7456d8ac1238a422433886350c92115c550926d21860ba418a8ccc87af1b3c3669352800f080409989c909ee1404257859525a20f5c00387f30d2a137456e845515991fce34a8ac288931a5456640078b2a1b4436684492276183430a863504621fcc69b8c9d19e244dc08480071a851fce36791e123161a8c6748cd70b661cc469944499a62478400443d788fe1b44366859d238a18d431e860d19fa34ec35b9201001108064e484f70a020804125844908fe129c1eb8037085e228c1ec84dd0f3a412c5618ac50c621fb434a881318e21fcc2ce849d08b62afa638c6d10d9e1b340f4858b0ade16b42e3860d0011204e8818c710fe734dc8c586a7221a335a1ebc2010496140427b8449094e11fc4e486cf0d9a204c68087f30bbe10b41eb84dd20962b0c3f68695220634e469b86ff0903120432951038b3a190c8dc47f38496204c680847f0da21fcc22882d90aa216440f98d31046233ac324879f0fda1fac3f7904b21121dcc8cd83d700021acc8de8d3b08b245f431947f38496425c409910322761fca881ccfd0d7a34c284bcd3d2276326a680c5770afe34d2409c47f049631c42068813193e44ec2bf8d3c993f204c89d8c7f19d60174019913d021e440a638c58b0da21b3c36681e9085a228c26e856f158616b42e386950dfe351a393c3b907622af455885ef05391126100824b13921b443668449085a10bc393858b18e2321c89d860d0ca2327a643c58b0da21b3c0f48d3d19d6321c2b785b10b56336465ac7311a75321e455840d090a349a638c58b04961b4436786cd03d2204c89d8d3d18fe33ac2bf805d0066043c04287232096466c8518d3b0b5615bc33788bc9027162c36886cd18de325c019860d191a192c08790a319311c9e217842d04961c9c3f9824b227633f499f8d308fe7323c64d86bd19291c9e1f582d90e4e103a224c20113922b043f9844905b21c9a224c9c90d9a2b2433782010fe627243668ac90a1e092c1f586d11026104c69a81ad0b3a27cc2248d3d227616443068c9b0c6a1272224c5770b3a190c2e287ed0fd6412c844924926620004224844707ee0eee23a83bb08512aae6a0844b157d204e68088a30da21b3c1b2836903d2162c2b785b10b5a0c7466e8d4505ee2aaa3f9c9c90d9a2b2428788a307d61b44367836506d207a4207858b0fe615bc2d885ad063a2aac3378ac307363b32100c9c9190e204c1008ac10d9a2b2496890969027321c4e484f70a0211fc257859518e2204c6584c87885a10bc659913b190d31c656191e10d2a32e2409c6d10d9a16744098c87093a18d4321860d1965204e2bb913b196632ac21691fb102508064e492550d9e1b3434383eb0da21b3c1af836903d20ba41008015008601242b78c710826321c74685ab196949561af84f70d9a0da428085910b2a49546598cb7095e10b45608ac90cea2a729c5c6bb0d8234029c4c4b519bd0c5636785bb06294e162ca9384a70f4dfc6854451809a11429c2c6cf0d9a092c92186868c77016c31d49c98a0613dc21e913b087525e60df8cb08dd31ba4979897903a227229c1c36b06be07ec100859104b14e061318a96a6c74aac0f485972616335c9b18dfca6ff1adc3578cf525a234429becd430d5e35029bdc49f26f31abc6414a8b990231cc1b5836504f62a2c63a5377997a3212955c1e90b164aaa545c26315154d3e2dd8cf7269e34629bac03324914c2e36886cf079e4c2a9b9d33f19f94dc667a8d0b0d7a34429b7c62116c94d2e324934aa3171b3c8c5536da5a2337465e86af19bd32f6367936c995313f41e681e90b2e13dc36885030cc6337c96886af19b91f7e9688cdd0aea01749a280510d661e7c0878cdb0fd61fc42d990890646337c3ef8085011232f4017817919520b6425090e0a48f1b3c923536d8b721a8a936c6d10d9a002464e824f24d94dae9a28597079a1b4428184fd09ee07a49a485751a3e34ac33186b51a89342668886bb1a114d262e2864926914da668f86af1a414d36368934ca5a31b3c36692d0a6cf4d1402d86cf0d9a33949b392d119dd)) (q (ReplayFast.packedGroup 6 0x191c4c941f3800e4d1403085df1bfa140c27e836509ee189c0f984dd0322110406191ec83e7001c20385df1c0a0d94366829b07be19640f984e4853718d4003934500c216cc2db83fb080e177c6fe82311c0a0d7c36683690322127c25082e90cb21c0c1d5810d041a34646748cd71a6e0a742f0876e841b001c1068ccd0fbe334a106c0071bfa08c427487ef0ee60a749b3417d86d60d7c12c4061800e101c2ef8dfd06d60d7c12c865300c203ce0878647013f001c6fe899315a2030c0c88ac709ba11545714061800e101c1fd8ce519da33a402e85730d65001e04f919f000e027c955806101e6190c2b9817d19c6334402d88ab07ea09749a68d0e82fb001c030809f255603cc321937520961fb42748ccd26da42fa079cd0b19d2335c019857d085a043c451908a800f027c9558061000e343469880330aee03cc66c8ceb01ef167c0878649230903ce00381e90d9e1b4404f83cf01e634ec2da856f0b2a34f40308d0d00664aac6988df3006a09746758ca7021e192402b80850e461c948258773226203dc14d86af1a4e32cc1d5800926e606bc8d340f3800e027c079919f19b103ce0038d0d013e4aac698857700c2016c1fa8cea800f03cc04f92ab079e01844e486cf03d244ec2c883150e4e17dc98585b5000e10bc64a8c99191a322c2bb9142800f07a404f85912556001c3f98d0a81e7027c4e4836b06ca07a40798d0d1172164430c930b19c609ec1068cd081e7027c95583cf00c2272436781e9006603cc6988591062a1c9c2fb8813261633a42cc85b519ae34cc08cc263020103ce0308033013e27242bb90870f3a412c31887ed01e60c5445e863525e103ce04f806101e633642cf805b041e0bc434b9247001103ce04f81e92616165444f409f80c201fc2098061000e341c01989c903d2162c0798d1b0afa10b484587a10fea027c11881191a3a05f431a908e823318e42f8409f800e341c0798d1b085a0184019857d21161e74318858b078a1b4436781e902321e2400a856f0b5a16c432d8d2119a6347c86482db19ed01864e480070da20dac367835f03d201842c592ab1a0e31ec078809f01e6346c12c842d02fa347402686ad062105f636886cf0b5615bc498864f1a4503ce00392ab13920c543288d22813f001c03092ab19ca272431a8647062a346a030c00700c231ec0038d071a32027c68d8043139233940798c9302fa334c39a869319450c462278ca282fb001c6838d19013e346c672842d13920d7c1b2817d076233da0bec007114d03ce32185770fd203cc0be8d1d006a328a04fc0071a0e272489d83150e4e324c6728635046200dc21791830f42412c39687ed013e328c0be80350eae34720bed33d093901864e480610622189463f8c7922760c5445e8c6f0c6a05f245ec3cf13921b4436781e92276164418a856f0c6a16642da849d193122e61e786d10d9e07a46868d0f0b2216d42b7462588060f3c4e486cf03d24e1431286bb0d6a34f46a283150e4e16e42fb4625879e1b4428184fd09ee07a46938d2b0b221abc3318d2c862301841e789c90da20dac367836503d234c4685913b0b223254985856f19d210bc66b85b51a6609ec106c263151d01861e789c90da21b3c27b850103d2018445c820d1a1634cc21685b50ade165469a84031a4a129c2428d2509fa13dc29f8537187d08361068d0f080607a436786d1079e16d42b785951a110836188820c87630ee41d88ab0841b10b432185df079e272436886cf03d218942da856f0b2a083466e84030d763352106c59f0b6a190c2b986d10b8a1fb4825924900024d0410648b980c20f3c36886cf03d231f464085b50ade1654641870b8d5e4dda030c06118f210b431c86190bbe2724312c653158d018631c86190bbe272402186250e16194c030842d158d01862b986390c320dac1b288b90d2609fc6508df300c2334245cc5df06d60d7c12c8c91086208e458f470b939222e42ca86390c32177c27b850119c6194c677842d08061c2c67348b9808618e430c85df13920d940f4930b03fe338c3299039085a2dd43108c388c4b18e42ef8d0b085a33a46858619139213dc28086530806349431285951a6a1c2e2538485188118964e4861906ca07a4985862519ae40e41318b748cb716642d585ad0b6234746908cd30b9e196c0f1870a9157016c10648a78ec20f0c9b448a3a1564cba080c10100b63a1244fcd3d0d5e32f400447f3a6fe4d6a393c6d10d9a471a356c0430d27044c86644818226489a18ac6d10d9a4b220f9d0290e05015649f864119d5013661c89270b8e15ba003c9c90da2001c2408cad04960c54685859d266a0134648913b1a1a190c2e287eb0fde42243b98ce302221a4c22882d90aa207cc118829904ba015422586331a1d015686191bd19a2015410c469399c60d7c1b286cd0e4e33d21ebc063089a46f2026c0af062a001c2408cad049601349c182d926e10c5600389c90da21b340f4858b07ae343418a860c8903001c2408d0d227606fc6484481800e12042a8869326c2344a349c00707ae4e1a240c3d7000e342c240937f1a251786844863126a244aa240c00707ae342c2b986d10d9e07a4240856f0b7616cc66891591a1d12061eb80071a16190c2ef86cf090222e21ebc00713921b4436786cd03d2162c18a83d71a2616b42b788bd1146) (ReplayFast.packedGroup 6 0x6442cb808108120ffc04585c1268a37f41b5836501364d2c13d85bf0d321b345688a970c4234a482886bb1a81026e0038191010210240458061268a37f42d9809b1a4e339c69686070c921a5456f409b800e165c04083ff268a16cc0c8808b00c237f404d81190202092c228938a8137001c2cb8191011601846fe86cf0d9a1a1c04d4119800e165c04083ff0322022c0308dfd0d9e1b342448687023104066578cab1966040465c41199a3e34f46778d450203181c32481f281371aec69e8cef0c0e192456c408b810201840038597081634c489d8c95011611444bc408b8102001c2058ce9081234941748d19268a33ec0458cd70b761ae469b408b81161cc469b85b31a65020603080070b2e026c080845102fa02049b18007268a166468d8d19195e44ec2d585b1005e324c6728d1d0232334a040c17d000e165c08084511c0a0b6c04d8061268a16646fe8231079a1b4436781891a36347c657913b0aea00bc64983f519ca192407b934919a61fbc3f890b90ee60c8c68e82992202020412e8ca3197e0c4c79d418983d2001c2cb930b020232a400393451c0a05f40f4859707ea13f41e684f70da2140c331810105b6026c030859900b60c4404283230fe20fec9b5417d800e381408082db013631ec64192ab0e1631f2080c09b000e4d142cb83cd0da2140c27e836509ee0da40f4810118f631dc98586630b6a31cc18e8c8505ee2a2a080c09b000e4d1408085b10b7a4d3a080c3f50136001c6fe8231268a04049b18d1919ca334c2d5805b0b463472080c3f50136018400393450b32062489d817d1926339467b8cd3005a040435b82631a4216cc68e417d8b820fd400393450b3237f41188597079a1b4428184fd09ee07a433185b526960a6c0be820d19c233fc08c8cce841b4cec02d86b719e21ec46a14189800e37f411893451a3633ac67e8cd90b6a4d5c02d87b11a75026e1f58007268a026c2d884150312001c9a2809b0b761b441e686cf0b2e42e42d883b109d208346a186b719fd0836274934b07ea001c225820d21462b44125849f26b2468432944e980c234c4699913b1d1a32521d8c0070b2e114470282db03121b441e686cf013642e49a285b1076201846988d33196244ec0c587af19290ec60c48007268a026c2dd86d1079a1b3c2cb90b926fa083602e80611d1a1acc2ba909683130fac3688007079a1b3c2cb809b21724d142dd85b100c237f463f8c7518fa3204642913b2696112c63781090312181c0c8937b0829062608f89dc8137001c9a2809b031231d4324864118fa16ac6404189813618d40308007268a0fd40c486490c8208346998d3b0762336a106c007268a16642d58d3119ae44ec64a802d215e04020c4c3f500ba026c31a8061000e4d146758ccd22760c546468427005a0624674934b010a1c84318932d0c5d062666686350d9a16ac676844b19e648f429986fe813701840039345013606241068ceb19d244ec2d58c8d1d1a33b2106c007268a026c0c483f500c208342d585b31a62335c69b913b02fa169a106c20d07ea018400393450e6234ec69983b1a27616b41d88d43005a169a0c4c36b06ca31d46398c7d0b5609ec640844b04c6171c5bf409b8136062463a8c730e6232020c4c5c107d6001c9a285bf00c20174106818907ea021401683b1227632d467543f580c2043c0818ceb227632320c4c1890e410ec66468731193108360308cd919b644ec7468c8a813717040308007268a16cc04d820d19b2333466f913b021e05f48508cd50fbe1adc667420d800e4d142d983eb00c20c441068cf10d6e4d9c670420d821e083499743118b82001c2cb802f02fa44ec0048cb30d6e114467e420d800e4d142d98dfd04621c84392863121121dcc89580390fee0a7412e832f0d364d94681417d800e165c016935908a20a6a04dc007268a16cc7028c850d6e31dc16d937880c3001c9a2859703d2177c030817d013631f43218311041a31ea188cc7506d60d9498585b518e6194c640827b27010836003934500c205f404d8c7d0c8615cc2cc83eb062231cc10685b30b8a32142f087ea862305f4030809b18fa190c00385df0b2e0f3436886cf2172194c640844b15a1026e0038dfd0bbe0dac1af825909fa0d940e680071c0a01441e683690a0207a404d42e987fe001a04dc06b0226028404d906b04b6472c098417d800e01849a285990b824aac2d585b102fa102c106cc7b18ea320463985cf0896098c3ff90c281e713f427b86aa80c3177c030820d01e50a6e64a8c9d0d6e323a106c007268a083495589d8841b001c9a285c700fe1052079c06100fe001c6fe8231268a03cc9b1817d082a16ac2d685b1041a0a6c31d8ce719ca33c422584b518a90a6e6698cd508964e2462a420d9a3a350c69481f3896a2b7a0bec6470c7233a42d58cec81e7018427e84f70a7e190c0038dfd01e62b8c568845508ba2b1c061899281e7001c2ef817d1bf9027e22884aa80c307cc003934500c216dc1fd8599041a03cc32185730b8a2b8c3f59089013e043c22e8ce52186333204fc0f30c86001c0f98dfd0bbe0dac1af809f04b103ce0038dfd0bbe0dac1af825903e6101c0798ce8841b001c6fe85df06d60d7c12c84dd0322030c0f9934500c216dc1fd840709fa13dc366854310061c041d5810d0536190c106429b99d2))) (q (q (ReplayFast.packedGroup 6 0x212c0118015019248dc0ed88b50dfa18941e08d490362073c43c47ffa46e076c45a85350dfa15942af87f703b622d43ff85190f6214d42b28557002a008c0678615101a48dc0ed88b50dfa18942ab85690cb210343438d4910ca20ec42a80b70bde19bc6ee480da46e076c45a86fd0c4a047c20686588fff48dc0ed88b522da14d23fbcddf0c651ec691b81db116a14d437e85650abe0e243d8453583b622d429a87570fbe1fd627186248a6b14d43abc1db116a15942af82fd0c651cb680e835f06d6001c129453583b622d40ea85970c4a131443281d11066137c3f1885b10aa210c296866f065e203226cc33d235d0ffe00a8023019d076e2b2855f07fe18cc073876f0a6a0c440ed865b07fe48dc2af85650c66039c00e80270a6a0ea40e381770e5a13c42998557079e00542b483cd07a64a2c3ab81f50c9e1a2420784e521fa12ba18ac3cf079a131420884e9062a136443d43ff8a6a0ffc4258455109d0ffe29a846307fd1fce1b09028843b0e1410e47b1896618ca2c6c5290dd900f62bb803d0e6514d691b83d1079a18ec29a843b2496163427885650abe18cc2bec0e70af91cb607381cc8b1b1cb430c81d710aa1d7c40a8ffb0f36216a29ad2370c9a177c31d86190b1a276c29a81d703a620547fd87f30f6220cc37983c107360cf442147f3a46e19340ec85650abe009c31980e70752071c08e889d078212cc0f987ef86ba0c4c13c458d8aca157c00e81d903ae074c491886511220e8c1e0833d077e18cc1ae80e724c9055e0ab858c8bc317844b288cf0bda24da3f4c1af095d1f7e42481cf10ed1ec60eb81d910911ebe34b88f68f43001c12a4789800e0dac1af82548efb15942ab83d1079a49f421e843f0a46183a3b9c3771e411dbe04c811c8eaf005401192b125f51cb64a2845d10c91c9e28f84ae8e2b0c5c1e0470b86720ef232dc65b11fd1b96288867320351ab61c786050dc918ee291863a8d57155c2b486890d1a148437c86051f611a661438f708b171bfc1df421d867208722bfc66f0761123e1e883cd0c16030c82143b186ee3afa161c37d20221fea0b2c0990379055e3378156810302040b285190a42147c27b83d105ae0b0a1b4c2ab06720e7c18d42c38aca155c00a802305860da40df83b1019e18546f0848f03a621b42f78890891f257c2f788c886d30b0c00a8023076215fc06781d306d236aa161c92d03a621e20b2c081004e00540a9816505860ec428d848f07620f3c73385650abe4acc17e8623089618cc73b448f879a398c00a8023019236ac217810710950ec61d8888b03a24acc48b43b183b2074c959887685870594013801502a6008c16183b10b1621b433788910a46123c43c458b83a615fc291866f12bd15fe4648015004624b4247c0cf016e36aa1d8c3cd1cc615942ab851d0a361854738842d0cde24da161c3cd1cc615942ab888103a6252c28e851b0c2a24ac2168e7082cb15942ab801500460ec40df82c3091e220446381d31296147428d861512a624ac0678164858706fc00a83cd00463754067851b0a460b0c0e9857f11010ec61d88137256621dc0ec888b0a3a15fe3378890876322040e892b312150da605b886c8587252c09b888a8103020480e41578ce22392040c36906be001c1d8808102a2055c0038ccb079a34541e98cbb095e162a0abc007199606bc68282c30d31054617681af05cd0206040847f004e00541e68d15091e054c65d4081800e0d7c1b48027002a02040ab88e502a60bb2040c3cd1a2a001c665803d0afe0f4c2578151056a1c540404151804e00540a846998abe15a4351935f11cd055e0038ccb004e005415a82c502ae32ea1d8c3cd1a2a0f4c2538d2f090a34bc31283b112951a4e0eb88328cc73fec816465b88aa2412274c3cf079a13a2277c74b09dd18ee1e883cd1ff9189631285450dfa0f3c1e684110c76026444e81d110d118ee31285450dfa44422cbc51d0d9a0f441e985968c4b17dc8d64623920a074443d45f78aae157c2e545f18fba40bc1a845e18bc224c42f788cc8bc317a42f588c28b9f0a843be429b85363d4a2d1c3a12135165e29885048b1b254c33988ee8b17123c16288e48afb0ea40e641e78a3642b20f2c1e503ce1c422bccffb0fb914061d481ca89d3026420844bd8a7614e480e4489870a0efa1ffc45d124d0fd6337892a876313344a4431588ba115442584d9013221e2188c87908aa21ea17bc2f7124e118449f42f788aa116c49842e989fe492a14dcf5f097a3a5a106c5770066422c855820c853315442ad861084972a8409b89ec841b015c31141f3834a48520c4c68512a905f61c085eb0a121b6a08cc7e30d4d04062c686df21d503ce28c853e813f0f041dc83890dfd026e2bc879e81171744868860c810300f48cd40618a3a4c92003c0070102102404f86a709ee13f4003809b013e040403083df0115018600393450b661b3456985bb00c20dac1b2827b152249644ed408b800e4d1404f85b30b72022c2e080611c0a046418a865703ea03ca08ccd1b089634ea080cacd07be2b0c22a853f15b9027e045809f2672022c67c809f81360204003859709ee14041e1809e8137022c2e08081000e37f49a28597079a1b4436783ff0322102404d90b90b764d2c34c8ad915a22b7c080844b0992345a080cd1d1a8612d4694409b800e) (ReplayFast.packedGroup 6 0x6146a74869832a06047504865870e004c0f681e90042452c33f47498fba1d24846485b83a2211242ac531003600848eb81cb075203b2427c1cf03aa21d2425c15d21a92126147829511951aa635086a890870ea446e483f90e219c4446483b912e20de33888ba906723b4339894e905b19bc47146a985421aa2409c5af232520369998999133e17a44d047a18f42119c22d89748f4325ec22e8a64842f14cc3d0821714b51e8622d846114a909fe13f927101d51896003836b0f42094c326862490070e8c7ce47ff8a621cb23fbc3a921c9177611685dc8feb026408f47f38752039c0e347e9875200522fcc3710bf11f7e141908c8f5f19cc76647a78b0e4142376c44708961e3441386ec8efb4a3c398866085ef089413c902505ee094a00ac53121ca00540e5424d871a1b9a123c3132331025e123824d06d9024604b809100511d6623490a523791cc6050804700291cb628d85428dab05ac0b884bc8d5716cc3ce8631210a158c83c40cb809646841f485930dd502962e980a50849005600a80ca8d2700548fa4665802a470232dc015239505d600a817484b7005412d40eb802a03aa002c015000918ee00a91ce8c4b005441640fd802a03f2311c01520c517f600a85fc8beb00542fa4615802a429a2fbc0151d8d178600a86648b2f0054865456f802a15ba014c01500510f5e8da83d68af303e43d3421381361fb483482128adb11d42b4c50f1df10856226911a81b7036c18f82148acb15e440a455f8abe159457985e915f515962f785eb1771157e5dd8afd0bda2f5226ac5850abd08ee00384d51986323411d8cea8abf19443074557800e330a26ac0070aae13546634557846e08d464b44e9800e0dac281835f09ee1b3421e912e89ab08e464444cf899e188430d8b8c899f2dec30e8c5489970e0c05b8f0e897b005405e9300891f38cc6aa817b1ac10f461e789f1066627b21e7c335066e2a6a125c13504950c5618a83cd879a2b5c2678ad4879b13542658adc862b27dc4fd84c713f10806974820085ef00542c8911285eb0bd4218842d1ba10bd66ec842f1f5508066118c290996293a0f3c291200d007634a8fea802b007400a81d91169007600e8911120a005445a855f0ad21a8c34a865b08b61fdc48e863b0e0500563fa801483b7039c83d40818cde143c76640158102005400e81d50fbd020600a801d10920744419405581ce0ea482f402787520bd200ac027002a0c54312840d03b6195c31284bd06ca439437b86250a7214ec20681db0aca155c1e883cd0226194c396877f0c29009e18a8027003a165c3804015862a165c1e783cd08260054013c0270c49008e27b84fd0a850056312801d002a008c25e835f0e02194408f87a103ce033a013c1db003a155c1e7856909ba14c42cb86870c4602047f7844b1f8d00760138201003a015445a92b30dfe123c17b43ff8706070a1e9c5291d910c4670892cf1ee50a5e1d090388403015410088b482af3fb479f82631ee900760138055116a157c00e856906220ffc0ab83d309d21a9483283a320521ebc355829703ae2194338883e89d30c44990802687a70c44013838703b6157c00e83a120720bbc8a441578622009c1c381db0abe0bbc0ab83a1044a46da0abc55f0ad2009c1c3831105de1a941ff801d079a0f4c83283a3077240a43d786ab09d213c414b81570fd2129a14bc0270c6a08c41d581db079e3f147f68f3f052e3dd2274d1f709d10ffe18880270df21ab478586aa86230ffc02a802706220f441e680c320ad0c4645a81d306210fd634a8fd08403075c41b404d873a435a013c55f0aae0f3c013801d002a15a41e68023009a0fd42b68099082213842f0931d0d0e1a8c0ff85f7040243748ae87af02ae076c1e78f3f1eea3fb43988fc48bef0e143f981508bc30fd41e683cf0ada02642fb84128adb01343be8055116a076c1e6804d24fa10fc2ef83d1087a13c483f83f5263a157c00a8023074640248d581cb0ada46dc6a4835d1bf60ee22b6c86510aa1b5442143ff80aa22d4349805503a622d21fac055062b22d40e9886884030e8c0ed855f01ce09fc8f4827d06ba1ffa026c055116a01342f0884f08c6249a026c055116a0bdc0268201081a0ffc08f420183b615942ab86570ca61be430a404d80aa22d4026838905ee1be43ac404d8aca155c30a83cd079e104420780f100aa22d40ed804d062a08041fa8455118615b42258f53046e3c0a2b6cf5d046e3c52100c1db079e3f341008fb4809b0bdc31a856d0aca155c2b485e1009a118c42747ff85be0ee22f0c45508ba212a1fac945124e17bc462405583b615942ab83cf0c4a0fd437e86fb0a7614e43ff860f03ce178480e8d1b1a76112c02a47ff8ffe076c31283f50a7214ec37e855f004640741b28803251e46ac16f90388fff0e1c31283f50a7214ec37d86fd0aca155c39680c30c1a12f43d0c36b0f410fd695987b10a3a14642ab85690d0e076c1e7851b0aca00541e680230c2a033c32a85e11f7e37847f28fb31fd2112c21783f512891fde0ed83cf1fe2112c7e447b18a62150a3abd02f0e1d14d61d381ca83b7076c45a8535246e079c30383cd07a2146c21e875724f914d629a87b1246e076c45a86fd0aca157c00a80230ffe20343fb80ce901b48dc0ed88b50dfa15942ab880d256618523ffc5350ffe)) (q (ReplayFast.packedGroup 6 0x9ec2acc8d103b2054446c401b9126097441b885f112620dc00d884c853b0e3c3d84263818647fa00dc893108620640a885330c6a156400985310a86151c28c8893106e241c0f4801b01de210c0098025053a1dc43ba90690e9e077c0bc813702a6390c2c18e628037210c12e85670ac207ac00d802101da18cc1314843906e210c38081ef83da07bc1888856908720dc421838f07161fdc3818151123e24042b29020908720dc33f87b10bbe1c0c0a8891f13b620547fd8842909b226c0ec88b0906f0e1c33f88370c0e4acc37e88a5114211544584837870e19fc2ef88370d4a21844ed88151ff6213414688b6909b1f74426426384c638ac1308f3c90c32194430828d12c1215e36692ca852f07ac14b88652581212615090d48d4b159c2ac81ed03d2094c862867e8ad7138c86743118ad620dc42b83108ad70c4430788950ace158431585610ad622dc30e83a70d4a212444c485f913622dc145889490b7226c0e8886690af226c45b828b0c1e2252420c4e30a891b7636e887110e920c6445803c8623031c41b884506ea0c4442d81d9106221743f1885710822146197900690931a5c7b848438fba2402164c32905420b223d8c6050cfd031e3d880c703bb4b6407781dd20a920fe1d0888a90671a546f543118026008441f8833062120f6288883b827e1eba3d8c51d10761bdc3d840c7818e20f241fc1ed03d220f4188838f04a520f60f681e90712094c01e483b818e03bc36681ed03de215441d836d038a369241dc0ef0a6200841ac8629235520de3668878818f03bc0098021018e20ce43d80c8905b147486747f791c2054441b43d7889a0f5a13dd2c104f50b9e29881ca82a305442b585610d4607ac0f782e7064e494a173c2e703a21f8c44642e785ce07443f1888285cf0e5c1ba81ed03d207448038e6f104e205c4ed900d0bbe07543f1883f10623fd417e886b050621ba0a8c151065e22620abc51910bd05461cb81511cde23cc241893a82a3209c40b81d102ae22740a8851910be1a5c439415183aa07442ac856b0d0e21240a8875f10f90546806882d03d207b44ed85df1fea14c4009802102a20d640e582e7219e146c06787f485cf068c8fb82ea82a3403441681e903de0b9c0a8883882af0dd41cb882f0f320ecc2988827102e07540e8856b0ac21a8c1d585670ab207ac0f781e90fee20ec0e583590752214441e85190a361a1c424863305ce210c43b815702a220ca43bc95b108625044a7862109923f42173c01303de07a401089db201a20b42ef82ed05ce19fc0d592f8907b14c40e58359107a217e26f90ce90a3223443789db0506177c33f886a907b156400980250ad607bc0f48687219e13143a890bb106520ee2b585610d46156400d802503d205dc41e8851219e137c0d1868705d620ec7d148519f4a1564009856b0a32151c29d86871f023e447d18485115120f60f681c503de15ac2b086a3004a006c0bb883d06da209c40b856703e606a4867851910920bf431990f3104e205c28c88490a3620a438b80130042047c06782510ca60e2c2e088330d892126430875f10a120f627b8d030352433a3fbc827102e006c01291d721ce05dc3fb867f0bbe276c45d47f7a3ae1fdc0098021107a047408d81a7019e20e628d90ce86af03cc28c8356906f076447446dd90e20764444468b902e3ef2307c1eb03da0ea445144a38a521bca17dc2210c3a0bea188c311109220e4148885e8623211448c8293118109963258edc807b0e8c01e42638c320c4413282631c1910ee1bc823584420b1a01ec6dd094615642b586cd0d12224c1af83bf08761bfc31a803d0d9a20ea01ec6cd0ace07ac0f48cc919ba33bc11a8237193634f497f84d5084e10e469a8d110b3e00f221dc6dd06be0efc44984a30ab215ac36e86cd0d12140c27b85670dfa183c345883710ee258421d83df0c8e20cc677468b8ab215ac366868909fa13dc69e868b106521de2ac856b0d9a1a240f485eb1102332411b8cee89471b741af83b9094615842ac85cb10ee1b7244ec69711f121de19c889c89471b7443b81f506be1b342b0856b03de07a435288990d2e227469b82e705ca48942519336913b22642b585610d4a1a5c19f88671a8e1bf40e988b090ef1b741af81ef03d221dc17382ed067e1b74366835f09fa004c01283bf0dfe1a3c0a948778dba0d7c1df84fd0d9a15642b586870d1e1bfa36ec8770db91d1e0eb87469123075c41a4837906e25842f68932906f17bc2f5892e8dbb1b7441b8891070a20ec2ac856b03d21a244498f77046e3cb2448c3bf106f1b740f681ef106e0db2419c833105b19c44164837876e0e140f581ef112e22ec44985eb116e447c45890210a5220540e98ffb10ce10ac8b288988dbb409c1c286dd076e224236ec38506de227444b883707820cf445d88990a2e1b7440a8ffb0906229244ec89d070a225c45d8893113e219a451c0e704f1227644e88b0913f04d428b867109961ffc450489d83a6219a448c8910782159c2ac81eb03da15ac44b88bb0d1219c47998f4b1f36183c326827b1f3e098c44a48918ac207ac2b581ef112e0cb444c86a30639222e0f681ef070e0db2440c8eb0ce2258243dc60b071e19fa43cc3a310ef0e24813487183a6074448a486d90da21c40c0818b1c6921c64368d5702f6358a436c18f032e) (q (ReplayFast.packedGroup 6 0x8948a891ae90ff04d409b8bc490fb1064220427f8752181c1c5822503f2255c8d88789018a03f4809827e90f7073c4c74879881e16e4854449187aa124243bcc1108b230621c9c39316ad21d6435898f039e29c2438c8171c4d21ae0eb898e8fd31fa436c428f851e29f2142ca93050a2a0a139c4d70cde09cc3af48498ce2212242cc2ab00e9090605b824087970e9c39880a121c90f263b4902f1dcd0f1e28d916c878b04ac03c817684c309840eb850b07960f2485a83c710d6209c773885911ea076c1e2486b878e09840e98884878f098428584cd078d219e2e4865884c30984459486587521fcc07381db044a05b4932486390a60732430c4f908f2052c07581cc90bf0884063485ba0de214c12d81c690a7038c06f8028908f0ea407581c68fc3038c82c47d98d2a0cd436343c787960f1c1e4852d0fb10f1646b83c51279150628e86fb0a811c662f0802907ce12a22e6d1cd104d0f161e583c90b990c1628e86f70a8109861e2830504c214742b5886084c30c14130893c860b0c1431a83c507561c643808545098a21aa38cc5310d1e0f1428e856b10b621aa182c305078a14c4429868f128624e43f084c912790c164298261908e14c42be83c5078e0f241cb852f10be237c3ee8621105220ac41787850e321e6422980d321ca475c1d3815d11f61a5c1978303060a0d3413083b290bf211c298868f0afa14bc1e2839707960f2442f88671cdd217e46b85f1128d214e28e88470a6215f4867801b11b613144ac839d10bd211e4328853108e218a435c39710bd218e416886290cb0f1426284e3072e217c430c1d11109217e1e583c70d2a39bc296925c90a7211c429485b89a22192423c1d5078915363c6886a878b0f14401854d108e218c429c5310d1e214c43a84c910b1211e423852f0a5a24f2423c3c5100614c442d84c51d96151437e885f0706211a42dc531078a1a3c2be928f02ba200c42d485f928624d422b8962908f1a3c42383cb07921f5c42f881510c1216e42383cb0792216c43a88d5127217363ee852f0b99216e1e583c7079221da423c5170a2225421e2c54d108e14c4347890905fa234c1e583c90a220f14490801b1236243c29685cd24210f16298868f121214441e283cb0cde1d7c40d87c50922132448747e98cd21b6c2ef90448a9b21c42a687e9251e14c40ae868f12a2144442d853107960f1c1e48ecb098a21de4ae852d232e152242dc8710a9a1fa442d86fd0a8a138c0e7888e90b724d423289628fd30e0c29887e910ee151476586fd10b614b4297895908ca249243bc4c510eb145c1e283cb0ebe19bc84a47e98a621a3c947815d0a2e1fa44948465129a1bf42a284e3039e21fa3f4c68f078e3b2c26289470a9214b43f487ca90e71bf4958454d90e22484481852f0a9a116447e454d8a2e14c428d853f0d1e13142a6890890e3200c48188030036117c48d486f8f6a1f02435c8271cdd219e28b85cc90cb2214264887e90c3216c790894c90bf24a41c1885b87960f2428787d724ad21362e69000906b108c2f047e1878a0f2c337850f212a0d423ecc78d0fc115361e283cb079219bc2a687d88fc31f2c3f04831848a07723f4c3c907961e323f0c695097d1df61978331065a28aa398c5310dab05d40e5465b86e64c7a315c5090f9e3b9a314c16f20f606cc06f80e30bc1189630390408c47039c13e40138026189230ac0130e61024600980908c1f004c36a45fd80261fa200ac013002917de009877c897b004c25e45f58026196a0bac01302e9096e009825a81d7004c07540fd802603f22f0c0130c4515be00985fc8acf004c2fa456180261852188c0130bed07fe00985e083db004c3f041e9802615ba014c0130051025e04b81fe82a3465427f9272818f0e74801403d89be03ca00dc53121f5004e009889b03d214c400d889306e600f436680c7106a183c44a822121f622dc188902710b60e343f1889711324a94456403d83d2004c0a8889a8037004c44d81e900360542009c1e90ace158401e8231070e0e8c41883bf0dfa004c31488b70c56225430e8cec83d32134458889103d200f406188a508aa22820f4c1ed03d245ac01e485d844209ba42ac351109f20547fd8ef290930ccc1d848458a461baa421c6570ba21962365c6951cde1344365469383ee1a4a41fc5af106f01ec1fc47f7809243322dbc5b704ee43ba3d8c04922811dd636f91348ee3158c308446d8c9211b2372c511027e125236ec5090ce2202c81d46a5867a1a9a33fc10d011118ee008800d02ed0c2e189830b0261189605d85f70c464a7a2c1c2570ab3381421f45498a5a4c6a04bc007012d132e28a84ca86ab04fc37242d586564c8a0c4c38d031103261b180c8814b10d4052423f86f208fa10dc37f0435099e1358266853b48bc8e44297874a4b72134c52d0a9107be1a6835483d70e6413441dd800e0b52064c36b0c7500961cf916e804311742338ad08027224c009801b853a07ba009c01b112607ac009838707161564010860f0fee00940ee815110aa1f8c486815d11e20cb44244025908a05440ec885c80431b74427860f02a22112009c67f0c0e07b40f482530026008406480250c1e1562012c013004a225425983a10c4a20fa13dc6fd256507ae00d889303d61a9413d8297112909ee314855883d707ac0f68359070e) (ReplayFast.packedGroup 6 0x2504528434f8d4e3dc2137c32f200a20bc3cc882b0ed620a43c2869722e60d3c1a6826f11120c0a4a4c9fb0a62252428a839714ca29cc4a6c52f083615344a5c68f14d9252622b89f4928f1f0c1aa494583aa25da494c1d512f9208e73788231251250e4bd845914c9250622b8a48927f14342a648df927e237c528493f85160a1c503493d875223f249dc1330ed924e629787dd21a6097a277c32108ea13ba49bd21b0385097e34b832d058e0a8412f4935942e1a8451049338d2a283a498c69514e924be33e856e8a9b11d42a6492da52a1e52495c6950a5a37fc1688efc858f0dec163492989924aa2493c38f0dd649ec9484925871e18242c386ea9247292c09f8a2a9243442c20b428992422864144896a92430a2c1468970923f0a2c4f848d58c3a235248ec4571439246e53882fd1441246634d86dc8e2704d409b8bb287df0fb41f78712922f14843429282920312940af8900922b2d7c3ee8c0c8e170e143854911845600a2487d2a7188d243602393129217057c3509018921308ac47c42818e821d1414087d6920b2414612490788aa118462a49058ce62ce2140c7c50501240e0e583a713710a5e1cf8297013d24063508ee891ff0e8c11288fd81ce499c3f948fb8fe6009c311835d0626431a313d1b101f9168e3f9857d09fa039c1d485a320be220403c862722910bde82f8311071e40d417b48c38c4e230a47cc11b023a00fc06748f7902a3fec3ee8a5491eb1bfc95948f383ae259a478c1d712d11ab637c83890d5a181412c909d04a923be0eb897c91db0edc1b6484390861962475c39d25bd1e8e1b1916e84c31e8c1304843a20e210a442c885084923a600b81149187171c32b48858bb60db241ac8851069025e2c8809688bb1174461485d850e2172398c3a70e611aa61cd86a8890301ac24041dda35e08941d0838703b91bb629786ec8e6715dc39946a982be1aa2125c1790495239e06980c691cb0e3c30286ea91c7291c22a8a4891c317a49664229844e08a421248df8506284a46ec137174d1d261bb87488fbf0dcc3ef48db8c3a307241ac83513851fde1cd87f691b301141f447f7873a2692370cee7147917ee11283870fed088e37085fb0445235e30390da83bb077412948d58c362872469c9ff0ebe27da468c4f12229165e1b381310b2d233e1988335153112a6022804109511fde82087f704a92336950825885ff154417f48438cae210c31941e388b62712005c1e300ca002a465c5b90b5a1052464c14724e5231e22d89b48b0703142c148c592da25dc09a89b29187230c22d845513a5230e4ee8461139d230620a84110b120fa245ec9df08aa275245dd2e712e10a5619b92e485130a2414a8a249173175c45bc0a908491df645c877d116d22e63be8337066628a245bca3b066a2e5a459d0f7175e19bc5d348b186622aa2245c48b12e522b6155832488c719bc24a445d88ce11742318c3891570e5c1ce931691373b9c5ec48919dce2fe2446c363245e165a442c45d08c6303243bd16f0c0a1be4356836304aa0f0416d929090d73b9c34b832d0ea120d622a89c48ee31f744e2461187120bba222c10b051e1bec43543c58aaa1dc2093c01f024e111215dd18d24be29c2147c10b1136147429890f9131e0754615845f18310a1607e865484170f1413c4151a3aa46540a8930d1069053e3b18371072a088415d82bc823342dc308410b95c20464446898f10d6082c0a7828507420a3c88f833d0d4a224c082810b0a620f1c96b80cd1a950a3e4c78119041622b20a7c28f03aa053a256c69717b90a3e1478884841721ac08c888d131e21dc1c382ef1122224c082810b074221cc1c391af1e4e089417786a70a62198494791f725ae03a40d08d4b04b60314025820b095a229c6d0489190d6046443b898f04f62242452c697180921de45288b110d622ac446414f829e21da458c98f02322adc1448a92915b2a0c1498ade91271a5c556489195260a3456f488595de0a24588411982322b821f2d21310510466456886b02320f1c459411990d6223429888b5131e04640668613116222444478dbe8233223443588ad110a0e1c1128f2704164a3c8d781a1074214c48fb81190cc203a412d87e3131e0f94449420b84164a42449c8a70c2e3dd4449845915992216446886b110a14c445ac4e31d95221644288b390d622b437e888d131e0e8c959917b1eda033444888a70c2e37a2442cadf10d622b444687e30a62263c922803d114e403440a8ffb08ca22145b848ad931e0754446886b115a22ae455814f8a620ea43f181cd03962f74074825b1832120c4138817201a40843af86691752308426f814e9163311422c8c54915b263c0ea886b111a2d9429888ab1d96137c610875f102a3fec3ee8c18915721dc4c7486b90d62b72454c14b036d229e338866f1789226e44d88a583aa263a450c7951ff6227e3ee8c52913b0f8421f4393872a0e4a44dc98f03ae30a2389c71304c122663158b56912f1a5c58348958d2e4d52449c69717d1224605980b11635223e2f485eb163522364c781d510f5153e3ee8c5484c309842a747e784c21f9a389c2610e251c36130870c91171a5c5f943e587ca12b2444c0d302ba475a442d00517d121ee43d8a4d10ea220e44183c7131e296422c8a60910721ec4c78a7308be2982440c3a1070e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b7217dca85152a4afc76488270ec60a9456242b791d6209a026c04d15710a961bf8f2e8403308c5278c29040211d448042a38a5e217a0fec52f058d07be268875083cf187495c4149869a1c7a026c04d15c5035629786211ff61d9c86c8786809b013454240b583a22842026c1d105220dd4026857d0a4a02d41cb80d5105e1e648f183b281ab4a244ae40c7a1e207f422140b58fe605742be852501ce0eac1ba907b14e2298c1cb9001105220bc8238799076607bc073907b11cd0136026837523c60a4477b87951ff623847fd829105f64a245fa404d86ea01341d380b50676216205ad0090a4a41ec06980b5075a03540638ec917150356415882f0ed61e640a4885d1691031e1998938816b0a4477b87950ece079c42e8b8a809b0eac045852305220dd451183a70fc20e5411092bf0c3a18bc5318a71009a3b24063829f104e20a4415882f01a60354823876b0f3207340e3826d076613ec0ae8173040a0c9c25e831d20b602d40f7c7070fb63f9c53540b58ec6221c1488a35054a0a8c0f7887b056e02d42ef85e30bce110c1f790f11e11256627083df2105254e1aa8eb312a124e69088b48926f10fc22083e7084600a2473c333146923869448b7c8f170cec4ac42cb8f16099c0a7808b0c0a0b2c2908605124e0d9c1b1822710b602fc77a42cb856a08f48d9837124664afc7778827105220bc3a1877b0f0a1e6416583b317fa097c5c2478b84ce022c470814e859704fc339830f0f160b2a470c2b5071e18143f0900902de41ec1d384f101be2394948836703124244009c0131dea216a3a8c6950ea237fa0c4d12d04320c920a7c14f03121bd2450c0e702391bd61d480e7121223f2289c7830f0a1c44414821f0dea1864013418984ce076c0a7ca95150a053c0c485130f2f0cbc1418375200e22843ef4513973a0e3405b822105060dd428a83950b9a0c9c5fa87dd104e1d0c3b185130e2117363ef87951ff61f745fa4513853e24da0c4c14f03122c2419482a106e20e549018795211a24e45934189829e0622120c62104d1086e2f081b483130dc419987df0f2a3fec3ee92ba829f0e541338515029e086c57c8189165a40242928b33164e106c2a6421b84420a0c10d833b12c5086e12086211781053e5428515072a0a0c11080b70436053c3cb87de89cf0e9c03a414f85060dd43a1814f03850bde14183710666257a045c08b15890906804907b0a4a239a045c2670482022c6178c3107063c8440a8ffb24824b845b381db185212945ef408b84821c14133808b05ee31b428981db10ca31a460484e70b9a129217bc8650c26139c17b851311c220547fd92891ede0a4459342f788ae316a045cae304821c1417b85130bd2238440a8ffb25122df4145895301163dba17bc8891725090655c826715c6090417b8961064e0ccc8f1896392b22a8a4b0c87106ea257e8038adc848309045714959874e2162120c24106ea25624aecc5317ea1a84777495992b2076c8f1495992b20e5c1d987951ff6076c95f92331ddd256e36f925092b30a44542424190e21c1c4ac91e304812566804907b0a4a034c317895925723dca444c62f12a509061ba839711121e547fd928916fa1e5c3b187951ff60e5c30e86ef240a17b4120495985161874063845704422c9a4a9c61d05163dca4a8c37b2559250e1bd830f0ce631624a0cc2912630c3c7438354923b023401448898cb60ecc1458af090f70dc43b18711056e4a1a17bc7f30752039c0b4816d05ed0b26164903f061d1c7634d8d990e3a0b2609f82c882930ccc32d41438286052401442c98ce60b22438c28b1529198e05b8b1284cf27ec13382e10cc5210e43888268e9f0cb472046639236198c3a78a5914ae4a3c13d880302ba282452e83810f791d3e1d5874f10f61f2c4bb845914bd1f2e1c1928f02ba1ef629686951dfa1e3682487688e9f200c0858a6f251e057428684750a5a24c477e87cb0f1a106c533463f8836188431f46638cc643d44b946639286200c4a8810b0cc611644fa46638d2a29dc40a866312e91b2629686951fc63bf2170c267123a27ec37e83c1064e18d42a284c501de0eac1d1827b05fa006c8b681df077e210c28c874f070a17043de847112a625644a088890d2a0b84364495994ce29d450a8a6f09de28e24abce270cb118fe28686950c7d25561aa8e870641253628e86fb0a85247613389fb0a620bf4401891d14b629cc53d8a65144a144c1ce894c923b254c4f98951070624724a9c52d0a5e298248ed2e11239252634a894892a3115c533494fa53622224a0ca0f14d23c14519446388ea118a133c26713e123de3ab8e6e84cf099c0ea89669113144c387903b1405099e44489fb04ce14c447b868f14ad23de00d8a5d05fa286c47b8350927f0884141906c84cf27ec133891b8a621a3a2f8c3111c16047a133c9fb1112099c49f8941123629a42f88a6092830e5c7378827102e0d444fb493f85fa20645138a6f072a299c53a841b0a5624fa133c88913f6006c17e82671402289c2f789db102a3fec1cb8e6f1235099e00d85311282099c2b287dd104e205c1a8868f141915962b2870e84cf0e541ba8a150a5e18843ee82210506031c415882f01a61dac3cc90e504da1f7c1d3826714892506505894114cd252634b8a3e928317bc38780b723022072444c9f31292) (ReplayFast.packedGroup 6 0x308c1ce8c1b0a5e18fc6144013804a022c170800d0c0a0e3c00991e3028602ec05f804d04b6239491992bf1dde20a438b86690d8e131404c81bb05ba06d20a1c25704b207dc1b1822704b6072c0e384f901c6050c2cb4013801a1e2c170400d804a0b844328ab9004a022c30281df02c2089c1b1836700260d0411e82e1071e41bc42d8189001a0c420efcab9004a022c0098341047a18141c78189015e077c551418984ae0964702821f0d4e48cc0048f811b9e3d3421983af176e09045b9401385c200940458605031205841b38363044e1f840094189804a0b840458605071e05bc80487e109e22394848929106ce0d8c0c441df85962fac1648c3e82e305c40b583108117022c0a080250393182c06182572046380c1e1811e82c31484493414185f62b8a045c025060e022a053c6f907821e8c356404d84b613cc27881cb03920d8407188530bea04c2012c04d014e4c740a0802503a22c4a012c141009a00941c680a7249a19a4301927b0a464c740b08c2318520dfc09b85110a5a10a41dd87c708321d2c3b6844082c307440a0c025009a0e34053924d0cd2180c93d931d02822c4c59683970a2204f45994141804a01341c680a7249a19f434186690c0649ec98e81411846293c28882f7046622ac0b04141809a029c012838d249a1a0c33e81df04660bdc1cb804d004a0e34053924d0cd2180c93d8201028108ce07383a90fe603f408e90b10126096a0a0cb8502822e2a100c373004a0134053860324f60a0c1008bfd10a2317a100c025014e01343018397071a49343348511027a1e5c60141df872e00941c680a7009a4934334860324f629ac288813d14e1058609e8c28829f030408f41418a2204f629684c908ea39bc2a6882708321f0c24888be814f013495380a7162607440538b1d004a0134170813d029e2c4a09ec6f91e150356296890a814f013495380d5182604f405380250fb6308c1bf8137047e1d2c9698c28814f03540268025027a029c5ef8697073605e48f286a7185214b426892b502be12943658201053e20a42e0868524f6199c3c290470c9a15bc90584c3040a0fac2df40a781aa0094366838d230e304c6148c1b014e2d9c0738908814f14b4012804d04ba0e7431f8c2324f617cc12480a7023504f606a8025071a0b8417b8bdf0d2e0e6c9208c130a2a0dfc33180ef0de2209c3a181c303be1d340a08711027a30a20a0c21f044224f45b3413d8e6e04cc489838d056a0a7c153813d18460504342927b00563cac176413d8d2e0e6c3788829208e14547f3854d027a058420e870c81ab0744012838d05c2053c17b8233065e035437a8b7281ab0e5c1b9822105061f7c3ca80d5186d0bde155907b02de1f8419d80df028649e40d9424198862fac1208c36816b0de41108240804b2a14551804d254e009411e82f717be0a841bc839b24821a5c05a8b670fe605742898302816b1a5c920839b01690bde012823d077a2abc2f18a94816b23ac4139216804b0bdc0128179009a05bc3f085cd016a170e29085c2802f005c06785e123f9179e3578ee08b9b0ac40a28e8885ef009402682f70df20e241e0931d22de12cc177832707222a8c2e68b7316b22e1405b82a1128517361108379155e0a843c3877912a22b5a17bcaa305ee08f42e68c2317be0a844a98c288b9b009417b823d0b9a013455782a10bce180c33c8b850fe6212c62f4679859202bc762857d1529179e0bc814f187e1c7462145cd85ee08f42f185cc85ef009417b8bab03b641ec5a48bc1257e034c49f42f7804a0bdc0ed8b67170a2e2c1d6c39710790cae288893106aa11d405787c110fa1f5a17bc02502f20134804832b0c063b1405782f707590cae2f38c230656304a2f3c14f050617e462143ad9282308a195c663128108ce5ef814f17d502d655c814f1589009602692a7004a02d45894025804a179c5d54025875a293c09a802506862f7c34b839b05420cac3538c291e9a1aa41198782875b00940e883ac8bc70de449687de875b47941d687f302ba178a2e1c6030a9108ce1bc877b04661c42012c04d004a170c55c45e783a228d22e1c1d113f516061418a948a9312f449b43ef874e1f841f781c6847f198c28a81c2809b013457141e78b5a0482026c04d03ce0e248638327047e0bbc79383bd955e0a5c34b839b077a20a43c2830302ba1fca1dec4a515b9079e026823f077a0cf431781e6877b01341c482a987460ee214bcaa305422aba11fc04d07121b4c11f82b5052e0974863857d0fe607d4193852502ba27ec5578acf15ba48cc1cd87e509a24ad448086cb10520aa423a85c30f0a411c38b920b0a921b1c01c875d0cf10d3e39e91290c450a5e317829703cf079c5428a95069e2aba17dcac508ae2b3a14bc04d047e0e8c1c486cd0556461c19c8917077a256c17d8523237e0a5c220436986d206540c18d6686d3360c0c08ea4852f0ce4155839f01821604940815306d2006406d423f809a08fc1c490c7052e0d122f1d2af14810a5e11f87f301ce0a5c3f083ef82e612f408d423f847e2a121a7c2870d2e0d3a1d6ca231482298c0fec22103f908fe0268297071227ec55192bf152a0a1c19a8a9515ba08841ce8ec909a2209c3a88669047e177c422429785f6039c3f98297072b467447c429785f6039c02683890d9a242414b434da11e)) (q (ReplayFast.packedGroup 6 0x90612089e686030ad4233807d0a66165c9458c4906720c9c43a81d311e21a542d884cd060223bc1c085610cd2075c4b78ee7104e1d0c40b8e27060d16c647881d706fe25bc4bb83c912f9165e233858b83a61e822b7c0ad01c9119e1c282b5067e15ba0bec6d30216119c0be852703ae27744df856513c105f6369810b02fa20547fd81d708b612944de446783ae267c233845b133515be863807c8acf426429381d7137e27742b2c697094a0b441d7456190164c52290c75708550ce61d083390a421c2a2acc32f0d8d148662487028847075c4c643678fe605b40b481db01ce0ea404983668483119c12040e188f22322056c22b01c2108c05e80ac81cb009408e811f01ca12f2174cfcf05d112be1ef840e85d3147c16682d9012e37f417484ae8a2710e408d41c7838e072c8768ec48a133b1402588d089830ea493381c680434264010899283f30ea411281f90716189c02a44bf8a6613948c68fd4850b230c2b38867050912b634883ae86cf244493240fd81ce03f4381420b86ce082a07ec38d0c064934341867d01fa177413e86530b621582064c0e70752467c3118279206a40cc2da80c88923024c48e448b8c2a06ea17bc1d314b10b8606187f484c718cc2d5865882b7024c014413d8522280206dc38d02b501f60ec807d05ee0b8409e8b4304c62d2c06d823f08aa2d0206dc07d03b20bdc170813d167e2d0c1d184551682023404c811d023e037c06084bd04b6122c59e833d22ba0ac406d448b80fa076417b82e1027a2cfc5a1826316962d1c9538b4d15d211545a083810a1212941e48827168a205c27087e888670cf40b782ef22ba0d6c06d426383b201f417b82e1027a116c5a1413da48a04f20a1c45b152104f609e843316d2050c131413d8f162d3c2998aeb06fe1a5c5b286a7099a04f45b5870307923f542708b62827b1e2c2858b6508e622ac299813d04c72d7c22a8b60827b0e34131813d16c511ce5b4843388b62d82170c07d03b20bdc17081d713450b8692282e085ef01f40e989ea85c3075c4d3407d85ee01f41708433153e18bc22d87dd1052411c3108529074614cc5e784cd0d2a027c1d786a5179213847e8443385ee01f425681d308b628da170c2f703b201f45d6845b174901f621982f700fa08fc54f8455153901f6245843305ee01f423992a7011a12441708af489230e74294822106fe124425f87dd104e20a43889047053e1a541d78455176641bc04c84e1023a047c841804b10a512fe5d888f7178512465df8bd10aca2ed2239c07d091610cc04692a705ee142c24887dd104e1d0c40b847315fa0e0c4ed86d90ed2177c334830715ed11ce17b8433254e023424887dd104e205c3a1837f09820dfc1ce87dd104e0884388829f1052411c28585290d2a0ebc25f85df08e62a82260c50b17a2276c36c85df0cd20c1c4534491873a2bd45df8bc304420dfc6ff8827102e1c444ed8769053e177c5de84738a3e41bc2a4408d811a038c08e407d8866122c17b81d900fa2e8c22a8ba480fb142c1ce852909222e943798829208e1c5c04c8ba9099a1a541d78ba706060f7c27084732106104420b932b0fc201f42e086690d4e2e5c3618f36891710cc17b848b047e074c5168455145d122e24592a705ee1304285839d03a628bc51c87dd0706209c3a188170db61b643b485df0cd228c4183894f145913060e98a32897f1f7441388170db62a9a256c1d3145d12463108ba489170bdc0ec81d3145510ce17b81d7130510a6099905c8787437c8f442f783b20bdc92283c2883b188446d43c38f160f4c3538ab30786115455885370a66098c38184e11fa90f4e34a84ac878714a43ee8829208e2adc34a83af156904f6301924d0cd204f21dec4bd023d0eee1e984a517c10ebe2858475098e0c0e37684be85f70cc477242f78a16076417d82f703a60c0c1dd83af073a0e342998263249a180c5258669027a29321ddc45b14a10c0e953845b13f90bde17d82f703b2074c285830314a60e0c3ee88270e86205c3af86db0db2292c2ef8669060e0ebe22a8a46860f147c8ca83df23aa13fc49d84ae86070c0c22a89f2860727fc3ee882f104e205c183850b07061b6c2ef88d3070a0e8c1ce830313d208843c8829f232a0c6e281924e860f0e8c1c285330b150c0e061860723a90bee0e989f485ef076417b830305f6074c979931d0f410bee17d830383a60c060eb848a85f7142c0eb87dd104e205c0e9897d12e20e0c36d83a30bbe1d7c4bb91d507be23448f642f783ae074c4ba42e188aa2bca165c69511490b260718853097a22720a1c0c30716181c0a142a7807e43b2131c38d0d0a4a343ed42598e0649fa121c6a1094a0b448b3424188b6277a11fc0c30c0e1564131423386f2070c1608242844f145c1bc80b703be1c3c40a881f0f0e1c6c78842018ce21b1c40388090f6a205c26041f78a3e1c620f0c60f0b9a12f20efc5ef016e200438741c9a1fe031a0c4c5df060105061d386d481ab36040c58e58804b02540478028801b009406a81c90019035600692a70281022e06a82d124d50036045800c82c3036c18d408b83a22ae2009cab910e22b8a006c025071e022c302800d0186004c0a189fa8027022c012800d04c618143db805103c2408a006c02501160e3c43b802505c22194012808b001a4c1c0098b671826) (ReplayFast.packedGroup 6 0x234063c09912b1014e28f857d0fe60d9c05682bd09f605b40b4825b034612f41f380c700a50af62be87f3015a13e40b6816903ed0906345882683c701f415e8c1082fb2c0c22a8b0082c70e2407f40fd81fa05f421140fd82fa03f40eb8241064a263c23a81e300fa04fc2b481630c2222f20b1c1d7131e01f418f845502c626f218fc1631375078e0be81d701fa0c9412080c903c6184418f41e382fa075c07e83250482032418f80fd02fa0c9494581e2864b076441a41e5899a0dfa0bec0fd02fa0794130cc3d08aa31320f2c1d902fa03f40f28261041601f422a8b2316f20e741108461044e313c9538c5084c3115460b41e5981e30cc58c80c91766082c5b780b517ce026419e816f0366382408f417d81fa142c0ec817d03ca0c9413043399dfe2052192c20b057a11544838b25254e3c1462b42bd96e230d43ee882708b6205c62287fb121d09860648bb508aa2efa0f2c529098e11d4138813f0ad2082c0f2845504c22554595426188aa118495389551651079609f81e516da0e743d741e5827e11d4263856906f6116c15e839d0fba209c41487430f8642d40f29047061e1b94249841f060619b433b803704c10af65bb92a716e90a065f792a717d909c6105807c82fb05f412141fd981a2f5c58581fd16bd090e6088455183105f612180c902fa04fc23a84c70a4e09c415e8c0d161a0a0419042bd81920af40be42af855e2c32138cb5f15d613bc5b04243819205f429387f303b605741218bd717b213bc57f417d8a4e01f40ed8ba50aca2e5a07ec50b03ae03f40be84cd131d09060eb84c7131d05f607e842302fa075c07e80c9048209c418fc98f08ea149c1d18325067a05bc177835b06de0c7c3488339027e15a44ef83af10de0d5219cc527136e26c43c683ae864b11d42938325027e15a44ef856513810c9629389ad0aca26c2138c1d903ae03244d789cd027e09c42b4424183b2075c0648523263a180c4d78241134e1dc4192827188ea0a3a120c5290752263c4e2856525ea05bc072417d83ae03f40be89e108b6275a0bec0fd04e203240eb81d90232263c23a83a3048205f40b780e50bbe276c40d87c5056e19d437242b7918e26c2130d08b0d3e0982138c0fd02860e2417780fd03c7075c2b3898e828707640eb811983c6272a07ec119028603f403e833904e20adc1dd8c630c562fea1ddc3bb0c562fc43e787dc87772cc462880b518010dfe1968918856f14a41bf84c7056d0dfe1ce837f0ff620547fd87dd11161bc21bfcc0708762cda15bc13f08ea15a415e8b2b17f20adc448434f867a027a19cc14301fa01f4291931d0c220ce41a78b2f189e2ffc05a8c60869f116c565433989a614a41ce8339099e1bcc413834f08b630144758b34869f2c944758bf2867311d415e83251d9212945fb4325827e209c3a187c3216a0c3c2498419015e3b0a15ec7dd128e209a0a1c0fd00fa050c15e8b8904e218ac5aa4301a3a2205215ec1430a5203f403e837b04e20c0426382bc86032e3c1e48b56857b04fc23a82bd0ad22e0215ec13f08ea15942b48b5c828703f498e861102862e1c22d8b78828714a415e82e90aca050c5bf42e982862d6a15ec143171909c607e807587460cf4177835b00e9046607e811900fa076454680c904e22c3c60b8c270fba209c40b88b3262909c60ec813f04e2307c1168c1884e31f7441388170ff62af2116c4c70ad9046607e81d90231058e150832d12a5046603e837b0a520464301822d20121f840b784f91d8a234405784bd07aa0ac4098813325d6070c3a087451ff61f14138839d0fba058c378427196c64aa45b2422d8232180c294807d0a4609c41168aff161a2c442b28b0e845b0abc3ee88270e8623ac5ee822d061e11d4057887d21690abe5ec8c19053f23ac90e42718a522d3c5b18b610aca2d9208cc52900fa046483d816f074e034c239839d083a1bcc41388291056411c3b582e904420af442e8271053e30ac60e8c25040a12b4192411980fa11cc08c882710561d0c3b5822d061e02bc08d80d3055e0ba658a845b16190abe475885d17c108b658788eb17b5046629483bb1d92153a064c50b019103f61b387f301ce05b40b4822c8193032407e811925e503f607e811903a60324142c1d911c503f615a811900fa032429980e705d20fbc35380fd06020abc14241178182025408b42e9823203240ec82e886031a9c25f81d907a50ba60e98a5108b62922116c4bd022d046615a807d0232082e07381c786ce04720a3c1bf1bb5046606492fc81cb072c28481c681c313347ea40c988ce0ad403e830103ea1fcc073919d023a485447c80e103a60322070c4c501c24632064c2b508ce01f418081f50a5215f427d80c9254e1fcc31d8385218e039c8ce811d11f20e840ae915b01ca1a5447e8327096604648ca82e90c9a4bbc13e8669040a051c52285611409051e1f284a482331a5435385290a6613947108119208e20a4370844f0b1904668b384c3089a297a072ca0f147e29d41bf842b0792209c53488171c4e4652064c2b508ce01f418081f5074223f411687f30afa13c427c80e7070a12cc863853301920d3c37f80e50232074c35389f90d2a0ce47108fb7089a299208cd18d24f612bc08c40e5841618ec8ce84e50d0a49ec04b82ed028e456c9ae80e511d10ce67af86491f95))) (q (q (ReplayFast.packedGroup 6 0x5c20bec0c303b905c6053813b02e205f498e850b0a4e01f42d180e70192280c1f78a39145e0e0451484a50aca209c5188743102e403436d86690bbe0c1a0bec13b014e01f4073811b044e030c064417182e205f409d82b5047e029c285857d01ce1fcc27884fb023a046c1f7815d0c764b6c057869500060df429384cd1f7a080440f82c11e1905f60b88fbd102a3fec6ff80a713d505c60b880a702764c744ff4171814e05f40b882b5027614cc38181e30436039c1f7827083c70e7494e417d856a04ec05386030a4608fc157817d0436039c2be811d023613ec1f7803f25b61a9c34a877d0686000c00482371e9905f6053813b056a08fc15785230c06149c11081d9058e0cac51d8a4b074e1f842e18173039613ec8ca417183b2294a09dc0a703a6085c09d83a322de09840b8813b04c2029c0e9807d074645bc29b817d03c50abe0ec8a06850b0764526427186861df434a927e84c3029c2d187f301ce0e54053928b0b46078c47d861903a6029c13089f3014e09c4180870e84e3074c22a8a6684c3074c50484551415089e0ec8a2a8437076450c420b81c647a4036811c82e301f40e980a702e2029c0f181d3073a082c94e8a5c84171154505822714cd05f61c383a307720c9c0be41e383a6298422a82f682fb05f422a8f1d14cd05f678e8a5c82e3286c22a8a1c8277029c0e98284814f00144328271027600140b89321014e2a4c1ce862f0a521a9c26784a310521e144498aad04be3dc209dc00502e24c84053813b073a0e6c174413b8d2a00140b8932106f6029c04c850b01de39bc41388290e861c5c08e811f015e030c05f80bb038604ec09980af0d4e1334002838702f218bc12d81b50366138419382af0d8e3cec33482c50746072c27886eb049e3b3c7948d6f0eee3b82053c005041600140b88099023a047c05d80bf018602bc0ec80a704b60014990838701320e8c07183b904360c9c15782610ce6134c0f1886b02f90abe266893115821a5422a86dd18a105c6002820b000a026408f80c302e1029e002820b000a026408f82e1014e05c600280bb017e02bc0ec809902e2096c15787411ff6245422a889a82e302bc0ec8099000a05c415787411ff6245422a82be855f0dec285830f03860ae409982ae85a71a5444942bf96c237fc60c42b9982e1154607421b89c2086a15bc5510aa643a2159ce07104d0076264801c854b147c2a441df8702077a14fc50f08c50a262968900850318d414442438a2248ea11ac52d1fcd085e10b82668467076c3c5422d80fa2d22111c6cd0445082e432807c83fb24842e5841683ef0de45c48235180106f624581bc82cb0264245816483470e043878769176505ae09f822c82c705ac2e6415b816e265a0a8c32123de0a92002c15102b60e8c002844520a6042a0a8c15b000a0a3a0a1c2a106524352002c1d702b600144c48455131503f637c81628147075c0ec89ae800b075c0ad897f02b6142c07e8005019205441d1931d0146050c266869503ca40ec36e8815103a207c7fd87650e3639bc1a9898502de402407284fb0bbe08cc057907e8287056c07e80c900fa133434a83df09c2050c10585ff0d1243ac2ae8fd50ca242a2051c3a30a3e26dc0d1816f20120cf427c84fb0145068e26681a31382129419688290e2e3b94334820a8347270414f89aa8147138483f81bb01460f0a0a8c151019203f40ad80050a6614dc0ec89af139a1c0c34a867109c2050c7ea8fd30bfe43aa0a8c00501fa056c301814389c20542002c00502b61172051c1bb09520512002c0a3074614cc1a781d7000a056c4de845b137d03862dc91928147056c0a140058a160bc407e851f02b603240ec81d702320e8c1ef84e1056e0dec00291c301c2090c05181fd20c2110c05791ed038613e421440a3a0de0e8c8e1851f0d9a0e241df836d0dbe110c98691ed014613e40fb40e1874603f427083df0a3e14cc8c784a709f2068c0e540058192056c17881d701fa13841ef81d902320e8c299820b0486038400286fe81c30bc435386a101c1001607e906f02b613840ec81d702320e8c36683890cf61a04002836d04560244490424385660b4c82e420b89c20f7c28f918f10c2129a0fed22b0e81068e0d0809e828b211c0a281b682b703f40d1828103fa056c0ec820b00fa090c5f48b0711320e74113420b83b62fa40bec45517e5056e0fe8281034603f4105815b057205f438788151ff637fc22a8b5282b703f40d1828103fa082c03e81d9057e056c55842bf857a2d42113c221044d0a060d180fd03fa0a040ec82bf0487056c12142bf980e2fa45ee92a708c23012140c1fd034603f40ec820b05020ae683d87e102de037c2e685e10052024c157c4e103690a0603e850b05021334157845517f24a9c2308bf6855f0dec4558aff169e39bc05b8221104e1c443a181c3057e0ae43a8428197ae0a0422d8be482b741ec3f0816f067a037c2e6815b0c5107f60d181fd0a52082c03e82af058e0c7c22a8b24863f088422a8b7a855f2c6c21d8b7083fb068c07e81d9094a20a438b820b00fa0a840fe83a3065a133486a8ee502ba19a48f481cb01c6037c27c84f10bc2138425541fd80fa0bc40fe8455055e2d8215ec2411bfd078634a8ff08393147c804907b0fc205bc27d80df03c217340e480290bc2024c96341a381fa) (ReplayFast.packedGroup 6 0x2902194c00514f10c96002899c86430014584431f800a2cea187c005164d0c060028b1c85ef001458942e9800a22ba170c00513f50b1e0028adc858b001454a42c3800a2a12160c00515c90afe0028ad6857b001456242b5800a2b8a157c00513210a0e002846884ff001462d426f800a2fd2130c005159d08f60028b8a83ef00145be41e9800a2d9a0f2c00514c507260028bc0816702cc60a41c180f601b420941a989ba06420d1c0a102264ada0bec00503a2099a01ec005186205f401e856b14a500f60028c1f186214c417e868f16d6309c2888137185a1884296839d0a9a00f4411808b083230541ea8be30efe03041e5417d800a307c618851b0a323054613803d185905c62c287cc807b0014213852d186214c417e803d16d6099c1ce862101162f8c1d381cb02ba1a543ad8efc807b00146188531007a309c3f18be305fa2dac1cc852d0c7e307a0b5c6cf0da207a207fc3591c0103de019857701ed035e00280171852001407f8bdf001a2eac1cd80d681ff00140068bab03b62d9c1ce80d7800a4a746184053800a481200ec2fd16d9006e9089001094a2d4a00bc00502d6005c00d800d179a31ac1999021102a20843c087990fbe2e2c0ed87f31806029c3c9401b802e05ac00e801b0fc60bf40298333072618bc267826f03ca09fa029c3930569007617e87e3003a055c199839306e60b0414187df0f2a03fc60382c317f5007617e87e3072614c45cd8b4717a20cbc1418517076200f44534017800a0074006816b06e608c4077870300a60ccc0b8825d03b61fcc073857d06ce029c353816902da38b408a84f909e2368c7d284bd00ae06a40d08fd51cfa132401780850e421cbc06b809d0382005c962817d02322ff20b8c0050b0217e2029c005001a08c45e983971cde215447b882f178e2edc3cc81c900a608f43ef822c803b05ac0b8801d052217e200ec7e302ae17e41cb828305fa14b400e929d170e006c0fb41718fc605ac0b8863502ae08dc17e81a30e021ffa0b8c2fd0fc60dcc0ab826100360abc0b8885505062d12130c373173e09845a541a3872e0dcc0d182af969a2e84130c28310a1068e94d81a2847f213c81041d380ee48a20b5c261047e074c0028397055e0af463587e305fa301c0b58b8e857b001415783330c6a1c041cb90210a2e20544248ffb05164a2462987e305fa45ec16042af800a0ccc1b88635072e1a542fc8e6f0516209c41488170e2e0abc15e8b3b10ca2e4a15ec52d003a1c0417e917b17110abe33886d70c8a1b120e9c00504c208fc31a870103a62be443288890459074e130823f072e074c3f182fd055d074e31a8701072e14b415e87ff22f6074a15ec3971cde209c40b885514ee1ffc8bd8bb2847f098411f82b9000a0af46358b33204220547fd8865113e2e2a15ec005072e4a7457242b9800a2a8a11fc26105720af411f837517a214c417e803d168e2efc5e28f130fb908fe298803d047e2bf442a8af6847f14c401e83970a5a08fc0e9885515410af63808bd5179e21548bd8bc88573098415c8333057a2cdc28b87e30a620bf4583803d1c820b0215ec3970a5a17e4737801d10521e143f1853105fa00f4576825f16090ae63f188650a620ae415f90cf01e6141c19982c1057a315c7208bf285832e0c5c785cf16ad0afe26284df06660afc62b8b7b17e6145c72042bf8a5e0af45c188951fd50af6297833306e20e5c3ee8827105220bc40b87850f3240841d9825f180d0ae63f183970a5a17e4737801d104e20a440b87850ad6141c28c903b1802097c5c442af855e2e6a15acb9b179e0abe0b58b46850b0c4408f427f872e2fcc0b58b7a84df1a9c45283411f410986002800d046f14742b54227800a006c00641e5a00220bc3cc865a83b3076456d8671154107663378673154d075e0028ab883a72f0c5dd8fdb179505f600280a718ca302c264852d100905c61bb8855200e0cbc5cc416b851609ba09dc4c921260a7a08cd22d0db103fe196929481930f1423e40c5800a2aba053c0052465028e34a8d4c80fb18743108c5c8043306c002c1d903a6008400280a3027601f405380c902e2039c51983ef0c560982053c0a3000a074c142407d800a074c03e80a7004208dc51040a783a605c4051c00503a623ca002c533000a03fc08c822501460e1c26c8f271bbe0e8426080e9014e235c3128255018a381412d88d10395029e0028119044a028c26c84c103ae029c4c780210706142c2fd85df0db620547fd84a5137611544de40a38232029c00280ff02d6028c13f883482d7029c08c80ff000a075c4c78021056a05ac0f289c720f6058c41a80eb0c0e160a08cc1d7014e00144c7802102fa0e1c177807d0fee4a7207fc00500421b4c29980ff257a075c053811881ff00140be838700fa075c053898f00421b4c29986ff01fe089a0bec1d7014e263c010807d057a269a010c02102fa074c0b889f8850b05c4142417d83a623bc97983a322de162a010c1d7014e00140be802125661be44ca4021814e00820bec0a725f9032609d817d0191090620e824084e31fcc2be84fd110223fa130c0a702e228fa0a2c8a9028909065b4861b16c108de12087dd14c107960ec81e525e9089e0f2898484370d141e0421786b64c420f1c923026a23720eec60b0f6d05c60b880a713fa116c4fa417183a6)) (q (ReplayFast.packedGroup 6 0xcc642991d6863713d48f9430d89ea476a17ac1cf04cd0b46271819c85930e0c28b86710231080619a8200849b1474126409f8dfe027c3f783be853b1bfc244427386fa08be0e88328843707440f241e19ede190c7b340138e0a004c7b9419d8a8a438c29f41518672405a0a4c6471ee104e6244821a802b246c33080df01a6200c947801b05fa14c431a862f029209cc00a81730e6200940f082670c260674565861d073a04e42a1821d1b3e3f94283815103161ebc2af41398036200c0a482730c6a4a3c00a81730cc2037c39881e104ce034c48d82fd0c5e00940ce8acb0c3a038c1d1829d045e047c0fa85f702720edc186831706da11246a141398c2603542af83350272396a14ec6350aa6156c2e591930513090c20941e18cc2037c01280e31006146c3ff82c9097a0f84214843d2326108426a8412833b115c3ee88271056205c3b5885d16321d7c590401585fa18d4317891b251e057400d80150ffe0a24353861f03c20a7200ac19d04e6052448d928f02ba006c00a8289053a115c11b8ac0853b115c5614289959624ac56640158cc2037c1d1928f0c760054071817705fa18d4317801b0a62146c30e812b0d4e0e8c14482d106360a746768d43050e225a168c385076e233c43f8e5a85131a9c1d18289203e0c6c1c283b7119e1a547d042898d4e1a546a1419d84e60bf40a4891b00364a3c35386350c5e1984069815d033a187c4fc86950d3227a2139c66101be038c947816904b612442718245a106090e025811e833b1a9c5658acd099218746ff8695105220ac7e890470ed6138c11a885d1419052617e86350c5e246c33080df01c64a3c0ae88030746006c298838707720c9c0ce856b0a7e0c3426282450186047c1218025012a100c204840d0a0605cc092843f06da0d1404b92ef0cd2052430e82730ea22982139c6a713f21a54139414982920e743a8852f11263c5a139cfc11bca3dc47ef8f2907da11b20a4c75118ae31340a48bf2848b0e8c1c3928f0cc2038c1dc856b061a47c4298853f2566246c06f842504860c442fb8173203e0d1400387890eea0bb2121c11f004a102480f84e90f11067695982fd0c6a18bc48d866101be200c947801b0a3614ec0ce80990902009404a826702e61a9c122824305fe10dc09090a88487095c0c88242848b18741fa8c350c3e0fd4561424385ea135c268845718990676959853b0a3613dc1d183870772246c33080e3251e0bf408f8311017e17dc095816902e60db4841834504920914987878e82a318d4309862f099e06746318c47166e05445e8419d911e3f9200dc91b05fa006c0ce828908ae2dc20cec2fd04e5006e198819d003a0b44947815d00360bf409b824286630bf41448b82833b0bf40ce827385122dea0cec01d05a24a3c0ae801b05fa0674121c6c91441067630d82d10706143c41c84c5003a1984069928f02ba1d7c33788151036207c3d9873f0f8a1c6c1218495092e070c27684eb015e114c20d833104e6067402e91188837198406f928f05fa2d5c0b98025023d0b4600e880305fa2e3c144c2d1003a200c947815d05fa1304168801d05124a3a168c01d251e0bf45bc861b05a20e6c5aa81730836115c5b7441b85fa200c5c486610592210c3cd42d185fa00744018b8916f2400422b882716de205c41c901713b62bb42ef80c3087e102408f401d80360bf400e891b143e07445b1401d803a0b4417e801b03a22882168c2d1003a006c17e81d114390b4600e853105a20a240e542d183a20e9c17e852b08ea006c1338839251224d426288290a22411c181401d803a14c41d381cb05fa2d945b0828982ba08de34a823505a240b200ec2fd169e006c50c84d716ca11d4144401b8a6222d400d82fd003a2dc430d82fd0fc62d4425f926b104e205c2b5851d0ebe2dda00dc4bf0fc60bf4286801b16a614bc20d8b5708ea08dc455884c846f1f8c5ab928f100605743648b5c80370bf422b8b7b05fa115c25f84c316c20e6c3f1801b104e205c3b982371701130e947880302ba2dec260c6c9170112fe17e8531116a1a3c5b7845716f10806296869509a2080217dc66f0a1e481a0a4c697073619bc17d8e8f0292201a259c4d10fb110a62a89268883b06ac8ab4325901a3c8c20e83250bda10a2257c2b5057a115c13044ad9c96062c6ba44a98d4e361a1fac4d107e9035606a8195031a3562251c48b055d124e226842a88e30e2c1b686650d2602fc238448b83aa075a239c6470c8219247eb447186b6488a237c81104331f4c20c40198d9a0e348c383a70a6214742b1855b0baa176c351930924f61414807847d115a006410c4005800a2e4214bc005052d004e002801288d700142c0400d800a0032133c00504cd11a6002866288cf00143ac43d7800a0f5a231c0052271118600292c488bb00148e9445b800a478a02fc00500bd11560028af088870014511443b800a2e4a215c00508d510a600289e488470014625441f800a30da20ec00513a1106600284da87cf001423843e5800a11ba1e4c00516b10f160028bde8787001453543bb800a308a1d9c00518c90ec60028b32875f00146294395800a30a21c9c00518d50dfe0028a4e86fb00146184379800a304a1b9c00515f10dc60028bb686df001451a4355800a2f1a1a7c00517550cce0028bd2865b0014538432b800a) (ReplayFast.packedGroup 6 0x9542ca819b0a0a197c094868d05b606cc1338055091d066e27f842502620b8c0cd42d5801a215c09582e681970d8c114901e81770a5405d849f023e0a1c1c780c301950aee00f8222852f0a2c547845715210a5614390cf001902ee143838f0dd61b9c811800d0a72047c05d80cb0932088a13cc00d0df6151212fc4d1187907e632481f884b30744612422b866e2aea10fcd770316393210acac7154a05b428a837b03861d143e281d1120a30aa0fcc63d1e91004e006801283e30a1c28e801280030a0c23387b90002454a03ac0750875077e09a813715ed076e72a8def07ae395a0e3ce5d031636120bad229247e0fe20a1c6950845039e4c6899510aa261a036c0a704b101561df89ee80a70a5445d402785fa001407387f302ba009c02980a70d4e0e24036814311420d9c27280550c464c640ba83cd05760e0c3de83c282eb3cdc7108f5f243e3eda0a1c0e7023a01b419382fd000a009c029838901ce0ad405385a30752073427c87f306ce456c8ce88f924e60f7c262841b0e4d01b617e802700a60ea41dc835d0749009e07381c701ce1fcc013863b00d9009e17e8005056a050c0fc800d01ce0ea40e6852507de099c0ba81f103a200f41bc82f70e1e077c40a821f06a63fec77d802682eb039c1f7826703a20bf400282b501ce0fbc133814303f205d4006803d072a0de417b821508ba076a10ac2fd001a00f400282b501ce0fbc1bc814303f20bdc2f783770a2e0e0409990310385076e17586690996063c78d414385fa075c10a80e702860fbc0be4143842a1fcc0ae82fd03b6050a10ac2fd01ad076e17e81790fe605740ed814386de0dfc19581430659076e0e882d5069d01b6036811c82eb039c0ba876f068d05d607387f305fa001415a83a903b60fbc1898349114607e4484406d8fe601b41b382fd000a0ad4006870308ba230c1fc821502ea0d1c053927e842b1fcc07380ef0752097404e919d045609e418783131f4a386c7c585a50429091e1db842d1b8d004e369838900260aba08cc3830cde046211ec6d30711089673d8e7d0d5e39aa0fbc4f30a7904fe4368266818f031c1b7813f0785031e09a80c683e719247ee41eb8ca60ad203cc0050dd101568cf9129082a44a41898079034a07cc03782472526498c412805505fa103c002800d056a194c289910680eb19c4810881b0e2e01d422184b3047901d60f59021102a3fec0fb8075079107de24181f683d7408440a8ffb022e39bc11e4187a566107c22292450572061c11284d9018a0e6c94e8389058218d496184ae830f4acc20f84450a5a0e8c92282b906f60e1c162839d2642031414b86a1094a209c41487110f0a0ee43538327253a097c0f58389030e3dc2214c0a7084704340888d78883f491400692b30dfe219499086350712145c062841f0589108671d80fe883f1d3c15c441b8cd23c621e2c695131d0ec637e884084e309c455243a5874223f21c0c46906f10dde1bb838105ed0e261c482b505824a9c245438985820db600682ae815702ac1b643738756005a16ac3c505aa0e521b8c3a7230e072c0b9888c86ab00240a4c63902910ca642083a103f604e217cc1811ab10b5e0aa82d705f10c862aa9346863b037476c42718ce219cc63341fb85fa014a0b2c4e30fea02640b2811c80a7014c13883a103f64a8c187c7f3224e228a184c3730e1e0dc2150c00d058109c617e8270853b3d8431c8f62850f1474006427184e2014c0fdc0e703f6168c1f7890883f70e9407391e90626228a021c1fb21fe010c08f427184e2431c1ae802684e30f041d290c706b60c7413b83ef04e1014e02982b484e30bf4138427f84fe0a1c5448ac8850f17ac2f48a8084ff2b1c54385ef15cd09c68638389070e09fc13880090d2a0b1a13fc64d0c2509c616082c30bde0af2137c42f0462460a134c037085e040c8458231a3b20f9a102c5d1220e18ca0f4c18b030238e20e4cd5d02f635a20b6c135154905464f18e7a822f0e5c1ce81e8818f04dc1aa409f839e0ca2010c48708dd004e31a8746800b014c006863500420014317801280430084161809f10ca02b60e882e0813f014c0eb402180a6039c3f980c70042027c1e2845706f202b408b8174813f054404f40c781ce027c0e89017102a3fec94481e5075e41ec252826e813f014c006837d0c6a1c2404f88890875027e00680530fe609fc1c9815d046e0ecc04f816d018e115c211409f801a09ca029c00d058218d404f862f000a014c00686ff1ee60a1c162409f83920e8c0068635013d072602982310392405c40a8ffb0fca0312029c3a3001a18d4210829d083e106c138857d0fe60c8418783b106e614940ae861b00a60a841c182690612087c10288a2883f18d400683a3083e115404fc0e7013e1fca210c00d0c6a097420d841f07620e7437f821d253a0dca20fc00d11e907260e4830e883718d436986ff256618d4317800508360c3c22a87dd104e205c4ed86471ee5106e0e49017102a3fec3ee87e50791072620d81c904dd106e96a83ae8393405c40f871b0a2e0e0c20d81f703ea1fcc0ed81c902e6079409a856f038602dc20f441b875e405c40a8ffb24210fd60aa83491cad0fb62268db309250f862798752877f0cdc45842ab85da0aac1a343b79efa10bc6e542e5868e0b9219cc1d103ad01ee1fe807b2105)))) (q (q (q (ReplayFast.packedGroup 6 0x3b6431a81e90c863b8c76d8481006a36c475e91830d560b3c14f403784ca3b640d784031daa16742048ed30106000c76884e3090236c401b849d0d3a07a435e9218835f3b4404184e3035e35ac6fc80f9023a4c120d7c2651db235ac04184dd09c606bc209810d032a259c08f86b70d7a46847708edf1db6190c900865313f9037606e8edd0896119a0d7c2651db2020c27183fb03a63b4c06e8edd053a00cc0a9c59b0e65020e0418ed3035e3b542018d6b0066099476c857702a61fb43f8904b0646466c15281790cfd0a9623f84e48547060413341eb8b36074c76e415382a606bc76a82651db2020c769857703a603749788edc82a706bc76a84031ad637e407c8152835f020c769826507d6104c0018ed90b3a0b1c0d78db1230612743ce863503d218c401a8ebd22561aac34d8ee0835f020c13283eb0826000c01f848102260abc87681870915020e04184091ad60fec13284e523121284133818b1c79020e2048d6b07f63b5402e82651db216740bc84e103d606bc71e810d005e0abc041811f064646843f88edb0ae6190c2e241eb9db23b4435b86bd1dc63b8476f9201226603740f5429f8bce3b7a132c265081a35aa14ec427032a099a14bc10d010909a6825908a84cb0a5c6d8810308023b542038ed3085e0994134908f0b963b742cc844b0e720a6e852842a84d30a5c6d884071da609942b8858504d23b6c31c90331db90a5e2008ed5052e13742718265080e3b4c086829b0302062c740911d1c790a6e019805d0106099c3918725084e412c3dd908b085615c4225834c852f09942008ed5080e3b4c019805d00fe0ad408682af023a0a3414b80830e461c8482590892182115c225908b24623b72132c4011daa101c769810d04c90a5e2d085a91dba00d475e42658c6a0a1c14b8edb0b42099214bc635050e3b6c3258edd08960f94852873885270ff4769428d9ad6047408f818b030238f430a8e80803b00740ea8998803b05f4180801d158e089c0ab8b211632215458d401d851a07441338301105e1e6400e832f0fc62c0200ec3ab06ea45cc00e428da5122c5a115c1370275076e31082a2836346fc6fb8440835719a40ec8385043a05dc9ae92f6827704ec3b4419188b6075a082c00d04e607443f085170886079413387dd05660a92078c0410e01036622b899281a316cc0f640b38f760a0a04ec22b00160694947409381f63882005c1ab0362069411580930a62072c1d487e3116a002c04e829703aa264c3478305131626544c68985091a0d4204ec00b03aa069411581ab0362024c29888b50a62072c1c88327105a1a3c4c48995131a14542bf400b835606c40d2822b012614c40e583a923ae01ac14e829f01da027445a90cd0fc646641b1835901b203fc129829305b6002c0688abb130e0a34546400b916a18d4347830510820644326865100162ad407881050166269c4e2866f037e188473940f1822200f44d389c50cde18846f1400b81e236dc6de8dad1b4e002c6dd40f1837e3924723810704dd036614f81a50456475c0d581b1012614c445a90cd0fc6072c1d4835906c201ac4c080d10d1e0c141a081db05da03c406c8f2b056d076e81b8e8b02ea0a3c1e9829b03b612dc74d40d183960ea406882411c9a06fc6e0429f835606c40d2822b012614c40e583a924c2475a14ec22b0fc63a0a049c53103960d848eb809310a60f84098429386c60d64210422b84560cf4251822b067a0cec06b4147828e39aa115c29303ae02641154293834a061c19f82c305720a7415780b1053e0e2414980a723d21a9c153c2591b850a7e06282c9058d0a7600682c10a2e0cfc15c8671030e0b0c0629315102a3fec25282c684570eac25141f9873a08aa040c4c9010101860fc806083d346a418e41c983d2072200cc01900250a562ef8324816702cc01e42878066118a12cc113054d007600e800482e3192c0b842559cfe003201ec03d1399005600a8004849b0934009401b80360012127c1f1261108f62968302845714ac31f422388d60b0a10acf470c863d120eec7070e0618d411e41db9d2a0a6c25c8f5883372214282408181020a7c337850f06961f14717413d91be04f20a9c11d055d04fe239829d0c7a190c7b44115a20a485205dc1b5027d02a6052842501520452020c0bb0132003440182950082003405d8819071e1b3404a840d004e18bc0ed853102a6066c0fc41db8c5e14c40a98061033701541b883d082a709641a440619f2a19047a2404183ba088c1338295098a0104334800d10320034013880304560744615875116d101060068287219e0a1c1c786eb0dce093c0ee80bb001a14e40308041035a054c98182ba80c300341c782870dce14e412780bb03ba1bac30488d900c220643668255012a138c2018267033608ac10a81db04b30dc41a341db81de076c72b8e53022609bc6d4421584ce08ac0cd80ef042a0d241fa826f1ca5095620680ba849f003426e82948447026405d41dd8176003469f840903b9032e054811a8177032c14380bb082e24940068819044616bc2e5422381761044065c11d001a1374065419b826e0962065c0bb03ba0034143838f0d9a200c29880df01c6047c2a18311017e1cc406582d506c207140cd86eb049e088c09482ed04aa138c1a142558366099c3be848e83370a1c1c786cd0dbe) (ReplayFast.packedGroup 6 0x3b8c02b8013006e3b542d784452326047201bc02d1dae01c477086b11dbe3b8c0178ed900ae004c6b5803722d23b742258a6080e33b8c0098d6b00e23b5401b8267084e00bc76c805700fe16248af86350c9e040c76e87ab089602ca03fc013005a1042038c02f1db2015c0098d6b005a3b5c1fe8ed300e23b7c8988485043101c601791e11db100be0168ed70d763b7c35a8ee10d823b4403890731d0216e432e85c100ae004c6b58417228a38f40178123010e1c8439d917102cd01c601685c100261052032c1c12181008682d8ee0802700840168ed700ca01c4009840b1db200b476b86bb0d6a3b7c8c88ee080e300840168ed703323b42010c01308163b64016807f1dad004e0168ed70026101476c86bb1dbe3b8c35a8ee10d823b4402b8ed320e63a040108e3d05ba040404e80710aae38fc20e84b104f20ed41a290eb03f6154c0c2929704ce4ca4093402182fe0082009ced300ae00b476b8ed5081e02140418edd08960fc43d4904b00263b7c35893431dc23b8c0f38eda80273b54016840f010a015c0418edd08960fc43d687d50f561eec769858700263b4404e80d10c6a18e483a8ee31db6156c36f860d084e10ac077810a81a30a0c1f2842f053a41f2009c58700ae00b476b81990d7210647708ee308fe19748b086870dee004a041ced5005a103c0428ed300ae3b5c89b8edb01063b7c35f86b126863b44770879d0ec2422485e8ebc810700b4041840e810b00b476b85a50b4216a47708edd1d7a1d8476886bf1dbe020e8b48ee280cb063c71e4057805a3b5c26880651db2015c03fc6b50d761b047708edf1da202748d28ebd2402099c213800301c23b5403480dc80cb00b476b84d10992019404184050816000c76a84b5096e3b8474085ad00fe0f0c133851f01ea3b4435f8edf2402021203fc099055e041c2518db1030e0962032c02d1dae0684068807f1d0212dc76a840500c901fe2d6802d1dae01fc6b581a5033e102c76883e10a8a1afc9108edf0f4e1bdc83a41a1805a3b5c26881799072099a041c057005a3b5c26884c901060f0c13383df0a3e03442d681791d0203d476886bf23c23b7a0bcc083005a3b5c2688267084e13241e183df1da635ac01983d90f4a1ca402c808681eb41c418b8477094d03460168ed71dc247e425a8e81107e3b52041c0571ad600b401b8ed50b5e020c8fc88371d01020e02b8065810635aa02bcd6b005a3b5c26884c91db21ad435d86c11dc23b7c76891a51d7a016c032826713ee015c1ef8ed280cb00b476b80d11d0212dc76a85b91db21aec77186c11dbe48047688755234a3b74178833b1d7a166c08080651db6083c2b9863707b9034676c802d1dae03442dc8ed5006e35ac04e81ae810b00b476b84b71d020214068ced9005a3b5c35d86c11dbe41c4768408584ce3b74016840b089607942a2830d03ce4832041c0371daa0a4c03f8e8100b205e40168ed70066478476f810d228e44c203fc03720b63b5201bc179005a3b5c01b8e81096e034402e83eb00fe00b420a8545021a040c84f8088806f05e40168ed7006e0684768810d0112020c35f8ede806f021402e81791c7a00bc04387210c6203d401b86a681eb01740bc8e3d005e021c3909089010a01fc0168ed71d0206e425b80f507e63af4226913f1bf1020e042802d00fe232c0418ed303da1c843189275006f0bc418c8036835f1b0476840d1810a020c769805d00fe05e40688ed11dc60fac0168ed7082a162408187ad0faa106435f847f00263b7a081c3f707e616842d4844d1dba3af46fc864f22110346771808501063b4c02e817901a23b7c08181af001a118419f81dc838342941f241af821a0aba081c02d1dae11fc1f184190fa242241fb859d0b4216a476c8edd1d7a193c89140d1805a3b5c2c9801308fe10643e8908907ee16742d08ed922d23b72009c01320a102160418ed31dc200b476b81790d6a3b6425a914d0f5a1f5420c847f0d623b7c2c387ab0f763b8c22280ef0fea012c1f49169084e3b74225842a81070fac03f802d229d015e019857707b6099c391842704d100de8958ebc805b06bc6b5808309ba099476c80370c863b6c02b8413234236c40168ee31daa167408681e90c6a15e46fc91211dc216dc2d38ebc80af06bc6b5808304ca3b6401b81e909c60fec0e98ed31bf20834213826703023a040e09228806f06bc6b582651db200dc6fc80f900ae0f5c76a83fb1da615dc019919f1ad6099476c8ebd0b3e152a01bc1af1ad6020c27182651db200dc75e80851daa0fec8d181eb1da63a0401982a3084e1cca042c0d11b6200dc75e81af1ad6020c26e82651db20fac02e841323423b6c2b986b30109034601b8ebd035e35ac1328ed9020609bc76983fb1daa3a34042c0351db900de0d78d6b04ca3b642cf805b006e36c4081802d093a0214769872506460fec3dd87f11daa0f9c2e28e8d086215d42d38edd1db63b7c77085d101a100de0d78d6b00b6099476c859f006e3b541fd8ed30aee00cc2e287f106460a5a01bc0a1035e09946b58ed90b3e00dc04184dd09c60fac20991a11db615cc2e287eb0fe218c41919163225609741788347053e03bc1468088853f03b4039928e835f020c27182651db2102420180031da63b542ce81af093a0a762408db0835f020c00184031daa102476984e304ca)) (q (ReplayFast.packedGroup 6 0x3164c98079132902de1e2819a816b1b443669276816718f47b940a7873e3fe4177406f85fe48d2018c2630ca90036018876e80174664461806e800b002c00280b3055e003401380c5058a098415c82c7016a0b0a005c0050016061c05b4005801602cc157800d0542145c1c18005004e49147fb832705d2031417082c504c2029c1cc86210dde3a3c4138829057e1d0c40b8785201a276c334857b0cd6177c06382c72416081c18385c5057a1fb42f287e6818f02cc157800d0016009c16280c507323fdc193924505c21b2c163406d885a10c46e9400b81660abc00682a10322009c16281d7018a031c28b874f057201b4005811d04c2038c3a484830202209c1428817029a0d4415f406d801a0644059836d00d9031e19c82e0808b011412140b7801a0e8c1a2902a816702dc00680b2816f122c0e782e1030e0444006810701f6029c35382a71c1d02ce353842881631a9c0a140ad832e21a204fc29b218101fe03f807913260abc37e8989078a1a9c04f827b019a056c6f5409f931e14b4157852104f625fa03fc2af00f2264c37e898904f600b44bf80cd016e20cc4c740799312115c1c18f21102a3fec157928f02ba263c25289bd03ea05bc4d8820104cd00b638a928e804310342a2400d801a0abc01681cf01ba0cf4177835b09ce0034157802d039e03740b7833d05de085c8ae85bb0d4641ec03f816301d603a40a28021029606ca016c4a3001b009c0168117001a1c0c03c81eb000a0ad404f81d10729027e22e800d03a239bc365837d104e170440b895680f300b40f5807906fd00b601383a70fc200b421980dc805b009c00681f5005a027c19382b905820384163409f804e00340fa802d0fc20e9c81583b906b60a8404f83ef01be079c0b0409f8a2e02b44138817013d02b61ce92bf0fba1bc434a83ae813f40ec184407980f20ad4374822704e6145c1c1802700fe074407a810504ce110c3ee801f002211e40b988270282477c3a1881709f604cc0e1818913b501fe03f82b5000a02ca03fc0ad00fe027c36980c6815b027c03f81f5070602b4078407f80fe08cc92284a280ff027c28b816f0da618d41d380b1030e4024177833d22ba14941ad83c1233e185c230900d102a035c157810b022201fc7ab8e99084e12ec03387d701ca194422384671ec9035e01384e68163035c251409f83da03bc25180b101fa0c7c0c3809e81fb03bc25180fd263a0bd2058c0b101de128c0fa83a722de0e4c1d98931066507b61578227004e0ecc21d839d0a2207b40fa839310760cca0f6c22706fa08bc0f5c23301ad07a637b81e904a9036e27184dd098a037406d81ed03e627dc133802703d622ac7378827105220bc40b90470f321d7c11a8a53144e29140ae832f05ce1f7c1ac83630ffa28520f9c26701ba29a45268a750cde1d7c40d81eb0e2e28fc4a4855883db089c06d41eb874e1f841f782e701be079e0b980250779036e27184dd01ba0a3c0f584e304ce1bdc06d81e683d707ac06e828f0d2a14b429881ed14a61d7c40a8ffb0f6a1bc411a8391241d07b606e828f10aa24a20f5c0dd128a292a0f3c4e304ce137426281e70dee07a6301831b241a101c32c41e781ba079c5258a6f047e28c20f3c0dd08ea079c5158a5303c615a20f3c855075a28e2063c46109ca0c54063419b852a184c00440ab8156066a0f2c02700362a5a0eec0d51b0218540c08ea2839b1fe47cb41c19af6062c7294195838206540c68d52838335cc0c58e4480b7016c89241b99abe05ec6a9401d803a2c2a0d7c16d04e239b20d6c1131c31069632b81d3082506160c2803c83430aac1a4419f88623eca0cccab5156e24c454d41858bde29fa055c0ab0a0905fe0f1815511663972045cbe1048230940458c2a82cf467431d80ce827b0edc2188246827730d4619813b1875049e4998a0f141a144423a823c824736740c0818b1d6e39d4942935c821f049408a41038206062c0bd8d6482070be471b41018446075a07ac1d5055e03d40ea82af03a20dcc0f240f58466086a078c37f072a08ac1dd40e18ce207ba063c617018e055473440dd84ce03741e382e081bb0b8494780d385c2024406980151105034e069815d0a62200c3478a670d92297a069c09105c2057400a85310d1e117c068c23712ed02ce3a382ae812302cc4c98fff056a29cc298880314f602444a540b3856a14c415a894b01660ad413380d1154a07d45218697070a3b2c262894d14f619bc78c83270551034615a80b3129a29ec81088151ff60ad417e8a731bfe2892059c26701a2284c06180b281a329440138a25056a14c41ba80d1072e088453287dd0c42076c413882b105e034c388876b0f320734136908d074e0bcc52140b3804e289415a82670ffe034408d80d314ca076c05940d1856a099c3ff8027144a03c446f40b381e2284a048c7cb0569021e32381f2810b237c09e8a188107112c2268e1680ff0af422c826080eb043c323828680e31684225864100c901660e781d513e1015e55a866f157900de958838706c62332017c92f049900b603a822c804306b424d8090802700840098d6b005a3b5c0cb802e8043004c6b5802d1dae016402d805d1d023af476a80371da244a476c86b5004100de0098d6b00b63af402e8ed50b7a0164740802d1dae1afc35c8edf20ee3b82017c02f1db2) (ReplayFast.packedGroup 6 0x3e24137805f035a3732023c1d11165010e0348aa5066a050c093802900d2022c0c882710c2e1024047801b00860d140238ac702aa05b42168e60808f07ec1cf80f1087e1edc1308ff311a212f40ed81b10a060ac4476404381de3dfc039842d1de22b1c3db80428053049c0a18155023e02bc0148143008e2a9456c893115bd011e093802901d6006c00a83490c8e065201bc181031638c2014c143024e03bc31a8029006e0fec2038659022e041430b8e0506920f440ec8f89039a3bc201bc069023a047c01486350036050c09380ef050e00dc0b783d10302070474f804703fd00de08f8349068a0644082839f047e08341308e090316185c0ec8e60805318d400d814301de047c03480290322041430b8659047e45fc203803704c238240ec8d8b085a09e43898d5080e710b413c40298286049c0aa807700d2047c00d8143024e00a402580c107a235540e0842d0e2500a603b806900520f3c247402980ee047c08e80a100d2050c03980290172185c0ec8088817307a414b4089838e06346ad4077824e0d2200dc0b9003603a42568068803703a403480b9023e006c03b808901ae02e438080c79b36062c7384077811202e403b408981720224082823f0cb2047420380370142098406740898172049c063401b8286035c30b80b9024e012400d8089018f0d2406a40898286049c07781050caa196408e81d30072031a00dc0bf028602240a180d70c2e049c0728e6d04e222cc145801a81d3049c0a1815480d3049c03440e583c605b414881de81af064405c812706920f4405ec127023e04740ee80688173049c0778403081a102405c819100820d241e88ded1f0a3df47a38f931dda192402f82791c2a044c09e40b98286103420480bd0806185c0ec80b8817b185c08981d901de3dac7ec8faf1bba192413740b99ed63eec7ec805f1c4901de0c881430c2e049c075811f00ee07640c581811cda3ac402390e08113064430b81e7002a06ba03bc1910c2e365c1388d750c9219046c9873d1b2901a606d80ea8073022403b8039017204cc6cd812704ce050c6ba8c7f028a03d408e810301aa44a46b8806900e236542d5864f11721414859856301d102e601c81330822162406b82670fea00340da804b023a08f41f4816100e612ac01491e102c60b4c0044039811201dc11184271ada35d42038d891d8209e43ce86350c8218c46ca80b9023a097413b80391ae10226044818b01e207cc07580db01c9022614d8133024e1fd400681b50822012c12d40778266363414e829f1f6a064c03b8267001a022203bcd8d054202f403b808984b606d203bc42700ee0222150c7f500ee099c213808987ce1efc3948088853f363408f84071f4e049c0c5807704ce109c3db827923763c1a14ecd8d023e012c0608411024e0a6e0c58266834f041407e4115834e04b408a42998186419a14bc011003e01040674295828603f2149c0110be10a360d38505025a0a0a045c1d101150a0e429811482e70e9c0b98862819707444c340a5814a032c826427d839e262213dd00b25d909e61f391d91d8109b61368989158e117c606426d84da09ce4c98457138909b6232845918390616020838d24dd00b60c28ab0800b00b4002402180420012134d04f0009036e06d800483d307a4002426587620012131d2210009045608a800484c3483400241f783ee001212cc2d7000905960b28004849b0ca40024247900600120d4c1a90009090e1988004847f0c6c002423d87c2001211ac30d000908ce48d8004833b0674002422f85ce0012116c8410009088e41c800484432534002421b84f6001210cc8b50009085e1e38004841b21cc0024207860a0012100c541000907e6765800482af055c00241f38ad600120f6c357000907ae2fe800483cf17dc00241e18ffe00120edc72d0009008e011800481e703cc00241d7a64e00120e1d28f000906ce3308004835745e4002419ba2f600120cbd16d0009064679180048313439400241878fc600120bcd1d7000905be88f800482c3151c002415ba19e00120a6c68f0009052e3bf8004828b14e4002414389ba00120a0c5190009049e2718004822f1bdc002410f8a620012082c6fd0009040637d800481fb151400240fb8a86001207ac53b000903c628d800481d701dc04840c38532010417f40a98ba602a2030c3d10692018204fd193233e09f2042c44b0b42027a03bc00504ce030c0758077023e030426e8531004e0212043c08703c101de08f811d082a105c03b8439245204fa075c00504ce20e400284dd080627d400284c501ba099c3ff80270036247c30f80dd0c6a1c04317852f1d9201047aa8829089a411c0ed812681d3009c31640c384ce030c00282671072009c00280e909ba03aa05cc0050a3616ac05c8ff30c5903ae0028267018214c4042c3cb04ce18d431789490d4e0212074c40d01c9030e002811f081a102c8ee4085800a047c060851b023a0d5421a80e90186037446a80851ee103a66ce86411af1030e0c0818b018618549818cc10a09030e72786411ce9021631a826701860212072c1790009022e002891b000a14c404582d10121022e6158005004e30945b4808b074e0b9c872817301be214c60e8025023e03040fc8ac681c3001430a810e81af063c0c58d90818f00141d18531245e4a3c79181ab1cd9))) (q (q (ReplayFast.packedGroup 6 0x19e04e81bf1ca1013e08d81ff1baa37146d58577007600d46da81c5012d00d604d87ed026a3312000c00b08121034077800100ce05e40898069012616740278dd51b8a15dc0388de7006a36e43cf87eb0c624224035820e809f024c11f814b0066013c7a8817b030602147c1806d04263c02027c59d00ce03bc04e826f2306013c88c86350f3a00d40af80c321de18c4798825d0421024e11f814b00663eb47b38ddb02f6060c7358f9900da1cac792403381de19640438ac7012610bc0198fac812737542168de0810b398c735809d1b5501b62c884508017100c204840d1eb63ea47dc809d1bae044c0bc8403081a3ee47ad84091f5202746eb81131c3e1cd479a80690c92025403c80e1022a0a0c8938e671f9206347c5830b00160b2a035c15f07ed013e137809d00f500ce21f8ac704de067a017c04b01b900060008ea9009e03f2010c06307d9000674e8001004235a403a8eb5014e000403580211ad200cc74e80ef005e016c0498eaa80d701ac6b4800100da1004755802f1d723a7403a91371d6900be02e802f084e0434042406d80d635a4017800107aa10440eb8921233e204c89b8e931bea3ae413580f9089e027c4d4406b805e0004206810f035500be04c806d005e000404c80a100d610340fb8ead07aa003413384b1244e38e41318daf090e10bc12f40a19bea1014755844d004601b2000c0b70142000205bceaf1b5e027474e40a19d5e192474e40019d5e000405b80a1034602ea050c001016e3abc2bb842707ce1ee4825908b007638e475780a1017737d41eb8eab080603f2050c03f022601ac05081eb01d902de7578d69005e00cc21380b38462421a000ceaf07aa02cc21380011ad2104c01980f91bea074c0a98eb880033abc1ea80011d5a21e435a8eba800302cc2138eaf024e100c7558001089a12046fa40b381de00bc07e840300da008c755844d034637d204ec649021209ba04cc0fd005e3a740778403081a3aac757805f0c9237d413781131b5d00be6b4803301323a7403a8eb501fa00bc04e40a7a26e3ae204ecd6907aa3abc20980f7012500be07784011d56428c75c802f02e102666b4810d1ad200cc1ea8989085a3ad407e806d004618d404c8eaf082615dc8cf8e930b3e461204cc4010c963aac2258eb8809f050c09384091ad20434027806901b625dc4ba898f046e264a027c4071d5e0fec75581431ad204340e4804f03c206a41f48e910b1e1fe43218eb48127467c749409187a607444a4408f821e023a01bc03703710226141824280c3051407581430d9a1b8c282862f260604bc1768061011502060b6809080f702cc7b34079824e012c0068051821e0672025c1270446012c04c800d00d9012e02580510d4e043c100800d038606cc0b4806f03f20314169842280df0114429404b80960cf40dd841520b6467c0534051882e012e025810f0431012e040800d00f201ec07e810100de056c0a088c103fa0114025805104ae024a040c07922a901ee2d6800d0642172a03cc5af00f220dc0dd407980f60ff40068079011207b411a80fd0b5e0484130833f010205641fc4093812603346a4407d80fa186c3108b870d922e5203ec07d09822de203ec07d0c3a0352040c0bb013a06da011c023016e020410b80c08103039c0798023816e078411380e9016e03ec0118c1718a230cc1268b79073a313447b92b31645008e073813701f6089c0748023070619bc040813b1832132c10d8b248047039c05b800d183e315c34a925b047e008c5fc810f000a087412c8e7c81f7074407340e9816e0a52073c00d016e078413340b7816e041407380e901f6041e09b808081f7041405b80e701d208cc0e88c1681e707440e789c481d300341338a4901e2215452f814302b5039e0068a61020a074460c40b7822e04140068a6703a2307a058c4d10146135c0e881c31841028e0a0815a8127040408280b6805f01048ba873d0c9e16ac017801b04a90236327873c809b07440bf4017889e384a006c00d002e041c006801704ca1a54093810f03f20534026808d030e1a9c0888dc2811b061c35381a30d2a024c0ea84c91569013602681870d4e003400b8127011a06f4051408d801a352400b404d830e003400b809d01610036132828f02ca061c0f9800d0681005e0f980e70466005c006c7f5024e0264006808d048a013200bc2650fea02bc00b40e781d209940ab80e681d3045c11640d7820a195a00bc0170331030606080d7045a0bd206bc9c5048e01fa060c17d03aa043c0c3819b137a03f407d89d70d2e0cbc26281f105f6277a017c02f04d101fe03f89de80db0304133806d048e03ca03cc10101f901b606b81cf01d201b44c9807901e7074413640e99312073c06bc2670183049c087819d024e056c0f88507021e03cc0c381c302ba042c060806d00f2317406ac6c9189d03064c48ac708be30ec619811917c901e6232807913bd01b622b84591325002603680088173043c29a408f874e05cc0e54089a53241d419f827a80ef041432a4047821e070c0e583a7068e01542544043821e03ea014c1d125c627a200ec4310472007200dc1270286006c014840d0086011c0c8834907a2191c10a40478c2e076432186471ec9010e0148409081a100c0a1812700d2010c32c8117020a185c1a483d1008e03bc7a58f7f1f2e) (ReplayFast.packedGroup 6 0x400689668003000c000822303a201a2000c003000e023c0f08027000218bc0828009156d000600181e1004e08cc000800f0202085c0e184cf02ba01f2007c0010006001c04780270482008c9b7800983c2045c1118069004e08cc03c805500ae07bc54640018006001c04786a700f200041e98055068e3e82000c0030446001c04786a703c201a411980790202085c00a82cb0002048a003c095029d000e00181f1004e001c1d180090c5e069c08292b1040a122400d4009800e0e8c00181f100f2099c11980090002047c0f3800f020a01dc95884891d1607641258e72801f001c00181f10002047c0578009002a141c03c82670466079456c8ae709ae04dc337839d101e0ffa000c1c302ba00541198001020a2b6456f86c915cd00260038015004e002400081050f9100260038015004e047c00481a70f91002600381e7074606cc00181f100f2099c11980f509124acc00d86170c26008c00481d90496112c7324007800607c4013800701ea000408e811f001e0044178808f005602fc0098613220e008c004820523d60004077801708963cd46c7805b1eb5005e0008fc31e7a00846cf40138006001c07a8001023e004404780bf0092011408e800f0c2a07c403c826701de004c00481a5002e00e4738401780f2099c07781d10059004e13f80c68023000c00380f50002047408f800f0c2a071407180df09ee01e4133802702ce05dc0958011003611c4009862f0d4e031c04881490115004e32a85d9006100461249014801f01e411783a7068e000c00380f5000201e4133822f074e01e402a800f0d4e02440c08ea6801f0244023400980020fec20081a4800f01e4133800f000e004400480ad00aa35fa008c10f000e067431a8179045e003c07e800300f2099c11980ef012a044c02a83470162372400884370ca23dec1378f8c802337247a180ff003a3e3a003c007001f1f8404780950489001e11980790c764204003800980f20d1a003c07901221a9c1338055000e063c7c840078d4e0022001c15b008608cc08780790006006c0aa80a5000e00d4027803b0082070c00a8775041242cc0408271196e1412003c00300f208cc02182670022023c0038105022e0d0c3be86170099001e0ad8011011e000c00d80a50d4e01e411981550086099c3ba80070082040401983430efa0394004c0911cbd001e3538079046605543808015010209c41658e788007010c087800f003e00441568003023e033c020838b000e002438083a31fee079c80f91f1106245dc77587888013001c0078011003e000c08f80cf0716023c0218079020a00243d883472412004a004c10f0f1214140968012800f003c008801f0006047c067838b0082047404782ad02b6010c03c82670466043c27f85030152109445c822901563fd42a9855b24720e8c0e28017232601543808369017a008c2258d7d1e8201d47bc4003801e0044047801f02b610342048007014a10942eb92750006194c09f81130596002456340078022056c0878013051a001c1b281130311004e008808f055a08cc0878079045e070c1ac8365068e1414981847b030a479a003c15b0022023c1568043021e01e4092828d06be0dac00382ed04a60b9405a8105002a08ec543400f80f2003c04a8088801f003c0218019022e008c31a803f009e01e41338233021e03bc08e811f01c601bc4298311121a01240ba8289011a171c2e4801302d6141423e865f0049003e0218019022e00fc027823300f2003c117817904860d841ac83a701c622dc14985630aa60d1c887400f80f2003c31d921510a60472007c0430032045c0118635007e013c03c8267046603bc3f0808f074e05d40078095008a0a4c0c48425023e0a2445c85630aa6243402486870026009601280290072015c736402981de00b2009c0ef095a087c009807308963d3a012c079004e00a200cc03f00861c0401f804f00ba056c03c8267004e08cc020862f0006037c42988b7004a006408f863b121a040c01b86470115017601f80430466043c38086cd049e141433e847c809f010c01a804100761c0201fc079038607d410581768077056c021864d0006037c0718025050900d6052815b008608cc0878035022e194432691070006037c8c98853004a0a2201ac6130d9a03242824033821e1b342828079046605540ad801b0086009c008812d040600dc20680608043017407782752255000e08d811d007e01e4001801f0111000e08e8001028a03d42018143081a046c01f8025019e008432980d70c0244ec0528251000614141b281888007010403c812f08f604a434391770342000a010c11b023a00fc06781b3008204743808000802f0b3416c813080070f44001400b820a0a52001c0230106005c7c3400181fa00040058409081a01e4019811300d2038402780031ea2017c70e4003801610340008033022601a403c80e1009e16740778003004238446f88649007602ca001c40d00160004019811300d201e4070804f0aee109c21680631c2237c4714803b227600d4001406381de113402f83d7004601ec14c8f6e809f03bc7b38e231cd6018c226818d00e2008c7cc8fe1009e008403284270532021a027c5990b520b7c79c40338002002c204840d012a01e411f806902360a0c0a581ff0066051c08d81ff0256013c03381bf1cc5)) (q (ReplayFast.packedGroup 4 0x4003800504e62622004c0030002001406c8988800f001c08780030756049c0ce400782fa001608781f9000a050c00083ab051e000c08780010756049c4c981d112ea03440ae80070a020a02003c001024e0dd41d580b900a6401a002c0030002264c0028007131e088c0a189c70172057411b89c4800f043c0fc810f000208840a1802f131e2654083898c800b001c0008985021e000c00081c3029a263c002925b1319001e00089b9021e000410c814d12e2263c92d89c6800b012c0694003800a085c000800f000e00140828009001a000c10e8155118a002c30b81508007000c00281050742003409c400f8002001410d80cc8017000c9458004800f000c00281050012001c1238f1f0c2d001e0028003020a002400682670742070c1e08f1f01fa04e46a4831702aa001a004c00b000b000400680050196259a002c00d00b1000e000800d0006086c10b8197048e04141d180cd04ce050407e8139091200140aa8617000e35244bf898913c623142658994800f10341258224800700040878007000600340fc826704fa116401140078006073c06d40038002000c0048007051e05740af81d10002043c48140098002000c0878207001207440014009807a0e0c05189c704560a3a003c001051e050c00181d10002269c49589c68007) (q (ReplayFast.packedGroup 1 0x60938001000a099a000c00701e207cc0004007800a00ba000c0590001000e0018050800b073c000c10f000e08840008007000a002403f40078006) (ReplayFast.packedGroup 0 0x80070005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30456 : (runProg 6 (evenMask 217) (s30456,get4 s30456 0) p30456).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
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
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h40 h60 h63 h64 h78 h79 h80 h84 h88 h100 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s30456 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z933 u84 84),Z4952,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1852 100),Z5691,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2773,Z7088,Z2773,Z2773⟩⟩,⟨⟨(R Z162 u20 20),Z4096,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1199 u88 88),(R (R Z5318 u20 20) u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2145,Z6016,Z2145,Z2145⟩,⟨Z2989,(R Z7308 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z365,(R Z4522 u103 103),Z365,Z365⟩,⟨Z1382,Z5445,Z1382,Z1382⟩,⟨(R u109 Z2323 109),Z6524,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7530 u64 64),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4785 u20 20) u84 84),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1509 29),(R Z5564 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2531 49),Z6834,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3572,Z7695,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),(R Z4973 u107 107),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),(R Z5732 u107 107),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z2807 63),Z7156,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4278 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R (R Z5345 u20 20) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2177,Z6132,Z2177,Z2177⟩,⟨(R u63 Z3018 63),Z7346,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z406,Z4547,Z406,Z406⟩,⟨Z1410,Z5479,Z1410,Z1410⟩,⟨(R u109 Z2361 109),Z6596,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3351,Z7554,Z3351,Z3351⟩⟩,⟨⟨Z594,Z4811,Z594,Z594⟩,⟨(R u93 Z1581 93),Z5596,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2587 49),Z6881,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3635,Z7728,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4002,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1119,Z4997,Z1119,Z1119⟩,⟨(R Z1974 u104 104),Z5798,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u40 Z2850 40),Z7209,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z286,Z4326,Z286,Z286⟩,⟨Z1321,(R (R Z5383 u20 20) u84 84),Z1321,Z1321⟩,⟨Z2212,Z6288,Z2212,Z2212⟩,⟨(R u60 Z3072 60),Z7491,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z483,(R Z4642 u103 103),Z483,Z483⟩,⟨(R (R Z1461 u84 84) u124 124),Z5512,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R Z2484 u80 80),Z6692,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3451,(R Z7634 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z4847,(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5627 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2628,(R Z6978 u88 88),Z2628,Z2628⟩,⟨Z3707,Z7792,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4042,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1154,(R (R Z5030 u103 103) u107 107),Z1154,Z1154⟩,⟨(R u40 Z2044 40),(R Z5839 u107 107),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u113 Z2928 113),Z7254,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z329,Z4426,Z329,Z329⟩,⟨Z1351,(R (R (R Z5406 u20 20) u84 84) u107 107),Z1351,Z1351⟩,⟨(R u100 Z2283 100),(R Z6452 u88 88),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3198,(R Z7510 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z532,Z4714,Z532,Z532⟩,⟨(R u93 Z1489 93),(R Z5534 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2514 113),Z6768,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3506,(R Z7673 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4885,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1751 100),Z5659,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2736,(R Z7030 u64 64),Z2736,Z2736⟩,⟨Z3756,(R Z7839 u64 64),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z957 u20 20),Z4957,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u100 Z1859 100),Z5698,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2778,Z7092,Z2778,Z2778⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z4102,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1209,(R (R Z5325 u20 20) u84 84),Z1209,Z1209⟩,⟨Z2152,Z6048,Z2152,Z2152⟩,⟨(R Z2994 u124 124),Z7313,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u40 Z369 40),Z4527,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1386,Z5449,Z1386,Z1386⟩,⟨(R u45 Z2332 45),Z6544,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3316 u124 124),Z7535,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z574,(R (R Z4790 u20 20) u84 84),Z574,Z574⟩,⟨(R u93 Z1530 93),Z5570,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2551 113),Z6843,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3591,Z7702,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),Z4979,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1925 40),(R Z5738 u107 107),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7166 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4286 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1267 29),(R (R Z5352 u20 20) u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2184,Z6184,Z2184,Z2184⟩,⟨(R (R Z3049 u107 107) u124 124),(R Z7361 u64 64),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4595,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,(R Z5484 u103 103),Z1414,Z1414⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6640,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3359,Z7562,Z3359,Z3359⟩⟩,⟨⟨Z601,(R Z4818 u103 103),Z601,Z601⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5602 u107 107),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2591 49),Z6906,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3644,(R Z7740 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4008,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1131,(R Z5004 u103 103),Z1131,Z1131⟩,⟨(R u40 Z1982 40),Z5807,(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u40 Z2859 40),(R Z7232 u88 88),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R Z295 u78 78),Z4352,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1330,(R (R Z5388 u20 20) u84 84),Z1330,Z1330⟩,⟨(R u60 Z2245 60),Z6392,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7496,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z499,(R Z4652 u107 107),Z499,Z499⟩,⟨(R (R Z1465 u84 84) u124 124),Z5516,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u49 Z2490 49),(R Z6719 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3456,(R Z7639 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4854,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5634,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2666 100),Z6985,(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3716,(R Z7796 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4060 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1161,(R Z5036 u107 107),Z1161,Z1161⟩,⟨(R u40 (R Z2051 u36 36) 40),(R Z5853 u107 107),(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨Z2946,Z7275,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z340 79),Z4450,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1356,Z5418,Z1356,Z1356⟩,⟨(R u45 Z2299 45),(R Z6472 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3208,Z7515,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z539 79),Z4736,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u93 Z1495 93),Z5538,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2518 113),(R Z6778 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3538,(R Z7678 u88 88),Z3538,Z3538⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4937 u20 20) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1763,(R Z5674 u107 107),Z1763,Z1763⟩,⟨Z2748,(R Z7035 u64 64),Z2748,Z2748⟩,⟨Z3773,(R Z7847 u64 64),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z962,Z4961,Z962,Z962⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5719 u107 107),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2783,(R (R Z7117 u64 64) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u100 Z176 100),Z4116,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1216,(R (R (R Z5332 u20 20) u84 84) u103 103),Z1216,Z1216⟩,⟨Z2157,Z6064,Z2157,Z2157⟩,⟨Z2999,(R Z7319 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),(R Z4532 u107 107),(R u40 (R u16 Z373 16) 40),(R u40 (R u16 Z373 16) 40)⟩,⟨Z1392,(R Z5458 u107 107),Z1392,Z1392⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6560,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3323,Z7546,Z3323,Z3323⟩⟩,⟨⟨Z579,(R (R Z4794 u20 20) u84 84),Z579,Z579⟩,⟨Z1553,Z5577,Z1553,Z1553⟩,⟨(R u113 Z2555 113),Z6864,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3596,Z7716,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3974,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,Z4984,Z1095,Z1095⟩,⟨(R u40 Z1940 40),Z5745,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7176 u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4294 u20 20) u84 84),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1292 93),(R (R Z5364 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2188,Z6212,Z2188,Z2188⟩,⟨(R u60 Z3055 60),Z7389,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z455 u77 77),Z4608,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u60 Z1423 60),Z5492,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6656,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3384,(R (R Z7577 u64 64) u88 88),Z3384,Z3384⟩⟩,⟨⟨Z611,(R Z4830 u103 103),Z611,Z611⟩,⟨(R u16 Z1623 16),(R Z5617 u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2605 113),(R Z6947 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3651,Z7761,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4022,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1141,Z5008,Z1141,Z1141⟩,⟨Z1996,(R Z5821 u103 103),Z1996,Z1996⟩,⟨Z2877,(R (R Z7237 u64 64) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R Z299 u78 78),Z4378,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1342,(R (R (R Z5393 u20 20) u84 84) u103 103),Z1342,Z1342⟩,⟨(R u60 Z2252 60),Z6412,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7501 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z506 u78 78),Z4667,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1473 29),Z5523,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2506 113),Z6750,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3489,(R (R Z7651 u64 64) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4871,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5641 u107 107),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2708 113),Z6994,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3725,Z7828,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4070,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1174,(R Z5042 u107 107),Z1174,Z1174⟩,⟨(R u40 (R Z2056 u36 36) 40),Z5964,(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨(R u60 Z2959 60),(R Z7286 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z354,Z4470,Z354,Z354⟩,⟨Z1360,Z5426,Z1360,Z1360⟩,⟨(R u109 Z2313 109),(R Z6488 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7519,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z546,Z4740,Z546,Z546⟩,⟨(R u29 Z1501 29),(R Z5553 u107 107),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2522,Z6813,Z2522,Z2522⟩,⟨Z3546,(R Z7683 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z883,(R (R Z4941 u20 20) u84 84),Z883,Z883⟩,⟨(R Z1786 u36 36),(R Z5680 u103 103),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2757,(R Z7052 u64 64),Z2757,Z2757⟩,⟨Z3799,(R Z7851 u64 64),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z985 u84 84),Z4968,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1871,(R (R Z5726 u103 103) u107 107),Z1871,Z1871⟩,⟨Z2787,Z7125,Z2787,Z2787⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z4266 u20 20) u84 84),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1224 u20 20),(R (R Z5340 u20 20) u84 84),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2164,Z6088,Z2164,Z2164⟩,⟨(R u60 Z3007 60),(R Z7340 u88 88),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4538,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1406,Z5474,Z1406,Z1406⟩,⟨(R u109 Z2356 109),Z6580,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3335,Z7550,Z3335,Z3335⟩⟩,⟨⟨(R u16 Z584 16),Z4804,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1564 29),Z5591,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,Z6876,Z2575,Z2575⟩,⟨Z3619,(R Z7722 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3990,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1111,Z4989,Z1111,Z1111⟩,⟨Z1969,(R Z5792 u103 103),Z1969,Z1969⟩,⟨(R u40 Z2843 40),(R Z7187 u64 64),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z270,(R (R Z4300 u20 20) u84 84),Z270,Z270⟩,⟨Z1310,(R (R Z5368 u20 20) u84 84),Z1310,Z1310⟩,⟨Z2199,Z6228,Z2199,Z2199⟩,⟨(R u60 Z3062 60),(R Z7394 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z475,(R Z4623 u103 103),Z475,Z475⟩,⟨Z1440,Z5499,Z1440,Z1440⟩,⟨Z2467,(R Z6672 u64 64),Z2467,Z2467⟩,⟨Z3417,(R Z7622 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z615,Z4838,Z615,Z615⟩,⟨(R (R Z1653 u80 80) u88 88),Z5621,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),(R Z6970 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3690,(R Z7786 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4027 u107 107),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1145 u88 88),(R Z5023 u107 107),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z2034 40),(R Z5828 u103 103),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7243,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z322 u15 15),Z4402,(R Z322 u15 15),(R Z322 u15 15)⟩,⟨Z1347,(R (R Z5399 u20 20) u84 84),Z1347,Z1347⟩,⟨(R u60 Z2261 60),Z6432,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7506 u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4679 u107 107),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1484 93),Z5527,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),Z6759,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3500,(R Z7658 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R (R Z4877 u103 103) u107 107),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R Z1734 u36 36),(R Z5655 u103 103),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2720 113),Z7017,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3735,Z7834,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1195 u88 88),Z5049,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2116 109),Z5992,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2971,Z7290,Z2971,Z2971⟩⟩,⟨⟨(R u40 Z360 40),Z4506,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1374,Z5438,Z1374,Z1374⟩,⟨(R u109 Z2318 109),Z6508,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3305,Z7525,Z3305,Z3305⟩⟩,⟨⟨Z565,Z4746,Z565,Z565⟩,⟨(R u29 Z1505 29),(R Z5559 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),(R Z6827 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3563,Z7688,Z3563,Z3563⟩⟩,⟨⟨Z927,(R (R (R Z4946 u20 20) u84 84) u107 107),Z927,Z927⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5685 u103 103),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2768,(R Z7083 u88 88),Z2768,Z2768⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3847,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z934,Z4953,Z934,Z934⟩,⟨(R u100 Z1853 100),(R Z5693 u107 107),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2774,Z7089,Z2774,Z2774⟩⟩,⟨⟨(R Z163 u36 36),(R Z4098 u107 107),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1203,(R (R (R Z5321 u20 20) u84 84) u107 107),Z1203,Z1203⟩,⟨Z2146,Z6020,Z2146,Z2146⟩,⟨Z2990,Z7309,Z2990,Z2990⟩⟩,⟨⟨(R u40 Z366 40),(R Z4523 u103 103),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1383,(R Z5446 u103 103),Z1383,Z1383⟩,⟨(R u109 Z2325 109),Z6528,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7532,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4786 u20 20) u84 84),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5566 u107 107),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2532 49),Z6835,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3574,(R Z7696 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1056 29),Z4974,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z1906 109),Z5733,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2810,(R Z7162 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4280 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1260 29),(R (R Z5347 u20 20) u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2178,Z6136,Z2178,Z2178⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z7348,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4548,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1411,(R Z5481 u103 103),Z1411,Z1411⟩,⟨(R u109 Z2363 109),(R Z6600 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3352,Z7555,Z3352,Z3352⟩⟩,⟨⟨Z595,Z4813,Z595,Z595⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5599,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2588 49),(R Z6883 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3639,Z7730,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4004,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1120,Z4998,Z1120,Z1120⟩,⟨Z1975,(R Z5802 u107 107),Z1975,Z1975⟩,⟨(R u40 Z2852 40),(R Z7214 u64 64),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z289,Z4336,Z289,Z289⟩,⟨Z1322,(R (R (R Z5384 u20 20) u84 84) u107 107),Z1322,Z1322⟩,⟨Z2214,(R Z6356 u88 88),Z2214,Z2214⟩,⟨(R (R u60 Z3073 60) u64 64),Z7492,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z488,(R Z4643 u103 103),Z488,Z488⟩,⟨(R Z1462 u124 124),(R Z5513 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6696,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3452,(R Z7636 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4850,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5630 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u60 Z2639 60),(R Z6980 u88 88),(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3708,(R Z7793 u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4043,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1155,(R Z5031 u103 103),Z1155,Z1155⟩,⟨(R u40 Z2045 40),(R Z5841 u107 107),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u113 Z2933 113),(R Z7256 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4442,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1353,(R (R Z5408 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u100 Z2286 100),(R Z6456 u88 88),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3199,(R (R Z7511 u64 64) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R Z533 u15 15),Z4715,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u93 Z1490 93),Z5535,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2515 113),Z6772,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3528,(R Z7674 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4887,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1752 100),Z5661,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2738,Z7031,Z2738,Z2738⟩,⟨Z3763,Z7844,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z958 u20 20),(R Z4958 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u100 Z1860 100),Z5700,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2780,Z7093,Z2780,Z2780⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z4104,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1210,(R (R Z5328 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2154,Z6052,Z2154,Z2154⟩,⟨(R Z2995 u124 124),Z7314,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z370 16),Z4528,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1388,Z5455,Z1388,Z1388⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6548,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3318,Z7536,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R Z4791 u20 20) u84 84) u103 103),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1531 93),(R Z5572 u107 107),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),Z6845,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3593,(R Z7704 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨(R u93 Z1082 93),Z4980,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1935 40),(R Z5739 u107 107),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2835 u127 127),(R Z7169 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4288 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1281 93),(R (R Z5354 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2185,(R Z6188 u88 88),Z2185,Z2185⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R Z7369 u64 64),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4596,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1416,(R Z5486 u103 103),Z1416,Z1416⟩,⟨(R u45 Z2393 45),Z6644,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3373,Z7564,Z3373,Z3373⟩⟩,⟨⟨Z605,Z4824,Z605,Z605⟩,⟨Z1606,Z5603,Z1606,Z1606⟩,⟨(R u113 Z2602 113),(R Z6916 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3645,Z7749,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4016,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1138,Z5005,Z1138,Z1138⟩,⟨(R u40 Z1983 40),Z5809,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2867,(R Z7233 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z296,Z4354,Z296,Z296⟩,⟨Z1333,(R (R (R Z5390 u20 20) u84 84) u103 103),Z1333,Z1333⟩,⟨Z2246,(R Z6400 u64 64),Z2246,Z2246⟩,⟨(R (R u60 Z3078 60) u64 64),Z7497,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z500,Z4656,Z500,Z500⟩,⟨(R u29 Z1468 29),Z5517,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2491 49),Z6729,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3458,(R Z7640 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4855,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5636,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6987,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3718,Z7821,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4062,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,Z5037,Z1167,Z1167⟩,⟨(R u40 (R Z2052 u36 36) 40),(R Z5855 u107 107),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R u60 Z2947 60),(R Z7282 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u79 Z343 79),Z4454,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1357,Z5420,Z1357,Z1357⟩,⟨(R u45 Z2302 45),(R Z6476 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3209,Z7516,Z3209,Z3209⟩⟩,⟨⟨Z541,Z4737,Z541,Z541⟩,⟨(R u93 Z1497 93),Z5540,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2519 113),(R Z6794 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3540,(R Z7679 u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4938 u20 20) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,Z5675,Z1765,Z1765⟩,⟨Z2749,(R Z7036 u64 64),Z2749,Z2749⟩,⟨Z3793,(R Z7848 u64 64),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,Z4962,Z979,Z979⟩,⟨(R (R u100 Z1867 100) u104 104),Z5720,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2784,Z7119,Z2784,Z2784⟩⟩,⟨⟨Z178,(R (R Z4254 u20 20) u84 84),Z178,Z178⟩,⟨Z1217,(R (R (R Z5334 u20 20) u84 84) u107 107),Z1217,Z1217⟩,⟨Z2158,Z6068,Z2158,Z2158⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7331 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z380,Z4533,Z380,Z380⟩,⟨Z1394,Z5459,Z1394,Z1394⟩,⟨(R u45 Z2337 45),Z6564,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3325,Z7547,Z3325,Z3325⟩⟩,⟨⟨Z580,(R (R Z4795 u20 20) u84 84),Z580,Z580⟩,⟨(R u29 Z1554 29),Z5579,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2556 113),Z6869,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3613,Z7718,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3976,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1096,(R Z4985 u107 107),Z1096,Z1096⟩,⟨Z1943,(R Z5789 u103 103),Z1943,Z1943⟩,⟨(R (R Z2839 u103 103) u127 127),Z7177,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4295 u20 20) u84 84),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1304,(R (R (R Z5365 u20 20) u84 84) u103 103),Z1304,Z1304⟩,⟨Z2191,Z6216,Z2191,Z2191⟩,⟨(R u60 Z3056 60),Z7390,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z459,Z4614,Z459,Z459⟩,⟨(R u60 Z1426 60),(R Z5494 u107 107),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2435,Z6660,Z2435,Z2435⟩,⟨Z3385,Z7585,Z3385,Z3385⟩⟩,⟨⟨(R Z612 u80 80),Z4831,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1628 u64 64),Z5618,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2612 113),Z6950,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3680,(R Z7762 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z87,Z4023,Z87,Z87⟩,⟨(R Z1142 u88 88),Z5010,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2003,(R (R Z5823 u103 103) u107 107),Z2003,Z2003⟩,⟨(R (R Z2889 u88 88) u104 104),Z7238,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z300,Z4379,Z300,Z300⟩,⟨Z1343,(R (R (R Z5395 u20 20) u84 84) u103 103),Z1343,Z1343⟩,⟨(R u60 Z2254 60),Z6416,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3158,(R Z7502 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R Z507 u78 78),Z4668,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1474 29),(R Z5524 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2507 113),(R Z6752 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3495,(R Z7653 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4872,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5645,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2713 113),Z6999,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3726,(R Z7831 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4074,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1187,(R Z5043 u107 107),Z1187,Z1187⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨(R u60 Z2962 60),Z7287,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z356,(R Z4490 u107 107),Z356,Z356⟩,⟨Z1362,Z5434,Z1362,Z1362⟩,⟨(R u109 Z2314 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7520,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u79 Z550 79),Z4742,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1502 29),Z5554,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),(R Z6818 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3547,(R (R Z7684 u64 64) u88 88),Z3547,Z3547⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4943 u20 20) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1787 u36 36),(R (R Z5681 u103 103) u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2762,Z7054,Z2762,Z2762⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z986 u84 84),Z4970,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u45 Z1873 45),(R Z5727 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2795 63),(R Z7127 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4270 u20 20) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1226 u20 20),(R (R Z5341 u20 20) u84 84),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2166,Z6092,Z2166,Z2166⟩,⟨(R u60 Z3009 60),(R Z7341 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4539,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1407,(R Z5475 u107 107),Z1407,Z1407⟩,⟨(R u109 Z2357 109),Z6584,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3337,(R Z7551 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z585,(R Z4805 u103 103),Z585,Z585⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5592 u107 107),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2576 49),(R Z6877 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3620,Z7724,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3992,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,Z4991,Z1114,Z1114⟩,⟨(R Z1971 u104 104),(R Z5794 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2844,Z7202,Z2844,Z2844⟩⟩,⟨⟨Z276,(R (R Z4306 u20 20) u84 84),Z276,Z276⟩,⟨Z1315,(R (R Z5369 u20 20) u84 84),Z1315,Z1315⟩,⟨Z2204,(R Z6232 u64 64),Z2204,Z2204⟩,⟨(R u60 Z3066 60),(R Z7397 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z4626 u103 103) u107 107),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1442,Z5501,Z1442,Z1442⟩,⟨Z2473,Z6676,Z2473,Z2473⟩,⟨Z3422,Z7625,Z3422,Z3422⟩⟩,⟨⟨(R Z616 u80 80),Z4840,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1654 u88 88),Z5623,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2616 113),(R Z6972 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3691,Z7788,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4028 u107 107),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1147 u88 88),Z5025,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 Z2038 40),(R Z5830 u103 103),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u49 Z2895 49),Z7244,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z323,Z4407,Z323,Z323⟩,⟨Z1348,(R (R Z5401 u20 20) u84 84),Z1348,Z1348⟩,⟨(R Z2264 u36 36),Z6436,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7507 u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4686 u107 107),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1485 93),Z5528,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),Z6761,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3501,(R (R Z7659 u64 64) u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u16 Z796 16),(R Z4878 u103 103),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1735 u36 36),Z5656,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2726 113),(R Z7026 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3737,Z7835,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4092 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1196 u88 88),Z5052,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2128 109),Z5996,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2978,(R Z7291 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),Z4507,(R u40 (R u16 Z362 16) 40),(R u40 (R u16 Z362 16) 40)⟩,⟨Z1375,Z5439,Z1375,Z1375⟩,⟨(R u109 Z2319 109),Z6512,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3306,Z7527,Z3306,Z3306⟩⟩,⟨⟨(R u16 Z566 16),Z4747,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5560 u103 103) u107 107),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2527 49),Z6829,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3564,Z7690,Z3564,Z3564⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4947 u20 20) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1846 100),(R Z5687 u107 107),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2769,Z7084,Z2769,Z2769⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z936,Z4954,Z936,Z936⟩,⟨(R u100 Z1854 100),(R Z5694 u107 107),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2775,Z7090,Z2775,Z2775⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R Z4099 u107 107),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1204,(R (R Z5322 u20 20) u84 84),Z1204,Z1204⟩,⟨Z2150,Z6024,Z2150,Z2150⟩,⟨Z2991,Z7310,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z367 16),(R Z4524 u103 103),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1384,Z5447,Z1384,Z1384⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6532 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3314 u127 127),Z7533,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4787 u20 20) u84 84),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1527 93),Z5567,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2549 113),Z6836,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3575,Z7700,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),Z4975,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1920 u103 103),Z5734,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2817,Z7164,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4282 u20 20) u84 84) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1261 29),(R (R Z5348 u20 20) u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2182,Z6148,Z2182,Z2182⟩,⟨(R (R Z3047 u124 124) u127 127),Z7349,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4591 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,(R (R Z5482 u103 103) u107 107),Z1412,Z1412⟩,⟨Z2382,Z6632,Z2382,Z2382⟩,⟨Z3353,(R Z7556 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z599,Z4814,Z599,Z599⟩,⟨(R u93 Z1590 93),(R Z5600 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),(R Z6889 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3641,(R Z7732 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4006,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,Z5000,Z1127,Z1127⟩,⟨(R Z1976 u104 104),(R Z5803 u107 107),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2853,(R Z7227 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z292,(R Z4340 u103 103),Z292,Z292⟩,⟨Z1327,(R (R Z5385 u20 20) u84 84),Z1327,Z1327⟩,⟨Z2242,Z6380,Z2242,Z2242⟩,⟨(R (R u60 Z3074 60) u64 64),Z7494,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z489,(R Z4644 u103 103),Z489,Z489⟩,⟨(R (R Z1463 u84 84) u124 124),Z5514,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6704,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3454,(R Z7637 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z767 79),(R Z4851 u103 103),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5632 u107 107),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2651 u20 20) u36 36),(R (R Z6981 u64 64) u88 88),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,⟨Z3710,Z7794,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1158,(R Z5032 u103 103),Z1158,Z1158⟩,⟨(R u40 Z2046 40),Z5845,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u113 Z2934 113),Z7262,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z332,Z4444,Z332,Z332⟩,⟨Z1354,(R (R Z5410 u20 20) u84 84),Z1354,Z1354⟩,⟨(R (R Z2291 u107 107) u124 124),(R Z6460 u88 88),(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨Z3206,Z7512,Z3206,Z3206⟩⟩,⟨⟨(R Z534 u15 15),Z4716,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1492 93),(R Z5536 u107 107),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2516 113),Z6774,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3531,(R Z7675 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4894,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u100 Z1753 100),(R Z5672 u103 103),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2742,Z7032,Z2742,Z2742⟩,⟨Z3765,(R Z7845 u64 64),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z959 u20 20),Z4959,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u100 Z1864 100),(R Z5717 u103 103),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2781,(R Z7106 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z172,Z4114,Z172,Z172⟩,⟨Z1211,(R (R Z5329 u20 20) u84 84),Z1211,Z1211⟩,⟨Z2155,(R Z6056 u88 88),Z2155,Z2155⟩,⟨(R Z2996 u124 124),Z7317,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),(R Z4530 u107 107),(R u40 (R u16 Z371 16) 40),(R u40 (R u16 Z371 16) 40)⟩,⟨Z1389,(R Z5456 u103 103),Z1389,Z1389⟩,⟨(R u45 Z2334 45),Z6552,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3319,Z7537,Z3319,Z3319⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4792 u20 20) u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1533 93),(R Z5573 u107 107),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2553 113),Z6851,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3594,Z7712,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),Z4982,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1936 40),(R Z5741 u107 107),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2836 u103 103),(R Z7172 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z244 u77 77),(R (R (R Z4290 u20 20) u84 84) u107 107),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1286 93),(R (R (R Z5357 u20 20) u84 84) u107 107),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2186,Z6196,Z2186,Z2186⟩,⟨(R (R Z3051 u107 107) u127 127),(R Z7382 u64 64),(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4604,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1417 60),Z5489,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6648,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3375,(R Z7565 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z606,Z4826,Z606,Z606⟩,⟨(R u16 Z1612 16),Z5604,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2603 113),(R Z6920 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3647,(R Z7758 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4018 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1139,(R Z5006 u107 107),Z1139,Z1139⟩,⟨(R u40 Z1984 40),(R (R Z5817 u103 103) u107 107),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2868,(R Z7234 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R Z297 u78 78),Z4356,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1335,(R (R (R (R Z5391 u20 20) u84 84) u103 103) u107 107),Z1335,Z1335⟩,⟨(R u60 Z2248 60),(R Z6404 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7498,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z501,Z4659,Z501,Z501⟩,⟨(R u29 Z1469 29),Z5519,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2498 49),Z6746,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3470,(R Z7641 u88 88),Z3470,Z3470⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4857,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5638 u107 107),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2681,Z6989,Z2681,Z2681⟩,⟨Z3719,Z7823,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4064,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1170,Z5038,Z1170,Z1170⟩,⟨(R u40 (R Z2053 u36 36) 40),Z5864,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z2956,Z7284,Z2956,Z2956⟩⟩,⟨⟨(R Z349 u103 103),Z4462,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1358,Z5424,Z1358,Z1358⟩,⟨(R u45 Z2306 45),(R Z6480 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7517,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u79 Z543 79),Z4738,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5551 u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2520 113),Z6801,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3543,(R Z7680 u88 88),Z3543,Z3543⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4939 u20 20) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1782,Z5676,Z1782,Z1782⟩,⟨Z2750,Z7039,Z2750,Z2750⟩,⟨Z3794,Z7849,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z983 u84 84),Z4964,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5723,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2785,Z7123,Z2785,Z2785⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4258 u20 20) u84 84),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1221,(R (R Z5335 u20 20) u84 84),Z1221,Z1221⟩,⟨Z2159,Z6080,Z2159,Z2159⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7334 u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4534,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1395,Z5460,Z1395,Z1395⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6568 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3328,Z7548,Z3328,Z3328⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4797 u20 20) u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1555 29),Z5582,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),Z6874,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3614,Z7719,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3986 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,Z4986,Z1107,Z1107⟩,⟨Z1960,(R (R Z5790 u103 103) u107 107),Z1960,Z1960⟩,⟨Z2840,Z7181,Z2840,Z2840⟩⟩,⟨⟨(R u14 Z264 14),(R (R Z4296 u20 20) u84 84),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1307,(R (R Z5366 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2197,Z6220,Z2197,Z2197⟩,⟨(R u60 Z3060 60),(R Z7391 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u14 Z471 14),Z4615,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u60 Z1429 60),(R Z5495 u107 107),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u40 (R u16 Z2444 16) 40),Z6664,(R u40 (R u16 Z2444 16) 40),(R u40 (R u16 Z2444 16) 40)⟩,⟨Z3386,(R Z7604 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R Z613 u80 80),Z4834,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1639,(R Z5619 u107 107),Z1639,Z1639⟩,⟨(R u113 Z2613 113),(R Z6958 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3684,Z7777,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z88,Z4024,Z88,Z88⟩,⟨(R Z1143 u88 88),(R Z5021 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z2032 40),(R (R Z5824 u103 103) u107 107),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R (R Z2890 u88 88) u104 104),Z7239,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z316,Z4395,Z316,Z316⟩,⟨Z1344,(R (R (R Z5397 u20 20) u84 84) u107 107),Z1344,Z1344⟩,⟨Z2255,Z6424,Z2255,Z2255⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7503 u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4674 u107 107),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1477 29),Z5525,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2508 113),Z6753,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3496,(R Z7656 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4874,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1712,Z5648,Z1712,Z1712⟩,⟨(R u113 Z2714 113),(R Z7000 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3729,(R Z7832 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4078,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1192,(R Z5045 u107 107),Z1192,Z1192⟩,⟨(R u45 Z2084 45),(R Z5984 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2965,Z7288,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z358 16),(R Z4491 u107 107),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1368,(R Z5435 u103 103),Z1368,Z1368⟩,⟨(R u109 Z2315 109),Z6496,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7522,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4743 u103 103),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5555,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2524 49),(R Z6824 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3548,(R Z7685 u88 88),Z3548,Z3548⟩⟩,⟨⟨(R Z907 u20 20),(R (R (R Z4944 u20 20) u84 84) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1788 u36 36),(R Z5682 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2763,(R Z7067 u64 64),Z2763,Z2763⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,(R Z4971 u103 103),Z988,Z988⟩,⟨(R u45 Z1880 45),(R Z5728 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u63 Z2796 63),(R Z7136 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z194,(R (R Z4272 u20 20) u84 84),Z194,Z194⟩,⟨(R Z1227 u20 20),(R (R Z5343 u20 20) u84 84),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2175,Z6096,Z2175,Z2175⟩,⟨(R u63 Z3012 63),(R (R Z7342 u64 64) u88 88),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4540,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1408,Z5476,Z1408,Z1408⟩,⟨(R u109 Z2358 109),Z6588,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3339,Z7552,Z3339,Z3339⟩⟩,⟨⟨Z589,Z4808,Z589,Z589⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5593,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2578 49),Z6879,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3632,Z7725,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3994,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1116,(R Z4994 u103 103),Z1116,Z1116⟩,⟨(R Z1972 u104 104),(R Z5796 u107 107),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u40 Z2846 40),(R Z7203 u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z277,(R (R Z4308 u20 20) u84 84),Z277,Z277⟩,⟨Z1316,(R (R Z5371 u20 20) u84 84),Z1316,Z1316⟩,⟨Z2209,Z6244,Z2209,Z2209⟩,⟨(R u60 Z3067 60),(R Z7489 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u14 Z477 14),(R (R Z4627 u103 103) u107 107),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1445,Z5509,Z1445,Z1445⟩,⟨(R Z2482 u104 104),Z6680,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3427,(R Z7629 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z617 u80 80),(R Z4841 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1655 u80 80),(R Z5625 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2617 113),(R Z6975 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3692,Z7789,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4030,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z5027,Z1148,Z1148⟩,⟨(R u40 Z2039 40),(R Z5833 u103 103),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2921 113),Z7245,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z325 u15 15),Z4414,(R Z325 u15 15),(R Z325 u15 15)⟩,⟨Z1349,(R (R (R Z5403 u20 20) u84 84) u107 107),Z1349,Z1349⟩,⟨(R u100 Z2279 100),Z6440,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R Z3183 u61 61),(R Z7508 u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z512,(R Z4687 u107 107),Z512,Z512⟩,⟨(R u93 Z1486 93),Z5530,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),(R Z6763 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3503,(R Z7669 u88 88),Z3503,Z3503⟩⟩,⟨⟨(R u16 Z797 16),(R Z4879 u103 103),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1736 u36 36),(R Z5657 u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2731,Z7028,Z2731,Z2731⟩,⟨Z3739,(R Z7836 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4094,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1197 u88 88),(R (R Z5313 u20 20) u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2133 u107 107),Z6008,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2979,(R Z7292 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u40 Z363 40),Z4519,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1377,Z5441,Z1377,Z1377⟩,⟨(R u109 Z2320 109),Z6516,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3310,Z7528,Z3310,Z3310⟩⟩,⟨⟨Z567,Z4749,Z567,Z567⟩,⟨(R u29 Z1507 29),(R Z5561 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2528 49),Z6830,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3566,Z7692,Z3566,Z3566⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4948 u20 20) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1847 100),Z5688,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2771,Z7085,Z2771,Z2771⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z954,Z4955,Z954,Z954⟩,⟨(R u100 Z1858 100),(R Z5696 u107 107),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2776,Z7091,Z2776,Z2776⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z4101,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1205,(R (R Z5323 u20 20) u84 84),Z1205,Z1205⟩,⟨Z2151,Z6036,Z2151,Z2151⟩,⟨(R Z2993 u124 124),Z7311,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),Z4526,(R u40 (R u16 Z368 16) 40),(R u40 (R u16 Z368 16) 40)⟩,⟨Z1385,(R Z5448 u107 107),Z1385,Z1385⟩,⟨Z2329,Z6536,Z2329,Z2329⟩,⟨(R (R Z3315 u124 124) u127 127),Z7534,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z573,(R (R Z4788 u20 20) u84 84),Z573,Z573⟩,⟨(R u93 Z1528 93),Z5568,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2550 113),Z6837,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3589,Z7701,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),Z4977,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,Z5736,Z1924,Z1924⟩,⟨Z2820,Z7165,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4284 u20 20) u84 84) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1266 29),(R (R Z5350 u20 20) u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2183,Z6152,Z2183,Z2183⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),Z7351,(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4592 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,(R Z5483 u103 103),Z1413,Z1413⟩,⟨(R u45 Z2383 45),Z6636,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3357,Z7559,Z3357,Z3357⟩⟩,⟨⟨Z600,Z4815,Z600,Z600⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5601,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2590 49),(R Z6905 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3642,Z7736,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4007,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,Z5003,Z1128,Z1128⟩,⟨(R u40 Z1978 40),(R Z5805 u107 107),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u40 Z2856 40),(R Z7228 u88 88),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R Z294 u78 78),Z4344,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1328,(R (R Z5386 u20 20) u84 84),Z1328,Z1328⟩,⟨Z2243,Z6384,Z2243,Z2243⟩,⟨(R (R u60 Z3075 60) u64 64),Z7495,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z495,(R Z4651 u107 107),Z495,Z495⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5515 u107 107),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6712 u64 64),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3455,(R Z7638 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4852,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5633,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2660 100),Z6982,(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3715,(R Z7795 u64 64),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4058 u20 20) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1160,(R Z5034 u103 103),Z1160,Z1160⟩,⟨(R u40 Z2050 40),Z5848,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2942,(R Z7264 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u79 Z334 79),(R Z4448 u107 107),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1355,(R (R Z5413 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u45 Z2298 45),(R Z6468 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3207,Z7513,Z3207,Z3207⟩⟩,⟨⟨Z536,(R (R Z4735 u20 20) u84 84),Z536,Z536⟩,⟨(R u93 Z1493 93),Z5537,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),Z6775,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3536,(R (R Z7677 u64 64) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4899,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,Z5673,Z1756,Z1756⟩,⟨Z2747,(R Z7033 u64 64),Z2747,Z2747⟩,⟨Z3767,Z7846,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z960 u20 20),(R Z4960 u107 107),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5718,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2782,(R Z7116 u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u100 Z174 100),Z4115,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1215,(R (R Z5331 u20 20) u84 84),Z1215,Z1215⟩,⟨Z2156,Z6060,Z2156,Z2156⟩,⟨(R Z2998 u124 124),Z7318,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u40 Z372 40),(R Z4531 u107 107),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1391,Z5457,Z1391,Z1391⟩,⟨(R u45 Z2335 45),Z6556,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3320,(R Z7538 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u16 Z578 16),(R (R (R Z4793 u20 20) u84 84) u107 107),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1535 93),(R Z5575 u107 107),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2554 113),(R Z6855 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3595,Z7713,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1091,(R Z4983 u103 103),Z1091,Z1091⟩,⟨(R u40 Z1937 40),Z5743,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7174,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z247,(R (R Z4293 u20 20) u84 84),Z247,Z247⟩,⟨(R u93 Z1287 93),(R (R Z5358 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2187,Z6200,Z2187,Z2187⟩,⟨(R u60 Z3054 60),(R Z7387 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4606,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1420 60),Z5490,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6652 u64 64),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3382,(R Z7566 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z607,Z4827,Z607,Z607⟩,⟨(R u16 Z1620 16),Z5606,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2604 113),(R Z6931 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3649,Z7760,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4020 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,Z5007,Z1140,Z1140⟩,⟨(R u40 Z1987 40),(R Z5819 u103 103),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2871,(R Z7236 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z298 u78 78),Z4364,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1337,(R (R (R Z5392 u20 20) u84 84) u103 103),Z1337,Z1337⟩,⟨Z2249,Z6408,Z2249,Z2249⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7499,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z505,Z4666,Z505,Z505⟩,⟨(R u29 Z1470 29),Z5521,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2505 49),Z6748,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3472,(R Z7643 u88 88),Z3472,Z3472⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4868 u103 103),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5639 u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2682 49),Z6990,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3722,Z7825,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4066,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1172,Z5040,Z1172,Z1172⟩,⟨(R u40 (R Z2055 u36 36) 40),Z5956,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R u60 Z2958 60),Z7285,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z353,Z4464,Z353,Z353⟩,⟨Z1359,(R Z5425 u107 107),Z1359,Z1359⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6484 u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7518,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u79 Z544 79),Z4739,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1500,Z5552,Z1500,Z1500⟩,⟨(R u113 Z2521 113),Z6804,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3545,(R (R Z7681 u64 64) u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4940 u20 20) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1783,Z5678,Z1783,Z1783⟩,⟨Z2754,Z7042,Z2754,Z2754⟩,⟨Z3795,(R Z7850 u64 64),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z984 u84 84),Z4967,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5725 u103 103),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2786,Z7124,Z2786,Z2786⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z4262 u20 20) u84 84),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1223 u20 20),(R (R Z5336 u20 20) u84 84),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2162,Z6084,Z2162,Z2162⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7336 u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4536,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1396,(R Z5473 u103 103),Z1396,Z1396⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6576,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3333,Z7549,Z3333,Z3333⟩⟩,⟨⟨(R u16 Z583 16),Z4801,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5587,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2558 113),Z6875,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3615,Z7720,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3988 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,Z4987,Z1108,Z1108⟩,⟨Z1967,(R Z5791 u103 103),Z1967,Z1967⟩,⟨Z2841,Z7183,Z2841,Z2841⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4298 u20 20) u84 84),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1309,(R (R (R Z5367 u20 20) u84 84) u107 107),Z1309,Z1309⟩,⟨Z2198,Z6224,Z2198,Z2198⟩,⟨(R u60 Z3061 60),Z7393,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u14 Z472 14),Z4616,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u60 Z1432 60),(R Z5497 u107 107),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6668,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3413,Z7616,Z3413,Z3413⟩⟩,⟨⟨(R Z614 u80 80),Z4836,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1645,Z5620,Z1645,Z1645⟩,⟨(R u113 Z2614 113),(R Z6959 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3689,Z7780,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4026 u107 107),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1144 u88 88),Z5022,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z2033 40),(R (R Z5826 u103 103) u107 107),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7242,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z321 u15 15),(R Z4399 u107 107),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1346,(R (R Z5398 u20 20) u84 84),Z1346,Z1346⟩,⟨(R u60 Z2258 60),Z6428,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7505 u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z509,(R Z4676 u107 107),Z509,Z509⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5526 u107 107),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2509 113),Z6757,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3498,(R Z7657 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4876 u103 103),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R Z1733 u36 36),Z5654,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2719 113),(R Z7008 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3733,Z7833,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4080,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,Z5047,Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z5988,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2966,(R Z7289 u64 64),Z2966,Z2966⟩⟩,⟨⟨Z359,(R Z4492 u107 107),Z359,Z359⟩,⟨Z1369,Z5436,Z1369,Z1369⟩,⟨(R u109 Z2316 109),Z6500,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3304,Z7524,Z3304,Z3304⟩⟩,⟨⟨(R Z562 u107 107),Z4744,(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R u29 Z1504 29),Z5557,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2525 49),(R Z6825 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3550,(R (R Z7686 u64 64) u88 88),Z3550,Z3550⟩⟩,⟨⟨Z926,(R (R Z4945 u20 20) u84 84),Z926,Z926⟩,⟨(R Z1789 u36 36),(R Z5683 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2764,Z7082,Z2764,Z2764⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1042,Z4972,Z1042,Z1042⟩,⟨(R u45 Z1885 45),(R Z5730 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2797,(R Z7144 u64 64),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4277 u20 20) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,(R (R (R Z5344 u20 20) u84 84) u103 103),Z1254,Z1254⟩,⟨Z2176,(R Z6100 u64 64),Z2176,Z2176⟩,⟨(R u63 Z3016 63),Z7343,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4546,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1409,Z5477,Z1409,Z1409⟩,⟨(R u109 Z2360 109),Z6592,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3341,Z7553,Z3341,Z3341⟩⟩,⟨⟨Z593,Z4809,Z593,Z593⟩,⟨(R u93 Z1580 93),Z5594,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2579 49),(R Z6880 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3633,Z7727,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4000,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1117,(R Z4996 u107 107),Z1117,Z1117⟩,⟨(R Z1973 u104 104),Z5797,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2847,Z7206,Z2847,Z2847⟩⟩,⟨⟨Z285,Z4314,Z285,Z285⟩,⟨Z1317,(R (R (R Z5382 u20 20) u84 84) u103 103),Z1317,Z1317⟩,⟨Z2210,Z6260,Z2210,Z2210⟩,⟨(R u60 Z3068 60),Z7490,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4636 u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1451,Z5510,Z1451,Z1451⟩,⟨(R (R Z2483 u80 80) u104 104),Z6684,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3434,Z7630,Z3434,Z3434⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4845,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5626 u103 103) u107 107),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2626,(R Z6977 u88 88),Z2626,Z2626⟩,⟨Z3696,(R Z7790 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4034,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1149,(R Z5029 u103 103),Z1149,Z1149⟩,⟨(R u40 Z2040 40),(R Z5838 u107 107),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2927 113),Z7246,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4415,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1350,(R (R (R Z5404 u20 20) u84 84) u107 107),Z1350,Z1350⟩,⟨Z2281,Z6444,Z2281,Z2281⟩,⟨Z3195,(R Z7509 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z522,Z4704,Z522,Z522⟩,⟨(R u93 Z1488 93),Z5533,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2513 113),(R Z6767 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,(R Z7671 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u16 (R Z802 u15 15) 16),(R Z4881 u103 103),(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u100 Z1749 100),Z5658,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2734,Z7029,Z2734,Z2734⟩,⟨Z3741,Z7838,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z141,Z4095,Z141,Z141⟩,⟨(R Z1198 u88 88),(R (R Z5316 u20 20) u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2136,Z6012,Z2136,Z2136⟩,⟨Z2982,Z7307,Z2982,Z2982⟩⟩,⟨⟨(R u16 Z364 16),Z4520,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1380,Z5443,Z1380,Z1380⟩,⟨(R u109 Z2322 109),Z6520,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7529,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z569,(R (R Z4784 u20 20) u84 84),Z569,Z569⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5562 u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2530 49),Z6832,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3570,Z7694,Z3570,Z3570⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4950 u20 20) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1848 100),Z5689,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2772,Z7086,Z2772,Z2772⟩,Z3824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30456 ok30456)
