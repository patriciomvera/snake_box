import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s31350 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201096216) (lf 57349) (lf 57349)) (node (lf 3154485291) (lf 131955757547606) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852101) (lf 7969741112153366380552) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507057627309) (lf 135247849717808) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 110511187435657) (lf 1080962877555081268) (lf 110511187435657) (lf 110511187435657)) (node (lf 62126769446957) (lf 1008905279020630068) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395921) (lf 8707754992490189996044) (lf 53331750395921) (lf 53331750395921)) (node (lf 135805995245751) (lf 118760544075846) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 79724123619464) (lf 8855355968876922372112) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651925142) (lf 9372026971011221946454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972287513) (lf 140747421122580) (lf 48933972287513) (lf 48933972287513)) (lf 3244301)) (node (node (lf 101715094446217) (lf 112161729380396) (lf 101715094446217) (lf 101715094446217)) (node (lf 532543) (lf 138001057972280) (lf 532543) (lf 532543)) (node (lf 140752589668568) (lf 107763145932836) (lf 140752589668568) (lf 140752589668568)) (lf 3211601))) (node (node (node (lf 1335443) (lf 11677491246) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 8855337969871575646252) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 118760746303624) (lf 7231952413996934955016) (lf 118760746303624) (lf 118760746303624)) (node (lf 16175194287) (lf 140753998102576) (lf 16175194287) (lf 16175194287))) (node (node (lf 81000834017446539126980612) (lf 112163273277516) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325255864357) (lf 900819989354315830) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610181) (lf 91268994875406) (lf 64327403610181) (lf 64327403610181)) (node (lf 206716105818168) (lf 2097232) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 46732801122309) (lf 10201563160) (lf 46732801122309) (lf 46732801122309)) (node (lf 3825639449) (lf 698136016963354636) (lf 3825639449) (lf 3825639449)) (node (lf 680011) (lf 8707610882799672016918) (lf 680011) (lf 680011)) (lf 3375401)) (node (node (lf 532505) (lf 11677958190) (lf 532505) (lf 532505)) (node (lf 4362575921) (lf 1269840) (lf 4362575921) (lf 4362575921)) (node (lf 1925315) (lf 828753594659766310) (lf 1925315) (lf 1925315)) (lf 3375457))) (node (node (node (lf 11074183301) (lf 1597524) (lf 11074183301) (lf 11074183301)) (node (lf 26941189316623) (lf 8265006131814288850990) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 1107960283043332104) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1657386792527724592) (lf 118759604551736) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 3154255887) (lf 7526956208386795044880) (lf 3154255887) (lf 3154255887)) (node (lf 134702322458773) (lf 1080969471202066496) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 129751902421006) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544902398014) (lf 135255768875116) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 118207768879251) (lf 8264952076524132401176) (lf 118207768879251) (lf 118207768879251)) (node (lf 516139) (lf 1130511268676403222) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 10066984982) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3506487)) (node (node (lf 3557138469) (lf 117659958689846) (lf 3557138469) (lf 3557138469)) (node (lf 1630403) (lf 630578717843881992) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 1153029267886997542) (lf 7449927751) (lf 7449927751)) (lf 3408249))) (node (node (node (lf 10134610055) (lf 783720904101576748) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664260774) (lf 8855446057362144362542) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040681671) (lf 9076473701182937939980) (lf 16040681671) (lf 16040681671)) (node (lf 8389566549) (lf 140750642348100) (lf 8389566549) (lf 8389566549))) (node (node (lf 26939175854089) (lf 139647641436176) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104703966975552176150) (lf 9371954905720602493000) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8191327264458147414166) (lf 9932505108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141303419248833)) (node (node (lf 1677910025) (lf 8855355973274968883224) (lf 1677910025) (lf 1677910025)) (node (lf 2056363) (lf 91269867634726) (lf 2056363) (lf 2056363)) (node (lf 1040479) (lf 8707610890496253411364) (lf 1040479) (lf 1040479)) (lf 3227973)) (node (node (lf 1035927981531652258) (lf 123158724870216) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736542807803314182) (lf 6124994647185017716744) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943819) (lf 1098979471933243440) (lf 16040943819) (lf 16040943819)) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 810737553325326360) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 15033401440) (lf 11745452171) (lf 11745452171)) (node (lf 12101460473106039095364) (lf 9076545756577952743432) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1080994218401956012) (lf 1071975465952673840) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 900803497552822404) (lf 963875879145463872) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7583703057) (lf 1008905280899776564) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192721) (lf 1107962482066587660) (lf 62128917192721) (lf 62128917192721)) (node (lf 135805189939383) (lf 135253218738246) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 9731948680) (lf 1080943083728535568) (lf 9731948680) (lf 9731948680)) (node (lf 1515577) (lf 698139315229851656) (lf 1515577) (lf 1515577)) (node (lf 5973286937) (lf 129752305074196) (lf 5973286937) (lf 5973286937)) (lf 3277077)) (node (node (lf 828746454143238280) (lf 131952938975276) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523341879) (lf 107762542051396) (lf 8523341879) (lf 8523341879)) (node (lf 876647) (lf 11006509092) (lf 876647) (lf 876647)) (lf 3391829))) (node (node (node (lf 872488965) (lf 13087719478) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 1008900880974118956) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 8707691939896383438856) (lf 15772262603) (lf 15772262603)) (node (lf 16040911023) (lf 107764488110136) (lf 16040911023) (lf 16040911023))) (node (node (lf 112709673787531) (lf 10939760724) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025198314593337364) (lf 8855401025763917086774) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 972855590743572494) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1024123) (lf 1108019656671526992) (lf 1024123) (lf 1024123))) (node (node (lf 810731505810817156) (lf 7084324427007554584600) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288719541) (lf 85221547048972) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 10066722838) (lf 1810635) (lf 1810635)) (lf 3391789)) (node (node (lf 794689) (lf 109963242962996) (lf 794689) (lf 794689)) (node (lf 141300197728441) (lf 16846094424) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 11140464678) (lf 1876069) (lf 1876069)) (lf 3490145))) (node (node (node (lf 2617319431) (lf 15033720928) (lf 2617319431) (lf 2617319431)) (node (lf 91276186993368266130636814) (lf 900815588623450158) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 112713566560397) (lf 129751499767816) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175186156) (lf 135252279214136) (lf 16175186156) (lf 16175186156))) (node (node (lf 96216999387271) (lf 94567664025616) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002839869819446395028) (lf 9371909865326282195008) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215052822) (lf 7969669061156398088212) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304358953151) (lf 17181868148) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 118209782145171) (lf 8264961083723387158552) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548467) (lf 1130538756467507222) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 9002983967960930648086) (lf 8389402717) (lf 8389402717)) (lf 3440955)) (node (node (lf 125906229436549) (lf 139650191573046) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 639585919246123016) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 1071947978161913894) (lf 6912794663) (lf 6912794663)) (lf 3539321))) (node (node (node (lf 13355901063) (lf 918828892922937388) (lf 13355901063) (lf 13355901063)) (node (lf 3288719405) (lf 7527091336166825705524) (lf 3288719405) (lf 3288719405)) (node (lf 16040648847) (lf 76971183046668) (lf 16040648847) (lf 16040648847)) (node (lf 16443654372) (lf 9076770969544670511172) (lf 16443654372) (lf 16443654372))) (node (node (lf 44533509398543) (lf 8855211853688846254096) (lf 44533509398543) (lf 44533509398543)) (node (lf 105015777091751) (lf 1008918473160163404) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 7969822183543728963604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141303352131776)) (node (node (lf 3825410069) (lf 83571205898264) (lf 3825410069) (lf 3825410069)) (node (lf 4362575925) (lf 1062940781927301158) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 891802890870849572) (lf 1827031) (lf 1827031)) (lf 3211591)) (node (node (lf 3288653861) (lf 13690896460) (lf 3288653861) (lf 3288653861)) (node (lf 13490512007) (lf 82472499068936) (lf 13490512007) (lf 13490512007)) (node (lf 68727060930637) (lf 107757508788272) (lf 68727060930637) (lf 68727060930637)) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 89620399226904) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 17046683772) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502125765) (lf 74772159791112) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826572574767) (lf 16375513136) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9597722763) (lf 1080973869248479299) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 7527136373262611120182) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078722576) (lf 129751768203276) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1112522164304265398) (lf 14496235600) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12013707411) (lf 100065759117336) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 1130512367248523272) (lf 4362543159) (lf 4362543159)) (node (lf 123709622395033) (lf 1153055654958497812) (lf 123709622395033) (lf 123709622395033)) (lf 3408159)) (node (node (lf 972878684850667656) (lf 100067235512366) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575607) (lf 16845930564) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 129753378816036) (lf 1990885) (lf 1990885)) (lf 3408215))) (node (node (node (lf 4630814725) (lf 13423108168) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884109) (lf 963864886579478572) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 9076680864566774104072) (lf 1679437) (lf 1679437)) (node (lf 62129856946257) (lf 7969885253729721565240) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 112711552868493) (lf 117656066375747) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702591025331) (lf 9372026953419035902006) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726246480931749908) (lf 107761669537806) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056427) (lf 130856380121176) (lf 2056427) (lf 2056427))) (node (node (lf 98966046916740) (lf 8264916047727113371672) (lf 98966046916740) (lf 98966046916740)) (node (lf 105565532897460) (lf 85221681004558) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827019) (lf 101165136543766) (lf 1827019) (lf 1827019)) (lf 3457327)) (node (node (lf 1297089473536000016) (lf 123157382692916) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 140750441922748) (lf 16846274670) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443613413) (lf 140748628820006) (lf 16443613413) (lf 16443613413)) (lf 3309935))) (node (node (node (lf 4764852231) (lf 16107044931) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943850287122137102) (lf 900815591307804718) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886822541) (lf 17180983304) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 7969885260326791331908) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 105562780467216) (lf 11745222791) (lf 11745222791)) (node (lf 31339772698647) (lf 8855355999663247949896) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 1153003977911222292) (lf 122610110881943) (lf 122610110881943)) (lf 9445881521099734106334)) (node (node (lf 963870386017198226) (lf 900803493995544600) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564851) (lf 11007123492) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 17181098006) (lf 15101305037) (lf 15101305037)) (lf 3375425)) (node (node (lf 1026919682161262724) (lf 117660629778496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 112713432342661) (lf 5534689829625983565832) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781959) (lf 134151559610406) (lf 16577781959) (lf 16577781959)) (lf 3391869))) (node (node (node (lf 4899086345) (lf 107213927448620) (lf 4899086345) (lf 4899086345)) (node (lf 4362477615) (lf 8265006135112823734324) (lf 4362477615) (lf 4362477615)) (node (lf 130855441318030) (lf 1107962482066325516) (lf 130855441318030) (lf 130855441318030)) (node (lf 16443539636) (lf 135253084520516) (lf 16443539636) (lf 16443539636))) (node (node (lf 3288473613) (lf 783705508321542160) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 1008918475039309900) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401685) (lf 107762072190996) (lf 5973401685) (lf 5973401685)) (lf 3416479)) (node (node (lf 5973155865) (lf 1008889887736987672) (lf 5973155865) (lf 5973155865)) (node (lf 8389107765) (lf 16844980272) (lf 8389107765) (lf 8389107765)) (node (lf 6510321745) (lf 1107975676205858852) (lf 6510321745) (lf 6510321745)) (lf 3424585)) (node (node (lf 3288653833) (lf 13691224140) (lf 3288653833) (lf 3288653833)) (node (lf 8486466154191170060422) (lf 90169080578056) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110016382146554406048989228) (lf 140750642249776) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 900827137522073616)))) (node (node (node (node (lf 1597575) (lf 11544059948) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 8264961094718503436332) (lf 59926403915789) (lf 59926403915789)) (node (lf 118760746303684) (lf 1071931485487235080) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194343) (lf 140753326932016) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 112163272949836) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 9371810780636921724982) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 1153051256375050252) (lf 14430134419) (lf 14430134419)) (node (lf 7986913337) (lf 15838576720) (lf 7986913337) (lf 7986913337))) (node (node (lf 14161436819) (lf 10201235480) (lf 14161436819) (lf 14161436819)) (node (lf 4362543157) (lf 10402988040) (lf 4362543157) (lf 4362543157)) (node (lf 1008925627905540248) (lf 1153011674626949142) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3309861)) (node (node (lf 188431) (lf 11677630510) (lf 188431) (lf 188431)) (node (lf 17114325175) (lf 1130522267014070342) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 17181212708) (lf 1990887) (lf 1990887)) (lf 3391835))) (node (node (node (lf 13221568645) (lf 13690830915) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763674252) (lf 1144008871808827436) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928820162629) (lf 9127460872) (lf 59928820162629) (lf 59928820162629)) (node (lf 1657386792662171728) (lf 12348686392) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 918828891648401546) (lf 139646433460291) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702859493557) (lf 918839882737614912) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254295) (lf 1071934784022380558) (lf 65426915254295) (lf 65426915254295)) (node (lf 14020088513050138345532) (lf 9076897081329353392216) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5838675991) (lf 7084333434206809341976) (lf 5838675991) (lf 5838675991)) (node (lf 516157) (lf 698140415546802196) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 107762206408726) (lf 2056403) (lf 2056403)) (lf 3359031)) (node (node (lf 1368227) (lf 105565330604086) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 2097307) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 9002839861568947552294) (lf 16443547813) (lf 16443547813)) (lf 3457393))) (node (node (node (lf 9597689991) (lf 1597564) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971407) (lf 8265060175009817395246) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062962225558880396) (lf 639588116121894924) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880243) (lf 972885277557784644) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973581) (lf 117657408552976) (lf 1140973581) (lf 1140973581)) (node (lf 65424633159703) (lf 8265105225299742343240) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 747678905225494548) (lf 135804116164807) (lf 135804116164807)) (lf 9408965512754617893054)) (node (node (lf 1253401) (lf 900803496679899160) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 1130537657895387172) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 1153056754604359702) (lf 8523620447) (lf 8523620447)) (lf 3522881)) (node (node (lf 88859811120685952352403462) (lf 139650862661696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 7969660047360073564168) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 1153056755678101542) (lf 7449976939) (lf 7449976939)) (lf 3506557))) (node (node (node (lf 110511187370119) (lf 864786796906020910) (lf 110511187370119) (lf 110511187370119)) (node (lf 62125695688721) (lf 8855337974269622157364) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750395977) (lf 7969876222341210996748) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986667575) (lf 1153055658179723332) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957257) (lf 7527136352371890192400) (lf 5435957257) (lf 5435957257)) (node (lf 135802505322663) (lf 123153624596564) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401625) (lf 1153030366190682132) (lf 5973401625) (lf 5973401625)) (lf 3383707)) (node (node (lf 119307280507029) (lf 98967589650476) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058221) (lf 129752774836272) (lf 12685058221) (lf 12685058221)) (node (lf 141302345474265) (lf 9002839860469435924516) (lf 141302345474265) (lf 141302345474265)) (lf 3440973)) (node (node (lf 3825508361) (lf 16107044948) (lf 3825508361) (lf 3825508361)) (node (lf 40136939708425) (lf 1153011673687425032) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057873069) (lf 118753162035248) (lf 132507057873069) (lf 132507057873069)) (lf 1080971122617221136))))) (node (node (node (node (node (lf 90117) (lf 13087473688) (lf 90117) (lf 90117)) (node (lf 11745468587) (lf 14362312790) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 91268592222216) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497500845) (lf 17180524592) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 684626317392527492) (lf 98966986260532) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 62125695672337) (lf 1144013269855010868) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418129) (lf 972854491232206860) (lf 62127843418129) (lf 62127843418129)) (node (lf 140204310323415) (lf 9002983994349209714758) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 79724123619464) (lf 918813497142902800) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076626847213796245654) (lf 1080987064193646688) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385241) (lf 118757188632596) (lf 5973385241) (lf 5973385241)) (lf 3162383)) (node (node (lf 119307280490633) (lf 11543412780) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523358271) (lf 12349300792) (lf 8523358271) (lf 8523358271)) (node (lf 140752589652184) (lf 1153029267752779812) (lf 140752589652184) (lf 140752589652184)) (lf 3244369))) (node (node (node (lf 1597587) (lf 12080930868) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307602444) (lf 8265060173910305767468) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 118760746287240) (lf 828737103596027912) (lf 118760746287240) (lf 118760746287240)) (node (lf 17114718443) (lf 7305793459875714990136) (lf 17114718443) (lf 17114718443))) (node (node (lf 9887797121270329483274) (lf 1144026463994478659) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 64325255864341) (lf 9371846809433940754486) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 828740400520232974) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693418338862694456) (lf 1099008059235991632) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 83418980840614172431630340) (lf 139648178307096) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 532537) (lf 738675560435449868) (lf 532537) (lf 532537)) (node (lf 12765696389844770111562) (lf 9076545764274534137878) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3424553)) (node (node (lf 794649) (lf 139649654702126) (lf 794649) (lf 794649)) (node (lf 4362543153) (lf 2056272) (lf 4362543153) (lf 4362543153)) (node (lf 1990851) (lf 882796790993518630) (lf 1990851) (lf 1990851)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 14362632278) (lf 13221666949) (lf 13221666949)) (node (lf 61026184060967) (lf 8855301942174068244526) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344237589254090412032012) (lf 140746615816200) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 141303419363565) (lf 8707836081472738623544) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9961448974183116652550) (lf 684626313834856464) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6936804533563976614036) (lf 105561438453824) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103366625961301253300994070) (lf 134149948997646) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14093884496544365527102) (lf 17181802604) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 100615582834823) (lf 810731504132325400) (lf 100615582834823) (lf 100615582834823)) (node (lf 417835) (lf 10403102742) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 1062931982679932950) (lf 1810525) (lf 1810525)) (lf 3522871)) (node (node (lf 88255274414894044026257412) (lf 123157516910646) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 630578719991365640) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 108862791794726) (lf 7449927719) (lf 7449927719)) (lf 3424633))) (node (node (node (lf 11208351879) (lf 810742501865848876) (lf 11208351879) (lf 11208351879)) (node (lf 1071952929991475342) (lf 1008901982364893230) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 13624729743) (lf 7231862344203410636812) (lf 13624729743) (lf 13624729743)) (node (lf 8389566517) (lf 118760409858116) (lf 8389566517) (lf 8389566517))) (node (node (lf 44531361898505) (lf 6420241635954756255760) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407757334) (lf 1080973870054113352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 1062930883168043028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304291786976)) (node (node (lf 3825410071) (lf 918817895189413912) (lf 3825410071) (lf 3825410071)) (node (lf 2056347) (lf 137999850012710) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 9002758795676143108132) (lf 15101321431) (lf 15101321431)) (lf 3260741)) (node (node (lf 1035923583015338118) (lf 131954818023496) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 7305586267904576503816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 1107986671322202160) (lf 16040943787) (lf 16040943787)) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 864774695835664408) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 139653010145376) (lf 15772016811) (lf 15772016811)) (node (lf 99135164195684672269221896) (lf 828737101985349640) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1067481769849749676) (lf 1098997064119550000) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 900803498022609030) (lf 109956800512067) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1466419) (lf 9371954894725486215220) (lf 1466419) (lf 1466419)) (node (lf 12396644407632368042000) (lf 140746884251660) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1144050111280365782) (lf 17181491270) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 9731932296) (lf 94568200896536) (lf 9731932296) (lf 9731932296)) (node (lf 3825655861) (lf 698140414741495816) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509769) (lf 130851816718356) (lf 123709622509769) (lf 123709622509769)) (lf 3408153)) (node (node (lf 972861642219094152) (lf 11543740460) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516143) (lf 138001863278660) (lf 516143) (lf 516143)) (node (lf 843811) (lf 118758262374436) (lf 843811) (lf 843811)) (lf 3424597))) (node (node (node (lf 4630585349) (lf 12886237248) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 1080958476085788716) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 9002839845076273135624) (lf 13758980235) (lf 13758980235)) (node (lf 17114718383) (lf 9002893914660080746552) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552835723) (lf 8322187331) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593222676) (lf 8855446061760190873654) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762089264516544363790356) (lf 1098956382188994574) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1040507) (lf 140753863868496) (lf 1040507) (lf 1040507))) (node (node (lf 83572884127876) (lf 7527046284777389129752) (lf 83572884127876) (lf 83572884127876)) (node (lf 101717107974297) (lf 10403020812) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056413) (lf 1062931982679670806) (lf 2056413) (lf 2056413)) (lf 3457325)) (node (node (lf 4362280977) (lf 112162266251316) (lf 4362280977) (lf 4362280977)) (node (lf 106115624304824) (lf 15838961772) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 1071947978161651750) (lf 7315693637) (lf 7315693637)) (lf 3514795))) (node (node (node (lf 4764803079) (lf 15033172035) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122169894) (lf 7896107279136445759534) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886871693) (lf 130851011411976) (lf 130305886871693) (lf 130305886871693)) (node (lf 140753663541484) (lf 17181376568) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731956871) (lf 95667175669776) (lf 9731956871) (lf 9731956871)) (node (lf 9002857884217955877012) (lf 8855446067257749012544) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748167) (lf 82473304375316) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304358887647) (lf 17181884534) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 118209782145159) (lf 819738703387082776) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548459) (lf 90170355744804) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 9076770944255903072278) (lf 6241820749) (lf 6241820749)) (lf 3473723)) (node (node (lf 810742502000967812) (lf 109964048269376) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 78074452492296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 118758396592166) (lf 16577847527) (lf 16577847527)) (lf 3187075))) (node (node (node (lf 13356032135) (lf 918841537910636588) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622125) (lf 8264961099116549947444) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040845455) (lf 972854491231944716) (lf 16040845455) (lf 16040845455)) (node (lf 134706416615604) (lf 129755526299716) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1140957193) (lf 774698309066784784) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 1080976068271833164) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 101165002326036) (lf 1777753) (lf 1777753)) (lf 3195139)) (node (node (lf 5972893717) (lf 963853891463200792) (lf 5972893717) (lf 5972893717)) (node (lf 4362575917) (lf 138001863180336) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 972867685371478052) (lf 17114587351) (lf 17114587351)) (lf 3227975)) (node (node (lf 3825524773) (lf 117661435084876) (lf 3825524773) (lf 3825524773)) (node (lf 127008023060679) (lf 9002686722688942260232) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930605) (lf 972885277557686320) (lf 68727060930605) (lf 68727060930605)) (lf 10939924496)))) (node (node (node (node (lf 1138823) (lf 83571205759000) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 7084333445201925619756) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 972852292208689160) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503584177088541573222) (lf 16509747248) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 11476770955) (lf 109959484866627) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 864791189650931766) (lf 16308936883) (lf 16308936883)) (node (lf 101553901350691461164236816) (lf 134149814779916) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1144050110474928310) (lf 1062968266563715152) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 14161191059) (lf 105563317338136) (lf 14161191059) (lf 14161191059)) (node (lf 3825655833) (lf 85221278613512) (lf 3825655833) (lf 3825655833)) (node (lf 123159866687688) (lf 7969732112650693017622) (lf 123159866687688) (lf 123159866687688)) (lf 3440927)) (node (node (lf 972878684850651272) (lf 105564793733166) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953575599) (lf 1062957274601717828) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 130852890460196) (lf 1876163) (lf 1876163)) (lf 3424599))) (node (node (node (lf 9463472261) (lf 13422362691) (lf 9463472261) (lf 9463472261)) (node (lf 846771849111306380) (lf 8855446056262632734764) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388921925) (lf 108860778528776) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856946225) (lf 108863999754296) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 112711552835717) (lf 1144031961552699459) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322573477) (lf 1144014369366966326) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400518164) (lf 108861181181966) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14020088513050675347548) (lf 134154915053656) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 98966248267908) (lf 8855211858086892765208) (lf 98966248267908) (lf 98966248267908)) (node (lf 101717040857240) (lf 10403037198) (lf 101717040857240) (lf 101717040857240)) (node (lf 2056415) (lf 8707691947592964833302) (lf 2056415) (lf 2056415)) (lf 3375413)) (node (node (lf 303139) (lf 131953475846196) (lf 303139) (lf 303139)) (node (lf 140750441922744) (lf 16846323828) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676933) (lf 7231952430489609371686) (lf 15906676933) (lf 15906676933)) (lf 3375473))) (node (node (node (lf 2617434119) (lf 16107724912) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943849737030778894) (lf 9371846805035894243374) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960629901) (lf 1153052355618258952) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443662547) (lf 108864805060676) (lf 16443662547) (lf 16443662547))) (node (node (lf 783705509597364358) (lf 109960827043856) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424767508519) (lf 1008916274136907848) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415303) (lf 90169885884436) (lf 135804250415303) (lf 135804250415303)) (lf 9445881521099734106302)) (node (node (lf 7896026202252887867526) (lf 7896107267041817853976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564843) (lf 16845668388) (lf 1564843) (lf 1564843)) (node (lf 15034196172) (lf 1153051257046138902) (lf 15034196172) (lf 15034196172)) (lf 3408193)) (node (node (lf 8412526040113556504708) (lf 123158187999296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907571875973) (lf 666607514862911496) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781927) (lf 17181229094) (lf 16577781927) (lf 16577781927)) (lf 3416479))) (node (node (node (lf 79791760533807327459983364) (lf 1144008874291871788) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719377) (lf 864790092823658548) (lf 3288719377) (lf 3288719377)) (node (lf 130856783528078) (lf 140746883989516) (lf 130856783528078) (lf 130856783528078)) (node (lf 2023543) (lf 17181474884) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 810727103401459728) (lf 5435957261) (lf 5435957261)) (node (lf 100617327796375) (lf 1008923970718318676) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603545) (lf 9002893894868871446548) (lf 48934106603545) (lf 48934106603545)) (lf 3449251)) (node (node (lf 84628054252196339615170568) (lf 9371954879332323426328) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8389107757) (lf 138003205521456) (lf 8389107757) (lf 8389107757)) (node (lf 6510288977) (lf 140748494602276) (lf 6510288977) (lf 6510288977)) (lf 3457353)) (node (node (lf 3825524745) (lf 139651667968076) (lf 3825524745) (lf 3825524745)) (node (lf 1646665) (lf 8707601867903835865096) (lf 1646665) (lf 1646665)) (node (lf 110016824881924623630434348) (lf 108857020432432) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 918841536031588368)))) (node (node (node (node (lf 1204363) (lf 11543273516) (lf 1204363) (lf 1204363)) (node (lf 90671650296583557193433100) (lf 8855301941074556616748) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 972888033719779464) (lf 1098953083654111240) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507192058031) (lf 1108016358136594480) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7453250302387237781643) (lf 963882476215304259) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 7896107283534492270646) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309182611) (lf 7969732108252646506510) (lf 16309182611) (lf 16309182611)) (node (lf 7986683961) (lf 15972810832) (lf 7986683961) (lf 7986683961))) (node (node (lf 7748434236364146507923) (lf 117657945423896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 16845438984) (lf 4362543157) (lf 4362543157)) (node (lf 123159866572952) (lf 747680004737122326) (lf 123159866572952) (lf 123159866572952)) (lf 3162407)) (node (node (lf 516119) (lf 117659421818926) (lf 516119) (lf 516119)) (node (lf 17114325167) (lf 13288824902) (lf 17114325167) (lf 17114325167)) (node (lf 1892547) (lf 9076897052742051069988) (lf 1892547) (lf 1892547)) (lf 3440987))) (node (node (node (lf 10000375941) (lf 13691805772) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 8264952088618760306734) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 1062924286098538504) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792662171696) (lf 1098979471933440056) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 918828891447050372) (lf 83572547584016) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973625493) (lf 918839885421969472) (lf 101716973625493) (lf 101716973625493)) (node (lf 47834326425623) (lf 140747018469390) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852565098911132447113276) (lf 1153055659521900632) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5838659591) (lf 7527055291976643887128) (lf 5838659591) (lf 5838659591)) (node (lf 499763) (lf 85222083657748) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 9076680872263355498518) (lf 1728667) (lf 1728667)) (lf 3408183)) (node (node (lf 1400995) (lf 109963377180726) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 2097403) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 9076626837863919976486) (lf 15369543845) (lf 15369543845)) (lf 3482023))) (node (node (node (lf 10134560903) (lf 17046986878) (lf 10134560903) (lf 10134560903)) (node (lf 131404458746023) (lf 8855355985369596788782) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062970472097464460) (lf 639588118269378572) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16309182643) (lf 13153992772) (lf 16309182643) (lf 16309182643))) (node (node (lf 26939175854093) (lf 123154966773776) (lf 26939175854093) (lf 26939175854093)) (node (lf 93694038668630720082395158) (lf 963880279742267464) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 91269397528596) (lf 118211661586583) (lf 118211661586583)) (lf 141304358904033)) (node (node (lf 1677910037) (lf 9371846792941266337816) (lf 1677910037) (lf 1677910037)) (node (lf 1466523) (lf 137999849750566) (lf 1466523) (lf 1466523)) (node (lf 794719) (lf 747687701318516772) (lf 794719) (lf 794719)) (lf 3547567)) (node (node (lf 100617059360903) (lf 112163608428616) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026930679425286276) (lf 81372987424776) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040960235) (lf 882806686598234160) (lf 16040960235) (lf 16040960235)) (lf 3539325))) (node (node (node (lf 84122371432581) (lf 1144009973803499566) (lf 84122371432581) (lf 84122371432581)) (node (lf 4362477613) (lf 900818889842688052) (lf 4362477613) (lf 4362477613)) (node (lf 62127843418185) (lf 107761535320076) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826975031351) (lf 1153056757691367492) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 44533509398537) (lf 864770298930003984) (lf 44533509398537) (lf 44533509398537)) (node (lf 135801968320663) (lf 131949717749844) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 9932767252) (lf 53332287332425) (lf 53332287332425)) (lf 3227913)) (node (node (lf 101715094462601) (lf 100067101294636) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 134150821412912) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 9076626836764408348708) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3457357)) (node (node (lf 3825606665) (lf 1015892) (lf 3825606665) (lf 3825606665)) (node (lf 48933703852103) (lf 7231871349203642138632) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307900154029) (lf 655408) (lf 130307900154029) (lf 130307900154029)) (lf 107212048400400))))) (node (node (node (node (node (lf 90119) (lf 774708756306296856) (lf 90119) (lf 90119)) (node (lf 11611234443) (lf 139652339056726) (lf 11611234443) (lf 11611234443)) (node (lf 48933166948361) (lf 8707610875103090622472) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080994218402152652) (lf 14496235568) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7379382255801213173892) (lf 1144013272338382900) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4362477585) (lf 963869284625989684) (lf 4362477585) (lf 4362477585)) (node (lf 62128917192777) (lf 9395896332) (lf 62128917192777) (lf 62128917192777)) (node (lf 140204310323383) (lf 129755660517446) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 79724123619464) (lf 963849490866536464) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651826838) (lf 1144037459111149664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288969) (lf 8707836061681529323540) (lf 6510288969) (lf 6510288969)) (lf 3211535)) (node (node (lf 119309428007061) (lf 117659287601196) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309039) (lf 16845832248) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 7969885242734605287460) (lf 843877) (lf 843877)) (lf 3260753))) (node (node (node (lf 7158066364012550996100) (lf 12080144436) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 8855355984270085161004) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 7969822176946659196936) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 882806687403638840) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887797121270329483268) (lf 117653516222531) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 64324987297813) (lf 1008906378532257846) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 882783596853985294) (lf 64327403610133) (lf 64327403610133)) (node (lf 206716105588792) (lf 140753326932048) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 99516071190675) (lf 6420241640352802766872) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543129) (lf 85221546786828) (lf 4362543129) (lf 4362543129)) (node (lf 1827037) (lf 828744798566744086) (lf 1827037) (lf 1827037)) (lf 3457321)) (node (node (lf 532497) (lf 100067638165556) (lf 532497) (lf 532497)) (node (lf 11806208975238779568176) (lf 129752774836304) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 91264834207782) (lf 1990819) (lf 1990819)) (lf 3440993))) (node (node (node (lf 13221798021) (lf 14362001475) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060943) (lf 9371810776238875213870) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939107644646129676) (lf 118756383326216) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140753663541484) (lf 129754720993336) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 96216999387275) (lf 8855121781696298680336) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424759972) (lf 8265105220901695832128) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 135249460641806) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 115457101795695841518534718) (lf 17181818990) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 118207768879239) (lf 7084369463003828371480) (lf 118207768879239) (lf 118207768879239)) (node (lf 11585104751533025017898) (lf 16845553686) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510321749) (lf 1107967979624726550) (lf 6510321749) (lf 6510321749)) (lf 3359035)) (node (node (lf 99517413499013) (lf 131953610063926) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 76974940848136) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 972868784883367974) (lf 7986798663) (lf 7986798663)) (lf 3449251))) (node (node (node (lf 13355835527) (lf 819749701120606252) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 9371954891426951331886) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040681615) (lf 7231871351402665394188) (lf 16040681615) (lf 16040681615)) (node (lf 7852433461) (lf 8707836088069808390212) (lf 7852433461) (lf 7852433461))) (node (node (lf 3288473615) (lf 7084324422609508073488) (lf 3288473615) (lf 3288473615)) (node (lf 101717107957927) (lf 9372026963314640552008) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 1071938082557001748) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304291786944)) (node (node (lf 5972893719) (lf 963853888913047576) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150015983770) (lf 11141341222) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843423) (lf 9076545771971115532324) (lf 1843423) (lf 1843423)) (lf 3293509)) (node (node (lf 1035927981061849222) (lf 13422788680) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430052551) (lf 675614716265152520) (lf 14430052551) (lf 14430052551)) (node (lf 9224444023324234301610) (lf 140749836845104) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 83568521404440) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 16107143280) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101460469257547055112) (lf 882780298319101960) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1080994217999302828) (lf 15838576688) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 900803498022609028) (lf 963880277192015939) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3691421747) (lf 1144013269855338548) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226405969936) (lf 118756651761676) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1144050111280365750) (lf 9076897071433748742214) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1543675923) (lf 95667712540696) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 85221278351368) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509721) (lf 134150351650836) (lf 123709622509721) (lf 123709622509721)) (lf 3490073)) (node (node (lf 972878684850667668) (lf 139649520484396) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8523341871) (lf 1130522266879852612) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 9002983975657512042532) (lf 1892581) (lf 1892581)) (lf 3473749))) (node (node (node (lf 4630618117) (lf 12885450816) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884133) (lf 94566322176044) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925323) (lf 107761266884616) (lf 1925323) (lf 1925323)) (node (lf 9372026984762366017710) (lf 9076680890955053170744) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 95117487743109) (lf 139646433132611) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973740197) (lf 1008906380411404342) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 140747018207246) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089211) (lf 140753998102608) (lf 2089211) (lf 2089211))) (node (node (lf 98966248267922) (lf 774702704428941336) (lf 98966248267922) (lf 98966248267922)) (node (lf 106115288719513) (lf 16845471756) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 1107967979624464406) (lf 1810587) (lf 1810587)) (lf 3359023)) (node (node (lf 6509764625) (lf 12080283700) (lf 6509764625) (lf 6509764625)) (node (lf 1153027620231151800) (lf 16846258284) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 1098969576328527910) (lf 7852564549) (lf 7852564549)) (lf 3195245))) (node (node (node (lf 1543626759) (lf 15033983072) (lf 1543626759) (lf 1543626759)) (node (lf 91277957880799342247591950) (lf 8265042160611307880494) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306960629957) (lf 134149546344456) (lf 130306960629957) (lf 130306960629957)) (node (lf 17181843694) (lf 1153051259327840312) (lf 17181843694) (lf 17181843694))) (node (node (lf 11745239183) (lf 98965710602256) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424645268) (lf 9371954901322555981888) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 9002686729286012026900) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304358887615) (lf 1153055660864077932) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 819738705199775878) (lf 864774696976515096) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1548443) (lf 137999715532836) (lf 1548443) (lf 1548443)) (node (lf 8389369941) (lf 129752439291926) (lf 8389369941) (lf 8389369941)) (lf 3522875)) (node (node (lf 1026919682631049378) (lf 112163071557696) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115943859833552900) (lf 9002650693891923230728) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 9002983976757023670310) (lf 16040911047) (lf 16040911047)) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 1080971124496269356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189365777) (lf 7527136372163099492404) (lf 26941189365777) (lf 26941189365777)) (node (lf 130856783528134) (lf 9395634188) (lf 130856783528134) (lf 130856783528134)) (node (lf 16443654324) (lf 130855037943876) (lf 16443654324) (lf 16443654324))) (node (node (lf 26939175837705) (lf 7084333429808762830864) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107859607) (lf 112158508220492) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 8707691946493453205524) (lf 53332287348821) (lf 53332287348821)) (lf 3219847)) (node (node (lf 3825410057) (lf 9371909843336049639448) (lf 3825410057) (lf 3825410057)) (node (lf 8389140541) (lf 138001997414448) (lf 8389140541) (lf 8389140541)) (node (lf 2089183) (lf 11006246948) (lf 2089183) (lf 2089183)) (lf 3342663)) (node (node (lf 2617548809) (lf 123158993305676) (lf 2617548809) (lf 2617548809)) (node (lf 15503909063) (lf 9076473698983914684424) (lf 15503909063) (lf 15503909063)) (node (lf 62129722466349) (lf 13153894448) (lf 62129722466349) (lf 62129722466349)) (lf 9664225296)))) (node (node (node (node (lf 1204359) (lf 1144003925751349272) (lf 1204359) (lf 1204359)) (node (lf 59926672416805) (lf 8264925065921484406828) (lf 59926672416805) (lf 59926672416805)) (node (lf 119310502125705) (lf 9127198728) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175194347) (lf 2097200) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624254603) (lf 1144024264971190339) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 7896071254737473241142) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 135249326424076) (lf 5839167571) (lf 5839167571)) (node (lf 9372058511608756486326) (lf 1098997064119550032) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12013723795) (lf 109961363914776) (lf 12013723795) (lf 12013723795)) (node (lf 466999) (lf 137997836746760) (lf 466999) (lf 466999)) (node (lf 123159866687640) (lf 90170020102166) (lf 123159866687640) (lf 123159866687640)) (lf 3490079)) (node (node (lf 1269907) (lf 109962840309806) (lf 1269907) (lf 1269907)) (node (lf 17114341567) (lf 1107993268728021060) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 134151425392676) (lf 1876131) (lf 1876131)) (lf 3490135))) (node (node (node (lf 10000343173) (lf 13423370312) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763674276) (lf 1008900882853265452) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388921869) (lf 9002902895471056437256) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 9076689898154307928120) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 774698310208405636) (lf 131949717749827) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103916265447589) (lf 900825484228100160) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 8707754993589701623822) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675347516) (lf 135254426697816) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1237015) (lf 774702707113295896) (lf 1237015) (lf 1237015)) (node (lf 105565532897432) (lf 16845488142) (lf 105565532897432) (lf 105565532897432)) (node (lf 1826971) (lf 9076626829067826954262) (lf 1826971) (lf 1826971)) (lf 3391797)) (node (node (lf 319523) (lf 12080611380) (lf 319523) (lf 319523)) (node (lf 140750441906360) (lf 16510050422) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906676901) (lf 828753596270444582) (lf 15906676901) (lf 15906676901)) (lf 3408241))) (node (node (node (lf 4764917767) (lf 1335420) (lf 4764917767) (lf 4764917767)) (node (lf 96218744414351) (lf 918829987132964910) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464516) (lf 1153055654153191432) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16443662515) (lf 9002902928456405270596) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 112159850332176) (lf 1187857) (lf 1187857)) (node (lf 65424767508503) (lf 109959484964936) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 9002749779680795328532) (lf 119311441649815) (lf 119311441649815)) (lf 9445881521099733975230)) (node (node (lf 963870386017198214) (lf 8265042148516679974936) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1564827) (lf 1062939682415673380) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 9076870023447705403414) (lf 1826911) (lf 1826911)) (lf 3440961)) (node (node (lf 1368103) (lf 131954281152576) (lf 1368103) (lf 1368103)) (node (lf 1026932878649893058) (lf 6789068426640514777096) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15503777959) (lf 9076897053841562697766) (lf 15503777959) (lf 15503777959)) (lf 3441021))) (node (node (node (lf 84122371432583) (lf 810743601377476654) (lf 84122371432583) (lf 84122371432583)) (node (lf 7583703087) (lf 900818887158333492) (lf 7583703087) (lf 7583703087)) (node (lf 130856783495310) (lf 7231952416195958210572) (lf 130856783495310) (lf 130856783495310)) (node (lf 8523800663) (lf 8781713136357328388164) (lf 8523800663) (lf 8523800663))) (node (node (lf 44533509398541) (lf 810727106085814288) (lf 44533509398541) (lf 44533509398541)) (node (lf 135801968418983) (lf 1080981565829988436) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288983) (lf 1153029266679037972) (lf 6510288983) (lf 6510288983)) (lf 3482023)) (node (node (lf 84122774184073) (lf 1080947481775046680) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 1269808) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 7231952429390097743908) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375437)) (node (node (lf 3825606693) (lf 14362001492) (lf 3825606693) (lf 3825606693)) (node (lf 44535120453701) (lf 9002749773083725561864) (lf 44535120453701) (lf 44535120453701)) (node (lf 110016824881924623227781164) (lf 13288128560) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 107212048072720)))) (node (node (node (node (lf 1335435) (lf 13087637548) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651620) (lf 7527172396562072010796) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 110514207752328) (lf 1107960283043069960) (lf 110514207752328) (lf 110514207752328)) (node (lf 17114734831) (lf 140753461166128) (lf 17114734831) (lf 17114734831))) (node (node (lf 1155085) (lf 1080976073842098252) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 8265042165009354391606) (lf 1482805) (lf 1482805)) (node (lf 1089988771729391762) (lf 90169483231246) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852466233) (lf 16375513168) (lf 7852466233) (lf 7852466233))) (node (node (lf 1220629) (lf 123155503644696) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 1062934733338279944) (lf 3825639449) (lf 3825639449)) (node (lf 778333) (lf 7305658333195195957270) (lf 778333) (lf 778333)) (lf 3227943)) (node (node (lf 1288081174635397134) (lf 123156980039726) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1144019871287656622) (lf 16845946950) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1892515) (lf 1153055656032239652) (lf 1892515) (lf 1892515)) (lf 3490139))) (node (node (node (lf 11074117765) (lf 1335380) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763625100) (lf 7084369475098456277038) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162573) (lf 1071931485487497224) (lf 59928820162573) (lf 59928820162573)) (node (lf 13577312605488510795824) (lf 1107986671322398776) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 918828891648401540) (lf 6346364587667236257808) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702591025317) (lf 963875879145603136) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641372183) (lf 118756785979406) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089087) (lf 130857722298476) (lf 2089087) (lf 2089087))) (node (node (lf 5838921751) (lf 783709906368053272) (lf 5838921751) (lf 5838921751)) (node (lf 499755) (lf 10403086356) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 108861718052886) (lf 2056395) (lf 2056395)) (lf 3424567)) (node (node (lf 1466531) (lf 112162400469046) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 140753998405750) (lf 680003) (lf 680003)) (node (lf 1099008066820014244) (lf 107763280150566) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3252619))) (node (node (node (lf 11208302727) (lf 17046683715) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 1008901980485746734) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 81373255860236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056519836713138) (lf 1098986069003206724) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361898509) (lf 131951059927056) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407855654) (lf 8855446071655795523656) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 828743699055116308) (lf 135804116066455) (lf 135804116066455)) (lf 141304358904001)) (node (node (lf 13745439023113) (lf 918817892505059352) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056371) (lf 1130511269750145062) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 7969741127546529169444) (lf 8523604055) (lf 8523604055)) (lf 3178821)) (node (node (lf 127005875364007) (lf 13422461000) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878448541828) (lf 8707529810309797806088) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726091) (lf 101160438923312) (lf 15906726091) (lf 15906726091)) (lf 3359103))) (node (node (node (lf 110510650499205) (lf 819754099167117364) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288702993) (lf 9371846808334429126708) (lf 3288702993) (lf 3288702993)) (node (lf 44535388905489) (lf 1153029266142167052) (lf 44535388905489) (lf 44535388905489)) (node (lf 140204310421719) (lf 13288210502) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5436219409) (lf 8265006115321614434320) (lf 5436219409) (lf 5436219409)) (node (lf 7010591510958326464662) (lf 139646433460308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288981) (lf 1071938082557263892) (lf 6510288981) (lf 6510288981)) (lf 3293449)) (node (node (lf 119307280507017) (lf 105564659515436) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592311) (lf 1130511270958104632) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095064) (lf 7305793448880598712356) (lf 123709958095064) (lf 123709958095064)) (lf 3490125)) (node (node (lf 1333096279248781320) (lf 17046683732) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 44535120453641) (lf 7305658325498614562824) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057823949) (lf 129749620490288) (lf 132507057823949) (lf 132507057823949)) (lf 1144021517400522768))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 783715955561054232) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 131956428636256) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 9002758780282980319240) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080994218402152620) (lf 1062968266563715120) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 900799099506311300) (lf 105558753960000) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7583834161) (lf 8855446060660679245876) (lf 7583834161) (lf 7583834161)) (node (lf 62127843385361) (lf 1062926485121794060) (lf 62127843385361) (lf 62127843385361)) (node (lf 140204310192311) (lf 134153707094086) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 9731948684) (lf 79173159387152) (lf 9731948684) (lf 9731948684)) (node (lf 9076653868811560468630) (lf 698134917183275016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288921) (lf 9002983966861419020308) (lf 6510288921) (lf 6510288921)) (lf 3244303)) (node (node (lf 119309428007049) (lf 123156845821996) (lf 119309428007049) (lf 119309428007049)) (node (lf 516151) (lf 1130512371275055172) (lf 516151) (lf 516151)) (node (lf 876645) (lf 108862657576996) (lf 876645) (lf 876645)) (lf 3375445))) (node (node (node (lf 1089541) (lf 12215148598) (lf 1089541) (lf 1089541)) (node (lf 130303739125925) (lf 9371864818334892130348) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679563) (lf 101164197019656) (lf 1679563) (lf 1679563)) (node (lf 17114718439) (lf 7969876246530466807864) (lf 17114718439) (lf 17114718439))) (node (node (lf 95117487743115) (lf 131948912214083) (lf 95117487743115) (lf 95117487743115)) (node (lf 93091568025198314593337380) (lf 8265105215404137693238) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 78070694674446) (lf 64327135043605) (lf 64327135043605)) (node (lf 206715971371064) (lf 1108016358136594512) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 99516071190661) (lf 6641602569237720039448) (lf 99516071190661) (lf 99516071190661)) (node (lf 466969) (lf 882790748511567884) (lf 466969) (lf 466969)) (node (lf 1810643) (lf 972859988790083606) (lf 1810643) (lf 1810643)) (lf 3375405)) (node (node (lf 794641) (lf 105565196386356) (lf 794641) (lf 794641)) (node (lf 141300197744825) (lf 14496784472) (lf 141300197744825) (lf 141300197744825)) (node (lf 8929278100447367282850) (lf 972868784883105830) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473761))) (node (node (node (lf 1543577607) (lf 14362894422) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 7527172397661583638574) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871749) (lf 9076770936559321677832) (lf 130305886871749) (lf 130305886871749)) (node (lf 140753663541484) (lf 134152767569976) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731956875) (lf 684626316519211024) (lf 9731956875) (lf 9731956875)) (node (lf 9002857885867424759956) (lf 8855401031261475225664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511405016791359471638) (lf 17181032462) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141304358953199) (lf 135256305746036) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 118209782161559) (lf 7896026202248525037592) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564861) (lf 1107970730551590934) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 118757322850326) (lf 6510321741) (lf 6510321741)) (lf 3391803)) (node (node (lf 125906229502117) (lf 12214829110) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 639585917098639368) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 11140726822) (lf 7986798631) (lf 7986798631)) (lf 3506553))) (node (node (node (lf 11208417415) (lf 864785697394393132) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 7379517383576880857140) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966907023) (lf 828739301008605196) (lf 14966907023) (lf 14966907023)) (node (lf 68727329169461) (lf 9002983993249698086980) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5435957263) (lf 7527046280379342618640) (lf 5435957263) (lf 5435957263)) (node (lf 101717107957911) (lf 1144024264971616328) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 828743700665794580) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141304291655872)) (node (node (lf 1677893641) (lf 1008889885857841176) (lf 1677893641) (lf 1677893641)) (node (lf 1548349) (lf 16845684774) (lf 1548349) (lf 1548349)) (node (lf 17114603743) (lf 1153012775078117412) (lf 17114603743) (lf 17114603743)) (lf 3162439)) (node (node (lf 8486322024707295297670) (lf 139651399532616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503794375) (lf 7969669054559328321544) (lf 15503794375) (lf 15503794375)) (node (lf 1941613) (lf 891820483057057840) (lf 1941613) (lf 1941613)) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 963853888912908312) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 139654083887216) (lf 1417261) (lf 1417261)) (node (lf 12101460473106039078920) (lf 891787497708060680) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1957999) (lf 15972810800) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 1008916280780783688) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 7379562420672666271798) (lf 12282405043) (lf 12282405043)) (node (lf 12396716473473078755344) (lf 8707836057283482812428) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1144050111280234678) (lf 1153055658313941062) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10134659219) (lf 98966247473176) (lf 10134659219) (lf 10134659219)) (node (lf 4362543159) (lf 1130511267736879112) (lf 4362543159) (lf 4362543159)) (node (lf 119311441666201) (lf 17181081620) (lf 119311441666201) (lf 119311441666201)) (lf 3359007)) (node (node (lf 7969822186296669536392) (lf 98967723868206) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1040447) (lf 13154607172) (lf 1040447) (lf 1040447)) (node (lf 1925349) (lf 1153040262869221412) (lf 1925349) (lf 1925349)) (lf 3359063))) (node (node (node (lf 4630683653) (lf 13087801408) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 8265105209906579554348) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663115) (lf 9002893888271801679880) (lf 1663115) (lf 1663115)) (node (lf 1974385) (lf 891813886658396216) (lf 1974385) (lf 1974385))) (node (node (lf 112709673787525) (lf 1080981565829988419) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973740181) (lf 9371954895824997842998) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974708232082422267924) (lf 101164599672846) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056435) (lf 129756868477016) (lf 2056435) (lf 2056435))) (node (node (lf 810731505810817156) (lf 7895981166252251250712) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288703129) (lf 1062934733606715404) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827027) (lf 7969822184643240591382) (lf 1827027) (lf 1827027)) (lf 3440943)) (node (node (lf 6510092305) (lf 117659824472116) (lf 6510092305) (lf 6510092305)) (node (lf 1153027620231151800) (lf 15973179502) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 1107976775717486630) (lf 6778560549) (lf 6778560549)) (lf 3285391))) (node (node (node (lf 2617368583) (lf 16107462768) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122169870) (lf 8855337970971087274030) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793800333) (lf 135249057988616) (lf 121509793800333) (lf 121509793800333)) (node (lf 17181843692) (lf 1153055657374416952) (lf 17181843692) (lf 17181843692))) (node (node (lf 11745222795) (lf 100065222246416) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 918844280784126024) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 9076473705580984451092) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204310388927) (lf 1153056760912593012) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 963853893275631750) (lf 8855301930079440338968) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2056381) (lf 882795697320525860) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 134150485868566) (lf 8389369933) (lf 8389369933)) (lf 3350935)) (node (node (lf 1026915284114751620) (lf 12885590080) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840344261) (lf 1152999579059339272) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 129753513033766) (lf 16040911015) (lf 16040911015)) (lf 3375485))) (node (node (node (lf 1122313) (lf 94568939749420) (lf 1122313) (lf 1122313)) (node (lf 62125695688749) (lf 864790090139303988) (lf 62125695688749) (lf 62125695688749)) (node (lf 122059348295822) (lf 1062926485121531916) (lf 122059348295822) (lf 122059348295822)) (node (lf 134706416615604) (lf 134153572876356) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 44531361882121) (lf 7527055287578597376016) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669479) (lf 8855446073854818779212) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 9002839851673342902292) (lf 48934106603593) (lf 48934106603593)) (lf 3227907)) (node (node (lf 5972893705) (lf 8855446045267516456984) (lf 5972893705) (lf 5972893705)) (node (lf 4094074925) (lf 10402529328) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 1098968476816900132) (lf 1843297) (lf 1843297)) (lf 3408201)) (node (node (lf 3825606695) (lf 131955086458956) (lf 3825606695) (lf 3825606695)) (node (lf 14430036103) (lf 7969732104954111623176) (lf 14430036103) (lf 14430036103)) (node (lf 68726792233005) (lf 1107993268392067120) (lf 68726792233005) (lf 68726792233005)) (lf 13087408144)))) (node (node (node (node (lf 1335431) (lf 1143997876692082712) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 8264952087519248678956) (lf 59926672416781) (lf 59926672416781)) (node (lf 119310502109321) (lf 1062924286098276360) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192090799) (lf 1099008059235991600) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11476787339) (lf 112155823800387) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 8265006136212335362102) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 17181016076) (lf 16309215443) (lf 16309215443)) (node (lf 7986913369) (lf 140751984590928) (lf 7986913369) (lf 7986913369))) (node (node (lf 14161207443) (lf 112160387203096) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 1130522262853320712) (lf 3825655833) (lf 3825655833)) (node (lf 119311374549144) (lf 9076536757075279380502) (lf 119311374549144) (lf 119311374549144)) (lf 3277089)) (node (node (lf 1269899) (lf 112161863598126) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 138001997496390) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 135250937036836) (lf 1925351) (lf 1925351)) (lf 3359067))) (node (node (node (lf 11074084997) (lf 13691543628) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 9371954890327439704108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551710789) (lf 972852292208951304) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722499121) (lf 972878680488017976) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 918813498284261508) (lf 131954482577520) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916265447573) (lf 8265042170506912530496) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254343) (lf 9530114062) (lf 65426915254343) (lf 65426915254343)) (node (lf 14020088513050675216444) (lf 17181638744) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3691192343) (lf 6641611576436974796824) (lf 3691192343) (lf 3691192343)) (node (lf 105565532881048) (lf 1062934733740933134) (lf 105565532881048) (lf 105565532881048)) (node (lf 1728715) (lf 7969876227838769135638) (lf 1728715) (lf 1728715)) (lf 3424565)) (node (node (lf 1351843) (lf 139650057355316) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 16846340214) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 101166210285606) (lf 16443547845) (lf 16443547845)) (lf 3441009))) (node (node (node (lf 4765048839) (lf 1015875) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971431) (lf 7896125293534955274286) (lf 131403384971431) (lf 131403384971431)) (node (lf 990904631520952460) (lf 6051171644292049518604) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880275) (lf 9076689904751377694788) (lf 16577880275) (lf 16577880275))) (node (node (lf 9346855575561) (lf 9664364560) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258007) (lf 1144024264971288648) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415255) (lf 1153011674492731412) (lf 135804250415255) (lf 135804250415255)) (lf 9445881521099197104318)) (node (node (lf 963870385950048390) (lf 8855337958876459368472) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056383) (lf 1098968479434702884) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 9076897045045469675542) (lf 6510338135) (lf 6510338135)) (lf 3473729)) (node (node (lf 3691372583) (lf 12885917760) (lf 3691372583) (lf 3691372583)) (node (lf 918844288368394372) (lf 666607517010395144) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1108016365720617126) (lf 1153055656166457382) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473789))) (node (node (node (lf 110510650499207) (lf 819750800632234030) (lf 110510650499207) (lf 110510650499207)) (node (lf 62126769446959) (lf 8265042163909842763828) (lf 62126769446959) (lf 62126769446959)) (node (lf 1071978770662473870) (lf 101164465455116) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8523800631) (lf 9076897070334237114436) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473609) (lf 9371765723749927010320) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 117656066375764) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401673) (lf 108861583835156) (lf 5973401673) (lf 5973401673)) (lf 3547567)) (node (node (lf 101715094462613) (lf 95669054717996) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559213) (lf 2056240) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490649) (lf 101166076067876) (lf 141302345490649) (lf 141302345490649)) (lf 3391821)) (node (node (lf 3288637449) (lf 15033172052) (lf 3288637449) (lf 3288637449)) (node (lf 48933166964805) (lf 9076536749378697986056) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507057873101) (lf 1107994367903711280) (lf 132507057873101) (lf 132507057873101)) (lf 963877532305375248)))) (node (node (node (node (lf 1597579) (lf 11678277678) (lf 1597579) (lf 1597579)) (node (lf 90673421184014633310388236) (lf 8265042159511796252716) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 972888033719779464) (lf 140746615554056) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140203907735727) (lf 140753863868464) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 42334217707533) (lf 112158508154947) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412517) (lf 8855337975369133785142) (lf 64324987412517) (lf 64324987412517)) (node (lf 46734814781461) (lf 747675608838094862) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716105818200) (lf 16509747280) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 46732801155093) (lf 131951596797976) (lf 46732801155093) (lf 46732801155093)) (node (lf 466997) (lf 140754333794312) (lf 466997) (lf 466997)) (node (lf 761939) (lf 91269531746326) (lf 761939) (lf 761939)) (lf 3326247)) (node (node (lf 204817) (lf 131953073193006) (lf 204817) (lf 204817)) (node (lf 1581121) (lf 138003205521488) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1153056755543883812) (lf 1990891) (lf 1990891)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 688195) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 7379517380278345973806) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 1098953083654373384) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657386792661942320) (lf 140749837041720) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1171471) (lf 7084234350616960499728) (lf 1171471) (lf 1171471)) (node (lf 134702591025301) (lf 1008911876090396736) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 9002983963562884136974) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093884496544902529086) (lf 134156257230956) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 100615582834835) (lf 7084360455804573614104) (lf 100615582834835) (lf 100615582834835)) (node (lf 516147) (lf 16845537300) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 8707754997987748134934) (lf 1663131) (lf 1663131)) (lf 3473719)) (node (node (lf 1351717) (lf 12214501430) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 5239505895649074839560) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 9076680881059448520742) (lf 1892455) (lf 1892455)) (lf 3375481))) (node (node (node (lf 13355786375) (lf 17047249022) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 1080959575597416494) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097415308) (lf 675616915288408076) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007157) (lf 1107993268392165444) (lf 2007157) (lf 2007157))) (node (node (lf 1140973577) (lf 9664692240) (lf 1140973577) (lf 1140973577)) (node (lf 93696104730989123407855638) (lf 1008916276016054344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 81369229557780) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141304358772929)) (node (node (lf 31337759301653) (lf 7896125281440327368728) (lf 31337759301653) (lf 31337759301653)) (node (lf 1400987) (lf 1130512369261789222) (lf 1400987) (lf 1400987)) (node (lf 778327) (lf 91270471270436) (lf 778327) (lf 778327)) (lf 3195205)) (node (node (lf 819750800901554310) (lf 117661166649416) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 9002677715489687502856) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 12348489776) (lf 15906726059) (lf 15906726059)) (lf 3383707))) (node (node (node (lf 110511187370117) (lf 98966985932852) (lf 110511187370117) (lf 110511187370117)) (node (lf 7583703085) (lf 963869282075836468) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192781) (lf 108861046964236) (lf 62128917192781) (lf 62128917192781)) (node (lf 140204310421687) (lf 1098987168514834502) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 79724190736521) (lf 900799095949033488) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925158) (lf 9371954913417183887446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 1098959680724140052) (lf 5973385289) (lf 5973385289)) (lf 3195149)) (node (node (lf 119309428007063) (lf 109962706092076) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362592303) (lf 1130512370469748792) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 7969876235535350530084) (lf 140752589668572) (lf 140752589668572)) (lf 3178833)) (node (node (lf 1400875) (lf 123159664394326) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 747672310303211528) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057823917) (lf 130849266335792) (lf 132507057823917) (lf 132507057823917)) (lf 10939990040))))))
set_option maxRecDepth 524288 in
private def p31350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43c0a74c77992631da7dec58d0b1e18b27ddccbd0d3a330a7dcc53308dd3b9e12786ab1dcd324e646869d19253ede74e8e910d3a38e27cfc6511f4d3e667cc8f9f18b603c46534fb58122034a349c6ad0dcd19be328866e8d1f1a3c2cc86929263067c498496f833e069c4b74fb38372079e2e981e69f6315447b24faf87263ca27d5c5251f553eb62b2857d1f5714a42364fa3877e15441ee4583834e3e8a2c0c5830a4a16023a6c7e9068a1d6c3a64fa985be1f8c39ec7c50e793e9e2e586c70d193e961df85b707b93e8e0cf891c835f187437341ad872618b2099c133035e06b44894fa1834a067c4894f9f81ca03646344f9d812202da7cdc197016d3e6607380f301fa31627cbc1bb040a00927cac39307553e4e06581089f2317241f0c3b907c10f561df83d487c70ee402b83e29f1f0efc01c83dc9f1b0a3c1b24bcb81ce2f2a7a7c17d1e9d3e2e34c86971c813e26021812a9f0f06e42e785a69f0b1b341d386e49f07045c266849c9ef7159423748f58b9e01740f148f39ef623d433088f29ef7198c33289069ef31d9c3bf47dd8fba1f7c3c34f678406097a7b1c05908dd3d7e25487d50f171f143c54edf8d523b7a7aec62b01a611ba585c3bf082e1bc601c83da8cab169c35786570a8102ae32185b10c0a181c0558451088e113437886ad0d961b347af844d08a216c43388197032a0efc2d886431eba1954374857d16a2011479d82bd05820f6c5ba8b83161614441d189129ebb0de41af81bf04651bc637286e30dbe3d9c2bb86710cd2128c1aa865586be0ddc7b18f048563195433440ab8b62190c30280ab1ef63d7436682b10c0e179c7bc834b0406109c3784f8186fe0e923e1c7d50d461bce37987c28fa309d40eb8da88f6f152435946f189d6197c30784570a861544374867107563c0c1848f810d4e1f043e186f10de61f443db86b3141a09d431d43cb876e0f2a3b3c7cb0ecd3e064ce8f7f834624327bdc52d0a7e115a7bcc0ab1eba1b3435685b10c8618143038f7b1ef13df64e581a112293dee2d8822d06ca1954159866a9ef308cc1bb8f310dd13dde0788c888d6b1aa435a4f7381d603e407b8c6881573d7436585b10c86181430380b3045e112c055845319a61b2c0ca86690b4616947b980249eeb016402f846e9ee72ce47b8cb751edf2d440f48b648d671aa43594b3980c63daa585cb3d02ce056c58c805b16852c2659c8b0b02b62c2259cc16702c22ce27b6c6a906e21ad27aec2b10c8616c430386050dc615dc2bc8f5d032a065c1aa835f0a7e115c05986690b32168c2d2862d004a034412f8f6b80d611ba7aec6430dc615e42bb8f310b62112c669c66909471abc7ae42b18c8616c430282b10dc615447b342b18b62190c36586cd056214b42be86e90ce20d341d58f03057e2e9c5d08573171e128c59e42b18d9a1b2c35686430b62181c3028cd30896114c11482310afa15041b286e90ca60eac158866a99a71b3435685b10c8618143038f610b32169432a8f2f0aa21ba433883771dde0d9411383ab1e060afc19481e119a63da66e58e0503d2362a669ccd319b713f4283891899a73da42518cdb19a607a46704f6999e205ac48e44a382d6128c4b34f618b6219a27afc5b10c86111c2268f611ece1b2c7af4f678dc63d962b2857c9ec70af41194f618c863d842bb86cb0dc53d862d88447089a3d7e3348f5d8ca615027adc203012e034a05ec10f025502e605c800b01793d66356856b0d0e1b527abc3730bde1ae27a9c5671ea53d562a785e91dbd3d4e35686df1ea30e5436b43b59e361c4a0d5c19f123d04ce48e81ab13a504b6096800d02650ece0db80370b720af40e8408d876a0d1c1d9408b811a00240454f4f80b6022a376c04307ad1bae00386ed0dd53d3676b87a09e9738146ef869b1c253d261cd86d89e8f06e417681e49e8b0c04147813084ab025c12a80d29e870a5c1b24f41851e0bfa79fce391d221a6c74f4f3d8036053a662ccc5197a1a6c65746d98d5a1b6279dc3bf036e01140124f398b6611341ee4f37840608ca79ac5bb008a0f62799c6510d21026e0cb809a9e631544797c42708ad3cb62e981e49e5706e40f34f2984060992793c6ad0ada18ac36b4763837217540f347018f7a1c02384c7630f5e1c22792c6510cd13c8e2a884569e431f343af4f1f8baa07923c7c7df0f1d1ca63e987289e3b1e3c3ef87ce8f2b1eac3ca4f1b8de61e4a3b2c7950f561d0238cc7650f3e1c6277ec3771df91b4e35686d29e33198c1b886b69e2f07046b64f158bb6181a789c7b30c793c4639b87c50fa93c3e3ee87df0e653c3610182609e1716343464f098b961a323dcc7d10bd61bc43da86408f671f743ef87b28deb1bd43dc4f079dae1f3a782c37707553c0e1978ed49e030cec16f4eff837606f41b24efd840608e237cc6f90e720b7a77dceeb07491cd63e987349df30f0c1e285409def13c424a84ac9deb12542624edd9dba1902779c28f1ddd3bc61b689e49ddf080c1bc83649ddb1aa418d8663074a1ad4775cedb0ea53ba614682de8eb316dc1ed471b8f961c6a37bc6f70eb13b9e3618ee58fca1cc63dd87309dc7093c3d9872d8fbe1cb2770c10f00493b7e31e86b91dbb1ed476dc7d30fa11c3e3ef870e9db31f9c38ac7ab0e293b5e3ef87dc9dab0dd41d54ed388521152768c42d08d9) (ReplayFast.packedGroup 6 0x10cc3cb404f993a357c3e283f3009e3e443b6871f0b92014483b8d6d04821eec7aa471d8b66411a027cd5f0f8a013c2e3cd87082a362a027cf550fa6013c6c480e720ee1f141f985731ada09040a88d89059e0bc46cb85c70d2e06d46ca8d990e3a1e0c2488d71015636123ddc7bb036941de3e9817b1ea9241627a84fd120941d67e4848ca0e70e641b242e78b660f720a9c2e702a541c632b902aa0df195c348506d8aa21152835c08920d300cc0834007800e030a833c62108e14196298857ea0c7017404450618522046a82fc05d010d41760dc85cf1fd2009482dc29502351f4e3e98d76800f1c1c00347c58f8a3272816c5310af93f263c187608f8b1f147aa4d138332344a7abc5b320793bce01c805f1de535f66be8d769eab066468a45858b0a0f2a447c05b029d1f16447805b0f8a00340a7488f9b121f14006803900663d5403d888f11a53d5602d8f55029e05f46c54f55880236024a9c4f50a0e254a78cc5cd07e13bce1f8858d07b51f163e2805b1aee364e0bd80889b0b18d46c94d7f8b660f626bec69b1b2d35c631b8d909ad314bc29b846e98af10bc0124a1f8dc20232447c0e701e6315a3e2c05b1b12021c0448fd7020e1f4c0dc8f2d0f5e11c43d585cf03c63fa4310813f1afa1f146c5857315b2223c56e8025014e287c13f8d69096e35c26bec3bf004a02a41eb47df9eca159482847d39ada07bc6af47cd8b9e078a3e2c7c51b0a0fd46bf47c588020fec6be47bd8aca19b23ddc2cf02a11ebe2ea83f08f573d942b28ef28f531aa47aa479d8b9640b23cdc3731f9102ae2ed80aa8d771aa47ab43cd8d521aea0e1c1b3038507661db83cc836b06d40ec46bf8d561afa362c6ab0d891b0635586c08eb71aa478c46b78d521ada35cc6a90d711b0e35586c28e871d6c3a1474b8f561d2a3ccc7ab0f511df63d5877c8e1b1eac386477b8f761dea3b9c7bb0ee51c963dd87248ee31f143b847378f8a1cda391c7c50e451d263e987488ddf1f4c37747778fa61dda3cbc7df0f2d1ce63ef87388e2f1ebc38b47838f7a1e0a37fc7cd0dfd148e3cd85228f2f1e5c291474b8f3a148a3a4c7990a450d163a483448e8f1d2c1a246ef8e8e0d12003c6ef000d3f7e2d88fdea0b3167c3034fd380d23f4a182c3c10609074e0db81d291eb06e447a4f83878a3e0a7e5c6ad1f953e4602b8f908ddb0efc376505787263c127a8c6ad1ea13ce61df8f389e8f019c7a3425580c6095282ac55113e1046e0ca811a8cbb1abc32e420d83760832368c6ad0da11b5635686d48daf1ab436b41e38372078a0f0c1b903c107460db81d0839b06dc0e641cf836e073a0efc1b903bd0f5e1df83d687bb0efc1ee45e58d6217921f8c3c107e10a6e0de829a893b0f1424e41cb836e072a1ecc3bf07b13cb60338f2ca03315b480c47cb8ba21f2a7acc3991eb11d8e03587629e6b0efc79a505386b20d4c17f423d86660dd419a4237846e0d2c11e50518a5211ca827c6210c91413608e818ca09703340835049882a0f042698304a08f176c3025045857e1832821c5251de714a423746fd8b661bf212dc3971de5079602e81b911ea173c12b825b03c91d3e02e8ff08e3f1d3c38f50418d8e1a3a0f2c1e5207f0b941b2503d884e116a815c5cb205540ee01c84171fad40e62ed8ed09e5b06e417d8f2ca06f14dc274503583720bbc2e981e0a067109c2364ff183723fc2818c4d50a2d1e263e98788a05f044c2a0502d9fc21a2a815c6c70d15079e03381b905f6079a814c5b11e4940860dc9020a04f033c012502582fe145a78fc1b905f63c7a811c4c10f27148c3c987c50f3540861768f1ea03f02542a04ff18ba63fc280ec22906c9406e33b895aa03318ac7a450138302404a80bc4670a811f2e1e0806909ba0fc23d6c7cd0f5911d6213854088e311c429884748e071f2c3814ff782fe3fda80ac183202700d404450118db6403e2b3857ea01b033404547458fbe1d141a2500b82b2145a804c3950dba0ec2803c37905954016328868a82470a8c25381228b0b16141f050038b2e1812800c1b91e3d3ffe0ba808887b70efc1ed4ffd8a6e14c426f476986b2097a3afc75f0f9a015c3b44ffb87220bf41a483aa9ff314dc26f46fd877e00fc37e4ff789ae0ade1788150855f0adc15783649feb109c23947b18b361674012479f85ce0d9237ec45107b10be62b686d885eb0bd417c83648c271bf4309879f0f611da63b48f909fe7006c05d4ff185de07927f7c6f10c093fb606681089fd711a40844fe9837207927f3c53108a93f962e586c71fc73e9c7f0c59f0c59134626884cd0a813f7e30386f18b3e19a2273c3c108261bc2272c4e50a5e139a7eec51b07ca14527edc0c7020d3f662db8b0a8eb30efc3ac4fd782fa3f5602d8088860b174402f83f086070c0c1a883048e0f1ef43834fd38b46166426a83f09fa30034004814c859b00240a742c9859a0d241644fcf8ad20f9426f4f1f80d63c7a7e6c5650afd3f2e2b6861d0da13c9e1cd8f2682ab14ac29283990da905460aa801502a124fe0db803d039519c61938323127d19b6213846e8c1b19c42c8866c8c1318342c786089f931aa42a7809f1eae17bc1108fc78fae1cae3dd872a9587198c3328ac29f8b11d4236809901a5074e2dd81d29f87024405a4fc1872e0bf27dfc5a500493eee7dd8cae9927)) (q (ReplayFast.packedGroup 6 0x1c347be9145139545260f68da8a28f076c064825ea28b0e044dd832b228727944d4866306d20c244ee91110f9e1f543ed8ed70de61bdc1d2828713c6450427586a6a28316042be86db0aaa158c4f389df227f19d4360470d939606a44f0425386ee1c34129839522020eac781830913c227944d48ecf0cc61f5437986a709fa277289ec60d1c21446e16d81990491094e12989e695472a8c572ca1f22362b9289dc2330b6a074289cc9bb132a44de0eb8dd2a26b0aa439b87d50d6d44ce1448640a2633b74359512f86ee0ec2896c9e1034e234a894c6e301193f8e2e58fe295ab0ddc878425384a61c3456a832d065e26ec89489e4a257199435151298ac243ac3f08edb13c23b3e2a4875b13512b561bb83ab072226ec4f2856121d619dc3f186f315aa27726abc1d705b92b5633089e109fa0c5435142538e1a094c56a4adb851a19dc0eb82dd0e7a1f8c8754ad586ee2f8c046832f0b021af4286817f0d1e183456a8a9b94ea3b3c33a867715352b565508a7b15b62b5433b813d0cca355a129c561071e1c34129832d22521b0433b89baa2531c34129832d065e0c243f186f313ca26ec4d48677224f198c35051258fc61bcc33b86a11497199456a42538dc2278c82b8561071e094c36186c10c2219cc33a86770aca292c51f9121828e1434271911f8a4e3d92129d11f0c22094a88fd0571329094e1bb825307560e44550911b84ea0c546ef4253a23e1f9439887e11db60e3c1bb911b07560d4c1c882391376179c8908107067a02fc0eb8252a2371f9439887e11db60e3c1bb911b11a6030413c824f03fe08e42f39120a23f1f8476d837707560e4488f89db016215443f387150ac20e3c46989bb0182067409e89df224714347b251218d7215344ee511b867a446c469511f8a9e17a4359911d8cc2277288dc2790182093a789c6111e25446628683ef028a139288ac59121ad29d6330866314e92b3e35a86b70bd21534567473f8e621cfa386c70d1229256e330895aa0371f64780c7990ae9256e4ad901b21f243aa3dbd0eb0cc21f8476d87b68e1b05640d19109221a3df4780870d13c1443e18b867721d6198428190f88e1b056488786e1076243c41a883530722445405680a70dc216042758a1f061215841c78835106226544dd8137222e1d0438a870d033a02fc084806f0aca3f3482181730a4e14a402f811d08e6009478c84d50235445e0eb83090cee0b8a88ac107021608cc02c90e2a227180405882389e033c0405889e313c2443c1c785612226041c05f86c30fc21f9c76d8715033a04dc4dd8ed513ba26a44f291118a9a1d6a780c9db2222278c8898561071e1b0c3f087e31db61cf488a83ab072227944dd854f0bd204dc18b86771e021ae288ac38f061227942a785e90eb61ae44d4833b1daa26ec09b867705bd444e3078611132a03347d7511193c2443e88089e69e273c4c361510d833e234a885c6e11f9944261bb8f7c9f8f3f1c10e51078fc23b6c3ad510585960d6411a510386a608d2880c3950dbe0ec287fc54d0cc21ada87ec5ef141943ee78386b6a1f31a8c87bc6f30fc543d63c584a8a1e70f242778e68a1e30e4c1d850ef87260992876c67b0d8143ae1c490e98cee1b02873c28d0e89439637987d4a1c700dc04447958f2a1f9a3bec77d0fb143863ea90df8de61a9a86eccbd0332351a86dc233040e181286cc5b10cd6435e2cf86049dab0e441948ed49a3b0e3c0ce86c1026a19cc1804bfd839a072c2c6800903c52f8e1c8832d075d015e68e8be300ae01545f04be39a3a2ff40298be29a3b011c024804b1a3943560ba8c92a1a700dc0e74ee180c23b82258c7970f0e12c2868c5e306c941f6031907c8ebf120c3af507980c641e2867c5bb008a073a866c03d039d1d7e3af83caa1970b7c3b284c4a19300240e850c7807604c2862c5bb008a425a861c1cf2183078c12d8fe8a17f1e4426050bd889e42ee01f83d6a17316ec02283dca16f0e4478150b5841a0d922f1c5e3041942ce26a84110f5d0b0602082c1214542c615e81d0a15f16ec02283da899f133c2658540a02f118c80b50ad8f061bea855c2bb03a142a62d783ca8bcb10a42f250a7851e0c02852c5d503c5428e2dc81d0a1430a3c1cb8300a13f1494271509d8162116284dc1410235364e02d8d92a13300dc11b50979fd2078c0e8825b039d42562dd81d0a1270ddc1d5909186a608e2847c03907ad423601b81caa117105404450898ad2137a843c083210b002c069508381fe3ed222fc6e90dc60e9c36c445988b214a422f50818baa03340f1507f8c02192283ec25d20f7173c795507984ba1f3234ac69520ef126c32c811a993b0cb41d5404f809e32727aac2291afb177c78f43ad87220eb26b8c02d0876161624687810efe3c843b385848f8b0a3c16147bb8ba6078a105c20b0b4d171e13283590412009408d852f8a5e14dc23940ab82360092027c04f0156171c02e87bb0b9e3fa41768f548157013c6be8d771ada02ac83b8d9681571f1420b8d811b12039c2e3805107e6171434c83e11b2a36643b5878320f202ac6b88d910872123283cc7bb0b8d35f66c58d7d20ef3cb47aa50478a6a14fc23747bb87be11c22e3c7c50f76171a15cc2b907520cda7c8c5e31e3f024c10647bb9b0e013c3dd90211ea91eee6be8f1f1ea91db609f80248e3f) (ReplayFast.packedGroup 6 0x1902550cc9d071e1f943988aa11546294413782010c22075c1254aa3993a2a848db8f9514f60c2489249158f6a1b7c41a891515ce0e3c2b086c10cee327455049158f6a1b7c2f58aa3065e0cb41d38915233e28fc30780cd04ce47268008470922b245453e91af12b52a8e3da86df106a3e5455151c78f961ebc17f51c59a9a06646604aa3993a28fc5518a52947f15848cf90eb0c2228fa8e1c611233d47064ef91bb828e0c028cfc38f0ac21b0a41ac83506ea46544d451938aca3fd241ac3a923211ed63da883512fd464613f8e14906b0dd44d4836713ca17ac8e0866310631f543eb87370e560c7c8cf47b592fe1ed42f589e48f6b1ed48e18f9513c2156c4ca89db106a20c41c5826f040246444f391bd13ca1aa48e091bb0f9e1f5c8c987450e56183c145821d037e109c2b684730586032c0638125024e00928e1c32f065a0c244d489bb06de0a340e089e52382198c78847b5a3860cbc4d489e108fe151c13f86410f6a3b6c3ad89e4a3873e544ca826f13c211fc8de89e51dba4702155c36f03820c7c15551c18bd61ae42a489e0a37f10bc04d51bd86e627928ddc9e5135215242f581c11f8e1ae28dcc5b5039d46de1c98f029fc316647f051b58a9e1ae28c8c6110d8644368c887e492b709fc78b474d8d5619dc146874d0d8125460ed8332922b09fc706473b89fa25422e3c73b02aa24544bf89e5221a0dcc2f5895b0b8e46b63f091179db6439e87f89dc8b8f20c441a8561071e46b488686c30d8243ac30786110cea26ec7b2899513be0e440668ed504ce041c0848471025a076c01984d50b8d256e2b0838f0a4a14a42a186b90f9e3b5c361860f0c2211cc0668994922b46b439d862f02aa24544bf89e7072a1b7c2b389e50daa0dcc2f586731f9a150c2a886b90c1227743ea85030cc21bcc76686a30c1a0c241ba83ae8e7705548d689e30e761b842c0897f13ce3d4c8d190092022279430f89db06ce0dd42a186a9132a17bc4d48a750a2e0e2c10083cd1eb21f3c87389ba8e77158435e8155235a1b842c08a1f09d60c248da8543236e0dd419490f113761cec4ac895b12a11cee1c7813712fe27944ca867706e61cec88b51b7935204b4306891513ca27743318d11823e34428dad10b235946ce35190f70d811b1609e86c51db33b640ce500f8dbe403a527c393149d46c603381de9c3335cc70c91af8b6a07328d6c91503462782886d10d1229446e0eb83448e8f1aac3548ae6868b0e1c1a287470e7a1cc488d51ab83ae09228d4c5511f99469e14681c10cc61d6c788cf11054d469630e8f52a347154480851a18bd60dcc33186b50faa1f5c39b872b233f09fc0e0821d233b0d0c153519b8c221afa8ccc60f019a09928cbc28d061a0a9a8cac27f063e377a8c9c7d723231bd431d518f890644ca8c6c54509fa15d28c5c5030d4543a62ac90e8a31308041378220a30f070415351858a9e1aea8c1c42708a9460631080cd08e545b6140916ca2ff13c433086a2a2fb125427884c4a27f158c2bf4751874a1d4476b913ea2f71e2c2565167885e459a8bcc1db1f8145de3068ebaa2eb19fc34285f98bfe17e42d3517380f6042a8b8c55d227d45be1c186c0a2d3176c2d88604993b0e4464e473b8e761cf476d87e30d721afc323c5e70c1e191a129c55921d50556129815513951f7624a84f10cea12b43ee86c0a09b04d482651638aa215f28a5c0ad22d12b3e10180cd0c560e6c1324155959e0552778c319050e0e92567c9dd0cc227921d0d07906050556129870d1efa0e04567914b09d614344ef89dd1de20e841d1916313ca153435b87d50de61a8c33986790cea26ec4f385670db605542bf4ef193ca3bc42a686b70fb61bdc8b6c323074945ae30886c2a2d3029c012514b84a62b3c7be870d064645a41c085651eca149c2a189e51de21adc3e78ed722c6455c4f386c121d619cc33a914b137545a62b089e722ae458a8b3c0c7013545962c0857d0ace1b928b1c9e322c30a1c6ef50cb851a432a8afc7970f1610ce21984a8a2a316cc1ed51418e961f62884cefb0d6d2b3e1298acf0e193bbe146866722692b3e1298f7d22a244241848acf05160cec14689a9228214ac296854313ba27941c386610d6e1f3c3ed8ed70dee0e9413889951dde0e6c4f3915d8ac243aa8a0c30906760e1c8a089e3050e0e943aa86f31eca13ac28686a50cf2277a8a0c9e52282456e275850d13be277433c866121cb153435190e50d6d45061c39157228215f44f387e30ac619dc37989df0d4a13c44ee4acfa2a2442418482532196456c4f18287159d44761d28eeb0d712b3e1c3858113c6279477886e5074a159c3a9857d1db6154488e8acea2b7455c4f389e50ac219dc87587e30de6447435050cb870e13ac28689df13ba157c09e8679092a432a3bec77d08814566058810aa2af1b6c2c051558bd211028a9c1350315454612989caa26b0dc489a4f9380ea3e4a389c73d0e25453e0f087630c4e11c28a6c5cf03c1451633b86c1228743dc350510984a61c348a2910913960de41c089bb13ba27944d48663061244448a187d50a4e149437986a70d4213ac27886732297277c0a384e2a28b094c1848f7d228a14ac296854313960e0477889bb13ba279419589a90cce1adc3ed86f7074a0a1c13889e3132a080c1cb836505ca1884130514584a6))) (q (q (ReplayFast.packedGroup 6 0x12346b88781000a1bfc050402796ea009c5958b1917422e6c02383fd0a7e0654296819703ee2d4479d8457083a276a023c195032e10ec8738b8e804f2dd40ca81971632439c5ba8ba1020a2ebc31a8b1916522cac0cb8195078243140dc8025004e2e3c201843b03ee2d440208b3d215a011c5a150ada0422e0a023c04702ba42b2082cb7516322ca45d08b2b218a14fc296911708ae2e3c21d9079020a235288bcb2b032e06545ba835f069a3cec1198b5104262c645948469020a2322856c48d215a01ca874c2330c1143165ba90c516312e0e0fd8b82a1cf3cec5c950cb869a0d541d5441f883e0552862c1f116c940de3fb84ed0fe93efe2cf860a965303ec0768b289efb14fc29a846c9e9306540954f0f832a13540a74ed9832a065c2d18fbe8f6306540cb87b09d9f0fd40aa4bab8b2e182a5c4c19506aa0d6c0a7815702fe0bfa5b7c40702a9117622e8b74969703d421d88e688bb11745d54ae1811e036c050445d869a0d7c11c8ae116de2cac10b853f0a5a117422d8b13087a03d45c4445d965600e45c7852d0a7e00e422e8b4a974b41d41e54b6f96de2caa5c9c1f716a12dbe29f852d08b603b410b806f069a0d7c11c8b6f1713042c4734b6f887a2e825b0c2ed1fa12d2e21f821713012b9e0fb8b1c95c30d341af82390a7e14b45708b79164a2d8422d8b4b04322b9c21e8b6e96c30d341af823915c52d3e29a8b23878211ba571c195032e2c8a570cae1069a0d7c11c8ae30a7e14b422d8b2b032a065c10b8ae715ca10f479d8b61164f07a46c44b23839e06dc2c9802495cf06540cb886910d60092572cae5087a10e45934ae5965210fc5c44ae1869a0d7c11c8ae3032a065c5b48ae1004a06dc5724ae1869a0d7c11c8ae316d22b84572c1e916a92b8e29f81950a5a065c0dc8025077e164c22e8ae3165e2b940e78b5495cb0efc5c9821310d610ec5d24ae38a5a14fc1df845d15c608544358b2b077e10fc21e8b8895c7164c1df8ae3042e21ac21f81cf169d2b8e0e78b2295c3164c0e74adf8baa01ac8624ad78bee17f42d34aa38e7a1d522f0c6b10bc21502550c1bb0372097a54fc3d108452a76104826484470efc1e18454843f088c19e821e953715a481b847694fb069c4684a7b9cb630e41fc8e7c94cf100c6284a5381960fbc2384a5186d645b2527c58d0b2e06c6305864882ab06c40aa8f7c8e1b0e3c76c41558362055438642d786d60a041c082d684cf0d2c526422186d609ac110426384ce0d4c1314a4d819a188413246bb8a8e406c35d4221840208822e3c09d020505560d881550b8d292e36d87338c3e1cca524c687237528fe09a8a21817e067248ac6c121ee0c6c89547518cea45f2399c39b0dad171e4e583810e66171c4f385610ea21f3c76b86c10ce619d44ef856322411d464e589e512fe0dac87345c7939627944bf836b21ce272c1c083230fb61bdc3ea86f30ace272c4f2897f06d6171c1d2850d050209ac4ee89df13c626548bf861f0ce63d22399c9cb13ca25fc1b5838113760c44399915d13ce456c2e34733939627941b591ac8b8f272c4f2897f06d6455c4f18281074a445c3a943458ac21d4216bc5eb1dd906c60aa85c703620b5c1a2837513c61b8448a832d0e6524560aa85c70362278c50f82d6868b05542e381b105ae0d141978915143e293c78149158b8e05540d882d7068a0cbc48a8c9d143e2a7a48ac23f0b8e05540d882d7068a1e1419782cf143e2b9453e8a208f0b0e5436f83ae8e8f1b842c047338b020c2439943458362278c1a289e70b8e05540d882d70dc22f8c2c0850d0d1e27943068a9a8e6726a486589ba868b171c0aa81b1234a0b5e4bf82d706920d1c1b3837513ca0d144dd832d011a27842ad8ecf13c61f3c36e8ed713ce0e3c3c2434593522784146830d0cc628fc76742d792fe327453382d7011a0ec4184832f06f60e4c1a28ae1153a293453b856115b50d16399891485af327416b831513750b5e64e8a4b07260e9c550837b137632743a38a4915ce294c1b9820104d2075c53d83451b420b5c0ef80671a49292633b90e90fc23b6c53d8a5106e643fc5244aa195c22a745268a7d8cee0c5453dc26903ae378c6d08a798ba60782525cc9d07563c0c184891506de1ccc56f8ae1153a198c2b0828d03820a9c78790ea8e6726ec525836f070e0a348c387330e6e3b5c3ea90e915ce29d62a4875a9497198c5254a67993a0e5480483ab1e062b7454f8ae3061229e41b98549234d28fe0e08f10922b29dc53e8a7b14ce156c1b9854921d629d487d479b840209b43cd48358932046a3c2c6c10ce619d48e041b183621e1489648318ad20fbc33647858b8e05544bf8785072a1b7c1d789e5237a17ac4d4866310623db23c2c9e70b8e06c40aa897f0f0a27941b9832d0ac20e3c87387cf1dae1b04339867513be14340a39119032206343dac035010d1e164dd89e502aa25fc1b98561235a43aa362c561071e19ec36241b18b8e05540d8897e875f0dd419783ae8e2f018c0ef41b193ca20d438b90f117c61ed42b780d5073e1e140d88a3e8f0b2f8c87889e7072a159c1d786d5206a44e238bc8350f6a1b7c48a87e11db61c5c573837321fe2b5a0d8c7e50dea1f8476d815903611c5e3f286f50fc23b6c2b780d502b20e7c55081b18bd60dcc35c81b10a9e1c5c3c2827f0916) (ReplayFast.packedGroup 6 0x453a8f2c3430491478e0e28f9ca3c319a4162423b86f217fc0e3823aa3bf019c0f151dd8aa615028edc669058d0be61cc82f8a3b30d641a582c4a3af049401251d5852619728e9c2c5058e01040e74a238bd6288a8e8c54f13d9473e1488024a31719848c5467f8d0a19fa8e6c53708d910a613091bd04c90836214842b0419472e2e88690966f14b429f8b3708b5470601f842284173bfc1058364a37b018c7f451bb8c3a15b41cc91750db146d61cd8f28a35b0a4c1b251a78b2216343485125a24a0b2a88bc3c3222d4696041841ca34300fc1ee519d8cae169a8c3c56d0da145b602e81dea2d70d0c125515b812e08328a2c2ad06c944ae89586d88cff19fc2d345e5840e1792110c72b04413b762f484831dba44e62f491b4a25b433c0e78037084544ae307824aa24b0d6411d51218c2a18642d350ed8ad211ca30dc3e509c9185e30b861b0b4d1d7e243875ea1cf0e248a24d7187ea35c22bdc5650af51ede2ac87b6a1ab0e348b54b89884e2e225a1c55716851dae0cf876a94930e6452450c7863e4682840c06b2101054e08a815292a714144a94f578ac23d5a77ac3891de942ce2a8903c91fb15bc47e50a9806242a223bc5cb08ed3c3e0348f0ea163016c86a50a580d242ca776c36d1dd92c1e2db8b06968f0f045a347af80d61eba0e9c04503a53fce8ce821a9fdf3cd437e82329eaf0e3c3604ef58aba43b25c9c56707321b525c7c5d109b20fc25c4cf5708ad2e0e3748f268af711cc294857a96a309dc7c04b4389da3bd259ec36d21fd11362268472966742bc22c4ab589fa2ad2226cfb500ca11b219fc39b0c3e1b4a171c447089a1502170c2e3067e0b82595c03b1fe6431a58ec5b5045a073a583c04307b91bae0ca81970dd52b862d88fee8ed7068c46d470780d21f2c26a8b888e0b018406946ff80b24292023c065008d1bee466811f11751bae0db803d0049162e2d9803f08a20f7223bc5db0d8e190c31640a188ba012e0258b0701422c8c013806b0053012c0508b23004e2c1c031802881432e4c5ba4029809614fc29a802908ed012e0508b188053176c1ad853b160e173c5c18f4716ea07dc5cd8b3316862d441dc804b01c216d45918027165600640048029011e3e1c0e881cf05760af41078b3d0cba05740869035047e030c38287070dfe1bac3b586fb15c2162c58e807308622e3c1f98f3497072e0c5ba4b23807a2c8a7a4c0431e912d9658c8b6503da2d42856cb9b07f22e3a7bec5b307a92ca65948ba09e77051c0c64b7982ea020a5b4c07b004902865b480a0964716d411781ce8143009c0198f7d032a065c0508b79004902861aa80a1069a0eac29f853507823cec59187ee9ee320bc0d4884c9647429423740a18a6a14ec591818702f62da405081b91fe22ebc2718f710f5e42b27b8c1b9032a065c040807f0f6200947f4832d0fde3cee0d2882e91fb069c47e40a196d23cec1e080a11ee13cee5b48195032e42c479d8f70a1632da45918187208e429420c808702aa00e408250a581fe009a7bec22f21cd2ca65948b9a9ed73e8445d4b2396460024019802696ab06540cb8f7c96472da45aa8083004e03fc7b8853f032a14d40cb81b916452de60dc8f7096d314fc29a8f7496ab14fc29a85b5039e08bc7ba8026969f0fdc0aa4b318b7242c2597c35f069a065c05b80b9007a08d258ec3f907c12b9e1fc815488bb14fc29a8ae708de2c7422e8b2f166200fc1df8195032e017c20980250b2a0f6a5a3c195032e06e4035802496632cc4296853f08aa11745978b4f163b2d1c58e4b4f86be0d340cb8033046a02ea5a3cb3116aa07dc5bc4b39846a2cda573cb7916622d5422e8b2f06be0d3411a8b3701fe2b9a59bc53f0a5a065c05c80b5007e1152598c45d165e14fc0ca852d032e00f45988b69166e3cec22a8f9b16f22d1c07f8b38968f11745978197007a14fc0ca8b37036e2d3c0124b37966e14fc29a846f16f2016458e8b3103e22da259cc1f116392cde02f8b1d214a2cc629f853516721174597803d036e14fc0ca8535032e00941e0846f08ba2cbc0cb803d0a7e06540db8025078214d483c846c88bb027422e8b371ed62cc45a38b1c9ed72da403180269663117459b809d166102860ca81970141117629f809d1ed62c7429a80bf08de017c22e4f6b817e14fc04e8535214a3dac0135119808604c2852cb69168f07c45bc4b3180b21172586c3fd02a923f658688fc964b04f433d8b46964301ac8524b0d8352236a583cb6503e22dd2075c027160e2c9407580d9161a01645984b0781ee03c40728b0700b22c8247eca7d11f942b60aa8105971e04145cd4f7d8b262d2e2ca8024820b0fdc5d340279742041429f852d004e06e45d78457169641e45ba8b2b06be06541a68197171e10ec82383c1004a00dc1198b5104262602591cb2300492d2e5d08027020a06e429f81950a6a065c5a5803722312d2e5ba8027020a42b429f852d03722ebc22b835f069a0d541198f7d214a09945958b8f019a2d2a88cc025222f0f0423650ad841e42b4873c03715c542b6595821316a1001621d8004820b04147b84baf832a065c1df803900492ca61fa8b8e820b2e840cb81951e7614fc2968457004e2cac0cb8195036e00dc0128f3b171e10ec41d40a1836e00dc012404786be0d540cb80d308d20982002c3f5005a)) (q (ReplayFast.packedGroup 6 0x9c413d88e2947749448ed4a1984d2328a472c27304d2239239fc015001204c2393c55f027a0672369c47b0c810d161c1834484b309648c442dd936228ec1ca912f140e28ec7938a71140e09d43938a3b1e4e15b41ca86d51ea2183c18f867307161b4c5568a3523ea0a34100824b0e7e0b72369ca3b1e4e0e5450387270da6431c89b8a1894e328548638a6294cb09a456d44c5898a1d6a51dd2ad14ca2a1c5458a6b160a285c56a8a7114752c165329191150d2b6e100824a94cb281c56d8b0515aa4a9c5324adba55a270c57785611ae62b5456d899c9ae7281c6b9898694e309d43088a7095b70c2c56d52ad8e4e26c2955d0cf235e24fc22c52a9865a0232393ca071c320ddc3934d73838209fc6b94e1987220ec26b9cd731c32433c8d7893f08b2288a0eec1dd0c52098a582cb05146d1c9e9548a0884b3096439352a9a18e261a953c2751c294a9686a8f0722714a4e78386b8a4cf0d94172825e95f3183470f8a89a4ce2be454452678cc64a4a12ac25505e9421602c90850109434600d829521a109361268970875f3dcc5e180f1182109361d7824d072a44ba8cec037010545ae00d801501a543de77c919d0a813bae2348418875f0ebc4b84ee58cb20a6a1d7c583049a0e541d789b11412261c8638a069c3b04d40ce424d849a282a6d8c1d7062a45ac6ab4a8183be45b4033818894e338740eb8db092e70c7c538424d849a25c60d289d292633bac7c0424d811a24c456a8a0712e226744e1861104e609324b8c32d0b05252687b86a49283198c873424d83ae03048cf8ee5049924c65038931011a0c24196832f12822ab4544856115f2439a4a0c949142e15844a04949a18e29ac9328a809283198c9334931940e24c44b8808d061225044a4819f12e5250619490c7033e25024b8c19f12e125260cf8948a5470cbc04652a1828a01640c8529f86160e3456d4b05a18e2c1276ec3711db90f362f583cc9ddb17ac7764a29a22228a294ec47d1c0501b61f7806ca5370db435c4f158932046c1ae85408cab174432a4b038a72046a578c495079212a2577c387071e2aba35ac54f0eb50f3633186b4853f0dc41e6421d8e521bbc14f821c94673c542ed927a9447288c5788a350bda2c0a511ca330bd2288a519caef14654a6608b8540a52f16d430252958cf213c43514af98cca2be2949c66115014a461a48238a51f196c24c829aa51b0a3415350518a4a4142945c49b0cb94a2624d811a997732ec70180e118854a1e357829906c94a1600d800d016d4a0e1f28420a503047c4fb527f86e244e293ec033016d49ee2c6862ca4f30a541804aff8abe2bfa2fac3990be949de1a4830084b33b5c86a409784b2025a1a0c23304a316d401b81d0849b09441a0824ca4eb3c1c8b852738c42192a938c203245e18ac786526f94f2453436c5095808a4252187c30f14d60c6454b430f86160c3c53850a3847208d401e90a28a6314c422b526d807a00ec1615231a4da48c4557526d8cee19e457f526b8cee43e2934c0090255499e8738a18a1530f9c20e4ad3a4b200dc161496787e642a24aac9550a12140c569495592ce13fc4aa5263a4c643fa4b9c97312ce49962b0866121cd498e281866121c12bbe2f78aee898b147c262520b8ad2482a8e4d1c904c5165e2cf85970d211d0e3a187c8a4c3174c348525f841246fa92ec1bb03720982915d0272455496e2b586d88e271c4c16d5259858649440e746258c4a18a42d3523d8b2e181a915c263153a076c01251ad8d5e46b22f1c03b007a0b22077d23d04c9025e04b85e281af48ac07780d701c631a2328c6511e1619a292bc7950981495624c8540a19b494486682c2a4a71f3c87f5251858616e4163524f86e643fa926c54d0d65492e01a812aa49301840a65241872a490210dc2010435491e01f8fc2a48b0e5436e83aea48719e424a84f1027a1312651c1d7194542d629e8099085a42d2322c5b10c89490636e91faa47f3ed40048f9ca29335b48a48c149b6345346d8523d8c523fa412f5179828645e2159c359056608d291dc6770d45466e1c2919aa473307c6d881ed1ae531661bc82ad18b1485e1bc81c5242d48de2b686d70daa188c33f523583f607c46db4bfb83de2fea919c3e708e148c633a8aa6a45f18ac80c85d3085148b614782fc98b3089c1b24bc78066020a077cbc718b203bc653522b978e2f0406e8c10a4533d6c7da8238a44f075c18a8da0a44b0f94911c56908d948861ac8232a43f19a416551cd8ad24732843c059210d47fe30791fea43b12742a0521b871a45c290cc5cb1fc21a3290bc0330465328e18a8ca28da7453453c86d28e171e24385521580ba1eea909c26504be173c02e8fe8a0f7017483d475f8b5e00c43af52118c3a1932907c1d50ce604d4183520d8ad20e6434385f2a40f45349034a9b80ce2a6a905cd6909c1482653c876303be019c27252078ec61c5c23851f5a3ea2ab2902c3590595480e1b686b68beb1a1c36c45f38c3a1b622c3c5f50b0e17ca8cdc677233548063008236a39b473427051ff8ce61b628fec3e5083547ee30e91e8a3f304d40c451f78c0208d28fac1d714c547ce02c8061031547c61f28470a3df06f48e751ed8d62081c1b251eb80b2021a8f4c56d0dad409e0689026a3cf143c0c850e58cc2140c8724ca399461c5c6d0514f8e2e) (ReplayFast.packedGroup 6 0x1b9a159c379056522662a3854511311ede0d88047009215bc20e8421219e1b9c32485b31daa0f7421392250a2a0cbc78183930e2e4aba233d25903120a440ab41b1808e00240d88379038a107401f8f5b04650f4e47088df11ae1edc46741b18ade011c20e842107a20f4c021804511fa06c42cf842d0cd24894164832f0a29011e023846708c602fc47e8375065e32747818393089a2a7c5d2c3af1ee603cc07e8bc0953f40048c884a3a46a300c0f78c268267151446b404787ca0f9c2338463078215bc09983751daa3f748008047153e192421185b31e720f74543907f039e128c09581130042473c3578ad6950f0a445434a9f82663b5480080470ade3f741ba83e507ce119c23183c10c922e942118a9f0b66010c022855319a60b2a5d5c5911f7d2e96007800d05262a1c56b855295b710e42d58ba4950f0d74149921c943303f407b8c3691ff23fc60081e917dd23fe0fb81f11ab921e62f787b690cf02bc012476d851e0e6417e46c98b6a434a342c2912135184e2c68baa89b7054408d445380c623fa0e4c00b0012034a055c379058d0126959856d0c3a02ac7fa80cb084e11b402486852302031c05f91170dba114c07f86490c0217f427384570a4e07240d4897d137228644c941c9a02607240d4882a88a74acc2b6861d01563fd4065842708da01248c08adb222e1b74356856f021602c432485e708a60284309876d202e1b641a8834709b61b22024c56d0c3a02ac7fa92b3084e11b484086dd23c241bc040810b015e02c40e78049255d01ce0c98191024a055a024c0490c3a4acc05591e10dba15b4213846d1fea41bc040810b016202bc06380cb222e1ab432485e708a611440508da70846405c36c818506a20d1c6b98a8709360092024c61d256602ac8f0862f0d7a1b7406a856d084e11b47fa83f307ca42048378081021602c405781cf02b2031c0659181222e1ab414783990db23c941958073245a04fc8e9802505920d340bc901708a6113c55e80490352219c13488789bd704fc9444b4b8a9215144fd44a38596128c54341c9866a05ec03d9060815718749598deb0ada0724239842f0a6e11c488b8e0900be1924835807b1ec20de40838b2316960d440558df90bb20b0a055c17b202635cc0554f6180f602ec0834e09839204249594deba566072436e906f182702040844b698076475a56dc6850ec523fe2b6914f0f760e6436c46c987e2476c2cc858d001a044c543437b835227320e4d2b3018e032c2b785530ada187488b86dd0d5a41bc94385e701420dec0e485130d921b641a391a10edb118c6f546c9a56603342b7837b0392144c906914f250e179c05086dd20de031c06585530ada187488b86ad0d9240a43098ed111fe2d2c30585950eda17640c382c88edb06a44c9897d04d245220e4d28706f63df495980cd0ade154c2b6861d222e1b7435681c90db20d441a38399229e2b6c7fc84db8bce028483780c70196405c24c84db092e1db47b0906f058a0b2c0c08c128edb06dc5b4876c83934a1c1bd85e701421b74959906f018e032c066856f0aa615b430e91170d5a1b243dd90290c2611b47688537039223fc5a5860b0b2a469c2708141004a01ec609c1a9156a4ab25a5c5e701421ab41bc8b4b021602b41148a12969701ec70448ff836e16d447f860a8393304c19581c906f248b4164860b027e049c5a546138d5a1a146d3437ba50e179c05086dd256641bc06680bf0ade154c30e856d0d5a02040858613083a118c59083e5202e01cc36c837b073206a42ad89cf1372274439383b524854a1e30e8648a34311b429b84e902fa05fc0a0810b1bf20ac4012510586f244127fccff908d92b6e0aa81a9139e26e44e88adb139943ce2d2803d017600941bc8225250d2af60d48abca16b068c3ff506f8352068c4894e098d5a1b6477f8a13205217649024c13851e0e6460990b49bd7133c2894da7a02e174426c906e91ff0de411381c511fd304e35683991dfe46ea56dc67921e5184e2d991a08bb300d48eb80888b870a4416540738c3a15b4364865715b61274195813f245901267048e071b4e37ac60985d90b8600ac024861300e54ae61b5836d131529c62838a70a56f06040bd80aaa56b017c01b8086a5671b7447e52b18cfe1b62538c4f514e1451601b91ea856b0ad48a250738d5a0a3c8395061a0c200923b6c18b057606420e4c1b7051e0cac33f82fd03921db2957d2af256207ac0fc8c02a56336dc0f68c26a55f35dc6af81f317e14ab66c58c4503da372a953c5b70cd144961bc803f00864492342c61d0ada48341cc83f10d0a1b62938cda9182a07cc6ef4abd89ea13f455e51e18bfa19228edc3f10b3212728e7c047202d472e14891ca89b3136480b51cb824a046a8c8c8cf1946232a471c4790d75178e47185e2957715242a38aba94273bfc47fd1cf06c923b60c9818909aa144a472c90507ca13f428288fe8bc72394509827d11d90ac693685e3056216c432448e3850a238a8c4c5990b1a19a26fcc1b7037a37e289bc39b24e137e62d2859523c135ce0db85a50b2a487a6abcdf91826100c6f54b058a0a0552576c3f108d92536283894c956b141455a4adba44a472c2364a8b870a355a45fc5490a8e151457641338ade04cc0d188be950f073c90f494d89fa253245fc1a9117d29c627e896491c7)))) (q (q (q (ReplayFast.packedGroup 6 0x2e42484c1b70b76474c32acb6703e22dda151c2a324d22e421b1d015030e0b1a151d2b1163600dc1b185b50b722ecc5d683f300be02241e3853d069e0d5c295835d17461154200843917523f5c80a818720922d141808b3f24a22e145db82d5054629a21b1d2b116360fcc02f803701120f04358853d0d5e0d8c29983570a560d740db91d30caa169c5db85cd174610045d48fd7030e2d141808b8505aa2422958c4031745474e35886af0782474a945c6af0d5a174c34552898b9a2e72386c5610e194a1e1e08654a4e310fc1e5526987e642ba92fc34f06ae1ab41d586e4a4b316ec273524391fa25c446d4a3da0de24740d089d292132ddc5b3836106ae09845d8824316ee2e141a7835707560e8c51e49038d621abc0db83bf0b76169a480c903121217bc48049038bda17ac481400187ea10e42d583e100020f2a914c39725613ffe02d80351ffd339e8f5847087c717241f142a5854a339a0e1c03103850c6618c83a4945728ac2f78aeaa43b1cfc3da51e380ba078a8eec01524d1474618a86a6a38f1f0c901443789fa19842a786a9092a155c8c687a10f461e2476d84a90d6610dc3cb511386ee3272879c281074943260e08d88a16b189c2b6846ca1370c6c1a24ff3871e45c27eec38f0339132633a84c883c307840ef858d21913e462af92428e4f0e1c3934d1d8a924742571c0cf24bd29c614c928a94330d7c05085e7069a08e248ac5611a3923b61b78ff28fbb15743ee474d87121d322c2c3f50b0914560308c92856301a48e3407387062452023cfdd11da01cc023837506520e9c0858109019a032c0638717143202c405682b10ae642d46ed8ba10a2a3e44233451983d2371a28ac64904522b8c53842b1943223b419480470212033438b810b074e0dd403980490ade42d405680b1018e032c158864308ca11a42358519084210741df914b032a3e4411a83610a2a12648ee4f91838e43cc890451982aa146428d92ac8a333cd428d9190856319242f3822f0452028495691ad15c61a3c28c82b10bf235f61df83c108392b8e8d68569222e284c2fc83ed12a528664768329008e04240668717018e032c08583a706ea01cc6be86491f22286415690cf007a2b8c1b280bb0a56460a50ccb65143135f62f38d7d0142286650c81a3121609a44864fdd80e641ba476c0490ade23b43734ddb8346200a476c04711da033476a909a9b8b13548f04c5798ae02ea6d9c3730d6d315e00d812a80e701242b78c5700e5368e0fd81f517e1355e2b78f7099a70d1c180407380e6334c4764b69a30a25f2476c109008d1dae0098009017501ce024856f00e61b9a342c1250d09119e6ab914880e7011c1ba832f02163b5408480910196119c0c980731bf21dac5b4446786ea011c085832f07560d44936810901960d4c0488ed50ade368c21391131bf2119c2b4850f222e11b45b488ec88cf144c3248451083a119c1e08b689b470dd4023810b065e0eac1a8926d0212032c04880bb1bf2192411785ff1b8a0b0c33485a316d13086420866110b12fee5fd8db303e230825fdc1fb17f50f4e6068da303e6376a023cc01009215bc373832f008e188476a914d20c1011e8f183d3008e15bc7ee8470a3c701242b78c57009215bc373804711ca11c4590906081c31ebc23840db81ae038406d80e91785473e299853d08e5315e19786e6977f15a42704b7381f603d45df43d398022dcc0c98125024e06440238049239e188447e8375193a37e48f1921d0ad205141e98c5708dd48760c8807300ce41828f1c76320c1473e6008b73032604940938191008e11c41e0806911fa0dd464e8df9239e01ca8f0c06907e1475e00980090169474e2ea85a6a39f009421790eca3433cb426f41b183620f5a8c8d125188941fe2c683f09b8b0d441a382c49b4f044c0954d579b1207a40fb8bfe99a741e48304c59836e369a54fc379046a478c11c404796e6011c54f8ed520fa418261bc41d077e0f3c2d34b73953e0cbc6004b17a172107250cd14916ee0ad24a9c5330a7a11b2472c3751f291dae2b4911685630f9c2eb4047856241fc02343d3878a168c2cd868d09bd011e54f804707a60184032876b09d647344a9832f03211dae1e9804700120f5c03180d105622a7c1bc856f0ed60eac1a9835511ca48fc58b823291cb1dac91f90928ed715bc197851b02aa355c50c8c3708f21dac46043d385622a7c76a80490ade239482b832f0c92179c1e948e585623d6c54f8ed506f2011c2b792291f6a034c38b8ba5004e08cc04c88e5162f418419783a718b2146c58b8cd316e530de6ab8dc503e230da8a7c3c50b46166c34684e8a24b398c1fc8e809b4f06ec11a49db8b6a182a342c4990d09241628289da894714144ca42b1980201242b786e706ea0cbc78182b10726369c25142b1865e0dd405f8f031daa0ac41c98ba52321239647292231209426e38b9061894649c27fcc7170f76429a6d3c0631b4d3efe0a3922c9ec308541098c869b4f078c2cc8da69c133cd41ea86ed0b6e0b226d3c06303c61c5c2c6828f0cd2474a6b9cf7d0c910ac61588fc29abb30440f98da48de316c4378860a99a707c46e54c018ade2fba1e9c58307a51ede33c8d4a85cf0e441c98762836301148924047808e06c43db841d0c9241fc1734bef8b061dac45d4bc18cee270254fc0490ade) (ReplayFast.packedGroup 6 0x355c789912887f30f041e187ef019a11bc2b28ad08023166c2d0862d0be20f0400c801107860efc59f856508de03341fc851123490fe658a8019002205541fc889d0ff211f47ae8ea1010a240c0c3925e87f316842c986051ece1fcc1fc847b1d313d9e00c8011010e3d727b1c9031d413d765d9847d090e22727a6c00104692cfe7a6884d0b3616843168f5d167e03340aa8c131bb53d364268f4d1ebb1b8c7504f4d890a11e444e4a6794ce39ca789c1870211079658781e520ad3bee8568b189d731b8c8784e1f80020d841a782349baf15640d3919f206e2cd26b8cd6310992cfe59f87f9090222726b1c1a70fdd2cfe23f8b3e97f70db489c4bf58ada0f0400c83c3003e3d742364bb387820efc53d4bb1809247ea52fc51314bd210642c8b3d10812e7e6ce8e1f03d2375a477c3c1078615b44774b9d8002425a5ccc6651ded2e5e1ca83aa971b19842b08a54875b0ca41d64b4586ea2d125c5d0f922dd2e1e040841c970319845bc4b7f862a075c6dd4b7d9ade358c0f88bf496f30db48844b5f86e23bec8884b478102064a5a2c28f06520b1a59fc4890fe52cd67a6857492130f041df8908900720bc0d08802908f13c475c482990be211c3628828962b00640088f9b004d21b67838b3c90d721ac44e85ef10d921ae2f485eb10d517c652f83c1077e17c2588c56309c12c3e1c98f6695d70f0457583f7080239f252fca5f15d6297c20083f7078239f2575c3c1077e2ba672983fb1cb52b7e30e868c95a3376c4264a5f8782297c7404a6986ee402252fc3bf1d220fd47314a5ba24a0ffc2028e5294af0fdc6164a55a4d643aa523c5510445276e2b2911692a715942a0493b86563efa484c0810835240e2bc85771df123be30e846c8ecf1ab42b38ef887a72fec1e941d9894e07623aec03323811c0e0d1891e85d30ba481f45df8bb6177c132465580ba404a2f8c41902a916a61b985eb0a921ae225bc47906f5129625084a51a7a066465944a587f64372250cd41033232da1f5ce3903ea37ea1b1c1f51c810a8e2ed927b0c09030e13a8f12808b01140008b4715bd00065d182a30186000448185bb219e0efc299853907d60d8c20b8bad173a2ea425083b300822ecc59f90b9094a18042d485f10b962edc26f84b713e917c65b38b7706c20d5c1308bb10c6a16ae1218a5e8b531ac43578b1089430a8c0008b7707d616ec1df86b10d5e2e140f78b1116cd0fae00083c714d10a8e00082a3163624245ce42a387be1ac400083bf0d5e16ec588821796ee0fac58d40c381862c6c00090cf0bce0d841a782390546085c00089030a7a14cc237862900b2420a151c001219e179c1b0834f0472254c10bc001219e104c95a80b11e69030e1b180c300de000448183e70841030e00089030186173c32a40c380020d8c2088952800306dc00084a123a616a4061821717460a8c5c88b77005610e41e580fb0c6e41d2250c655042d0fae0f88b6681872ddc00083c1042e2d1435781b703e22eb45b38b7d018617542fc4217842e00021f1c53d0a663d8a000c0011739085e10b83c117462d1415186b106c21abc1ab81b7175a2e4458d8b230b6a2cb48e985a716ee10ec5b385cd01ea2ec41308243148e23bc20a83eb01022ea452b893b09e6295210bc3c117462d1415186b10d5e06dc10b8b1b17222ec421c85cd0b4e16e45d983e3175212845d485330a5615f42b98ae88b13017c20a904901123f5c0c38300891b061c04443e3882a055210bcb1b174618c42f38b9108722ddc5c8860f168a0a8c3248ad1082a2ea410b85b917661284575421785462d14568860f06ae06dc8e9912d16ce3c341218a5a81bb016c5bc40c38d62276a000cba31722000421c843b01862eb2000cb5f17222d141ef82a300022df45d68b5d16ee02fc83c863716ce2b440f78419083a2e1402c8187233a03fc5dd82171659000606e800101872c8c596400181ba18bc5af8b9107be0a8c5d68b77165a000459a907916ce07c40f78b1b170a016407f919d162a4512000c5ab00a203a424685850f021dfc00187ad1e421d9c38180010186162413485f081bb2ddc5bf8b910c5e03745af8b450546193c10bc09d06c20d3c11c86af0d5a2eb459a85ab161e085c83c875d144e2d9c3b383e3096a19d48158bb696ff2d7c3218bba81bb014406e8d7096fb1ac494b4b5f87be254a5aec53d1f712c560c3841896233e1c4a94b0f805a49c23fdc1a7118d010602090aa87f31fec2f487f286c70554151c3f306c62d7479a82a3161e0ff41fc8b8a961f2c541fa8b0e85470d8c1f98b5d1e6a0a8c5888b8708062e5a5aec3f3215e2d1629e852b08ae2c8c22a436386c6016429982a30a7a11ba1b1c2a306c60efc5ce8b4197220fd45d1436387e600dc044834f06ba2d045cc836321292d061f98037010e2d1400d808905460d3c1ae81b7171a40540c38b41229643340e54b41806e0fcc04482a30a7a0d840438b45171a061c7eb8357013603147ec8ff9245a2e045a083f516be2dfc0f78b6c96830d3c1ab83ab16ba2dac5be8b4107460b444dc4b8196e22e040f78b62968b00dc1f9835d0a7206dc0128b4517330a8c5d48ba307f62e725c6cb8d24b22e641fa8b9ea4b310041fb8b96971b2e1c5c583fb17193f661b0834f039607442da8238968b3f5c80a811a86c73f641b14a69a4b2)) (q (ReplayFast.packedGroup 6 0x15a41f2866c976704f41868679070e3ba25d4c28f06560b1a5d1c6a90a9a1d225c8c4430a4212aa5c3c4ff0792152c2594b8586d2426a5b8c26b1f012db62a58b6b88661e5a5b3c62b1f5d2d8e341867d0b4d2d761f28bbe96b7159c36f83950da92d3631591b4968315ac3684b3f8cc60c6c8e34b2d8c4e188c2d342d585da45b2116c227045a0d92168c2d505a236ba169cd2d05a6346a594c07f00f20092593cd691f9d0046048803b00212c562ed85cd0b4d2bae2a8857e95af04fc0a18866802300447704ad1802248a2550c01123dd284e0088a128bb300442ec4a5f802248aa312c0110c49291e0089120945b004491b4a278022409a105c011041519fe008867e944b00448ba4a1d802246ea2fcc0110bf1185e008861693b7004456b49098022452a481c01120b921a60088f968b4f00442d34025802200923ddd275167914ce3dd830103bd12967838f568427084c0008b53170a07d45bb43e3909a261a109c21316ed0d8635792a68427084c1f1803922a205541f1853d0a663dd410983e306c200e429e852b1b260224043818707ae116c07f84a486c3164c01c83610112061c29585330afa0d3c5d6821510d632740f4900116cd164e0008b5287c700044348b5286c300041b0834f04661bf42c9421380022d4c10983e310d307dc58d43e386c20d3c000823316a62424132c1e916cd084e5c88ba300022d4c4348bbb0a7a14ac35681550806100458d8ba9030e09941f191cf210a03fc5968457042610ec4c043e38c8628ca132c36106ae40341328aa10c860f8c3a7c00106c214f41a7852b08ae43a21f1c3e306c214cc1ab835d0a7200cc48189db16ba097c2ea87af0e9e40847f4858909c5276e008803306ba14e407f8091256e0212481c6ad120628ca1f1c05f07c52426008803306ba14e40dc865500ba417c6c9811b2295240e35885330d5a18b415185cd0cda02c402c8fb490d32e44295853d08aa00045d689030b7a00440008361069e08d435886af16a62e8c10a84390c6e2874512886907ea192494485a692072eb4295853d08aa197c0008361069e08d418486ad16a62e8c10a84390c6e28745128a2708021924353860f0f7e3b5c8cf48ef8066022245bc665145922862c6868a913b1bac11a4899872a496a438c35906960b0a435c853130d087e0e0821e90cf004405488668dd700443758026859b0034166485f90be21ac641843918f121ae21e843f1cb1217e7498c8f0876399242cc37b13d9214e0d4897c909b068c48548418656428241dc3691de101ce33a8072905f1e2c3bc48298cc215343ee481d890a2cd486a46d787321b5a401c605046d1f4e1c887d28ffb0ca47a047f98ab243523f9c3931e191fc659a82528fa70ca485345f18fa617c40fa81e91b6d17c66ef81eb1b5116863ad84f520350f0e066826287830e441dfd277193900462d083bf078600441e0846d0ad2297c0aa45a38432084c6fe43bf8b460f042d0884d077e2e1c6ed45a39ae2168600889da8b270d847a643c58162115a00fc40302a9006678391848023007c42680190aa2004452386431f99006600c883a804707dc0f48c0280330064008801f109a0f1437085930b460efc3348c211d9a39e421c8eaa8033004400f884d078a1b842f8860f0b42164c1e080230032182c1fc912f072215943f880bf105214340a6914e878b0f1441747f187820f0c7bd43c5878a183c42087cf1dae467c42f43c58c3a0042069c43b1921007e0088621078a226430787f10fe61fe41e080190786007c069846f0ad2375a3fcc7f91bb507961bb81e48ff30f1444c87f10fe61564307919f0fce1e642ba87f909d624223fcc57515d605523fbc32d20ad1fc66ed87f708f205543f88d628fef0f1441d47f5838236723f9c01111de217a3f7c37507591d9e1e48e788ebf074411a43c587860efc1e284551ac6427442c881d06e6216400888ef10be150c307919f0fc23b6c61086b6878b004430085e711de183c42f8859103a15241b98223a526467a008c0110be2088c1e28a470d5a164c2d1875f1206214c41d88590bd219a46108ecc8ebf0f041df852d201e200c2888b2902a90f162d085930bce18142a880a10ecd088e426822307820efc6b88ad110a612145c38154844700443af83c50fe6088c7b885670afe15443f78e988d973b2476586991c95088e3f983c50ebe00442f886cb044615e437442238d5a3be422e82230fdd1fce3af87f2878b1d7c2d085930c0e0f123f9c5a10b26181a1e2c3c50ebe214c3f98ea4878b0f1400886df1ae10f1600886df109a376c1e083bf170e0f123f9c81d0bd621621e2c0110dbe1b2c36385f107820f1428984e902fa2ecc0aa47ef90d622dc43885ed11411d7e00887ef0ebe17c47b88377072a1fcc0aa8ad10756061c5d947f395a21fc60408d7c8fdf00442f883f90d5a0f041df88030a2205545948f628ebf2fd4008459b84ea18fa1fcc3772201004642980110b36168431683c107860fe43f785650aa2291c23785e704ba028477c87f101fa00041e083bf16da2d345b5875f16b51fc60008b63164e2dc23f7c3f9034e21321fcc0110b36168431685f10c1e13ac1e083bf07f21fbc3fe919f0ac21f8c78d8d63109a15942a8850d0a221fdc3fa87f10cea125459484c116823be23f7c3c1078603342378565109a) (ReplayFast.packedGroup 6 0x43ca596c549220e094a594c1f103ee3592593c565206521be07f8bc6801f003c4374855801e2152008c00f00212c560078b2895af003c56b4ad1801e2c52543c00f1659299e0078b6290cf003c4334a5f801e2b4252bc00f186d291e00790f68bb3003c2ec4a27801e4a1a312c00f0c4928960078a468cbb003c32e4a1d801e289a33fc00f0cfd276e0078a249213003c50e45f9801e17e230bc00f0c2d1ade0078bae8bb7003c4ed45a7801e2422235c00f0b4d00960078024829b08b40e7401d801e176c2e5846b21ed003e5ec814d003a1adc1d3800e949716047e68415208528b61c68ee692e3299c7504671863e19c2442c373230a17bc7e348838a92406c888488186462e0243fc37920e521f687d8ff290f714447b24877863e35e243ac31b16f10bde80091a085e719d48b884f91291023e0e28aa0809b0bdc1798364800f0134047800690e70a5441a486f806a3ffc012811309c521962a486630f861d6a431c32d0d1d218601b906290b70bb4172811a90ab06544848a18909f425422c48498a1a060c83b868a87d70fac6c445a38b4631a2264c55d0991208e1cb8822845b000411641d9805e07623fec3ff14ad037601a80dc81b70e6c06d45af87221ff20e1c5af0385210e2b08fdc837306e48e945e58bf6179241ec00116b108761b7821c906f0e5c933482b870a36c2413c19521a1208e92e8a5e903f0e6c91741b19efa06c240cc35b150d0f361b783cc902b0a0477642b580020ad2404c1a712e119761cc8a2c852f0a5c32e480781624802402c39b06c916961cd85a4835b0e540d647ff9e3219b20a6c14d10551fae28885808d6f06e4603861b9c2a07a46e9400f97a2003a2d2c62b04c11676285861a8b2b0f9459344558a163d921a2cf830a810b4e0bd818709c50b461f2808884cb44348cf424786460d12122c47b02a905360a681a10ffd06ee2b38a4a836f07a46e8414d829a209c1be88550b2a06e42d281b7062206ec41e86690a9a19846dc8d7903d22de20ddc855029a209c18881bb108619e441e81bd8a9a198427891c6837706ec0d488488377215428681bb0a9e20da0ddc14d104e0c4442a837d0b2a16940dd8669037206f40db883d0cc22de413d8b731032060480341bb829a0e7c198414d90aa16540dc81bb0b4a06dc0a68843028e0e04123866b10460c6c431824516f209ec1388285050e2dec5b98819103e1fac427839704be098407f8643046d091e0dc832b245a0d1c6fc414d90aa0db42ca85a507020534184832b0cd6208c43181a91092091c35b8b790f9e0a1c76b8b7b109e45c436d885a848f2154122c54d107905361c088550b2a06e42d281b7029a19ac411831b10c636e46bc883d063607a45af414d90aa16542d281b7107a19a42a68495167a198427882c90faa04748bd41298a161602010c247048a369200bc5590d85003e1328129001e0e4c1c88395068e167400b80210b4a1a34169887310f609a4168814d065e37e2168c1b905a20cbc404881485a71694007839507221674346826502520e4c00b802105a60cbc0a68455037206dc33b8805100e04dc408cd1703d2348a402c1b904d2075c40281371a45115633b84549013075c09b8d1a88ab06e46d78d2d03ae04dc40342d38b4a003c1ca83910b3a1a34132845510110b4640882d105a63492168c2d905a23682408cde305a234b2404c677062a378a22ac00f0b4a0e541c8859d0d1a09940dc81b70cee0c546dd81e91af50996007839110ca0e441c9887704d238540dc81b7074e17c2094c00f07260e442ca85a5036e21fc335812910ca21f443b812b84d207046b74129801e0e4c1ca812b110a04a4439412b8b2a1694335800f072a0e442ce868d10fe0e4c0db812b10c221d40e086771b3504ae2ca85a50cd606e40eb86771ba904a643d81b9036e09a40eb81c11ab5003e007801d96ee06e40db826516a5003e5ec800f06ea0ea440c886f10fe16542d2866b0bce193c09485eb003a2202094c883003b0704612400f97b2204443785e70b2a003c0dd8017037a00741b2852d0a7e009c5ea80bb08aa04ac094808107b504a62ca85a50cd6179c29f8017004e14b4007801d017611545ab8129101206e40078017036e022420b8f6f174e05ac59d412b8b2a003c01085a5037a06dc197812b243d04a60078021030204a25bdc1b9036e2e7a408c86f18422dec1ba8b7d037206dc4089239042a2fe40f88d6696f730841d84b57836e2dec5ab8215103130860dd81bd18420d940db81b916c930861d48bd896fb16542d2866b037206dc5b9cb7d16e636b40f68c1a97cf008c8a4486f81423bfc1ba8bd907522f9c610886f0b2a169433586631d9130960db8d9498430704603c1b71b312f9e1ba882297b306e40db85f097ab003c00b801d016a009a5e8c1bb037a0ddc62c804b06c92dce0fb81e9180d2d065a0816b02de05c45ea4b41968230940b48bd8968305b40b38ce8920324045a0816102ce33225a0c90117b2056c5f3490182d605bc0b28bd0906f3ec441b48a988f60f2472d487f90c621fc44148638cc622a2408c8630cc621ba404c8090cc62042454c665115123ae1a382fc90ff198443f40ed8d062d0206dc61f0db1035e06b80db16e62f240768c5a91d3027c4c648e79202239c47485e911d52fd680087f28027004c00480b69777))) (q (q (ReplayFast.packedGroup 6 0xe6e1cd8bb0905f2f04502482d863e1a9a412c9eb013e261240dc0b51015205e04592ae90271abc7a147ff8236009228ec7ff23250ede28e83da800f0edc003478d8f1a246a059c0b314391e7e1c9837704061e7c82b480ba166454479848018426405a3d9c6df23511ea6308863d8bd2120c13c87a90c7a0cf419c8ee28f2f0e643c8c6db23f51e360cf88d88efb069c46c4779882a11c23bac66310e91d9e13d8b5e8e2302fc58746d589fa1984361c31514a9148e87f8f0704a51476006849c898f1b7c79344c38cc21d9a204c3990d0e1022220c5b707a9036e34380da881315b422043b788120edc4254409881213f441f43ef87de2efa258c6c10d8619cc30784c2895708045164443826a210a220c6d50db21874374440ba30a09ac498440990ae0edc425855b0a450ef602f8f188777075c17043b9823e202a1dbc409108a110c42e87b30a3a1df45ad86730e2220fc25883b7077a0ee41dd883310ae15348d49241107221442f48441105e1dd43bc86670f1e1dc43c58825098e102c255878502ba20023becc21107d110e38891a910ae20e43c6877d0e2214743d983b707761e5c3ba84410886179c2f7809d10360ddc848912e8f1b1c4441f854b0a9a22423bec40910891c4620488450efa20fc258883310ae13bc2a687108efb221c3d9451d907e1024258851d0a9a1df43c688b08efb1ecc28e8543201e20fc2a688b88a3b1df428e8b57107e10243be84b10f22223445884ff10251e4641f84f10e21147620484b10b0213ac28e888d0f221c4444a4791881212c428e888d0b0213ac3d98b5b0f22224a28ecfcd081221142c084eb0e22154440b858109d61ecc28e88a3113e2d6c3c8c6a90ce61e4228ec551102e1604275847b107e20b428e88b8905b1ecc5ad92410ce622d435487918abe1e4240bc7b3081222cc44d847b248222ba28ec55f0a391e5e1de83bb0d5615743cb4791877a0ee45ec478d91260e3c40b47118d560ef41dc83bb0aba19d481144098f66158c3be84090e221e443c3878b1dae1f5441c883f15d61b845ab885710a2153433086b30c62467a388c7b308121c4427584b1107e20cc23d882c88131e443c687730e2213ac25883b70772102441947918e2213ac41f8857076e0ef43c8482d90a2490442e88570ac214723d9c77d10591c463be882d0e22147c42e47119f62225c35585610f661f84388838f0ac2158c7b285270d82467c339860f09c628fc3ef489796c6215a448d1a9113d202e33284ae8efb1df4448889f11221df45be889709fe202a448cbf909d63ec2406c03f0eb11df63be880d114e12c44488bae901b20346039156902f13dc40b488b8cce3d7a406c8ad17f23084258888b09ee2294284880d0ac2448c4558543174530862588bd589fe0552448c4ff112122b645684b1112a13fc5ea4c0789d62fe641f880b10ad2f663d990be97ab2f5445646458c8a3c925eac80b11712f461eb83d5001241fa5d7c8a7101622d2042c03900be0212417c3b7077a0eec2a584ef088220bc2544b7d896205523bec4310ef92d6619186a68efb215c5b1836d09620edc1dd8833107244e42f4847b0ef9222628588218dca160240bc3bd077219d48b8855d24ad203e147832b14911fb62938b5c8e9319847af45558dc244ba258c80f0962215a261c3e51ffa4892258c5550962158442e44b189861d24258883e8e9305ac29145558d7a130c0d08b568987130c5be85550b021b84416455590ae2df42618fb10aa912c635483b7077a0eec2a68661096115562b287ed0aaa205c35484c3077a0eec2be85430f2e1d2441c87cf0fc220b44448371104a2144400885d236e43544104889975e44e445348178986160435e8b568aab130c2c085550abe15f429385291112130c2aa857d0a52149c2af85610b02205c45983e51f9e48943d584e1019a051c7f147ed89863d942c0854316b21fb2444c6df170222223f6c6a9076e0ef41dd87970eea20e43f68851090645525bec4c316fa16025d7c6a9077a0eec2a68ba78f2e494a5d1c6a9077a0eec3cb87490f9e1f8490186971ead2df642b8ba316fa130c7b285430a52149c2b2839f0dca2e9c1f292251f9e1eac27086191dd6108401c8fa30b221a340a38800974f1aa41de83bb114a22cc59e856122812e8e5be84c31eca14a42938b8110892e7e040810a970348943638fce96fb130c7b285430d520ef41dd855f0f2e1f3c9018661107d2dee34384e496f302040814b638a9e20e25acc56116af20b4443c6df10b9204e44488a50dbe14742b088b2901f130c2c0480b876e0ef4330854d1ebe2cf2291c51d107d147e36f8580898713ac28585110986147a28ec54d0a45130e285851d0f12202c275855f0986068478d87e3101e150c4098887201e3fcc4564813877a0eec5d18856901f157c3d986a910ad202e27583b7077a229445887918cc21534254451d8a1613ac3c8880b0a3a130c422480b8a16202c2af884490171e4427584c3114a22c4291c3b7077a0eec354866121ea148a261c3bd077204e4261451f877a0ee41dd880f101a157c28f8791098219cc33a881716b6202c40986a9167a15348a0451f877a0eec5d1881289670dd47c644af895e147c25945f38ada17ca5a9c22505691ece1dd83bd0e9118fe31f87b3233d168e7b085a2896f12dc0aa4b3b86d6) (ReplayFast.packedGroup 6 0x21740d187d08da71b4c0aa46418bd21f5c37a82750c811f466f192410e06244444c87d09bc749042fa860f0a8e1c0c490847f0bd23b54487837104ea3b7a4b7c38512dd37761b9852294cb09bc516496f83ae299242ec1a310ba245a44ac56f12de225242ec85d1efd375e27d88829bab069c45e48798ad20f9491291f11f56375242ecdd7034621742b783e3124624444908879123121766eb906f0ade0f8c76a85531242243c48c91850bde1f3c050870f1dae248c2ac838d0ad2217423c8155233e3d5c3078673152648946ea91f09bb70ea41b24dd78346375c2ad89211232248c36a89109baf068c83783770ade0e4476a83ab0612154c099855b0716248448c890f124613f4441911110ca11e43e786730ad205543878ed7233e183c5498a53244a47c442a8dd58a6e02fc70e88a49ba711e428285749b9317b487e4c9f86260eea04bc0971da2456a39dc6611305008639d8021194e090c64f4dbb9bf636e66dc8dc68b9f173c8ef4db983de38e2313c5e90bda24d22d7c3950d0e17d42d78329214e189c8ef41e783ce137a65cc8cb013e25da474c8e911c11cee6ff8dc9048232e2283c5070a0a1cea6dbc47f090223120a6c1951e29048e2da814c805f00bc0914ad19fc22b426becd7d241131ce31b8c728773140c1dc44b3872212ca6dac05d091936c62098ef2810b104c042486f80b221ba0ecc5ad03b1358e06a8d629abb415c101839314320ddc6ae4ca3847e328a061c38d018517868f885e10b9616526d7c661139d36b62f4929a926709ac4994b6996d2275a5b8c36b16e1102e1b6840a9b431bdc5a84d9d8b4e041a3f8c5590fe12b467de8ad0965f02845978a189b3700dc01a8871242d35f6590903505da13926bdc1df0ad22c8481a82ed09d135c628c8d888bc30f9482385e09acf3cd47f782348bc30f942b491f110e635a42f04d6583e2374a65dc1f71b31204e1f288128d974624365489b8d5e226a24bc49709c92a4644b8a908a3314646fd4bcf8b620b2a409c50f08410a961c8881281c732ec07180fb01d22f3a150c2a105492ebe1018377175d358e05080eb165f179c5974d5d856a08ca2d7c6870b5d2dee0a38b7a9ab714947f34d5786b2046c43445f58ad617d2229d07908a534962c88f0a892f125c3464bff93421d6c4c74297892e0a5a0f3c1e709c121ce1f290428d03052443942978d020a5a5d7cefd175e08d2561cac31aba07ec5ff4d1780723e92674c37113653326101837722763bf2656c58d20052d7629d8b5c97eb11a45fa4c7998f237ea2efc39304060ddc77e8c590bbe181263cce9918e718cc74d4a9ba1b608da53cc5490a8e258a3b1c6190bf1077e3b18717229a077c53c8a9a98d3452462dc02317e12ffe0f78bfe8bc317843164c59847216d41194b5d8a724a3c1b24a938a7a48941094a918a1e2d7214fcf11053d03b631380ec951f2a4c54883c9151d30de5ab8a1c984b15a47e5861d09a640ca610cfd10179307e2e8842083630f542db81b0980f0f948e6423ba40a08ea5fcc50513c9036e2b580da97b315144e74bc1a15e08da071ce03195a038c60f4baf807a3e7243ac50f10e92e8e01c8d7e96fb11842674b6386da237a5abc19524a92c0601c804303151bee37d88d6900b1ab410188049587308c6da81f11bb92a5630e8faa94ff0a6441a487587ca21d2539c14b02920092537cac314e619845374a3fa3b208ca4efc29b0b323fa2498c527213d230e27e8507118522e614783068bf7180c2fd846a916b125c27444ad8cc212b2456d017177d229680b84e89147051c4204897828a225a099c1a70ade2fbc92188ad026623348db832f1146232c45288ce8267069c46f81a7063e04cc3ad86630faa1bcc35384fd11ad22b60d3856f24862fbc47088ad236e1fdc46688b3919e2cb446f48ad834e237c0d388cb115a2382458c677105522b62b7924317de0ddc64e88cf04a619dc3f087e31db61cf4456833b115f0c5454548ada1fe235a455c1d705b5229e3fb8658914b0c540eb8db71133453453c889891471a1c0a387d2913f183c3398898913717e470f48978282009244ac1a31189224e18f90de912319941298677061a43e2446cd891b8e07ac71c4887863e438243acfc5028a473242ec5592222220c3e784eb09f63b5c2588154825f0054004812e90af491c8c1484b89fe211633286a68efb00541f8463d8c7a23643be827d130920ce564867715291df63be863d11b2211441983930aaa212a419c63d10662362428cb010cee2aa2425c289140120ce139899a8cb3080c41942f585ea1964930463d8c7a280a412c59120b11ea686c90a28f3714448b1463d8efa1e3442288d90c7a1e6c3d48a0103761b8450f832d10c620bc71047a98aa2131c502887b13be27d4243854d0cc218fc898860f0bd62c9c4c287af0fe51e6e46c878d0efa211431e839313d61e6c50086e1225e20923cdd1b71dba26ba31ec77d0f1a211446c863d0f66266c5028551235221ec37089df1096280231ec77d0f1a211446c863d133628144f580c10f361ea42888a0113be1b8494e484b8c22121c31f479b8f521d1c500463d872a3d4c307899b13d6030431e879b140215544c2484593a2069446c483f86222d423bec77d13fd20e6331866114fd209646c80b9104a31ca399c6dd0e6520ce315881f0fe5)) (q (ReplayFast.packedGroup 6 0x18ac7fa47698ed20c1a1dacf91076a1c9a45dc08123cd22c633a90f924351e3606580248ecb19e418a813d1f221d941dd476380ea0092036c0cb00d91b162878c068b9f0e647a090a70b9e1b62313c31b1675178618d8b508bbf47e42aac125024e0092168c20522cd076e35384b90d4106ae48e892903b6245c16881ab0dc224643a389210a1605541e48661117611f47558c8b1cc218340d88ef08357245c48c854b0356248433085e90d661f5c37a918f11750b4616889168887157433a917d1e3a43fa168c4430e8e13ac49082d10f1a3d342aa8a1f07220c242ae8c588887110c48b459b871e20a226dc66306e221f2261c13d1221110e0d5863d0986110c7e685430c7a248c48c892116b619842f486730d661f54379917f06120232221c63d0356110c261c9190a9613c433a89210bd219843598da10fa9110e36f8922857f184445841ab835623120edc929123a076c15f82d10dc216042858155122e1b842c0850b1e16110c37085630afe15541c884db15aa149c04683331af624641e484c31be2370415e81e91b05136e56a808d127a25a44a583c903ae149c6bd8dbc88871b842b1857f0a8616042858f0b124218a4326860f0886130c49685ef0445110e378864e857f110c48e892903b61af415f859b122d0afe37085810a2e231c7e68527011a0ddc2aa835106a60e4426d81510d1e169c08d812d057e0aec8ea82350ec619322cdc6e1011a0c242c084eb0b361fbc3268a4b0c1e02fc2b085df12d6259452a89468bbf3d34362894a8b37249c49044439252076c168d2411245076e48f81db122d08f608388ef0211076e11e85df1252247416881db0c4e17a449e91c30c221f943f386f50e2a166c35e85630a160f9422a85e10a4e02fc22184e08c4f189c486854f23863ba43f046278d7a158c49e8969238618443f286f5129e256428583e50c4e11543ce86650a4e3f844a184df1daa3c223cec3e51f561152168c23d123a177c2b1879d019a041c08480331bf21dac04a82d108dd1e76490862922721f3c76b91c3121918a61b9890a847b177c494823d1239189e1f284551f563ef47f082a30cd209d470b423d92461b7c7ac9101047a02322efc9290c4e24ac48b81db0f3a247a0edc39320ae03347d785df161e042431480ad014e01747a38fe9004a3b540ed82e5025a2c0a3cec95d124224dc2f486bd0f3a3c44760495d8d7a0a8c49bc9210d7a246c49b8ed502a21a3c488813d0cf635146aa86351a5924de2b0854f12ba4a9449b866310f925761b8890e871b0e3400c492b8c4e3d744af892b12c60dcc7f9895d0fc13d76490862712363d361c780191215249e1c7891b24ea249a313c929123a189c1fc89228c4f2474494891712461b7c304891f0c4e3b0a256c4950959322e64590bb1cc12e9e24a8ba6925324a44894019803245c2494c9291ed5249e2a791850eb6249a3ddc3830f753d0e2758f649e2b414478c90429267169c84c810a925324744998929121a294449183831242246459e87cf1dae45c474d891a9253248448c8b3d0fb61bdc1b682711251294636d9210844317bc8c282210fad24ce48e8a5112653c4e28584189dc33f8424e4a5194a23daa6d6cff30cea13dc3f18da18de61a7a528c91f14a2244a5c0c4550a16149c2948b810b0110ce2af84f1092a10ca528c921122e2944372836d22721f3c76b85e90a9e3f34294836d0702248c8b882232386246c307890d019a43b2528c36d22721f6c37b8acf121a0c8c5a8459b82aa11ec2cd494f88f618e2499c917123e244c490854f1b5a1f6c37b838114a2242a494c3231f0122be4578933129d22be13b826f12511fa68e1836906361fa230fc31503ae0eec457819923c90cfe1c886dd0c3e3b8419f486d90da4572458c7e50e621f8c39e88b08fd336843f44c599242244448c8a558cc2295226dc2330216041c62c9167006e01648718041004a142c26d4a4b820e37e4084876b0016292c0444f118cea246a786c50b0961276e36d8b9313b6193a785cf7d0c9d3c1e33f86d89dff0a3c1654ef98a1647f2159c2b32145101672d8e91080a30e2779ce631ce212e469c4de18cc60c7c6f04871844e21c2778c8bb013e242a776c27510553ba676d86b30cc224620f2c1e51f5d2f3e54d8359179d257676d90ff12b93b9e33c88649dc726ac08f89e898af00ec62b423b86f208ea10dc26904353b86878808d06960bbc1304ea58f9e457c3ea48238c42208a3a5c3290f8910ce219874a945728ac57d4313870a0c4a21bc9d7086e273a41bc3991761076e1bb820304be20dc0ed88548be70e642f948ab86b20d2c1634313862622aa70ec60f20a1375630c864c92af1b9c32648c781963b8a461cf5901b61ba242ec85d0fa33a940d3855b03461f440998dd51b6e231c46186ba8fa31f440d18ee71d4a255c2ad856f12423b841f186bb0a0a38740aa4ee7a0de1f4475281a31242247c2b786e321e22b541ba83e3218e243a752cea518013b8e03b810892af1f4423c847f1c3a255a770cacf0fa1087e13e821e9dbf03348334edd819a4722768c0c50192009270ec62b1c393a963e88e9b819a188408481071c3a294c4774e1d819a47c2701c0cd0c424722399c56b0e6537fe23f86ba9bf3041c08480330175378e1c9820314991f463e8885d8346245a3e8cf7f20de) (q (ReplayFast.packedGroup 6 0x15bc43589d706e60a74373839b002e36bc43e439b8ade21ac0d489d706e628f41cd87e11db61ae42d485e724e627521cdd15d1fe63d5c4dc88a313a1094e1ba829d0ade094c0ef8c0121e23b5470186e284a70dd42b7832f07362d0c4a3808d1e0632741a88253053a2d0c00b838b008e2b4c3b2811d139220a44e34947853a15bc1cd801716860dd43718be3128e094e4c189fd04a626fa4a3c94707161d9447192751391251e4c6867b12f50e6e197839b011919ee09e867a927704f44dc492f827a233a471c9c70b52271245ac0cd116912c61c784b0918313f44c148b58c564142384c661137d13968008420873723943734209a00213947f441fb8ade0e6c5c140c5916a19a2017c1d90e1200ba054cdfb03f630e204dc209018a10ac054809a90a7292c084810b0192219a272c5d309c920ae0668bba8ffb15a42138c368c37186c6cc47d1a322296c3fe8c328f8f0ff474047b79c2a32ec62846a598a2359470a44c380ce3fa2240cdb70902230224bce051d6218cc75743ad9cd212fc69b4241892e13820efc0171be212d40d186a520de248c27a8ff30cea1f8c3f38f1b0e2a077c76a81510d1e244426187270992356469680bf04820f7c023847120f6348a0efd06f06ea15bc48f86e3075a248c3088ff30cea077c48846d5827a1eda352d06f06ea40248378ed50346247c488892108eb152413a84f50aae19e418a86a50f7e1f043e3872d0e723b6c3cc882b151615d4318833b0d71092e356856d08e9005e6f8801700921b541258a691daa1a3c3dc832f011a20bc4e0804722da2dfa125c24b248a3b544c28a0504a62702125c37520123b5412547b98346246a125c1a3049624bc4b589471bba259236ac049002e37c40d1891b1e0628041ca8a050ff23c0c1ca8a050c223b544e0882f03bd092e0d1896c844718ec8ff869e8093005c1ba8df1049610c43e8832f0f72491442992a3216e0eac1aa835700920e2c2ad893b12b2088c4c186d512f5088e2ad854706e646142f787cf04461c3c76b860f1eae19cc43c8155160a238a4acc98b04a6271a49dc98d1392011c8b68269244d214e21887d1248a069c42947b988621f44197856f0f7244a2129c2530cee25623dcc4310ee61f42024c685008e01ec03a80488497005c6f8824b0d0a1ee4922893b13e64a8c85b8f03137a0d4c8ae8677034e2354023807b00ea00948b389590b4e260249dc1a70d0a24ec95185af008e032c0638ab492774914429c13311c2232446f837311ae214c29188ce90a70dd41c8814717c624ec3e99215008d1ee63b9832f0ade44a23d3c48502a91dce1ca8f028b5f0424083807510cd092e00b8df10346092c4918ed5124224448ae87e30de6246418a8d5484970dd480481a30e0609d449085490716156c48c8cdb0cc216bc48891d103ae1efc3e087c70e5a3b6c3cc90ff0d6615d419e863104951d8e2138569206611341f685db20791b163dc85a88c8b01ec3b1406d8022064200bc1a9002e2742024c06d12bd005e0d4855b002e25342b789cf09fa1b144ec89d70c8a0124435464586f615bc92186bb0c8a12da362c9cf09fa0dec2b792431576156c42e8645096e05542ba87f107921e9c4dc877306563824730804700de103a322c81310b903b60a386c48093012430e8fcb01da192c33e85f8802f06a400b89d087a3080413491aa802f37c41c5855b129a15bc0d488fd147a15a45ec89d71c2e273c1e888530cc20dcc6d987cf1dae19144ec8523002e1b044dc860f0ce6051c1958c249c2f02c45cf8806984b40cc59083028c8b012430e8fcb184a191475d4ab580f600924a6c8fd035227544e8856f0dd241bc4098155090a3a82237c0b1046d106e063846e87a313ac4a68ab50d0a0f940408bbb0836032c06383d0902702044094df19686263a6e0c0b1173d368636e92a889f713ec67643d187a200926c1c28f12512d0e7bf89a116860dd464e89911e060e544d1915d0fc61bcc18a89991aab13f4330923a99db15242d4848520352d0e0d48992966b069c4654a65966a3fca492c2811249196e308820114c90a6e32d829a966717c484690608e8719e418a83bb0e861a92419c675106523de33c88f695670c5c91d49618cf22aca0dec3110379201e05886011666201a244c66d10ce3fd45bc8f18837b19e40de4481891212044b0484f80663f0a33dc67b1dea1e545a146a3816218044278806898b198c35187bf0f821e3c76d84c499872ecc3a192948fff01ec0c087fe9917353c0cc8cc298b3209424e4713827a1c4c3934c07827e49e2081c78d02052cee5658c4496070034004815695ff30a40b38cec83e739146e781f318912b2e2028401080e30b254ec069029d2956590845308e1292e03e8077004925a65448e4e92c7043c7c4495f85a20092299c53305f925764ae828704e229824aeca4104ea2b2a398c0cd0c4a098a274c569112e13a2036c68500da01d42d341df8fca1cc43f1873d1dd901b60538685112e077c03685a6857f466c13a82be92b31f9439887e30e7a0e1c134861e929f18841e1494b818a2a72475c34911d5250e5ab8866926f19944584845927e4234080463f84ea18fa2efc5031089171e2ef884284b308041378a2d017e171c12c492b89f222c2494cad303111be619d86f8914719cc45149278ac22bfa462c56d019a) (ReplayFast.packedGroup 6 0x13f475d86dd096223822a2c1210c7a13b42ab85230a8a129427d86672222220c3ea87d701e61cdc395874c8a8b151407688370632129426d924111c1148e09088370632127c86384a489f720dc18c43bf89fa069c09084fb01da20dc46688df14ea1f3c9208ed711c222cc1c791711eae0e4446c8673028e0efa27dc8d311ba237c2ad8cec894b069c46f449f834e237218cc1a711990486076812109d620dc18c80811826042c24f832d09ca24fc362406d80da064a24fc08100da2d1a244c0811826042c04880bb007600fc0c591fd16050c66582812082570d2c18c4121825603b49208120854f121434f889f0c71048624480ed0256048441b849f14ea1f5439b866306e6070418f90c7096e0a9c4e2828b065a292224fc55b102613ea244c0ed02564904095812101da12241968a4906923272244c121106e26d44098b4b093e1e8c2448edb11c512264fd86650911127e2ad85750f4e2832244c735096d04ae076812102560cb40a38391193a0d2418086730912127c5088f57063e2522244c0ed02560e440908147065a32741b38349060219cc41b836f936a0aae4d689b7094a43fa095cb4b106e1834090855b0a461614095866314ea1f3c3ec870f1dae1e642ba82ab137a27242f78479071e3d5c8cf81c101420554339860f107a21e2155ca750faa1cdc33184b68257148c2c288370c1a048495582ab0cc604ac24442ab8d7205043318a750faa1cdc1b781c1063e0aac153811d051620d2291c837136a0dcc4d689b70a4626922c2ca1113f622444e344899346264444889988633033487742118ab220740aa412181da1224920883701da1224090888b0ab6151c21885850cc61aec23c81550102304c08580bf012202ec01d821113ea136c4fe4211a30a1f543c587cf0e1e1f6418c8573042228144e08843065a47e22c2c55b0a8e280c4fd8a110cca1aac7f987e10fce1e243cc84330ae915ce35486610865122609084310c1220dc244855b1b9216142b9847f0c1a1994751458593f237fc4fd45738a8e283435d8319092a280218cd1850f9e1aa438f83188913156c4da8dff136504ee3328573139222c44c84121906e03b4244888b169604844fd89f510a6136c4df8da113f9048641b80ed0912222c332812113d6280c53a87cf0e1e3b5c09d89c1065a4aa41c88c9d0dba0d245028f5710d6245209dc86514e9048641b80ed0912222c332862f0c1a2d2c06a863b065a4aa436e812113e64aac5698876824312542ab8665071e3fcc33a87dd0fc21f8c3f381210f123c6c3cc84a90ea213048c6813b0b0918ee2b98b4b138e136c920863a91172d2c4da89ad135e0dcc87f866110fa1f3c4db878f0dba3e4495489a4891303b441b8489111627e486389fa911703b441b8489111628048638a02911703b441b84890c1a15cc445832d0cca23b618f8e469117271c86389c48913156c5a589b5135626b44d7837321fe198427d87cf0faa21f4040870f0f1e1e2c4db8f91095a269408e832d118a15b40c48df1026a050c09f838b033a02fc24442598c220962435c0bf0ce6301c2d748658faa1cdc25b44fb935a26cc27d89a88eef26dc4d689af0cf626923a6c31f038209f4476449f863e2192108c521230a1f5c3bd87d50e6e1f3c2f783730d520e1c186828d1dde465c3a2849f04221112394c6630c1a3b322b9c665061a330a2b8c66515e112de1b781c1232d102620486e6887f07dc61c43199116461210ec7770f122e4210dc27b0631074e1c7838b148903b647e80ed168606a42b889cd0a8e156c41b89a712fa0dbc43589d716d21aa433187cf0faa1f643c580cd13260e2c1008745051a26e490689650b4210cc4e740ed835227640d4897d10d603344c982010ab620dc4d3836f0e9a26e41c786ab0ae2273405f81c104d20c7c516860f03a615cc25b80ed12ca45c445887e1043a1ca421e821a83a720dc0d489a712fa07042b889cd1b12074c49f91af087d24de49b89ce887f3a6472d843f190917ce88889ce8ae306a44358b430ae225f40668993040220dc4d3836f151609a418f857313ae1aa44328bbb0ce617cc4dc4571835225f441b89a70ade2a2c95581c10ae215cc18f89d70dce1d6c3318d8f1db62aea5ddc28d0616446a5a1c1a910d603344c9897d13aa09bc2b786e91c2921ae43588fc95a707044db4ab58a0a279a435cad3106e25b42b7886b156a2a2c95581c10ae6326c08485af009e05046894ad3906e25b42b7886b182612dc0e088451b112ad60d4883712da273c332831f156a2aee27587c10d4d2ad676d911113ad2a2e4b6856f10d64aac8644a5b8dee20ea4b6c1a9134d25ae0988195205d25960d489d092bf3c043a04959a0fa3eaa4a3c37f0706268a1dfc32d077d214e27a8852914719d433c89c890a70c34773463b940a28444e48667061a19e431d4743827a1d0a41bcb4b03f51b162b984668b53049c03f819284a7026c42941fb83521b14129856f10d616a414e81fb1686005c3e1c9cf0eca20dc4dc41fb8d8a07ec129463b8f8636ca2d4c1a913ae0a742b786e913aa17ac2d487d70dea09fc31d860f03f647a45a18017073211d44dc46c584a60a741ba88a303be068c2b7892118020f8c87886dd0e0609fc362847f118a245a451c77304a51ae604d85af01920e6e43391730049094e12981a913b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3443f985e5103e297c12a8603113911d60d1849f08ea04ee09d830b99b60c2a24fc47f08eb005c59a84a5002e128c099863d034e0ddc00b856f2482127c23a84f5993a233a252c0170949128e07688372482243c426847f218e1c0a242c8a3105d11fe0d1892088f30d24669437b84021bba16dc6750cf22a62070c621129e033407041ff879205520fdc94f019a18842388c130f5d077e0588d5c8277077c4874121802e21743dc813b05b607fc00b81a30b46156c381891708fe04844878acf03f50b6e00b81a303be0b6c487430b8cc6221c53a42db802e04ec0d185a30ab61c0c48b847f024104ee0ff9241027507fe00b885d0f720b6c00b81fe85b7005c42e87b9002e068c2d1813b1242248c48b838f09b60064487884d1bc6077a153c04f1fd90a7e308863e83ff068c38186bb1246148c48b413b802e41ba090c5a11241012602d8108808f18744848648802f03b402480170102042c0588047117e29a405680a7086e13b406181a90ab6264c4e889d70f8627344b68a750b421f543ec878b03fd011e00b80ed0092020408580ad014e10dc27680c30162304c05f8047132e27cc4f5838b22e21f9c38a837b0e4e444c4de4047802e03b40248081021602b4053843709da030c0d4813b1be2048488980470eed04862a389d913a2486c09087e10fce1e244eb81ff8ae6273a023c047254504ee0248017010203b460980bf0186042c05680a7086e13b40d4855b053e444c09d89a3140a27240eb81fe827704ec4cd929f138104ee1c784f522e21f8c39e8bb3063e04ec4df429f93b2264c4e884f5063e24da00bc0ed00920a7c5348e1706f6055407680491c2e0a7c45f8acf14d211e430e8a550a0a06a44c989d70ab60e2c0108575017e1e843d1870f1db6067453a89a71762005c1cc893a853f055407680491c2e0a7c4f989050ab203b40248e170186265c0d489cd222626f494f8743002e26aa14fc0ed0092030c2a38479053e2ad42ad85750f463b6c07689a30352276488989c90e86005c4db8a7514210a7e0768049018606a42ac84790a8e03b4282829f0aea1e9409086f3002e0a9c4d2831f109626fa153d113134e0c7c42589ce853f11e42a385050fe107fe146830b0e25030e1018621019a29341cb91c8809303b40249113018627141bb8a0d0d52152414f83951e0626cc674828d10a6198c53a8a010f9e1f543ec87370f32465c2ad8387037e1d140ff8b5d046602c405680a713de2a446e989e2853f28342b786e3141e0234596832f13650846168878c8187155c07680492226030c242847f042226444e3864114e90846242854701860a34186829f05b60a7c242847f0a8e030c2ab80ed0092444c251827503ae084450188991b490a7e061830d051a12142a38431053a155c076804922260ddc4d08bff0d520dc433188530bd22cb43e787d50fae266c14f89a30de61bd415381bf132a0e1c04088990e8a2dcc0ff87a8890b030c0768049222612144de89c70162198c53a8b9f0faa26ec37985051059121624280c30aae03b4024911306ee0a3418685c7072a0eac2f9854905b7198c53a91350f9e1f5408e87390e461bcc1c2827503ae47440fe82db09d601bc8a945f393e202c413a81d7173e2fe47028da9030e1c5c08045c7890a030c07684a30cc629d459687d513e61bcc05891d1173e2ad2251ca110ab64a7a242c0c30aae03b40249113134226444cb866314ea0c3405887d5173e1bcc25186a68187155c0768049222615bc6f8848508fe156c06183951e0626d44d2827508ea075c4d788991b51030e371808d065e26d42f480c2890b155c6f880ed0092444c1bb856f090a0e542b68f03075649bc4d580b1173e042c58289a503ae061c6e54485a2260ddc3718485011a0ec4058832f06a6042c1a0c3410471030e06189b68aaf03b4024911306ee15bc32c8eb889db12645484485937a0afc4f9410385a2040a21bcb9f118e169a108c55b09ea257c5d94049835201241bd89d508fe10dc4a640498aae06a44e789d50ab6012488886670faa1bcc10889cb10262af44164211890a375a024c0ed0352275410889cf05a2171c058856f134e253402483790dd213b424289cb16f202fc06583b50aaa26e4147832b24a21972276c4ed01da02c42b78e97173e144a2e3c211159e03b2108c0ed0aae1524058904b0352264c4ea89d90ff21f8476d85f301da27644ea80b12096264c4d3894d139e1fe43f3871501da0b4433d84ed13720844195808116f202fc06585c680e713c40394713870e1c4a38fc6bd1065177e19085de85670d6415944ad8a9a12b2052d28b0149127e24f8a06890312040d543d1870a0f42362c55d0ea117862758aca86d30da42f045078a0e25520e9c38103a51aee0d18a78809312d4024463b819620c231cc55b124d168e53c81aa83bf0a740ef4017853a005a14dc11905350b4605382d08b0b15a443a42f58ad22292007d015001d02961ac82f481470b3c6514003814a000c05145578352275a2a2c5570b41148e23f812089fb168c6c442a78a0a0a9a258c7d102a90efe06688448633070413f8d6a81db03b44c180ed063203b4460898b0cca221c8884319906e25e2095c12b1f2904862ad84f514c903b60d3812111ae069c1df85450a1e20dc3068523024203b425283190cce44443e78ed70ab6) (ReplayFast.packedGroup 6 0x1e2c4e184eb1f9a46a42a189bd137e1c2424a8505067b2dac3e74325802e270c19e8325221626e2192c017049e1bcc4e1840d09d614343848911064a1a9a206c017067a3d944e1433d802e270c29385290a861c2420689b924061f3c76b833d1376142c1f28fcf244a2a54339860f0c4227244a386be867b10344dc8709137e13fc19e440d802e270c38489bf0aa226f4127878b0e8e142c28689bb12222e1c0b48572867b005c4e18565049e1bcc3b886a70d3e0c241928673122214342d189bd0b8e149c26f8fcf07be26ec1e4840d00de0cf22e3c0172246270a2d1c017138615d62868fb08ae7093c37989bf0e1213fc353433d802e093c3c589c3224614342a88193137a04745c3424f8faa271c12785731371093e00b89c70faa1f8c4e1824f138a1b8492089c9233e183c4df87090a9a1acc2f3864a849f005c4e387d50fc6270c12789c92386467c4c8860f137e1c242a6924f0d6625ec2f48faf137a2fd4593424f802e271c2ba88cf0e5e1f544e184c71ea62644307838b018209e4127833d21fe26fa2bac017138e1f544e1857513921b7c1fc91a912f646144de45758aea27143f191c3233e26443078edc8aeb005c4e18565138e1f543f186e1248215fc4e485430e12467c32386b28ae72cf44df45719ba236540f58e468adf14440c8455b963607dc5bb45498342275227dc09101fe49f2252c1a113ad09563438254886b142c2b19162878b0f5c85d803917850c6e35786b108d50aae1a390908503017c1f84277802e282a123c4a50a91088e00b899c83531ebc090c463099d03b600b89d3008f011c07689af0702280c18d876713e903b602380730b42005c18d8a0913ee0e043b34073808e01cc07681a90702189c3aa86f3024220544fd41a98ace0a044d684f1136a17ac330924f037a1f543eb89a50de61bd41cc822281db011c03980ed05022e141c086270eaa1bcc09089fc81db01cc023828106d6091c4db4073808e01cc07681a9141a1b6c8ab90110fd613ac2a1905513f627942b887870e722ecc3cb89c6835303b40d4838101da0c6c3b389f883530c6c0dd86db22ae404427585430eb62cfc3ed86730cf21bdc5c98b71132101ce02381a901da09dc508855f170a01cc13581fb133106a602380ed035209de2b78a0e83530dac1c081a904ee07ec4d14277863609ac5af89fc8353157c1c08663063619d443e91b30a863d0a076c0ed136a1aa41b589b303761b6c80891a30abe263c2a189ab0c1a26b45d382210cc210d475540ed936a0dac4db86750555011e0768047035215cc5018a05130a0e041e28277159e266a1e2c31b16be27d20edc0b1216503b60ed804703520e0407689fa83b7011c31781db0dd20a1c0ef41db878a06a40ed80468867260c0de897a83b7159c0ed843302a9076e2af83810cc60c6c28880810afa150c3ad87cf0faa1c3c3798109017e076c0ce44338702198c18d84f70d4e296c3e443c58ae6011c2ad81a8808f15cc023801713fe28145288a00808f005c0238a09008e15cc5068a511421011e0d48573008d0b7603d8558808f005c16e8a07130e282c00b86a31a3a1d6c3e787391766011c4e142dd8c1a198c16e898d1312260c36d91a30abe153424a84f11d5613ec4c042dd86360e041e28acf14a227e416e899e878b157c3318a0f13fa385c2a6849509e22cf44f984fb0faa3a543c585110ae2279a0d4c9b5135e005c4d8897906da1aa430689ad0cc2153487f81a90faa1f64212878b092a13c425483c7078a26ac21983c91d2a14444d443c58aa20f122b9c5730aea168c50185a30d7a18bc37285c70f9e3b5c00b89ff0fd2266c8cf8fcd019a38722e3d11113e9168e18d83830cea15748b880730fc61bcc89389fa8b43005c4d845738ae615d64d786bd0cea26d41b682aa8ae715cc4c2855d00e6260a2b9c5730aea0c6c1c189f514062d7c13881fb133515d6351855d00e627ec4f4854f09b515ce500856f8aba01cc4fc455b93fa0e04076c4f10cca03b441d45598b4e042a202c40502a9155e00b8a17145228d22a3cd49033232fa2a2c5450a8d152660d80df1955151e7598e470d363b1a2a2cf8b1d6a1a7472444f589ea148a202cb3b0bc210142018e628a47005c306896889eb005c191897289db005c55b831b14ed0fde7438e6f07ee3aca256c01b09d9129607b80e5179911fe6268e87161a3a72226cddf0d3a3812185c66b0bfe428a16ec27116bd077e00b8af88353157c354854d174d069e00b8abe834719d447b413b802e48c2099c4f10959048633284f1105903b6449875481a33b8422640a585ba005e0d4847f002e02940768c010616034409081df106d03b60d1813a814b41bc00bc4a5034e005c46b8017014a23840768377026618f433d84f48a0b12a421c86b289f71aa488886671d49129600b8a7c88ff069c46f801708fd128e06685690c76109c4a18106893f03347f6882b0c7641aa153c0cd054d107e3e8841e8903179c0588efc88eb0c84495425594e6138a052c255014a41ba12ac0a5002e23f2052c475014a231409040d18346243a052c25508ea04cc1bb90190c5603443f98b2f014a201212ac4fb034611d492082550902229c076448190ba1fec2d184810a8a18f212ac4752482034407688950ff6069c07690c71179034610183770d5a15b45b390190c56)) (q (ReplayFast.packedGroup 6 0x1ac41c2813d0abe19e41dd87410e2a067405f8c12824b049405280c3004203b4195920704720d040d7822f2292008c21b43418472049405280c3004203b41959207035e1bf4117815508ce300c2018dbc8473042c092c0a5024a18742b6802101da040c168808100ea01ec322901302f6061c550811b0a6e06c4236830504710c962d181d70e5d08e642c815504720ab61e485f284733bcc35d420789b236f2092c0c3014a0084076832b240e0e74373813b0d1e37645de8e2103d2367c156822d0c9d030e06180a5804211841038125206a13bc88980a5229a117a103cacf0dc60294076412588c20084081825f09de08e41bb808100ea01ec0bd818709ea03fc1a08207024a163430687a306b20f5c1f883f7064913d630687a31915097e10180cd161e097c1cb833084731184277823909e914166398c790c6a3af227ac49703a200f408544ef8dd21e940ef423988c200840819113014a469c37183a70ada1b6411c8497212a16d40aa84ef182a37b42018dfa89df13bc6018c490f1a13d413a81d70a0913d62e385e90bc113be0f88dbd0806371a24bd1490046357c21bc1f117e108e60818c13086e11a4006841d212a3e9411c445f8dc615b422f4461865e1ba423086a508c20cbc37482d10c8a05ec8e5861b1c2a126c0e387310f491186197832b00421ba49038acf02761a3c765430b9aa2066466341af8c9206bc3274021804205140bd81410ab10786081850f036205364b88154804300842b48103021604240f080cd0196156442a868509320c2c0c288350d0218343d1855306ba053417a84651f6619241178b728617008408480cb03c2156424c88550206062c5df846107da226a159c21316ad0786010810305a2042c08480ad019a032c01288550d0a0c2c70f8461106a10041a48681056607843d18359189a07c46e84461893206142a988ac8803126441a8d57069208d2185c021021203340858f55046208bc05682d10196009424c8685020635ec3d482398f462dca010c56902060b44040807500f6191480981870d0a126441a86811aae2efc2718349053208241f68d670616008412887a902aa1e8c7b48d71080239ba010c08105a21914342807520261a0403d84991aae15a40c384e3106a0d2414c8bbf07da0c2c0818d6704120d44159823901fe154c12f814d08c2008424b83598f463842185c5f915be19220d6c2d10c8a01ec44b849900ea06b41ac88350d02355c1a4835105320eac18587a3061e391a1acc2d10c8a01ec44b81030aa606b424c807510aa060c5df83591c3e1504230864886b3030c3e1826384a217c20d6c2d10c8a01ec44b81ad030620d4340860d0f460d241a88e4707560c3a0d6c2d100f6225c3228499177e06b48009113081213d20d6c10305a201ec44b864509322efc0c6855300ea21542f8800103a21504007858f08c2098c3e181ad0be203fc1688645093201ec44b807510aa040c0008251212a08ac1ac88350306154c5df854108c2008424b8ded1c0a13662008154892f0c942b984970c6e18d42008e74864b265413a83248043008463c85c686b30d4414a83ab061e1e946ef41ad85a2191424c807b112e01d442a8103020e04940d6800104a2003c41a8d572521003e24c800e835b0b44322849900f6225c03a8855020608dc22b85b3106a1d3c007c00f0306154c26c8bbe824b0744401410385a202c40818dc1100e456403a807b0c8a04942c8859f05320d640d68897106a003c5338f250f461b8c76441ad884e0b448ac8645024a126c35780b114323704403810306b2150403a829908de167c2cc83f11f5603b41bb81ad07550d662c8807b0a4a13ba092cdc1024a456403d8dc1016216341ac84ef87b63cba22bc34924410d668ac807b020616340e880750162109c168852708ae03b41bb823306b20d4c1d5846f82f61ffa22bc3ed09d2172c91141258bf602c42378458820702c408582d10162109c040807b0c8a1f24342810322a2115c29391cb02fa1aec2f98125024f3a447408ecf1cc5040e16880b1020e032c04086450d0a0fc42cc810300f62a841bc84271b62115c29391cb1b2628ea092c4ef0c7d040e1688127024a191408147dd86da44723ecc54d0be51f4604080750c8a1a1478c47c9816211645cf846fa15e11ba3e1c07503c51ee6058860108b11e9e2018ada802f005c94047a5802e25720d5c0170355093600b824c8f47005c54447a1802e2bba3ccc01714450c3e00b830e8f1b005c8fa4787802e2a9a3bbc01714291dc600b8a628917005c2454767802e2822249c0170925124600b84908eab005c5794751802e270a3a6c01714d51cbe00b8a968e47005c5564713802e2aba384c01715491c0e00b8a5c8ddf005c51746bf802e2b6235dc01713fd1ac600b8ac48cf7005c55b4667802e285a325c0171239191e00b89868c83005c4e9463f802e2782313c01713d917ce00b89f68bcb005c46d448f802e123a2f0c01714b1171e00b8a608b47005c5204573802e281a282c0171555103600b8acc867b005c51b4325802e2b72127c0170d52270c127878b064a270420689b90a0a1b6c7e591a70abe16044df87091e4a468c275854d167a1254755833d1379141620689b9064a27044e487bb137d103600b832513861b849208747002e1a3c4e088a31d5a27242ae86a9049e) (ReplayFast.packedGroup 6 0x1ce3238073026623241af898d0dbe13221afc3c91216191c4c183691312262c330854d077625ec8ae87e10fc63b6c78d86b31f220d7c2ba89848777260c32383bb12fa262c2a683c912160e44196840512f2444426d87cf130a3b5c28681471eae3cec0c88673006a301c7a2440587763b544be43bb826613b21b4c13311920eec26441339306191c03981331312262c36d898d077625f41e4890b10da2cf43dd897b0f9e26140a38ed70a1a448c7ab8673126104ce1e4890b00e604cc19c836706d226342b0840512fa262c1b88979236e0cbc4bb90d50fc63c6c2118985130620a43628f91023a04d46c1897a884701cc323840512fa262c0998369131a15841e4890b06e225e48db897721aa1f8476d85630a1a458c4c085e90a9e1cec3594405a57204ca1b4c6470dbe4ae44be41338792242c3238073080a26342b386df12fa262c211897f0a221e6c040857d1302260c5fd87d50fb61e2c37b8133116a25da099c0730c8e262c36f897d0792242c41f8b5106d225ec1848979101e064c4c2811d0265108e039864713161b7c4be898309fe2cf433087d50de62d62202c43312fe108c3178983080a26146d68661131510164bf86470792242c4c184ff0a1a1012219c433130215841e4890b0102262c9528fed12ed10ce1c786470aa20f244859123130a45c43f08edb130643fc4c5442981fe01b2039c42912fa0f244858647086613a44c2807309db06944644433886613a632383c9121614342c08646886710a44be83c9121626142748433131513a619583231c9513260d2897c88530f244858429077618244c48981131617a4264832f0fde393418a897a8993262c3948978885346a432343c9834225f41dd83c9131a2624323898b0dbe159c57589810c1217a476143c98c8e0f24214850b130a260c230c13908bf3fcc21bc7950d8910a632383c9034225f41dd8561071e262c2148985027213e47f987e30fce3c6c38a84c9033a0f7c05f87aa8853191c4c4856308aa458c4c18543130219842f486b30f9e3b5c78643c9871e262c1e48985064e0bca1e4c647130606844be83bb131225fc21182130ac2443c330854d12f60f244c085510852179c35987cf1dae43540cf8977094623221e4c54d0cc217a41e486b30faa3b543c583b912f110a64c181590c8e154421390b323062d5c7c4803f0eb22d144bc811f1a19108e2b28646880b26244bf864722c6262c30489810bd211ec74943bb8776242c4c589830c8e1b843f5897f09fe1984920898d0ac210143f786c312f510164c186610a9a191c4bc860d09b63aec28689848777191c370815913160eec920898c877715844c1890b0cc2443c1dd43f78ac61b8457543bb92f61fbc4bc812d0c1a34421afc98b0bd226021acc573218e16821abc64706ab07042d043419f523d5a0f9cbfd235e42340f942dd884e159416e430f899e127216ec7bd15a211ca156c55110ae42ca130d1d71e321ef2127c58d247908e62a89182835f23a44f94105930217ac4f840eb931237244f740b3820a06541a6839301663b4406486ff004e0eac01d886703562c2492482ed218902ce0ca80eb165e02cc50c40eb83c204141a691d717de0b0c07580a10bce2cdc4734105849e0cb40d7835f072608e4130842900c640043d88027007e04140aa4239835e093c196907d08d20554197810504720ab2082c105030e3bea161c6e121e10ab65b290951df5093e1a68f948473016435b41e1804e1bac1af834d0142179c59c41af819a06540cb8b15035e009403190c4835f02842f3835f069a002401386eb167106b60ca85350a76065c012889700ca13820d3c4230809051687086b28283338c0b38c16827730740b08d2c824b2bfc0b6816917b903b61bb91f681871e643048dfc814b16cc32740a386f20d94509808f015a115a010ced5065e415c111875104e60304051400f801e029407680c300420b44084810b019a032c2d38555031204fc9039060820738a46de81ef1bd9030e081808100ea0b4400780a501da17641bc802100f62a841618f35058e19142899189031a0fc409f80c310b20ab457481268187279435f867b137606f44ee40a5801e00841688569018622ec092807b0c8a1a1424c81ad07da13a434186890b96255c052412585a2008406188bb001e040c0c486ed0aa60494084810b0196169c2aa885509321e8c306813b0d261b9c17a867d0d0617e40d7413b9d56315400f8e78824b008406188bb02060624376800f0dd204943d1860d03be148c73c83a309da21641e481a6824b00840618191001e1ba40f040c385a2030a052c6e9061e148a007c2d1014a003c061c145112e050416e400f814a0ddc01083ab06a20b4400788350c8a0622007c103014a00842a9837707560d5c1aa8f952226003c084810b0196169c24c82f51f664182007c021014a22ec1bb83ab0ad20d5c1aa810305a201d4322800f0306176490583ed035902961bb802107560e540468f9522261b8c09d868f240e093c5bf82228043040c01080a501860494889832f2482218c903813b04721c8c3a687130f0e347426d42398d7618e43d0813d04460c240eb83bb1a461d040bd871514420422092c0c3014a0084076832b0612049411c8341049f093c39143418d7619e409e876704460eec1b6827115463e0211cc5a30e5e))) (q (q (ReplayFast.packedGroup 6 0x7044d943bf80ca155488243bb8a1a062a051c85501450dbe3a881d7044506fe1b6837312f903be3a8867704ed03b6101839306ee06fc79b80ed250a004c59780ef09f6156c1b289df17cd0d7e30687a31add097e12f81aa86ab080c153434b80ea11ba19fc67b080e19f218cc67512c10c0676083bb0c6618c470042c387260ec41a582a780920e4c06692131fd9099e331866513f50406666816117bd012608084c7009109962c888a084bf04b45a040498202012415382651daa287c30688ed0383198c133404980923b54177825f00e6070419682a71daa0b0c29a41c184ca3b5408082a70e520124178832d03820c0450686e11a3204b40ad8cd685873b54080872900920bbc16143019daa0cb4080872900920bbc4ba82c38dc2186a153c2c3054e0994080833f20ae02341808265054e0cfc82b80490ce60c7c1aa8f570fc61bcc45b831886ab09fc6ef433f854e284419681ab04ca01243398f570fc61bcc2ef89fa854f0994024867306e2198c15382c306321f0476d913913e50c6618f86a08587040402480cd0aca3fb47d890490cd90a9e132831f009219cc1328f570cc6450a133c66515f5099676a89b51daa099c4d981010092099436f868707f2159c03992a9011a2bac4d785eb121e0bc430481391aa5099676a89b71daa099c4d98393054e415c1d58073069617ac13f919904c90a9e76a8267136601243398f5706120cb41e6890e84cf040402486731daa0b0c19f836706dd082e18d820a84a714445cf808108520422080c10102573b542d04101820209dc3b380490ce63d5c3f08edb07c50406080808d0202012456a8ed505de1a94846861a82030124363810105de0f0a080c0490d8e04aa024c04906be1d9a024c35f009228341c9826705850126080835f065a24845ad835f02020d5476a80490e520c2412983190772070415343b9951a0bcc542431994720bcc51842538a1627ec03989b50a060c62024c10116b60d7c1aa8049065a0c2476a885504a606ac1dc8a1105e6280a1dcc50b08aa14ac3cf893084a7094c058800d19910d56080835f065a3b543a6860d136a055418489fb1096047c33287c11a1a1e24097901307723a742018c4c819338343188e0e80930324024835486bf040419683091daa0e5c1af8b5b077e1b8429a874d079a1d944db874f13f90f363f087e31db61bcc1e680730ed2198c93f91111eda12044f44769935a140c33086a6879b0f3492789ac8ecb467c307894b019a127c7948df88e9f0dc4931474d893e06aa29ac9b30cc6247c67489f90a06221c87f449f819a127c7d887bd1fda14d48c9473b8a9e05121dfc101065a0c2476a839715aa0ec40398367077e1cec487926313591cee331860d0fe90bce1c782f28e53072c49f803702151c4e166808886bf0d7c389839704ce0ec2389c35f1daa0d6456a807286bf0d7c31790190dc50d7e2b9810106be0cb432581390e250d7e08083a920120cb41848ed50c96168413b835f0e273a6c35d43e3a22217ca1aac101065a3b544a880c90e250406080812a86031b7c8ca8a3882030404046421583ea38a2080c7290e760e5c76a8f9506920d341a7837705fe0c0412e821501361d3408088450212041c0198a73009e0d541f1410195ae301c32281008e9b041c43381170e83154421389528bb339146c881f51c1908567ca83770e3e3b541cb834905fe09744228301021208542ec8e44842b042476a8397108a0c042ec8d771daa0e5c1808845021217646ef821500e517662ec804f03ea0c9c7a5817d035517660a385d88e770e5c8a3472984ae414a38fc6430c111c4e1cb87688df319942f9409f8bca027c31346e782ce0584668413391be238446b8133119d1b0e7d58fcc8d7f1b9c3d191768d6f027c039418f8dda0f5c01c818e846708cc12882aa8d630de411b8bcf04651abe670816718291a4e79690790db11a264e689cf1152272a341cd5118a2057468746819b8607b46c3467d988a19ec20383fb1865101e20387c68cf730e474883ff1cf918fe0d08a6e82e305c40b581691c8105c6681817119d518e61bc8efe8bf711541ed441d87323c1a1fac41d07ea05522f0cf0f1611176619381aa88f7055423d85488b8f40e4302458f887a10e46328c6303d631d22bac4cf23b5154e0d089cc8a6b017c20a8f188a632e0444445238a9a2202289cb2108410ff62628af487eb29ec1fe840307ea30ca1fecc2d07fa394a0e9c1d3033913fe294906489eb011c53744ef8a5240b2276c931224513a62a8853122c5013602691b088bf14341e4c9d5098a280200cc45f003206844ea83750fde43c44e281370ae628044cf85810ac6075c1e4839516b60fe493784d701d61824690445f834227542b98ed5138a04dc36f83c993f228345078503026500660cf88dd034227bc27480190ae5079619481508033275409c84b502b21b7c22f8afb141e0e3c33a8ff300321f8c3f383c90e7a1c544218ed5017e27140a8868f193e04245a48b2503ca267a22fc6df0272117c50744e993f206844ea83750fde43c44e28765133d13260d081aa886f10dc8b844c5941a0c8c4fc84f10cc2438459e44339366047c4fc44238dbe3d62202c71f05b62b221ddce1b0c6e3a9a1b4cf7d178104ce18b813286bf157433a84f9098904ce33b83890cc22acc87286f90f7d) (ReplayFast.packedGroup 6 0x26da1abc0d9065e06fc19681870612147c1ab89b7135a26d44d28bd517190d5e0df80d9065e061c306851f065a0c24169866517aa3aca169c9bf13fa27ec2b0894084e3061c0df80d9065e09c41ab851f0ac60cb41da82d31a4a19bc7d8908f03820eb21dac187223e06fa1b6c1b71c210d5e0df81871f62061c0df80d906ae147c4314357837e03645ad832d030e0d5c2428e9f211e13647384357890a3ad214bc1870b0206fa119c353046509c606c81bf030e1d1a06cc1bf02f6061c1ab80d901cf1fb47b240d9852e0d5c1b681bf02f615ac138863d034a27344eb854f0b4603644dc832b134e1ad43eb86f501ce275409ec6db0fd5039e24185e92265036609e80d9076a10ba06cc0e701b2317a2d1c1a513b23fcc33a84db0fce269c38a832b13721a3c09e872701b23182138c29711a20e042b58357037e05ec0c381811eca149c21788df06be2c542918ae304e115ae1b684fb052e18f40bd8187085e13c486e455790e63d92273c5630826447c2704357852e0d5c1b681870916139c217805f010e00e40d289cd08fa07fc72c44e7885e017c043803911aa12660ff8e62892706944e6448b97aa10be46b841b834a273a1abc36d211e061c0bd81bf06da0a5c88f8b11081a102431e91890c1a0cac79984f70daa0d5c54781a5119d103620681a51b5e275a206c8d70cc2237a1d2ca6f034a23ca14bc36d037e05ec0c38181010201d41d28297223e0d7c32283d109ea423c30684098812103472e8b4f1d2910361fd8ecf1ccd10267418e5509b239fa201c56508350f4678c83d0875b3a7473784d91d650a5e1d281bf02f60a5c198868709d90a5e1b68081037e060403d83d7074a05ec0c391230b02447c1af860d06621b943228297018e0b44828908d144a1c7c2de43a5837e05ec0c383ad074a1a14322858109da1b1c1e8c0c70fbd0eb6195807500f602041b681bf02f6061c1d283d704121a1432282d109da34940e78324874b01d404081bf02f6061c7b2911f239619140638f1486db06fc0c38fb086bf472c82d833086af0eb4728427184e2232a139c353068e100a0dfc1bf065a09cc040924286170f945bd4273837e0cb4195818704e610247ac86bf17aa17ca139c357037e0cac0c3860d0f463aca0dfc18704e6179404081bf065e0c2c30687a31d660d5e5ea84f70ea90cf66fa8dc303d2361a185c2730bca0c2c322833d1fb506de0db8d94869736346e681e91c150cf613985e50616061c03a817b041206fc1978021211a020443390bb064b3da46b884d903ad0c2e24c830b0ad20b4a185c2730bca06040bd8835030e01d41048351037e0cbc1a483b114fe3e9c010908d1ed2020418585730dc60c946b880c909b216cc0eb4325893215ac7b48a7f0cd6139c0eb87a309b23a72185ca7f09321b7434685d1177d075e6de8ded03d236020dfc2730bca003c13985e5037e03340bd8e030dd20c2a0dfc2730bca0c2403781d713ae1cbc4be85a3064a06fc100826903fa1c8439683d112de183c05f8ed7070a1aa48ae8745081a0a2c2b6852f08e610bc1a541d7861201bc1c087f106ae075c19e43578ee2148c38141d78fe2075c1c0876706da0e943ab872503f90cf639185230e1109ce404875106120084197835704fa0a2413986670ae61d9c3bb866306be1f5437986a10cee19e419e87330ddd0d7e010855686af0cbc010908d06ae0cbc1af4357865e00841ab43f387e6122a248c3f30925103e1f9849087970fcc1e543e187e60f820aac40f02a901c6038815488fb11f40aa45098a120552243c48702a913de27b815487ff0ffc0aa43fb87f60552402c379147d1e9e6c28d6c89db143427642558ad60952076c0ed10110da685d8368805700ac3d34437870610da023c39f008d200e0ac87a08fff03fc4274299853237aa3fdc17912c5187e1c5861e8ff305f442447f58636291a3f8c27b04e21dda280c50102a9037e3f88cb701be30e23f8c0f91795093612685e48e1b1c348cf45838bca3c0c2c147ef84060ddc1c983648fd306543a0421d8a960872282c8af1249032628280c918f117ee7d185fa8f9300445a047c787ea11a432647a982420fc23cfc2850f3d1e867d081a111a11e7e144827314851e6e0b4816319951c4e02d87128f33064c5a081aa880f062c2034795801a005404444e789ce13823c6c5d507e91e1e09091da8ed308546ba476588ce2cc4561474f82722b1a262c405098a21421fec3fd1581001631a80048e9b22ac509474b987a059c67e414182821d2c3188c1102ce337a3a5cc1902ce339239ac1210a2d1be60898697a02e0fd233ec4a7135919ee2d98b0a8a3733bc0b38c2a8a0f19843318a828347068c46c40178a0e146c306812d0f46005c6834659864e0c8c18a8944867f108419f81548bbf02941ed42ad864e498a130c2ad207a09848c945359d923b2c34b8eb68903302425c8be088df1adc4f44407920206aa00bc64b002e1682167c10924850afe920857281db03543238bef0043444c07680210ea20afc11186590ea2168418f82770ac21be487340ed801e00842d0831f06ee15cc5348c9d04ee1d9c3a880ef1eae158433183710fc24a7c39a822301da4a3215fc23f001e179414481d7057e09dc1ca82cf0ada49bc6d44021801e00842f24403a2760aaa1e6c3750e950f0e37087ea8383)) (q (ReplayFast.packedGroup 6 0x1d9c0768223093e0d64010833281f703b411180ef06ea40242b9839504ea005c1b78f030c961d441c284ad01f61c8439687390c3e0c4c33983430ada44aa07dc01701de0e54781864b095a0dd4804857301da088c13a836f07560c240fe816f02ce087444c8d1b18423362077c0170ea20c540774021804201ca077c0170ea203bc3b3833b04ee158487587e11db643fc2f940ef8ece09dc2b086ab002e1d440768223070a03bc87587e10fc61cf416f84ad0c960084039820906f503b600b875101da16841468767025603ec3ea86f30e6e0c3433182a903e6192c0b5882c83e71d9c07d87d50e6e005c3a880ed0b42008425b807281db0e4c781864b0ece03b4095c7670726005c3a8833906760d9c1b882090756168401083090c96160c2568acf068209da07dc09f00e6415c18480210c96005c3a880fb14d209dc0778389095a45742b087e30fce1cf438a82e1033a075438840fb813e01cc56a86e300422b3c5f740178256005c3b3837101db0ab42f940178c961d9c00b8573004201cc2f580ed0722160c1ac40ed804201cc1968049216e07cc4ad85a0813f493c2f94017802e012404f80fb00e5027e53482770042192c00b804904463b5419385610716168435186631a3a11d43ad86bb0f9e1f543878ed70de63d5c8cf86730c1e294c549885510f2142435340178bca005c10780ec802f01cc2f28017044609b4060828a802f0e442c185a100e6027c2f284270c42136c35d9225002e183413e832d1bc1027e2f28627013e46142f787d70e56087a145c073044608049208277071e15843558391041217cc87f87cf0e1e3b5c3968745033a3d5c124828b241d136e9208277072201242c185a10ece1f6426d40fb9daa088c2d0820f0e5203ea256c1370ea1127e13a8dde890304b468341ad835a192a12cc01b001a206a0d6c1ab235206ac2a886e10dbe248c2408f650a2e096424f81ac84b306ac36f8923090215447b280f501620e3c2b086e1123e02fc07f80cd123612b412c85eb0cb624f212cc9210ac218a412c890c895b24d42b5892c890306ac7d884eb124218f47888ff30fc61bcc48c86610d3d0ede2a88109021601844338565084e065494c404b80962cda142c6371d8509064578505127106b62b285510cda0b74208918281f709a478b40f59e5e2e24585810a805703ec31b802a81d3170431a866a819f0edc06a864704fa03a407a80cf0f3e072412085650d1e34940d6858508ca172c30a87f51f463baa120c0cf0f3e294413e40cf84fa033c89b86b4819f03d4074827d0c8e0edc34780cf050a09045d2428580fe12b458a42418d1e0f942b18c1f1df2090401f889681eb09f41db80e90c8e1fac2ab90410fbd03a613e8647076e035407480f50b2a1c2403c81571f323ec494240f581d209f432383b701aa189488f8fb11f9e2c0c7ce80fd01aa18f41428f7681d3191c07a84810e1203642ce80e91e7d167606c8647198903d606a827d076e167431e8625050a3a7c07a8c948c4b4064354879e850b0a1416d448181aa189491f90190901189613e86471f6112061db80d50c4a191c27d8f9d09ca00f406a863d050a119c47f840501f612040f48bf68c4b167413e44b9943a1d04593849b0c490ede25c86510dd20edc19a4703939e07fc4e646e981ee03f46114651876e196225cc0d501160ede0368647076e03c407e8c8317aa106a1dbc4b901aa0edc7ce803f0dd2191c0d343b781aa12e43748647076e00fc0d343b781aa12e4374827d0c8e0edc032833e876f154437480911f6a009410987fd0fd2126c19f83f1034e16341db44b984fa03543848033010e004c02f87bc81bb32f46598b4f196101b632880dd01fa03c407b827d0c8e03542b28fb11ac632148f984fb1f3a48fc03680b9250a2c6c0c58b0307260cbc1bb8f5b0fde2fd45ae8ee509bd037607880f704fa191c06a87030ca21c6c06e87b51789037606a864704fa194438d80fd01e22e9406c80dd011a1b7c0738c8318be1a3c31e84b919111c6e01d8fb11f39194607e80e501ee2f2406c827d011a1b7c07286470ca11c2607e80e501ee2f22381c0e504fa191c00a80090e0604c419787850ca333143288fba8e07191c02c806103220cbc39f46ef9a4a151236ed1890a8909f613e8808868303bc1a0464781aa1b7428892430dba144413ec02104fa191a36ec0fd01e2039436e80d5190a32dc374c03323d51b7607e80f718711b560d289d48d7f30d47678c3e8d6b035435081bb0bc51aa636d8fca8b9b41242e646798cf219d455846a1850a0a2413e8a1a8cd719ac1f0466f9f6206aa335cf79081d199e81584650b2200722e6c7af060516f67bc83f28b471d843c183f2836b1c6c0da456ba2e21f8476d820921fd0ed6519903c875b0eb46a58161188d0eb60b7816517d90e3646f807311aa232c1c688e086e730e421e8bc4841b083478f845a86db433c8368b231e450b4e1f28f12852f17348f0421d84461d443a186ba84130dcc039415583fe055410e876e837f1d2459e417b8a1a011a06cc0d906ae0a5c1968309075a0ed4169866501b2061c0bd81bf06ae0cbc306832d00f2082403f84ed1a4a07441b643b581020cbc19681870612218c242863d0c1a0b4c3328846875b06fc06c81870a3d0a5e06c81bf052e1b7c197832d061226b44da89a524ca) (q (ReplayFast.packedGroup 6 0x127e0d5800f0aa20acc79744778cde003a120c62f035602c412044759ce2313c00f8e9e847b003c21385510aca08f413091d71466093c576446386e20fd2227d0b3001d102e01d80bc8673068c19c43238646003a1ffcfcd001d0e2e69c8e71097e394a16bc2d7071623521f7c37505950f8e5f981f11ac10e6e7c985af018e0e6a19dc64f02120cec08543e1a12a069a1e2ce011d9e37ba1b8c03906e10ed60b18c2282df05bc69343958b7a0f82159c551084e159431d84550566219a1c7c5b31f1d0c2e85c871d046d09361ea83f483bf077c007824d06161b9400581470ade13b490a8ffa86170cb4372424d8016143c18541df8016143c12685812552051c45d83090f4a077a126c00b049a143c2c0438b848a0b5c46e4389982a37ec5b78e0486ff11f47db41dd8daa2372010c1ff002f124c46a400b801e002c00b91228017003c286800b028e00840c8921d1e750446350807304fe2372010c00f0a1a3ec40a380d903ba062a005c00f0a1a3ec404f800b01b2069a005c569001e14340a3912309da1a1c1bf800b223e2c447c981911e7601ec098811100410dfe277804923022082010cfb1013e14cc590837f01fe0e0c01041038206136472043858c1a0e8c0f78a6f1ba10e0e3068fb7020613646e581ef1c810dfe1a38b2104662cca1bec3671c090dee0ff8e6686e70cb450f4371807e042a1b7c8f903fe23ea1b5c7a10355077e6f2832b03bd0d9e6f684d91bf50d6614a85328687142c28881ab2346248c48d8919096a06b449087bb12250d068a4833d8046345219dc58b0f8d0ce647386091d81079e59081e68647155c775879c862b0494614801102c234ca189c33704ed0c36186816d02d22f4a186cc0b02ce3372178c0ff08d2116432480c913de034e73580d31d310b86227894285bf39ac7428ecf1d310b5e243847d13dd0ac615882cf91ba0afe46a85e911bd0ac60d284930daa17a44eb42ada3b212ca146c28d1bd10aa61a39102851b30445738df282831d2c3198140838f17a425241c59d1a3b3c73b4145851e2b3c1bc83990ace2864085810720e647b402c8145038e071420e867f10d2173c5438b3109364752102c1d71d9e0cf20a2c23706f2286483982050216041c02c89db159e0fe42b3828d15361ac42d88555006a20140d5808908a614c40a2827b01b613cc7b44145846e13ac18481ab0bce129406d85530342152c6d78144851b154407a9162851707fc730427d88d20fd213dc1a113a109de71c8e29003e309a13ac06f07ea13540b0826d9a82007c69c426b82c23532124c1ff1cb508f62a883b52166202c127800907e22c9a111ca6f0c1a2dca100c4b11afe08020a5c14b1cfe30fc5738e5c844313d45b9421f872e1ebc1588fc0843b3a6400f8c48837f153c0ff8495037d086e2b1900105ee2c42100cc491d5e0ffc74241fd834e2f4419f41f38f32077637681a6831f019406384630aaa25aa0a5c14b1caa2c34617414b803e1afa0a4c10f2231041633c885081d703ac03985ed020904ae0b3908f21763b8c0ac812b08fa042c37d412ba11e3df41ea85bb1b1230ec1e2821906d201ca07dc3731891005e0078551002e06ac0d080ed002e3b54077cfa111a103b60078ed50aa2005c0d5800b0af2027c2a98e7303fe036e0d089ce818703242a4409fa176423c085400b801e154400b81ab1daa154c04f81490296160429285270a12030c26f80ed01b60f5c6b981b1001611a46fc40ed894a154c2a486e50bd209142fa8e9308d2367430440db8a4a149c04f800f0aa2005c0d58ed50aa6142406184df094a052c294918101b635f40d390e30649036e0a4814b0b02036c3ef80c714e603b4085803716420c92076c0ff0f91036e23486430212367492580db0bde01ca06dcd0502d2390a061c00f0b023b542a885290d0e0bc43e588211c123eb476f840308ee29cc42f8033067d027e0078ed50aa2005c0d585250a4e138427183ef0d0e208411e84691ae614240d087031cc5026e0b4816b02b634ba00bc00f0aa21494293850d06561a140a3880f09c2063c00b81910c8a1604063809b216e1b9204dc5290a4a46045908021013632bc0f78ca08137066468f81ef1a6100866948199194e329426c8ca8802f003c28681470a4e149419584e103223cec02f87b4801f005c03980fb001e03b200bc017248603b401080cd1826027c3a881dd01b61684195828f22f2083c00b8107059e00cc04d8df90c8a2b5c34291cb07e235a204dc0170c82027c3a8827b041e006c04d88230c4e15cc12280c28043036c2d0809f0ea203b410782230042189c7c980ef0036031c2d740ef8aaa03bc09f8ad70c8a042a077c32b051e24a41a385328043005c01082770c8209ac10083830ece46142058221110a1f3c04e872d020e02fc0f5824881db005c51e4021802e19040768017013e1d4492180210446230c0fd801700422e0c1114021802e190419180170c821d9c0108b7081b707cc0958573013e1d4400b81fd0446036c077924283fb005c320826b06fe005c32087670fb21dd20f9c0170c8209dc1c1836b03e61f6c37b821a83e70f8c3b3412b802e190416b876681f7179400b880881df0a7400b8641008e03b60d0864a813f1d9c00b864106fa09ec29185f280431d4c76d809e802f03bc15f80fb0b42005c3a8830d0c5e) (ReplayFast.packedGroup 6 0x10bc0ff8e6887f73df40d34347868e08ca1f1c47b0aa50dfe1b88d7e83bf4524594802317ed049e0ef812685ef1e847b542738cea029a0aacbd502a907ae03f805d07be14342b1863b0a3e138406ec1470ac6143c31d84190af2349426f40a791c206944ec40798a1a12c2010c021085d017628684ef00ba033c33f80d90ac6029c03c8e631cb609cc16b8687091501e602e82730a1a01e4277805d019e19fc31d856301b2029c0058087043600dc351888d05ae10e4343801680f3017406c850d00b64a8402f807901ba066469e405d807201742dd85fa80bb158c28680a706f6361c2b1850d014e0dec06c8e330ac61434053837b00720bdc043805d03d50bde2b1850d014e0dec273863b028e0bdc0f5c1eb1b850dee01c805f0826021a191c6371d5d077e0ef83fb09b2394a0efce5b169e39f20c0c4911f92259a0bac3e303ee07a460240cf8b3a033c021850d034e06040ba84ed20520c8c286863b0ac6033c0ba84e109da17440c0859d09b61a1c28f860920ae077c69290d70d190c8e286859d06f60c8c26d837f09250dee2b1850d034e029c2ce84db11aa10bc206827309160dea139c50d0645033e139850d0a46113406c8f3b0b3a136c2b180a720522b8429885671e9610bc06788e111a2237c43688ce84e7113406c850d031a167426d838f096a106420482730d3a049a25ac4dd0a891136286859d09b610a49418f7c885314340d3404380863ce21e8cb9f012204221c1c2bb06560cbc06c850d07060e16800833e870714342b192ad0916179404f81a685672c0c1eb42a78aca029a139c4b704e60fec25a42739c4a2d3c717410389ee2f544fa40a781020acc31d80a703ce041c2f2809f04e6036403a82a7018e0df432286850c1a3edc1c2810286cf174436e42a7860a0a9a0f3c7af2096079a153c6dd07e1029e040807505660a9c78c800b0a4618ec03d80a7112e138c7cf87d12002036421485e5013e0e0c1b3844d0a8d029e159808100ea0a9c78c800b200203642f2809f014e0f442c1832521a616e437743d18bca0a9c05380930566020403a8f190016400404f827307a2169431946a39d5e39ac26c8e9887a3148c06c832521a616e47de86c70a890a9e06c84290afd09ce15985e501b2020403d80750d0e0234292863b054e32b430483f11e0a0d54168889715a219148e5857f01fe09ca153c4ef01b202342928687056601ec15390931e0a0d5421480a7055211cc7de87d103a10a9e2f2808101b21a1c159807b00ea1a8c21480bb07a2024c005857f011a14941538fe11f7a486433485448d47027c08382f108d203244f78a2b17aa217a159c2b30bca020404f8126896f38c471b8ecf1c4d0ace2f28081096e0fec5a7809f1cb5003e159800e86e70dcc00742398472003a0a2c145001d0b4e169800e87770eec007421b8436003a1a1c343001d139e273800e82f705ec007413d827a003a073c0e7001d0db61b6800e87870f0c007425984b2003a2abc557001d12e625c800e8807100c00746a18fd6003a1dbc3b7001d1a1e50f800e87a30f440074435886a003a1fbc3f7001d0986130800e8cff41b400746798f66003a337cfad001d196e7bd800e8ca31d04007425384a6003a325c6c3001d13b6276800e8c8344fc00744238846003a274c4e9001d17ee2fd800e825304a400744ff89fe003a0edc1db001d18ee88f800e89df13bc00746339042003a16ec2dd001d117e22f800e8c531e5c007451f8a3e003a313c79d001d18965c0800e8c4721ec007461f8f22003a263c4c7001d183e405800e8beb1d1c00745f39112003a2f6cb27001d17ae3de800e8bcb458c00745cf8ff2003a0ddc1bb001d17065ad800e8b7b46a400745af95d6003a1fcc3f9001d16868c9800e8af715ec007459da246003a2cad00f001d16168d1800e8b07455c0074581a2ca003a2bfc7df001d15f63d5800e8af33e8c00745779eca003a2b9cf53001d15be798800e8adb3c8c00745638ac6003a2b4c577001d1436286800e8a17142c00745658aca003a288c511001d159e36d800e8aa3159c00745318dc2003a292c6df001d148e2c0800e8a3b15fc007450f8afa003a282c579001d136e2a8800e896f003c8b18081096e136473e44b7813e394a25ac4d91c4512ce07a891e82bf0c2409a811d02be06340d544ab9c2a0a14750424196de3aba0eccc530c6a310a07ac1ab01ea042c08481d908b603340d682411bf5128e1f9805f0779116e00784270566092a1f9c00f1f6212b479883bd01fe0fca22ac00f042615942a880cd094614721f9cf192325092e007855108aa3c8c22d837122a1076600781ab01ea042c15981ad035603d408580b1021202fc066891b121a09040ec89230c2212aa0ecc00f035603d408484b307ea11a40d6810b019a09040328867032a032425880b1015e1544218862f01aa092c28b8fdf1b4e0fcc70887811e4237b40ec8ce08967003c0d681ab01ea12c408580b1021202fc2a88451089203243078469019a032c48d890d0482219c0ca84ab049642d431185170936295a255c9230aba12ac03944b19f62003a07ac0f5035611dc20b8415077b003c2a88f2f01fe1ef207ac00f0356154423b83bd056603d21dec1ab077a11dc256c00f0aa236c43de80ff01e90ef600781ab0aa2127c2b28f2f084e03fc23983bd0cd9))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc00280bb022606ac286818302fa0fc408d91cb1aae16341a4875e822711c4084805f020e00cc0ac8088819f033c089809f000a08da089c1130a0a084c0d490170dfe08ac28687af218908ae2f081aa8353033c0638505000a084c29d8155035203242c689ef0456003439a83d90176042c178818721a6163c1f5422b8a0a084c29d80cb0f0d044e06585690a0a084c11585370a76044c2ba846c84571bb40678505000a084c11586ff202e08de07582de84571bb406380cb021600ec01281950d2d033e06380cb0a0a00141098855020600940c280cf0dda1be208cc6ed07e9033e00280cb030a040c06780c7004a21542828213023208ac85c873507e908ae2008516823300140c2810310aa15a428282130a1a06241eb822b055203241fa87af202e2e3c08c84750db20c1c082422b821608ac1128505000a084c06483f513de1ebc80b811906ca0e9c1fe81ff185a36f40f88dec830b03fc11b82ab0192438c28681871e0a0f22081c00d1265033e0658855018e14141098025022e405c7eb836907e9001600280ab019e35fc0818cad1b8a3f5c1fa417b82fa15042688117111d033e0558005020615a46568dc5019e3d3c1fa85b30b8d033e00281030156033c6568dc50c120dfc0bd8355006e478c1028d70819f02ac0028103019e05f47be83f5195a37120bdc0ab000a05ec08140cf8156001408180cf05ee05ee6568dc508c5038667d81691c71033e0558ba30356036c2a983e3049102ae0028531013202ac17b8f7d07ea06ac76f80cf006e0c9c06d855303fe37b43b482d503ad033e7be8fd507e9031608180990a2d02ae0818005206202662f380a10ace14c400281030a0a084c067817d1efa0fd47e987cb1f0611d480b8109011f09cc31e40058206001429886431efa03140d580cf011e02640c380ab01c104862428ec681c3061c07087af256a17c2070c40d083102ae30686f12312366c1408ce68133001408180c50356033c0478f7d0ace0fd40558189013240a4306847506561212055c7af030a418204cc0cf0c7a179c05085670a621414275821303120264055832b0d1e121423a40ab8612033c31e85670a620e9413980a70aba2e2a04cc18901560cac537809881571a3c16d847481330fd4055809902a902ae12388d081330fd42e8827308e9023e08180c50356001406785e70142159c29885690a0a084c04787af01c23e4c1f88613231217441688099021604242ac80ad046208bc0c785c3044102660c3818300f60c0c1ce809904a213d42b8409986f21d32047c103018a06ac00280cf1efa190c2b3853104260fd40c3818300f6048420c809914de0b2458e8ba9058e1a3c149808e813301d40c18187019e179c05085670ad21414055868f04ca05ec34585cf0b3e2eac3228d9d01321fd20bdc5d311d62ea402340ab8306061c32185690a0a02ac0bd808f80f601d416486c9163a17e451d8ba90bae0d44047894b150102ae03a80cf175629c43228d9d008e026440c80aa824301d40c181870bce02842b385310b6240a430686f1231219a443890c106f246b41818e03073903167be80050a62040c2b4850504c60a8409081a113ae09d455c8661083216c481480c484eb001429881031efa06844eb84eb0bce09d220cce9d060b39bc7678e8684eb153c06d8661249a07fc3ea87d70f161dec25784a9023a148418284448243179c050821302420fb413a4305860a056c67d843b19e10c166a0843b1a710a86805810284c700142988802813b059c0ad8bea800b3df404e81030ad240e415086090c0a16d416883f504c6001408384711ad200cc18281ab07c614941aa82a2860b0fd47c981870306240c2f84005813a040c2b49039054218142da83f5195a0334002830503550016150809d02060fd407f80cd0196098c2b490390c1218142da820f01aa0f8c29282a3089a1ac420c8d0b19c23174678800519ed113680a83f484c70274081856920720a8430486050b6a0fd46a0844d0196098c0d5816302b638e48098cfa84c7040c286818304c511366c483f5020e14640198db507d50c160c387c30be10a8615082d709410a8616b809d02060fd402c808b0f6a45140c38d8915c20b2474e82a119f619f472d4263a22a179c0508cad0206084c0c38ae1060a0ddc1aa8f050f860d4451d8262860b3a746fd84f5218236e204eccad013a18220f3cded0c6a39b204ec1e7013a0b5c7be8017049210ba0aac0650f5102760f383df020615a428285e704260b4405086e5060a041c084809d006601bc02f828100ba41240128b7d03561b641a88835023a0f8c06d81550aa5079e08185050bce084c0f380a1060a09d613a8108883310cc1228ee2881335040ad8cfa87f707042198cfe860b032c3d4427587be017c140805d0112048483441e787be079c140805d0115079e16b810303ce14347be81ab04ea30e20f3c2d70a4a040c2b487af07e201945878ad108e6177430285b508cd040e081853103ce3df40d383050115079e1fd81030a6218242928f7d06aa2b442b2857f034e0c1406580ff034e18ec04481e7006e0c921fdcf7d024d040e081840905ed040e0818f7d060b069c09380cf00be32b41f8410388123df42b383fb024e0f7c17b805d0c7a0c1408144099efa0fec15381ab01b606ac28484990aa5040e13980170206) (ReplayFast.packedGroup 6 0x4be1fa87af07a5014e2868511030e0424029809f025e07a40f7832b07ea01941f88cad00b6117a0f7c1e9025e1444029809f030e042428683f500ca11a42b2809507e232b42e8811f08ea1b4426241e98a22061c02981cb813e06d608483f5067611a40c0c0050c9104be2888053013e061c084832f065a033c29887c6819f144404f81090a1a0fd4032846907e215cc65685d100b6041423a4053830e042c0848511016202bc029832f065a072c0678451101a0f6c02d858d237a04bc0aac1c116e504be29885de819f014c0c3810b015e02c419781cb0a1a00bc28880ce821b14c42de40cf87ea1ebc0eb4053830e042c05780b10a22014c85791b90471014e0c3810b0162136c08485110426014c2f386fd0142033c1fa824f02a9033e02985e7014214440c3810b0dfa011e2c2818709b6042428882130a1a0fd43d78065202e2e3c23a84850656011c1114053830e042428685110472047c029804708be192483c822280a714440c3810b015e0f6c286832b234e014c242858508bd014e7098c4f03ee365a017c3c700a608e409785110a1a014c0678ecf078e084c0ac82df07ea2e6c6fa818700ea060c0be807b0c6e38cc1038d3d13de0e8c0868687005e07d40f7831f0832361c6e18a6d231216e4861412f8a22143402980cf1d9e10e421d815d190205f407f8d3f033232d2067c3c70f5e3e4c11c8f1907e2192406485990b1a27bc39880cf087207fc6e785ab1d79014e288801f078e084c28680d50bce0284097843109b60604085810903d21ebc0328f1907e2405c60a8c0310ce312c2df85d10486045c31a847517d2123c16c8053036a1dfa0f4c181078e0fd20c0c12f0a220f1c28684a282e703fc32d41419e321932097c511000a007c6288511000a143409282811baa32b2092cecf1d15040e0818ecf003e303a081cc0d161a379a02dc00300b6040c08fc15d0c6e032460a8b0d1fd637d2081c05b0192042423483f5000642bc064805b021241e4233405b8206016c22e800305be032402f8f19095614141098b7c80b7016c081c00301eb423c22d84ac81a7116c28b405b8006032402d863716ee37b42558b751d9e14140698df480b703246fd805b030e05f46a081991b7241e465b405b8c5e03d4081805b025e1022081c11f0066040c22c80ea823f000c04440d380be2df478c40038a22142c00180d30c1a047c70886371d39047e07a811f063a04940a0831d0cca198c57b82f315f9047e07a8327024a047c0a0c62f0cf20fe40754125866e4584537411f864e0ee441c82f30a0d034e288805101a6193c298860d066e19c431f8e4681a701444d9832109d61444285802b00de014406981c10c1a105c03b8003023e0ccc09289ef025a10cc1fd843919e50496024839109b6116484e867f1da6356c43385af041a14fc29e82951bb5047e06a8e2b1c76060421c8d7913de427439440d38ce20ff40d080d30a9a275a069c9b307fa047c0d08ac70e9e05cc3858b988057144409680d30a2204942598003028210cc67084b303ee183401581c1212a09020a0c511024a12cc00181410c6e1aba0a0c1090a2204942598003028211a483c83f5212a119a069c511024a12cc00180d3043a09ac0f48c1084d718dc60a421d886618340e08bde83d318dc61c402b886618341fd81c1005633ca092c51103d20494084864f0c9214c410e424182ce335210ed079066e48d2092c1250439060621c8180843b1444096821d00a2183431f851b02d22f7a10ec511066d07a6288812d0c9e14442988051066e0c32001c511025a000a069c5110259000e02880d300060902069c0d3024b14c432740d38006144419b812480a3144410e402d8a22042c08483150439000e28884170006383420a860d1d7e01dc03e850b1d323a146608051005a18bc0f48284805b3a6422e80d5038219ac32785bf0b8a17242b385311d82373c19b8265173a1762001c0ff1c1a183475f80d51d3239ac0698c91005a16b41e587610e021e0c248827f000507a60f4860d1d7d07a670681e902a247120f4c1c101920a1c5378525009223d47de81d1009e07a46e742418a2212cc0858109189209ac00881671a1107b60f68d6c843b0d0c259415d82ba312474c8b0d1d09057610e845d18922eb40ae8241052708e421384db099e09d20aece6b17a231241f682411b8a1bb41318d0902ba3532120c2411d310a2e265865084eb113c328803f07b616442c6877d0939098e0d5850d17a1091e304812d1a9a06ac0ad8d08848b105c847423f8a22063211bc79b035503ce07988d48457017c1f9420799ee3b3c67841d5a15e0fd20d9c91b026e2702018c33711720cd2003c565000e179404f4007800e08ac0d382a70a1212ca003ce91034e001c115837d197a03fc29184e90365001e01880068367001419181b2806300c4093805f054e438a003c00703aa0c920d9c85f13dd00c605f8108800f02fc0038031040e371a018c109054e41a48314007824e02fc06a8e6302120a9c6e5837d10c2362c018836310c2362c0d985d500be19548108d030112478c6a38033047e04340038c8c8457069c11582a708ed08ae2bb8523034e049c02f815909b60014324846920d5071e2a981c70a9106a6122828a822719c418940cf8872383204ac0cf08e2042402f856908e6041c04a8033004a)) (q (ReplayFast.packedGroup 6 0x143431e851104e638f472f8e010c8e0e8c1b740af80a6091405585670a1a011c0c38687030614448248265011f3c940f78419085e129c72d4053848a02ac2b381870d0e1434023851100a641241328f2501e9014e288850d0156011c0628567030e1a1c31e817d015e023c32f8273048a13ac0298ec081fb3a24767838a80a7014c72b8df71c6a10e407e83a311f1014e76783c50d3e38b469d8b9500a603f43df87c1097a12ec47d88d50f122db2047c50d0a22061c0be80af048a103404781c4815f0a042e69189081a0482055c1870a22143405590490d960a02055c0ab008e061c34380af0a2214342de82450c7a09cc217801703fe39ea057c0ab008e02ba07ac40d060902be288850d04ca3c9458581870d0e103410a40ab815641247e540ab8c3a192a023c04700f700bc75040478a2202bc04f8047030e01d4286807b0d0e047c30680f5013210641d18a6e80f7011c05785110156159c04f81870d0e01ec03a8183005e14340e582c90dd6047c07a8649031e3a7c6dc82650b962e720c7c18f0131072e0be8187005e144428691890502401407a80991d3e0e8c20288410f860c0a0c7c699083102be02380750a2214341f940478216072c0578511100e136c0848213049e11a42b285bd0736109c324818f0a6206542288541022e06241b68046849f1444017824387ea42bc111c2231b11072e28881ca8483136c13a82e322a2087400680090ae908ae5868680844710fc6fd42159cf23a3c7678eaa83db058c13b4137827204dc55441c39a82070c69c417389fe05ca0e1cecf1a7905fe2f685eb005241e417e41798426133a095c4f111ad044613389ad0cc226d2033c10508ce18c431b8c1903da36aa01bc9670e32070a014c215006e40ec088806703ea13543fd81790a1a42bc61c822302fe135428690af090e3e841e68433025614c432784db163e111c01484d0844742bc0bf8487123e3e84298864f22a21bf4326818101ad085601b903b0222135403387fb02f214340fa90af00e205fe37d83cd05ed05e65ed8cf7161a33ea088c51701bf044401b806702f2037c0fa903b02fe088c31e8297215e08ac1e68ba5042908ae14b90af04e6081417d92ae8447084c0338143006e42f485d85650455044601b81110bda088a115c03f08920f6c5aa85910689088e0fa863d0a2e05fc03380370222037c81d90bb07aa1104132820504e60dcc11182d7075d081e2b2846c82f305e428b4111a14a3f4c5e887070b423e0c26d880081bf019c2a8839901be13543e582970db1037e03381f501be143421182f681bf019c1cc85510d5a07d401b903b215e145c0bf817901be203422085b70c1a19a42c283cd0f8a194c1a6837905c604440ae8d6d00e6086463640df8aa20b2423f88f301be1a4c95742059d3e313c5868e8880cf019c01b82070409088e0fa8037207642bc10a87fb0591081e103850d1fa108762238f7c842b1834479847e840f019c01b8b03040b0f5c8a8844e80cf07d401b903b215e42f401f90bb101a11241ed858d0426019c0a8817f09864aba033c3db215e1434268835b069a3d245aa82cb00ce0ccc40b41f5806e40ec08581e9807e0f6c2c88f8321760424109806116aa19420dac4490ac60424109806105c100de0da817d040e3f5401b81e900663ffc38984d5099a07bc0d5904b02d207d41028d7b0131081e0be8fd5006615ba0facd7116c20faa0f7c20719f507a67a781b587ea135481283f509aa1ebc830419984da2fa20c0c621039105067508e8b161a314204cc0991c71040e081828c81eb03d46fd412f8212041c02f88ee81eb37b47678df4813338a47678e3280a70e8c6f7402f8132014c28880f500ea00bc8578b0b0b1a3fa42f8411f84563c640c08140805f014c08f8687013200bc2868ded03d204bc0c2c567242104be34784051ce1047e07a817d00a600bc2868511023e04bc07f8459030a37b416f863713de10f463d41858a221434017805301ea05f408f812f00ea1ebc1408f190b1a061486985f0825f00bc07a817d0331047e08f81071646013c10a8dec823f03fc08f80051ce5047e2b68ded1c5214dc2158645239609440f740f580a600bc288850d025e14440298099021208742c691bd20c10266029811f005e143428880f5043a06d40c1817d0b9a37b471480990a4e14a482d84030c890266288850d043a06d40be85cd0306159403d8075043a084c28e81f50132192411180ff04820a646b48ed9203e1912120c617205623d418142238a3a041c013846520f21504838830283eb1ee486981f50ada14dc215905b0c8907d607f81f5009d06d6288833b0ad214140da421d86e20f6a0dac1090216084c0da83f5015e2b5c0c7818881eb047c029850d0a2216442c680f50216042419d85050ace099410e81b50bb6460a10ec09f0b662b5c1d0864881eb047c029802f0a2214340c1817d01ea37b40f48e29043a16e410a8d80843b16443438e6f03de16d4324864f205611e45d48a6e83df07d46c041e9874638a208fc053005e047c64e839100920d240f781e900ea05f429941ef811a149464e850d0a22027c1b883db04ca11e40be8ad70215047e28881ef06e24544106811f08bd083628880f483df014c017850d0a2207a40be85cd1bda38a41d189d5077a1a220cccd39033232c20f4c50d0a22) (ReplayFast.packedGroup 6 0x1824075815d02fa03ac30480691a8606bc07c819b0ad611bc46b406d803a010c28882d700f20ddc82b87f70406359c1ab886308ea37ec0d18289020901a630480b901d6321a021c07900860a9c00e863d00d201b408f8c9d06ee01cc46e84b111aa182405c88e70256049c703826f1971047e02182a700d201e406c808d0c7a149434781a302563ad2036c043054e01a406c905711ca0074258860911ce42342ec4069896201a403c8043054e0364046852501720ddc64e868f00da3d2a034c07900860a9c06c808d0c7a007403480052126047c27b812781d6323a08fc07900860a9c06c808d0c7a149407c81af041211bc2cd904d088503ee1bb8347075501a6021807901b2023429280fb023e1a3c0368068823f010c06c8ed50c1a31da07dc07900860a9c06c808d0c7a149400e80fb06ee424c64e8ae10d1e151207dc0f9035e11bc104859b0886047409a823e80d331c4635869b18cd010e0d38043065a3b540c981490321010e0348385008501a625881a700f21a3c8d385250d420f52021c33f034e12c4034818b160e2c04093832f212a170403c801d0aee2f4402180fb026101a60938069034e0cbc84a85c1096201e400e815716060acc2bb8f390c1a03ee07d84690192041408f40fb8d4212c40d38079003a304c2bf9285061603ea093c07903260644087806902ad048627e8072823f0c040aa40fb81f602e45d24079823e01e408f805d07be14340f5812680f301e40f5908e823f04f4090832f08524254196850d0c76183410d811f11e62dca08fc50d023e001a09ec121065e0cb4036913d02420cbc08841218a1a12c428681f3023f14340f5928281fb094c00340fb8a62170419c40f991be1adc4f840f597da2ca409d40f38a2e001a06ec0030a2d02f6065865a815f2fb40b38cce8147028c28881e88147028c28580ae814700fc28b80a30b6e0f3c05e8011021102f60a88639016302ec3b58f3c8147054414782cd07ba02f41db834f01b9013608581590a2e0b340268b170162073a026c1590a2e00040a882cd082201a47878a9d003608e405d825b06f20894051804d05d6418206ec361059502be28b84d507ea06d485d407f8c262eac34540658a9e152c483404b855e04b200ec01d027a01fc057801d0786012c032851113b219d47ab89d70fc63c6c379841b0b361b140af917e815f012c0d2806480970074025863d04a602bc19580dc815f007402583c30a22160c4fa8a051406270443689d080cb00742888577003a144405782a71826094c06e832b017e18ec5cf83d10b060f0c02584db03f61224056842100ca00942aa835f026a03cc07c87ce81e703d405780dd003a144426d82530656012c0fd848906f22e7c056820f0786160c1ce82a707a203cc2a1852b18261394347862f02ee018410880a30b863d5432f8fa524060c647608765081e1e043d68587087236fc61881f11bdd03d600e80af173e144426d825301ba0cac24480ad054e03d47d281a681f31c3c2af81d281eb00741e180af04a60374195804b0a22160c4eb82a707a22e7c0fd80f309ca36bc5b940f389b614b4195803d01760e745a940dd803a144415383c30096183406e84db09ea07ec2898b732172069a06ec623003902be46f80af01ba1eec46b40dd803a04f447040af803a0f0c46840ab80e23112023c68118650076023801d0c5e02ac138833e8157011c3178271009600740d384b117a101fe00e84b0808f0074023804b00fe069c1b3828080ff01fc023c0ab015e0074025833f00720f642db80470a8902be055801d015e001c01c80c5a3d617aa057c01d067e02ae00e84b100962f4203fc01d024d014e298864c8097158c28685e50096014c220850d00fe159c00383d70376072429a861f0d9e15ea03fc05300960f54220800b0a1a349429a85450a6201fc0d8833080ff012c02984410a1a002c1ea8d250a6a14c48478f7d02ba42ec003807f002e11f435b8c8480ff235403985ef11bd012e029850d034e012c09340538a224a0c288863b027a01fc02e83df01ba2efa025c3df00b9011e1328629234d0076286851100a6011c3d7801d0d49011e02981590a22012c13183df0a1a011c31e82130aca007427585310ace1414062827302ba11d42e8868b07e2195c0098017085e029c57284950a961aac2ae8541098210943c9404b80a61434023863d0a22084c00e85850b7a14c4139842709b61594055823908ea17dc2fe86010096289a055c7af0aca023e8578b650481014e28680470c7a0074288805309b616142de85ed0a620fd4321903d04e600fc102826507b5014e00e80470a220fd41ea8f7d08821bb485d815d00a6057404780fb01e62f12047c0f9161a235421e8c7e80a7144400e83f5215e011c6c48c391d3a32147b9821911e608ec039401d8a1a144410980ab0a0a014c00e828100be36c40578f2f00661ec200ec05301561414023801d0cf617ac81e85ed00b218847da401d808e02ac029808f003a159c28681870d0e05f4288863d04e603f200ec5050ace1444109850d2092099458585eb084e460c2f6805903c20072047c0ab0ace061c34381830a1a011c28880f520920994585808e81eb02ac023850d030e1a1c31e856704e63a7a057c05f1e3236c41498f2f0b4218043ff40538156159c02381870d0e014c0578245030e))) (q (q (ReplayFast.packedGroup 6 0x176c372404589b6159403a806b1e5e143c01082390bce028400681b90ca2126c43382f6801b08e430185fd0b22136c797807500ce2c840358ff1203240041728045072e020400d800d0b1202d402486e50f6d020601082390bce028426d8f2f00ea01ac2138867178e01fc187865080ff156c2c94067808a01d403584db00ce00e4797803300fe020c311808680ff136c03a806b00723cbc019802f211612c201cc37b082600e40178088808b01d4022806c80cf019c6d18d6d03f23052033c0671aed01d62f590790bd9019e61381f71bbd012e0888b72807700ec065885506ee018c1d391ed015a169c27d8fed0a4a14c400a81ab00962b8430690452312100476a862d0d2a03240828137015d012e03183a70076032c42a80ad0b4e13ec7f685250a6200540d5807f025a369c76a871700960204003842101ce11a434783ad00ce05d403a8c168103387c38b80cb10aa06ac2b285050a82405c23281190a160204046c1390365020634780f500ce05d4695404b802a0e9c1148217009501fe1bb80150236101c41a83ef0a72407406e403b86ee13ec0318531002a06ac04880b7002648fc7ad803f007600f482b8baf04fa32b43f9807f01022d841ae85b10139018e046806306920d441d8406389f6148c00a809100c60dd41bb8b2b0c1a1dac05d800d007e0254047814e812b183400a80990355018e27d80150122018c05d8c57012a0ec204ec3ef0133044404e8100812b00541c88fd10d0606aa031c06309f62b5491f80cb0b4e0ec41a980950b1642e411a409587620e441fc83ff0a4e148c00a81ab06660fd4234864d012a046c15d80990156058419e8e14815702ac03cc13700f102ae0ec8e14813304a40cc816118a1025626a8150811f04a426a81110295018e1ff84fb0122018c047912f017202ec161803f0f1a078a047c39105ce256203fc0b304060ddc03f408181660c6c03fc2e9237901ee27f865a80f31a3c0828bec80eb05840b7406d84722c8c2b74069804212c2017c021054e04240038b9f067e069c3ae83d10c76148c00a801d0b021b9426d90b91f4a00bc034825521020882034c021003a00542c084db005e0cc407e402f8042001c5cf82a702120cfc0d3875d07a202ec7d290b90b160efa010c0210a2200a2010c021005e01a2010c5110042143461c806d0f5e371c0f88dfa80d31444034406d8a22090c010c17d004101a600a801d03ba01a400e806d003a005437240718f5e17ac12e85ec80db16f416b8ea080d3017400e806907ea01b431582070bda087416b815d187201c4167406d802a103423f84410eb207242f540698aca01d4036821300ba05643d78069011e098a034c06d00ba033c00a805d081a01a403c832b0ed901e631e892f033101a63068e6f189a007c034407580da18f427b805d0322062c05580750f5e4ab415d83e080eb017420f8b0109620afc100406d80ba005428683bb001606441c1833080bb0084258805b80b6005402e8021003a005c0ee806d0906039c31e842f081a0b3c2788eb315c23aba036c02101b2063406c8fb705820faa02ec06d07be017402d80210962010c31e8005002a007427b82b11d5d01b602180210962001402d908f05be005400e82b08043016c288850d0042091401c8db10189008602d80150a22007410980430a0a143403681c300420b5c2f58f2f047201640f080331f6a1ffc30184b8804318f45d08e5b1cfa008425f85eb047217b43338e9e80db017c288850d0f5e016c0c3801d010e4ad4019856f05ae223202dc043003a0a9c04080750a1a0fcc02d8f190129016e04082a70a1a01d41f98015030e08340178dfb01320e8c3818e5a8087016c2de85230a22010a02dc07b054d010e122801d002a077421781a9002d0056036805b0086144400e80150aa214943b98b970c1a04441bb851d09b60b5c30480eb1d45005602d80790c7a01b400a80430a22048403f80d101be1f4c181860d02222c846a784bf1d0d01fe02d80150086144403c801d023e08f408f804300f20994288801d024201b403f80eb07aa05740be85cd05bd047e889812081a304841c8806d00b60054021851100f200746038bb7176a3a7c16b811f03920342090c07900861a3c02d8485002a144400e812122d607245db8bb501a20b5c74f40d18aca194421380d10c1d048603c868f090a2edc5da8e9f023f016c00a80430a22007416b85eb05ba0a4a036c06d00861444196832f00b601e400e88630b2e469c2ca83f90c0e073426d82d701720482036c043003a14441ab832d00b601e42e0806d03460414067c071090e30e2036c0430a22084c1ab807902b211d41028263176a1594120405b802a010c288801d005e016c197832d06ae033c084915925561c5c233405b80b6010c017851103ea36ec0c48015150248541e0405b811a00540218511003a060c0849061164241e42f68094802b01b402185110426005402d84db072601e400e85bd1e06047c1d4812704c208e410190af0469049e2f380a10ca20a6c3f7825918b1047e26d9057219609641308c590ca101b664e80430a2201e4196805b07260d2410f817e80d3044474e401580b6010c28886b9002a115202dc0430a2201e400e8069005e012416191b70a4a0014306868f00b604140e08ea880d30074021851105ae01e431e84c700da) (ReplayFast.packedGroup 6 0x3ac123402b8c1a04b40d5809b022208dc6774019805e00340d58ed500321a3c015802f001a02340d5402b890a3b0469686371a89008e0038001001a15942f3838f0c122b84656911501420d5416891e30d160a8c525802901fe008c76a8291005608b42da83a70c0a40e420a85448057083c017800d035600ac09b81051022015a015c29d000e01340f387a7006e10ec2428c9480470ddc017823301f609441998457060d0006084810b004600042c5827d00550006017800d035600ec76a868f090a000201dc00d000e00bc0968003080d000608483011d8204ec23486370001008e7f6802f001a06ac00388c70046462430690051daa04dc03c81051e5605b469a82bd01e9008e017800d03560064011402b8212031c085802f001a06ac00388c701921824570822f046202b40118aa100760b12011c12d0131004621080068003008c008816500023a42008cd4100023a44011816b005600f4084810b00222f5a01ec007005e33ec087840b1fb6292a011c001005e11da000c0551cfa00ac000802317ca014401e8c23000e142c017815b17ae04b40ad8bd71daa0aec13d84bf18820bbc233405186120ed402a403d80aa308c5f2802f02b62f5c19982bb0445008e011803d000e009c285804d005e149419a8e38809b1a3c2428e9e807b0c9c02a40238002001c02a80230a1609ec09c8d408047001c0138ed50a62012400182511ae2478c0068cac80030004003850b0056008c02a90b101c1008e0548c228003001c000850b005e05441768d708003001c02880010a1600ac026802f004600f40858107004e01dc03e85690a0a054c091817b00061194064864903ca152201ec02f000e142c011803c809b001c0cb819514962c4a01ec0071646000c01e8b53056a024c00680ba805701bc036805f0216013401583f4809b01c46a0402b800e162c015850b014616ec026407182c201b602a805f80de0cfa02ac051000d010e27c8f688053042400387790afd001e003800f008600bc24f800700aa009c28282130052003c021802f00be01b40e1405f800e009c2828213001e00bc02f806d825e132c37f901680bf056c01787950086492c0f74055800e00a4021802f033204241fa846900aa12cc0b081ed02b6017c61c8bdb182a312c8228635189a070476a82bb2002316a02fc043000e00a40cc802f096607b40b0800f07ea134c26581090426044c19a80ed16320bd202ac04307ea0424234810b000e003c3e386490a0a179c00280a1089605e2021c09f000e00bc06940419bf631b421d8dec806b137415b40278a463a84013841502e6009c01a84170a1600bc27f8051020e223c2b685151ce6325c687843b02d227a472584a700823b241d9861a8083045c017885b02a100d601a8027082e354402180ff00a23a8427f856d00be015406a8e1501d2056c0b18ec51a1e392c83c80410c35017e32784ab13de017c21d8e7280bf31f421c8c98808316d40204043804e105403d4035804e10547454027803e009c01a81251d4100d60368e72804f00bc26a80f2803f010c017801f004e13fc003851701fe092c0d5803500be35440ad90151a1d009e00f803500be009c0834035805e03cc017801f1aa2158c01a80710b5e06aa038c007005e056c03a8cf8806b158c0178071003e35442d781ab02b6058c01a4075a3ba405202cc0db0cc2129201ac00700fe01640408ecf1a0200d403a4081a02a33d203fd0430c8101d6003802f1a0238fc8ee848c80e3007c021806d80da158c2d7908e80db003c0034043803e010c045801f803e3142035c00d0355007e750801f00d60084739806d03561bb4373406d80d6008428b8bb90282084c145406b9d6e3a845b78c50806700540d640278066009a033c6b7119d01860cf88d680af041409b8d2c808f35c40eb85a312cd011606d89d108c2276201fc433123d00e637286a480470bac0a8400f8042145a006c565001e008c26d800d0822143a006c0690426003c011800d084e159426d850f0072145c8578b65099d00e602f80388047003c2b284db1e5e008c02f8033004e10542874027811200bc0434023801a01b424b400f80d201142f580690962019c2de800f0bda190c030800d084e418424b909506da089c7c282b4801f16f42f684b10bd601a40338061001a109c26d8431207a009c06a800f03b6085c07983b706da194402b8467008e45248388395004617146cb40278bd601a42588067001a085c2f584b1004e17b42de80610ca212c426d903d007e01ac2fd90710c7a17ac25c809100d2019c006842700e242541b68225056a0e9c17b4071808e45240ef84bf0e0a0cf2035c5eb00d212c4033800d079e0754233822b18d1019e26d886f0cf640f2030c56509b60184010850e80c317ac0ca81970142179c11c84db207a00fc012805900c228742f685bd1e922c240338525035a0fdc7de85fa80cf136c05085e7207a109c0ca8197047200fc01280bd05ed01162f584db1e5e21bc1fa40278042003426d903d10de4182006c07500d600340ca802710ce0782006c4db0aca143c03a806b001a00e4590842709b6104403f84cf00e1003603a85d500ce40041728b21072e159426d82390bce0284287800d0372147402285310fde0ea4412820a808b136c2b2851d00ea01ac03385d504722c847f89019008a)) (q (ReplayFast.packedGroup 6 0x460068011000a000c000800d05ae235446e8e990bd2239c483801304910046008801f09ae0004003800f1d96009c33b8ed5119d0046007800d002a06ac00885091d6d004600088d70002000c0068005001e00540d588d50a0207fc00888e71cc6004e007800d0362009a008c001001a23540ff800f002a06ac280815d211e3992003c00111c2000446f80030aca003c29280070cba00347a886ad002245a42da80030002003446a88dd0bd2028401180268023000c00088dd001a23542f4800f0a4a3b0a003c0010006003c2e086730a4a003400a81ab11ba004403988e70c1202e4263800711e203e41378c6e800f000400680b911aa461464c87d5000e1bcc18b918b11ad00461fc800f800223440158003073e008431980010006237400688d511be2fec3ed86f70702003c41d88cc801f000c2b28001073e0e0446e800d11aa237c5fd87d50f161f3c3c7870f0a9e0afc009842f081a00a4467828f06560e64407800f11b204d40a1813f0abe45f400e8ef7033a19cc00c811d017e1b6417f8025002223d412b91be8053000c00088dd001a23542a78311050e1f72009c00300020e7c46e800d11aa02e4016802911be2fec3ed86f7005e2334009842f119e06f441f863d119618941018f27169a001454f402f8006000446e800d11aa237c5fd87db0dee0e0441d402d80060e7c010863280270004006839f01720de49428013051e0cac217926d001e3e6c4348135028e21fc46c8437014d00ae00684c8805300045b140278002005437d8001002a23cc306812d1a19008e19482ac803b2f540df401b800617ca00cc0210b51005e28580e6802300840c9400f804201740c840098002005a003c00100cd000e000801d0006188402982f68007003400c80070a62000c0048369029900260008019000e14c432785ff001e17e400d84eb00221874001801d0a1618f401383f50b160f740048181059a078c06b8022804f006c28580070a6200641bb801d004e38640a84027800200442348b210036142c31e800f0032001c298864f0bf213ac30e801d0006038c011c001165e0ddc0d581390682089c1528132803717d400340118002014c008400f8006163400d824d07da003c0fe401b800218642c68003246642a40e483dc8033006430c8a4f0002006400d85e30c321664001856509b640cc3b183e7001e0e2200dc61900a50066003810d0002006400d807304d2232a00dc0010172000c5d24019800e014c00180070bea14c430a80190036040c6e2801e803700042fa80b92482142c31e8ba50719006629880a50c16193a003c00d0031000e000801d210e022c0038003082a159433680198002004600e836a800f000400e90870116000c20a8565208614c428e40038bea000400e808b000e02141f48bc70ade000a003c001003a421c2be400386d60006000800305a6001a000c001030a00bc00681ab034200442988044802300040c2802f001a06ac01381090216018c0224003800200340038565118e0dc485c8fa507ba2d542d986490022143c20b80030212042c0638465004a02ec70f902f22090046003800106e200341ee80a50a0a16cc8278531217200bc0d588c70022036c2818f688003003400d8027000242e43db40018aca0064000801b004e0424011827d0dad008e00d80270216042400c8001001a008c65691150b1609f434891868047003400d80270212042c031802f0a46009c0d580070cb20cd40e3802c80370064000801b0a4a00bc00681ab00460c2402c827b094a071c2a980db09e61cea011c109019a114c830401b80320004292802f001a06ac00d802907320cd40114029803200040148007019a114c0638a4b01fe006c292802f001a06ac0158335066e00c40a286c70c12030a015c019005e00340d58007118e0d640114029803600640008525005e00340d580290c561b3436388f500620c0c011c02f0cb234c409c827a8037001c00c80010a4a00bc00681ab118e0544649814f07320a5400d81950046041c0148df90c561b1c47a82ff06120cdc5a99007009e197c68b827b094a071c021800701aa13ac39d8046804700640178007118e053c0ca800102a20e6429286ad001a06ac2b28693004614140bd842d08ca107417c80c30b6a3fdc2f84023800e0064000802f02a2231c649800d0356008c23482f9006a05c2011c0070032000401781510732159434980ff019a231c0a78195052a1494356866f0d8e0bfc19b8145012e209c15a82b900320004292802f02a20e642b28693000e231c649800d035601640114019800e142c09483e50c4e039c2ab863b09de0cfc8448403019a01f45398fe48003001c4638001004e0ffc08480cd001a042c031803900232c843e68faa80031b94017800d0356001c463800102a2324c0a781151daa0e4402481950c1a00443048cad222a0a8c1bb822d23da078c23580290b66006407f81111a1a06dc0208ee2803318340254011800e1594017800102a23b5430688c7029e06541c88115059a0034001850f0a560064085801104be02c481083a906ca08940254019805e054476a8007000613bc3068049118e324c166800d0356044400c8023164223d410340239a1a05ac1a54019805e07447de80c9007e3432000c02f001a001c0008023003204b4001863b00560ccc82d8a4b05a2) (q (ReplayFast.packedGroup 4 0x3c000801500d5000600c80370042002c25889b900120e1c00285610cee1b043f287e70dea1c5400080030da5000600c8037004212c4008801f108604d402d80011889001600c8037004212c40048023007200740098f270c5601cc4eb8005236a17a40ae84fb1921003e00c8035001e005c00380250036008a012c015035619e44914023805e006401b806913ae00242f4854f0049001e00c8033005200dc01084b113ae00242f48023000d00960189130800f006401b80210962001c01884f11d2a009c7494017804a006435e86110e1a04d401d8017006600dc010802a807700bc14f4035921a00544c9402d801a00d400a802c8037189400d40018002122a01cc001014d00de00080ee8007000400182b0800f106c00340358006247a018c001081900be2438006805b001c00186d48057000c3194029800218f2013c00315c1009606080068047120c003401f81ee001a00ec0f1000d00660d2800680270a0c003401181ca001a007c279000d00360cf80078002003400780150356001c2818060800f000c000800f0022003400a81ab000e235446e8065002617a446b86610d661f543798ab3119e3b5430686fb0032166c28588d880330004007801511e61202009c00111bd004600088d70002004446c800d001e00540d58461000d) (ReplayFast.packedGroup 0 0x1a00b40038001003610d400a81aa8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31350 : (runProg 6 (evenMask 217) (s31350,get4 s31350 0) p31350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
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
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h20 h52 h60 h64 h78 h79 h80 h84 h88 h103 h104 h106 h116 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s31350 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4051 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),(R (R Z5179 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1829,Z6811,Z1829,Z1829⟩,⟨Z2776,(R (R Z7665 u88 88) u104 104),Z2776,Z2776⟩⟩,⟨⟨Z185,Z4454,Z185,Z185⟩,⟨Z1216,(R Z5633 u106 106),Z1216,Z1216⟩,⟨Z2045,Z7004,Z2045,Z2045⟩,⟨Z3041,(R (R Z7776 u52 52) u116 116),Z3041,Z3041⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4872,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1409,Z5859,Z1409,Z1409⟩,⟨Z2257,(R (R Z7271 u64 64) u104 104),Z2257,Z2257⟩,Z3375⟩,⟨⟨Z605,(R (R Z5093 u14 14) u78 78),Z605,Z605⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z6504 u104 104),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7525 u52 52) u116 116),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4135 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,Z5469,Z1119,Z1119⟩,⟨(R (R Z1869 u104 104) u116 116),Z6829,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u103 Z2823 103),(R (R Z7687 u64 64) u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z270,(R Z4616 u126 126),Z270,Z270⟩,⟨Z1322,(R Z5670 u126 126),Z1322,Z1322⟩,⟨Z2150,(R (R Z7101 u52 52) u116 116),Z2150,Z2150⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R (R (R Z7807 u52 52) u64 64) u104 104) u116 116),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨Z479,(R (R (R Z4919 u14 14) u78 78) u126 126),Z479,Z479⟩,⟨(R u60 Z1429 60),Z6030,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2306 45),Z7327,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3508⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R (R (R Z5113 u14 14) u78 78) u126 126),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u16 Z1620 16),(R (R (R Z6606 u52 52) u104 104) u116 116),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2516 113),(R Z7567 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4164 u14 14) u78 78) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1154,Z5537,Z1154,Z1154⟩,⟨Z1945,(R Z6861 u104 104),Z1945,Z1945⟩,⟨(R (R Z2866 u52 52) u64 64),(R (R Z7712 u52 52) u116 116),(R (R Z2866 u52 52) u64 64),(R (R Z2866 u52 52) u64 64)⟩⟩,⟨⟨(R u15 Z308 15),Z4742,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1353,(R Z5734 u106 106),Z1353,Z1353⟩,⟨Z2210,(R (R Z7158 u52 52) u116 116),Z2210,Z2210⟩,⟨(R Z3234 u64 64),(R (R Z7835 u52 52) u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z542,Z4986,Z542,Z542⟩,⟨(R u29 Z1474 29),Z6256,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),(R (R (R Z7371 u52 52) u104 104) u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3578⟩,⟨⟨(R u20 Z894 20),(R (R Z5132 u14 14) u78 78),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6719 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),(R Z7596 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4314,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1196 u88 88),Z5577,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2015 103),Z6930,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u60 Z2958 60),(R (R Z7747 u64 64) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z359,(R (R Z4767 u14 14) u78 78),Z359,Z359⟩,⟨Z1384,Z5782,Z1384,Z1384⟩,⟨Z2237,(R (R (R Z7232 u52 52) u88 88) u116 116),Z2237,Z2237⟩,Z3310⟩,⟨⟨(R u16 Z570 16),Z5025,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1497 93),(R Z6418 u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z7496,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3635⟩,⟨⟨(R Z984 u84 84),(R (R Z5152 u14 14) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1788 u39 39),Z6766,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2719 113),(R Z7640 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4070,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z5185 u14 14) u78 78) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1839 u52 52),Z6816,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2784 u126 126),(R Z7669 u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z191 u84 84),Z4531,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z1220 20),(R Z5645 u126 126),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2050,(R Z7014 u104 104),Z2050,Z2050⟩,⟨Z3045,(R (R Z7785 u52 52) u116 116),Z3045,Z3045⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4899 u126 126),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1413,Z5962,Z1413,Z1413⟩,⟨(R u60 Z2262 60),(R (R Z7278 u52 52) u116 116),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3417⟩,⟨⟨(R Z612 u80 80),(R (R Z5098 u14 14) u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1566 29),(R Z6538 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2495 49),(R (R (R Z7540 u52 52) u104 104) u116 116),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4144 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1131,(R Z5489 u106 106),Z1131,Z1131⟩,⟨(R u109 Z1905 109),Z6834,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u103 Z2832 103),(R (R Z7691 u52 52) u116 116),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z277,(R (R Z4666 u106 106) u126 126),Z277,Z277⟩,⟨Z1330,Z5694,Z1330,Z1330⟩,⟨Z2157,(R Z7111 u88 88),Z2157,Z2157⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7815 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z506 u78 78),Z4955,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1440,(R Z6070 u104 104),Z1440,Z1440⟩,⟨(R u109 Z2315 109),(R (R (R Z7337 u52 52) u88 88) u116 116),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3528⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R (R Z5117 u14 14) u78 78),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨Z1645,(R (R Z6632 u52 52) u116 116),Z1645,Z1645⟩,⟨Z2522,(R (R (R Z7572 u52 52) u88 88) u116 116),Z2522,Z2522⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4170 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1169,(R Z5544 u106 106),Z1169,Z1169⟩,⟨Z1957,(R (R Z6869 u52 52) u116 116),Z1957,Z1957⟩,⟨(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R Z7721 u52 52) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z332,(R (R Z4753 u14 14) u78 78),Z332,Z332⟩,⟨Z1357,Z5742,Z1357,Z1357⟩,⟨Z2214,Z7181,Z2214,Z2214⟩,⟨Z3244,(R (R (R Z7841 u52 52) u64 64) u116 116),Z3244,Z3244⟩⟩,⟨⟨Z554,Z4997,Z554,Z554⟩,⟨(R u93 Z1485 93),Z6288,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z7380,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3593⟩,⟨⟨Z929,(R (R Z5137 u14 14) u78 78),Z929,Z929⟩,⟨Z1723,(R Z6740 u104 104),Z1723,Z1723⟩,⟨(R u49 Z2591 49),(R Z7608 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4334,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1202 20),Z5589,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2022 103),(R (R Z6974 u88 88) u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7752,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z363,Z4809,Z363,Z363⟩,⟨Z1391,(R Z5797 u106 106),Z1391,Z1391⟩,⟨Z2241,Z7241,Z2241,Z2241⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u16 Z577 16),(R (R Z5040 u106 106) u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1501 29),Z6430,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7503 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3644⟩,⟨⟨(R u20 Z990 20),(R (R (R Z5158 u14 14) u78 78) u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u103 Z1798 103),(R (R Z6773 u52 52) u116 116),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2748,(R (R Z7644 u88 88) u104 104),Z2748,Z2748⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4114 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,(R (R (R Z5192 u14 14) u78 78) u126 126),Z1101,Z1101⟩,⟨Z1846,(R (R Z6821 u88 88) u104 104),Z1846,Z1846⟩,⟨Z2796,(R (R (R Z7675 u52 52) u88 88) u116 116),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z221 65),Z4575,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z5654,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2055 u39 39),(R (R Z7022 u52 52) u116 116),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z3049 u124 124),(R (R (R Z7797 u52 52) u104 104) u116 116),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4909 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1420 60),Z5996,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2286,(R Z7291 u64 64),Z2286,Z2286⟩,Z3462⟩,⟨⟨(R Z616 u80 80),(R (R Z5103 u14 14) u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z6548 u52 52) u116 116),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),(R (R Z7552 u52 52) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4150 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1141,(R Z5497 u126 126),Z1141,Z1141⟩,⟨Z1924,Z6846,Z1924,Z1924⟩,⟨Z2843,Z7698,Z2843,Z2843⟩⟩,⟨⟨Z289,(R Z4687 u126 126),Z289,Z289⟩,⟨Z1337,Z5704,Z1337,Z1337⟩,⟨Z2161,(R (R Z7131 u52 52) u116 116),Z2161,Z2161⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7819 u52 52) u116 116),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4961,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6122 u88 88),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),(R (R Z7347 u52 52) u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3540⟩,⟨⟨(R u16 (R Z803 u14 14) 16),(R (R Z5122 u14 14) u78 78),(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6660 u52 52) u116 116),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4175 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1173,(R Z5549 u126 126),Z1173,Z1173⟩,⟨Z1969,(R (R (R Z6873 u52 52) u64 64) u116 116),Z1969,Z1969⟩,⟨(R u113 Z2921 113),Z7734,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4757 u14 14) u78 78),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1368,Z5757,Z1368,Z1368⟩,⟨Z2222,(R Z7187 u64 64),Z2222,Z2222⟩,Z3258⟩,⟨⟨(R Z561 u79 79),(R Z5014 u106 106),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1489 93),(R (R Z6378 u52 52) u116 116),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z7387 u52 52) u64 64) u116 116),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3614⟩,⟨⟨(R Z933 u84 84),(R (R Z5142 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1751,Z6748,Z1751,Z1751⟩,⟨(R u113 Z2615 113),(R (R Z7620 u52 52) u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4364 u126 126),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1206 20),Z5603,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6980 u88 88),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7757 u52 52) u116 116),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4824 u126 126),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1396,(R Z5809 u126 126),Z1396,Z1396⟩,⟨(R u60 Z2245 60),(R (R Z7251 u52 52) u116 116),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3331⟩,⟨⟨(R u16 Z584 16),(R Z5049 u126 126),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1507 29),(R (R Z6464 u88 88) u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u16 Z2450 16),(R Z7510 u88 88),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3654⟩,⟨⟨(R u20 Z995 20),(R (R (R Z5163 u14 14) u78 78) u126 126),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1815,(R (R Z6800 u52 52) u116 116),Z1815,Z1815⟩,⟨Z2757,(R (R Z7651 u64 64) u88 88),Z2757,Z2757⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4130 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,Z5449,Z1114,Z1114⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6825 u88 88),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u103 Z2819 103),(R (R Z7681 u64 64) u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4596 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),Z5662,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),(R Z7030 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3056 60),(R (R (R Z7803 u52 52) u104 104) u116 116),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4914 u14 14) u78 78) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1424 20),(R (R Z6006 u52 52) u116 116),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2293 u124 124),(R Z7319 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3495⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R (R (R Z5108 u14 14) u78 78) u106 106),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1592 93),Z6576,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z7556 u52 52) u64 64) u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4155 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1145 u88 88),(R Z5508 u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1936,(R (R (R Z6857 u52 52) u104 104) u116 116),Z1936,Z1936⟩,⟨(R (R Z2861 u52 52) u64 64),(R (R (R Z7706 u52 52) u104 104) u116 116),(R (R Z2861 u52 52) u64 64),(R (R Z2861 u52 52) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4731 u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1346,(R Z5718 u106 106),Z1346,Z1346⟩,⟨Z2199,(R Z7148 u104 104),Z2199,Z2199⟩,⟨(R Z3182 u64 64),Z7830,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z519 15),Z4968,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u29 Z1468 29),Z6170,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),(R (R Z7356 u52 52) u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5127 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6670 u52 52) u64 64) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),Z7585,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4184 u14 14) u78 78) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1190,Z5554,Z1190,Z1190⟩,⟨(R Z1973 u104 104),(R Z6889 u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2934 113),(R Z7741 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4762 u14 14) u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1380,Z5774,Z1380,Z1380⟩,⟨Z2229,(R Z7215 u88 88),Z2229,Z2229⟩,Z3263⟩,⟨⟨Z565,(R Z5019 u126 126),Z565,Z565⟩,⟨(R u93 Z1493 93),Z6392,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),(R Z7397 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3619⟩,⟨⟨Z962,(R (R Z5147 u14 14) u78 78),Z962,Z962⟩,⟨Z1761,Z6757,Z1761,Z1761⟩,⟨(R u49 Z2682 49),(R Z7632 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3878⟩⟩,⟨⟨⟨Z176,Z4378,Z176,Z176⟩,⟨Z1211,Z5613,Z1211,Z1211⟩,⟨Z2041,Z6994,Z2041,Z2041⟩,⟨(R u60 Z3009 60),(R Z7767 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z371 16),Z4850,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1404,(R (R Z5845 u106 106) u126 126),Z1404,Z1404⟩,⟨(R u60 Z2252 60),(R Z7264 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3341⟩,⟨⟨Z595,(R (R Z5089 u14 14) u78 78),Z595,Z595⟩,⟨(R u93 Z1531 93),(R Z6474 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2473,Z7519,Z2473,Z2473⟩,Z3674⟩,⟨⟨(R u20 Z1003 20),(R (R (R Z5174 u14 14) u78 78) u106 106),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1822,(R Z6805 u64 64),Z1822,Z1822⟩,⟨Z2764,(R (R Z7660 u88 88) u104 104),Z2764,Z2764⟩,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4052 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z5181 u14 14) u78 78) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,(R (R Z6812 u52 52) u116 116),Z1831,Z1831⟩,⟨Z2779,(R (R (R Z7666 u64 64) u88 88) u104 104),Z2779,Z2779⟩⟩,⟨⟨(R Z188 u84 84),(R Z4462 u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1217,(R Z5637 u106 106),Z1217,Z1217⟩,⟨Z2046,(R Z7009 u104 104),Z2046,Z2046⟩,⟨Z3042,Z7779,Z3042,Z3042⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4874 u126 126),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1410,(R Z5864 u126 126),Z1410,Z1410⟩,⟨(R u60 Z2258 60),(R (R Z7272 u52 52) u116 116),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3382⟩,⟨⟨Z606,(R (R (R Z5095 u14 14) u78 78) u106 106),Z606,Z606⟩,⟨(R u29 Z1557 29),(R (R Z6510 u52 52) u116 116),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7530 u64 64),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4138 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,Z5476,Z1121,Z1121⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6831 u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u103 Z2827 103),Z7688,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z271 u14 14),Z4619,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1323,Z5671,Z1323,Z1323⟩,⟨Z2151,(R Z7107 u88 88),Z2151,Z2151⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7809 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z483,(R (R Z4920 u14 14) u78 78),Z483,Z483⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6046,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7330,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3510⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R (R Z5114 u14 14) u78 78),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u16 Z1623 16),(R (R (R Z6608 u52 52) u104 104) u116 116),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2518 113),(R Z7568 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4166 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1155,Z5538,Z1155,Z1155⟩,⟨Z1946,(R (R Z6862 u64 64) u104 104),Z1946,Z1946⟩,⟨Z2868,Z7713,Z2868,Z2868⟩⟩,⟨⟨(R Z323 u39 39),(R Z4744 u106 106),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1354,(R (R Z5736 u106 106) u126 126),Z1354,Z1354⟩,⟨Z2211,(R (R Z7160 u52 52) u116 116),Z2211,Z2211⟩,⟨(R Z3235 u64 64),(R (R (R Z7836 u52 52) u64 64) u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z546,(R Z4989 u126 126),Z546,Z546⟩,⟨(R u29 Z1477 29),(R (R Z6270 u52 52) u116 116),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,(R Z7372 u104 104),Z2329,Z2329⟩,Z3579⟩,⟨⟨Z908,(R (R Z5133 u14 14) u78 78),Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6723 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z7599 u52 52) u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4318,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1197 u88 88),(R Z5579 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2016 103),Z6949,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z2959 60),(R (R Z7748 u52 52) u116 116),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z360,Z4799,Z360,Z360⟩,⟨Z1385,(R Z5784 u126 126),Z1385,Z1385⟩,⟨Z2238,(R Z7233 u88 88),Z2238,Z2238⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u16 Z571 16),(R Z5027 u126 126),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1498 93),(R Z6420 u104 104),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),Z7498,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3637⟩,⟨⟨(R Z985 u84 84),(R (R Z5153 u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1789,Z6770,Z1789,Z1789⟩,⟨(R u113 Z2720 113),(R Z7641 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4079,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),(R (R Z5186 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1840,(R Z6818 u88 88),Z1840,Z1840⟩,⟨(R Z2785 u126 126),(R Z7670 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4563 u106 106),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1254,Z5646,Z1254,Z1254⟩,⟨(R Z2052 u39 39),(R (R Z7015 u64 64) u104 104),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z3046 u124 124),(R (R (R Z7786 u52 52) u64 64) u116 116),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4906 u14 14) u78 78),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u20 Z1415 20),Z5966,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2273,(R (R Z7279 u52 52) u116 116),Z2273,Z2273⟩,Z3433⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5100 u14 14) u78 78) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z6540 u104 104),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2498 49),(R (R Z7546 u52 52) u116 116),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4146 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1138,(R Z5490 u106 106),Z1138,Z1138⟩,⟨(R u109 Z1906 109),Z6836,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2833 103),Z7694,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z283,(R (R Z4667 u106 106) u126 126),Z283,Z283⟩,⟨Z1333,Z5698,Z1333,Z1333⟩,⟨Z2158,(R Z7115 u88 88),Z2158,Z2158⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7816 u64 64) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4957,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1442,(R (R Z6078 u52 52) u116 116),Z1442,Z1442⟩,⟨(R u109 Z2316 109),(R Z7338 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3531⟩,⟨⟨(R u16 Z794 16),(R (R Z5118 u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6654 u52 52) u116 116),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R Z7574 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4171 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1170,Z5545,Z1170,Z1170⟩,⟨Z1960,(R (R Z6870 u52 52) u116 116),Z1960,Z1960⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R (R Z7722 u52 52) u64 64) u116 116),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4754 u14 14) u78 78),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1358,Z5743,Z1358,Z1358⟩,⟨Z2217,(R (R Z7182 u52 52) u116 116),Z2217,Z2217⟩,⟨Z3245,(R (R (R Z7842 u52 52) u64 64) u116 116),Z3245,Z3245⟩⟩,⟨⟨Z558,(R Z5000 u126 126),Z558,Z558⟩,⟨(R u93 Z1486 93),(R Z6354 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),Z7381,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3594⟩,⟨⟨(R Z930 u84 84),(R (R Z5138 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1735,(R (R Z6742 u52 52) u116 116),Z1735,Z1735⟩,⟨(R u113 Z2612 113),(R (R Z7612 u52 52) u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4336,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1203,Z5593,Z1203,Z1203⟩,⟨(R u103 Z2023 103),(R Z6975 u88 88),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7754 u52 52) u116 116),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4811 u126 126),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1392,(R Z5798 u106 106),Z1392,Z1392⟩,⟨Z2242,(R (R Z7242 u52 52) u116 116),Z2242,Z2242⟩,Z3319⟩,⟨⟨(R u16 Z578 16),(R Z5045 u126 126),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1502 29),(R Z6456 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),(R Z7505 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3645⟩,⟨⟨(R u20 Z991 20),(R (R Z5159 u14 14) u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1799,Z6776,Z1799,Z1799⟩,⟨Z2749,(R Z7645 u88 88),Z2749,Z2749⟩,(R (R Z3978 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4115 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,Z5420,Z1107,Z1107⟩,⟨Z1848,(R Z6822 u88 88),Z1848,Z1848⟩,⟨(R Z2808 u39 39),(R (R (R Z7676 u52 52) u88 88) u116 116),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4583 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),(R Z5656 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2056,(R (R Z7024 u52 52) u116 116),Z2056,Z2056⟩,⟨(R Z3050 u124 124),(R Z7798 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4910 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1421 20),(R Z5998 u104 104),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R (R Z2289 u106 106) u124 124),Z7313,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3463⟩,⟨⟨(R Z617 u80 80),(R (R Z5104 u14 14) u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1581 93),Z6550,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),(R (R Z7553 u52 52) u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4151 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1142 u88 88),Z5499,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1925,(R (R Z6850 u52 52) u116 116),Z1925,Z1925⟩,⟨Z2844,(R (R Z7699 u52 52) u116 116),Z2844,Z2844⟩⟩,⟨⟨Z292,Z4691,Z292,Z292⟩,⟨Z1342,(R Z5707 u126 126),Z1342,Z1342⟩,⟨Z2162,(R (R Z7139 u52 52) u116 116),Z2162,Z2162⟩,⟨(R Z3179 u64 64),(R (R Z7820 u52 52) u116 116),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4962,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z6146 u52 52) u116 116),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2320 109),Z7348,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3563⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5123 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6664 u52 52) u116 116),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),Z7578,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4176 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1174,Z5550,Z1174,Z1174⟩,⟨Z1970,(R Z6880 u64 64),Z1970,Z1970⟩,⟨(R u113 Z2927 113),(R (R Z7735 u52 52) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4758 u14 14) u78 78),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1369,(R Z5769 u106 106),Z1369,Z1369⟩,⟨Z2223,(R (R Z7209 u52 52) u116 116),Z2223,Z2223⟩,Z3259⟩,⟨⟨Z562,Z5015,Z562,Z562⟩,⟨(R u93 Z1490 93),(R (R Z6380 u52 52) u116 116),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2381 u78 78) u106 106) u126 126),(R Z7391 u64 64),(R (R (R Z2381 u78 78) u106 106) u126 126),(R (R (R Z2381 u78 78) u106 106) u126 126)⟩,Z3615⟩,⟨⟨Z934,(R (R Z5143 u14 14) u78 78),Z934,Z934⟩,⟨Z1754,(R Z6752 u88 88),Z1754,Z1754⟩,⟨(R u113 Z2616 113),(R (R (R Z7622 u52 52) u64 64) u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3875⟩⟩,⟨⟨⟨Z163,Z4366,Z163,Z163⟩,⟨(R u20 Z1207 20),(R Z5606 u126 126),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6981 u64 64) u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2999,(R (R (R Z7758 u52 52) u64 64) u116 116),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z368 16),(R Z4831 u106 106),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1400,(R Z5838 u106 106),Z1400,Z1400⟩,⟨Z2246,Z7254,Z2246,Z2246⟩,Z3333⟩,⟨⟨Z589,Z5050,Z589,Z589⟩,⟨(R u29 Z1509 29),(R Z6468 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u16 Z2453 16),(R (R Z7511 u64 64) u88 88),(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3656⟩,⟨⟨(R u20 Z997 20),(R (R Z5164 u14 14) u78 78),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1818,Z6801,Z1818,Z1818⟩,⟨Z2758,(R (R Z7652 u88 88) u104 104),Z2758,Z2758⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4131 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1116,Z5460,Z1116,Z1116⟩,⟨(R Z1866 u104 104),(R Z6826 u88 88),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2820,(R Z7683 u88 88),Z2820,Z2820⟩⟩,⟨⟨Z244,Z4599,Z244,Z244⟩,⟨Z1304,Z5666,Z1304,Z1304⟩,⟨(R u109 Z2128 109),Z7088,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3062 60),(R (R (R Z7804 u52 52) u104 104) u116 116),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z455,(R (R Z4915 u14 14) u78 78),Z455,Z455⟩,⟨(R u60 Z1426 60),(R (R Z6008 u52 52) u116 116),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7320 u88 88),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3498⟩,⟨⟨(R u16 (R u15 Z730 15) 16),(R (R Z5109 u14 14) u78 78),(R u16 (R u15 Z730 15) 16),(R u16 (R u15 Z730 15) 16)⟩,⟨(R u93 Z1594 93),(R (R Z6578 u52 52) u116 116),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2513 113),Z7564,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4156 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1146,Z5516,Z1146,Z1146⟩,⟨Z1937,(R Z6858 u104 104),Z1937,Z1937⟩,⟨(R (R Z2862 u52 52) u64 64),(R Z7709 u104 104),(R (R Z2862 u52 52) u64 64),(R (R Z2862 u52 52) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4733 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1347,(R Z5723 u126 126),Z1347,Z1347⟩,⟨Z2204,(R (R Z7151 u64 64) u104 104),Z2204,Z2204⟩,⟨Z3183,(R Z7831 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z530 15),Z4970,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u29 Z1469 29),(R Z6186 u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),Z7360,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3574⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5128 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6672 u52 52) u64 64) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),Z7586,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4186 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1192,Z5555,Z1192,Z1192⟩,⟨(R Z1974 u104 104),(R Z6893 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2939 113),(R (R (R Z7742 u52 52) u104 104) u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z356,(R (R Z4763 u14 14) u78 78),Z356,Z356⟩,⟨Z1381,(R Z5777 u126 126),Z1381,Z1381⟩,⟨Z2230,(R (R Z7221 u52 52) u116 116),Z2230,Z2230⟩,Z3298⟩,⟨⟨(R u16 Z566 16),Z5020,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1494 93),(R Z6404 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z7489 u88 88),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3620⟩,⟨⟨Z979,(R (R Z5148 u14 14) u78 78),Z979,Z979⟩,⟨(R Z1762 u106 106),(R (R Z6758 u52 52) u116 116),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2708 113),(R Z7633 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3879⟩⟩,⟨⟨⟨Z178,Z4418,Z178,Z178⟩,⟨(R u20 Z1212 20),(R Z5615 u126 126),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2042,(R (R Z6995 u52 52) u116 116),Z2042,Z2042⟩,⟨Z3018,(R Z7768 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z372,(R Z4852 u106 106),Z372,Z372⟩,⟨Z1406,(R (R Z5848 u106 106) u126 126),Z1406,Z1406⟩,⟨Z2253,(R (R (R Z7266 u52 52) u104 104) u116 116),Z2253,Z2253⟩,Z3353⟩,⟨⟨Z599,(R (R Z5090 u14 14) u78 78),Z599,Z599⟩,⟨Z1553,(R Z6482 u88 88),Z1553,Z1553⟩,⟨(R Z2482 u104 104),Z7520,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3675⟩,⟨⟨(R u20 Z1006 20),(R (R (R (R Z5176 u14 14) u78 78) u106 106) u126 126),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1823,Z6808,Z1823,Z1823⟩,⟨Z2770,(R (R (R (R Z7661 u52 52) u88 88) u104 104) u116 116),Z2770,Z2770⟩,(R Z4044 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4062,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1076 93),(R (R Z5182 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1833,Z6813,Z1833,Z1833⟩,⟨(R Z2781 u126 126),(R (R (R Z7667 u52 52) u88 88) u116 116),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z189,Z4466,Z189,Z189⟩,⟨(R u20 Z1218 20),(R Z5641 u126 126),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2047,(R (R (R Z7010 u52 52) u104 104) u116 116),Z2047,Z2047⟩,⟨Z3043,(R (R Z7782 u52 52) u116 116),Z3043,Z3043⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4883 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1411,(R Z5868 u126 126),Z1411,Z1411⟩,⟨(R u60 Z2259 60),Z7273,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3384⟩,⟨⟨Z607,(R (R Z5096 u14 14) u78 78),Z607,Z607⟩,⟨(R u29 Z1564 29),(R (R Z6512 u52 52) u116 116),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z7532,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4139 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1127,Z5477,Z1127,Z1127⟩,⟨Z1871,Z6832,Z1871,Z1871⟩,⟨(R u103 Z2829 103),(R Z7689 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z273 u14 14),(R Z4651 u106 106),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1327,(R Z5688 u106 106),Z1327,Z1327⟩,⟨Z2152,(R Z7108 u88 88),Z2152,Z2152⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R Z7811 u64 64) u104 104),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨Z488,Z4952,Z488,Z488⟩,⟨(R u60 Z1432 60),(R Z6054 u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2313 109),(R Z7332 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3512⟩,⟨⟨(R u16 (R u15 Z785 15) 16),(R (R Z5115 u14 14) u78 78),(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R Z1628 u64 64),(R Z6610 u104 104),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z7570 u88 88) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4167 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1158,Z5541,Z1158,Z1158⟩,⟨Z1949,(R (R Z6863 u52 52) u116 116),Z1949,Z1949⟩,⟨(R (R Z2887 u104 104) u116 116),(R (R Z7718 u52 52) u116 116),(R (R Z2887 u104 104) u116 116),(R (R Z2887 u104 104) u116 116)⟩⟩,⟨⟨Z329,Z4747,Z329,Z329⟩,⟨Z1355,Z5738,Z1355,Z1355⟩,⟨Z2212,(R (R Z7161 u52 52) u116 116),Z2212,Z2212⟩,⟨Z3237,(R (R (R Z7839 u52 52) u64 64) u116 116),Z3237,Z3237⟩⟩,⟨⟨Z547,Z4991,Z547,Z547⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z6272 u52 52) u116 116),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2330 45),(R Z7375 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3589⟩,⟨⟨Z926,(R (R Z5134 u14 14) u78 78),Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6725 u52 52) u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),(R Z7605 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4322,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1198 u88 88),Z5580,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2019 103),Z6961,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u60 Z2962 60),Z7749,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 Z361 16),Z4802,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1388,Z5785,Z1388,Z1388⟩,⟨Z2239,(R Z7234 u88 88),Z2239,Z2239⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u16 Z572 16),(R Z5036 u106 106),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1499 93),(R (R Z6426 u52 52) u116 116),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7499,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3639⟩,⟨⟨(R Z986 u84 84),(R (R (R Z5155 u14 14) u78 78) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1796 103),(R Z6771 u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2731,(R (R Z7642 u64 64) u88 88),Z2731,Z2731⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4095 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1091,(R (R (R Z5188 u14 14) u78 78) u126 126),Z1091,Z1091⟩,⟨(R Z1842 u52 52),(R Z6819 u88 88),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2786 u126 126),(R (R (R Z7673 u52 52) u88 88) u116 116),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z193 u84 84),Z4567,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u29 Z1255 29),(R Z5652 u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2053 u39 39),(R (R Z7016 u52 52) u116 116),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z3047 u124 124),Z7794,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4907 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1417 60),(R Z5982 u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2275,(R (R Z7280 u52 52) u116 116),Z2275,Z2275⟩,Z3437⟩,⟨⟨(R Z614 u80 80),(R (R Z5101 u14 14) u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1568 29),Z6544,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2506 113),Z7549,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4147 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1139,(R (R Z5492 u106 106) u126 126),Z1139,Z1139⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6842 u52 52) u116 116),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2835,Z7695,Z2835,Z2835⟩⟩,⟨⟨Z285,(R Z4671 u106 106),Z285,Z285⟩,⟨Z1335,(R Z5700 u126 126),Z1335,Z1335⟩,⟨Z2159,(R (R Z7117 u64 64) u88 88),Z2159,Z2159⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7817 u64 64) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R Z4959 u106 106),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1445,(R (R Z6080 u52 52) u116 116),Z1445,Z1445⟩,⟨(R u109 Z2317 109),(R Z7341 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3536⟩,⟨⟨(R u16 Z795 16),(R (R (R Z5120 u14 14) u78 78) u106 106),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1654 u88 88),(R (R Z6656 u52 52) u116 116),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2530 49),(R Z7575 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4172 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1171,Z5546,Z1171,Z1171⟩,⟨Z1967,(R (R Z6871 u52 52) u116 116),Z1967,Z1967⟩,⟨(R (R (R Z2891 u88 88) u104 104) u116 116),(R Z7726 u64 64),(R (R (R Z2891 u88 88) u104 104) u116 116),(R (R (R Z2891 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4755 u14 14) u78 78),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1359,Z5746,Z1359,Z1359⟩,⟨Z2219,Z7185,Z2219,Z2219⟩,⟨Z3246,(R Z7847 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z559 u79 79),(R Z5005 u106 106),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1487 93),(R Z6356 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2335 45),(R (R Z7383 u52 52) u116 116),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3596⟩,⟨⟨(R Z931 u84 84),(R (R Z5139 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1737,Z6745,Z1737,Z1737⟩,⟨(R u113 Z2613 113),Z7615,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3868⟩⟩,⟨⟨⟨Z139,Z4356,Z139,Z139⟩,⟨Z1204,Z5599,Z1204,Z1204⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R (R Z6976 u52 52) u88 88) u116 116),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7755 u52 52) u116 116),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z365,Z4815,Z365,Z365⟩,⟨Z1394,(R (R Z5800 u106 106) u126 126),Z1394,Z1394⟩,⟨Z2243,Z7243,Z2243,Z2243⟩,Z3320⟩,⟨⟨(R u16 Z582 16),Z5046,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1504 29),(R Z6460 u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R (R Z7506 u52 52) u88 88) u116 116),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3651⟩,⟨⟨(R u20 Z992 20),(R (R Z5160 u14 14) u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u103 Z1808 103),Z6777,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2750,(R (R (R Z7646 u52 52) u88 88) u116 116),Z2750,Z2750⟩,(R (R Z3979 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4118,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,Z5426,Z1108,Z1108⟩,⟨Z1853,(R (R (R Z6823 u52 52) u88 88) u116 116),Z1853,Z1853⟩,⟨(R u103 Z2816 103),(R (R (R (R Z7677 u52 52) u64 64) u88 88) u116 116),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z227 65),Z4587,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),Z5657,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),(R (R Z7025 u52 52) u116 116),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3051,(R Z7800 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4911 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z6000 u104 104),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7314 u52 52) u116 116),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3465⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5105 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1583 93),Z6563,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2510 113),(R (R Z7554 u52 52) u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4152 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1143 u88 88),(R Z5501 u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1928,Z6853,Z1928,Z1928⟩,⟨Z2850,Z7703,Z2850,Z2850⟩⟩,⟨⟨(R Z294 u78 78),(R Z4715 u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1344,(R Z5710 u106 106),Z1344,Z1344⟩,⟨Z2189,Z7140,Z2189,Z2189⟩,⟨(R Z3180 u64 64),(R (R Z7821 u52 52) u116 116),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z512,(R Z4964 u126 126),Z512,Z512⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z6148 u52 52) u116 116),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2321 109),Z7351,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3564⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5125 u14 14) u78 78) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6666 u52 52) u116 116),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R Z7580 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4182 u14 14) u78 78) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1186,(R Z5552 u106 106),Z1186,Z1186⟩,⟨(R Z1971 u104 104),(R Z6882 u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2928 113),Z7738,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z353,(R (R Z4759 u14 14) u78 78),Z353,Z353⟩,⟨Z1370,(R (R Z5772 u106 106) u126 126),Z1370,Z1370⟩,⟨Z2224,Z7212,Z2224,Z2224⟩,Z3260⟩,⟨⟨(R Z563 u79 79),Z5016,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1491 93),Z6382,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,Z7393,Z2382,Z2382⟩,Z3616⟩,⟨⟨Z936,(R (R Z5144 u14 14) u78 78),Z936,Z936⟩,⟨(R Z1759 u106 106),Z6753,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2617 113),Z7630,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3876⟩⟩,⟨⟨⟨Z172,Z4370,Z172,Z172⟩,⟨(R u20 Z1208 20),(R Z5610 u106 106),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6982,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u60 Z3005 60),Z7759,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z369,(R Z4836 u126 126),Z369,Z369⟩,⟨Z1401,(R Z5839 u106 106),Z1401,Z1401⟩,⟨(R u60 Z2248 60),(R Z7256 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3335⟩,⟨⟨Z593,(R Z5052 u126 126),Z593,Z593⟩,⟨(R u93 Z1527 93),(R (R (R Z6470 u52 52) u88 88) u116 116),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2456 u64 64),Z7512,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3671⟩,⟨⟨(R u20 Z1000 20),(R (R (R Z5172 u14 14) u78 78) u106 106),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1819,Z6803,Z1819,Z1819⟩,⟨Z2760,(R (R (R Z7654 u52 52) u88 88) u116 116),Z2760,Z2760⟩,(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4132 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1117,Z5464,Z1117,Z1117⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6827 u88 88),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u103 Z2821 103),(R (R Z7684 u64 64) u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z247,Z4608,Z247,Z247⟩,⟨Z1307,Z5667,Z1307,Z1307⟩,⟨(R Z2133 u106 106),(R (R Z7089 u52 52) u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3068 60),(R (R (R Z7805 u52 52) u104 104) u116 116),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z459,(R (R Z4916 u14 14) u78 78),Z459,Z459⟩,⟨(R u20 Z1427 20),Z6010,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2297 45),Z7323,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3501⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R Z5110 u14 14) u78 78),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R Z1604 u79 79),(R (R Z6580 u52 52) u116 116),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2514 113),(R Z7565 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4162 u14 14) u78 78) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1147 u88 88),Z5521,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1940,(R Z6859 u104 104),Z1940,Z1940⟩,⟨(R Z2864 u64 64),(R Z7710 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z299 u78 78),Z4736,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1348,(R Z5732 u106 106),Z1348,Z1348⟩,⟨Z2207,(R (R Z7152 u52 52) u116 116),Z2207,Z2207⟩,⟨Z3211,(R (R Z7833 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z531 15),(R Z4977 u126 126),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1470 29),(R (R Z6210 u52 52) u116 116),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),(R (R Z7364 u52 52) u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5129 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6710 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2574 u116 116),(R (R Z7591 u52 52) u116 116),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4187 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,(R Z5567 u106 106),Z1193,Z1193⟩,⟨Z1975,(R (R Z6911 u52 52) u116 116),Z1975,Z1975⟩,⟨Z2942,(R Z7745 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z357,(R (R Z4764 u14 14) u78 78),Z357,Z357⟩,⟨Z1382,Z5779,Z1382,Z1382⟩,⟨Z2235,(R Z7227 u88 88),Z2235,Z2235⟩,Z3299⟩,⟨⟨Z567,(R Z5022 u106 106),Z567,Z567⟩,⟨(R u93 Z1495 93),Z6412,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),Z7494,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3632⟩,⟨⟨Z980,(R (R (R Z5150 u14 14) u78 78) u106 106),Z980,Z980⟩,⟨(R Z1763 u106 106),Z6759,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2713 113),(R (R Z7635 u88 88) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3880⟩⟩,⟨⟨⟨Z180,Z4422,Z180,Z180⟩,⟨(R u20 Z1213 20),Z5616,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2043,(R Z7000 u64 64),Z2043,Z2043⟩,⟨Z3037,(R (R (R Z7770 u52 52) u104 104) u116 116),Z3037,Z3037⟩⟩,⟨⟨(R u16 Z373 16),Z4854,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1407,(R (R Z5852 u106 106) u126 126),Z1407,Z1407⟩,⟨(R u60 Z2254 60),(R Z7268 u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3357⟩,⟨⟨Z600,(R (R Z5091 u14 14) u78 78),Z600,Z600⟩,⟨(R u29 Z1554 29),Z6496,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7522,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3677⟩,⟨⟨(R (R u20 Z1014 20) u52 52),(R (R (R Z5177 u14 14) u78 78) u106 106),(R (R u20 Z1014 20) u52 52),(R (R u20 Z1014 20) u52 52)⟩,⟨Z1825,Z6809,Z1825,Z1825⟩,⟨Z2772,(R (R Z7662 u88 88) u104 104),Z2772,Z2772⟩,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4066,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1077 93),(R (R Z5183 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,Z6815,Z1836,Z1836⟩,⟨(R Z2782 u126 126),(R Z7668 u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4527 u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z1219 20),Z5643,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2049,(R Z7011 u104 104),Z2049,Z2049⟩,⟨Z3044,(R (R Z7784 u52 52) u116 116),Z3044,Z3044⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4887 u106 106) u126 126),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1412,Z5954,Z1412,Z1412⟩,⟨(R u60 Z2261 60),Z7275,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3385⟩,⟨⟨Z611,(R (R Z5097 u14 14) u78 78),Z611,Z611⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6536,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2491 49),(R (R Z7533 u52 52) u116 116),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3707⟩⟩,⟨⟨⟨Z35,(R (R Z4142 u14 14) u78 78),Z35,Z35⟩,⟨Z1128,Z5480,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6833 u52 52) u116 116),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2830 103),Z7690,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z276,(R Z4659 u106 106),Z276,Z276⟩,⟨Z1329,Z5693,Z1329,Z1329⟩,⟨Z2156,(R (R Z7110 u88 88) u104 104),Z2156,Z2156⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R Z7813 u104 104),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨Z499,Z4953,Z499,Z499⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6062,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2314 109),(R Z7336 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3527⟩,⟨⟨(R u16 (R u15 Z786 15) 16),(R (R Z5116 u14 14) u78 78),(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨Z1639,(R (R Z6630 u52 52) u116 116),Z1639,Z1639⟩,⟨(R u113 Z2521 113),(R Z7571 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4168 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,Z5542,Z1167,Z1167⟩,⟨Z1956,Z6867,Z1956,Z1956⟩,⟨(R (R Z2888 u88 88) u116 116),(R (R Z7720 u52 52) u116 116),(R (R Z2888 u88 88) u116 116),(R (R Z2888 u88 88) u116 116)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4749 u126 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1356,Z5739,Z1356,Z1356⟩,⟨Z2213,(R (R (R Z7162 u52 52) u64 64) u116 116),Z2213,Z2213⟩,⟨Z3242,(R (R Z7840 u52 52) u116 116),Z3242,Z3242⟩⟩,⟨⟨Z548,Z4996,Z548,Z548⟩,⟨(R u93 Z1484 93),Z6286,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),(R (R Z7377 u52 52) u116 116),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3591⟩,⟨⟨Z927,(R (R (R Z5136 u14 14) u78 78) u126 126),Z927,Z927⟩,⟨Z1712,(R Z6736 u88 88),Z1712,Z1712⟩,⟨(R u49 Z2590 49),(R (R (R Z7606 u52 52) u104 104) u116 116),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4326,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1199 u88 88),Z5588,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2021 103),(R Z6971 u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2965,Z7751,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z362 16),Z4804,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1389,(R Z5788 u126 126),Z1389,Z1389⟩,⟨Z2240,(R Z7240 u104 104),Z2240,Z2240⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u16 Z576 16),(R Z5037 u106 106),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1500,(R (R Z6428 u52 52) u116 116),Z1500,Z1500⟩,⟨(R u109 Z2411 109),(R Z7500 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3642⟩,⟨⟨Z988,(R (R Z5156 u14 14) u78 78),Z988,Z988⟩,⟨(R u103 Z1797 103),Z6772,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2734,(R Z7643 u88 88),Z2734,Z2734⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4099,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,(R (R Z5189 u14 14) u78 78),Z1095,Z1095⟩,⟨(R Z1844 u52 52),(R Z6820 u88 88),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2787,(R (R (R Z7674 u52 52) u88 88) u116 116),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z195 1),Z4572,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),Z5653,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2054 u39 39),Z7017,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R Z3048 u124 124),(R Z7795 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4908 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1418 20),Z5992,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2277,(R (R (R Z7282 u52 52) u64 64) u116 116),Z2277,Z2277⟩,Z3460⟩,⟨⟨Z615,(R (R Z5102 u14 14) u78 78),Z615,Z615⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z6546 u52 52) u116 116),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2507 113),(R Z7551 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4148 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,Z5494,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6845,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2840,(R Z7697 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z286,Z4679,Z286,Z286⟩,⟨Z1336,Z5701,Z1336,Z1336⟩,⟨Z2160,(R (R Z7122 u52 52) u116 116),Z2160,Z2160⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7818 u52 52) u116 116),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z509 u106 106),Z4960,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1451,Z6082,Z1451,Z1451⟩,⟨(R u109 Z2318 109),Z7346,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3539⟩,⟨⟨(R u16 Z797 16),(R (R Z5121 u14 14) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1655 u80 80),(R (R Z6658 u52 52) u116 116),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),(R Z7576 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4174 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1172,Z5547,Z1172,Z1172⟩,⟨Z1968,(R (R Z6872 u52 52) u116 116),Z1968,Z1968⟩,⟨(R (R (R Z2892 u88 88) u104 104) u116 116),(R Z7731 u64 64),(R (R (R Z2892 u88 88) u104 104) u116 116),(R (R (R Z2892 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4756 u14 14) u78 78),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1360,(R Z5754 u106 106),Z1360,Z1360⟩,⟨Z2220,Z7186,Z2220,Z2220⟩,⟨Z3255,(R Z7852 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R Z560 u79 79),Z5008,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1488 93),Z6362,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),(R (R Z7385 u52 52) u116 116),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3613⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5141 u14 14) u78 78) u106 106),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1750,(R Z6747 u64 64),Z1750,Z1750⟩,⟨(R u113 Z2614 113),(R (R Z7618 u52 52) u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3873⟩⟩,⟨⟨⟨Z141,(R Z4362 u126 126),Z141,Z141⟩,⟨Z1205,(R Z5601 u106 106),Z1205,Z1205⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6977 u88 88),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7756 u52 52) u116 116),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z366,Z4817,Z366,Z366⟩,⟨Z1395,Z5807,Z1395,Z1395⟩,⟨Z2244,Z7245,Z2244,Z2244⟩,Z3321⟩,⟨⟨(R u16 Z583 16),Z5047,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1505 29),(R (R Z6462 u88 88) u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R Z7509 u88 88),Z2435,Z2435⟩,Z3653⟩,⟨⟨(R u20 Z994 20),(R (R Z5161 u14 14) u78 78),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u103 Z1809 103),Z6799,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2754,(R Z7650 u88 88),Z2754,Z2754⟩,(R (R Z3980 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4119,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1111,Z5438,Z1111,Z1111⟩,⟨Z1859,(R Z6824 u88 88),Z1859,Z1859⟩,⟨Z2817,(R Z7679 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z232 65),(R Z4595 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),Z5658,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),(R (R (R Z7026 u52 52) u64 64) u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3055 60),(R (R Z7802 u64 64) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4912 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1423 60),Z6004,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R Z2292 u106 106) u124 124),Z7318,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3472⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5106 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),(R Z6572 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),(R (R Z7555 u52 52) u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4154 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1144 u88 88),Z5502,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1930,(R Z6856 u104 104),Z1930,Z1930⟩,⟨Z2856,(R Z7705 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R Z295 u78 78),(R Z4716 u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1345,Z5712,Z1345,Z1345⟩,⟨Z2197,(R (R (R Z7146 u52 52) u104 104) u116 116),Z2197,Z2197⟩,⟨(R Z3181 u64 64),(R (R (R Z7822 u52 52) u64 64) u116 116),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z518 15),Z4966,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1465 u84 84) u124 124),Z6150,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2322 109),Z7355,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5126 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6668 u52 52) u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z7582 u52 52) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4183 u14 14) u78 78) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1187,Z5553,Z1187,Z1187⟩,⟨(R Z1972 u104 104),Z6887,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2933 113),Z7739,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z354,(R (R (R Z4761 u14 14) u78 78) u106 106),Z354,Z354⟩,⟨Z1376,(R Z5773 u106 106),Z1376,Z1376⟩,⟨Z2225,(R Z7214 u64 64),Z2225,Z2225⟩,Z3261⟩,⟨⟨(R Z564 u79 79),Z5017,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1492 93),Z6390,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z7395,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3617⟩,⟨⟨(R u20 Z941 20),(R (R (R Z5146 u14 14) u78 78) u126 126),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1760 u106 106),(R Z6756 u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2626 u116 116),(R Z7631 u64 64),(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3877⟩⟩,⟨⟨⟨Z174,Z4374,Z174,Z174⟩,⟨Z1210,Z5612,Z1210,Z1210⟩,⟨(R u103 Z2029 103),(R (R Z6986 u52 52) u116 116),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u60 Z3006 60),Z7766,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 Z370 16),Z4848,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1403,(R (R Z5841 u106 106) u126 126),Z1403,Z1403⟩,⟨(R u60 Z2250 60),(R (R Z7259 u52 52) u116 116),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3339⟩,⟨⟨Z594,(R (R Z5088 u14 14) u78 78),Z594,Z594⟩,⟨(R u93 Z1528 93),(R (R (R Z6472 u52 52) u88 88) u116 116),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2467,(R (R Z7516 u52 52) u116 116),Z2467,Z2467⟩,Z3672⟩,⟨⟨(R u20 Z1001 20),(R (R (R Z5173 u14 14) u78 78) u106 106),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1820,Z6804,Z1820,Z1820⟩,⟨Z2763,(R Z7658 u88 88),Z2763,Z2763⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4134 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1118,Z5468,Z1118,Z1118⟩,⟨(R Z1868 u116 116),(R (R Z6828 u64 64) u88 88),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2822,(R (R Z7686 u64 64) u88 88),Z2822,Z2822⟩⟩,⟨⟨Z263,(R Z4615 u126 126),Z263,Z263⟩,⟨Z1316,Z5668,Z1316,Z1316⟩,⟨Z2145,(R Z7099 u104 104),Z2145,Z2145⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R (R Z7806 u52 52) u104 104) u116 116),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨Z475,(R (R Z4917 u14 14) u78 78),Z475,Z475⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z6028 u64 64),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2298 45),(R (R Z7326 u52 52) u116 116),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3506⟩,⟨⟨(R u16 (R u15 Z782 15) 16),(R (R Z5111 u14 14) u78 78),(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨Z1606,(R Z6604 u104 104),Z1606,Z1606⟩,⟨(R u113 Z2515 113),(R Z7566 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4163 u14 14) u78 78) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,Z5522,Z1148,Z1148⟩,⟨Z1943,(R Z6860 u104 104),Z1943,Z1943⟩,⟨(R (R Z2865 u52 52) u64 64),(R (R Z7711 u64 64) u104 104),(R (R Z2865 u52 52) u64 64),(R (R Z2865 u52 52) u64 64)⟩⟩,⟨⟨Z300,Z4740,Z300,Z300⟩,⟨Z1349,(R Z5733 u106 106),Z1349,Z1349⟩,⟨Z2209,Z7155,Z2209,Z2209⟩,⟨(R Z3233 u64 64),(R (R Z7834 u52 52) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z541,Z4980,Z541,Z541⟩,⟨(R u29 Z1473 29),(R (R Z6212 u52 52) u116 116),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),Z7365,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3577⟩,⟨⟨Z883,(R (R (R Z5131 u14 14) u78 78) u106 106),Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6713,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,Z7595,Z2575,Z2575⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4188 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1195 u88 88),(R Z5568 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1976 u104 104),(R Z6924 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2946,(R Z7746 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z358 16),(R (R (R Z4766 u14 14) u78 78) u126 126),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1383,(R Z5781 u126 126),Z1383,Z1383⟩,⟨Z2236,(R (R Z7230 u88 88) u104 104),Z2236,Z2236⟩,Z3300⟩,⟨⟨Z568,Z5023,Z568,Z568⟩,⟨(R u93 Z1496 93),Z6416,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z7495 u52 52) u116 116),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3633⟩,⟨⟨(R Z983 u84 84),(R (R Z5151 u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1765,Z6761,Z1765,Z1765⟩,⟨(R u113 Z2714 113),(R (R (R Z7637 u52 52) u88 88) u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3881⟩⟩,⟨⟨⟨Z182,(R Z4442 u106 106),Z182,Z182⟩,⟨(R u20 Z1214 20),(R Z5632 u106 106),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2044,(R (R Z7003 u52 52) u116 116),Z2044,Z2044⟩,⟨Z3038,(R Z7773 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z380,(R Z4861 u106 106),Z380,Z380⟩,⟨Z1408,Z5856,Z1408,Z1408⟩,⟨(R u60 Z2256 60),(R Z7269 u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3373⟩,⟨⟨Z601,(R (R Z5092 u14 14) u78 78),Z601,Z601⟩,⟨(R u29 Z1555 29),Z6500,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7524,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3689⟩,⟨⟨Z1042,(R (R Z5178 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1827,(R Z6810 u104 104),Z1827,Z1827⟩,⟨Z2773,(R (R Z7663 u88 88) u104 104),Z2773,Z2773⟩,(R (R Z4050 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31350 ok31350)
