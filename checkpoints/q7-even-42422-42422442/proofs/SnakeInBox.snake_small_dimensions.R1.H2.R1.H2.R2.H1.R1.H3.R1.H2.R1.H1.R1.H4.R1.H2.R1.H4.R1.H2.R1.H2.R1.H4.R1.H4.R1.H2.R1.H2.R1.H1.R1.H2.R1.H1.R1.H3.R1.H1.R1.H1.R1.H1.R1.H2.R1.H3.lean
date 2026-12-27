import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34661 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 31338833174565) (lf 116561118134336) (lf 31338833174565) (lf 31338833174565)) (node (lf 14295801989) (lf 1107970730551590934) (lf 14295801989) (lf 14295801989)) (node (lf 110016382146554406048989228) (lf 130851816718356) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9740061023700435124228) (lf 16913031292) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 918828887084204072) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 1062957274601717828) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 1044925280483049504) (lf 2007157) (lf 2007157))) (node (node (lf 79724123619464) (lf 131954482479190) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855654) (lf 8264961095818015064110) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956932425629850) (lf 1062924286098145288) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 118758262374436) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10330573028833030733832) (lf 10603528222) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 2056371) (lf 698139315229851656) (lf 2056371) (lf 2056371)) (node (lf 7047258149) (lf 8707836057283482812428) (lf 7047258149) (lf 7047258149)) (node (lf 3375425) (lf 9003074058645175894072) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 13087408144) (lf 1335435) (lf 1335435)) (node (lf 7046897705) (lf 14227783764) (lf 7046897705) (lf 7046897705)) (node (lf 15638143173) (lf 138005219033120) (lf 15638143173) (lf 15638143173)) (node (lf 139104127590573) (lf 891795194289324054) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81000834017446539126980612) (lf 94568939094056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583670289) (lf 864791188308672552) (lf 7583670289) (lf 7583670289)) (node (lf 134704470204565) (lf 15973179502) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 1098979471933243424) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3556941843) (lf 138548129792016) (lf 3556941843) (lf 3556941843)) (node (lf 135802505322663) (lf 1080959575597432878) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338127) (lf 8560036922513145774088) (lf 6510338127) (lf 6510338127)) (node (lf 3219847) (lf 101166210285606) (lf 3219847) (lf 3219847))) (node (node (lf 855771350710796430) (lf 12214255656) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091061) (lf 698139315498287116) (lf 16980091061) (lf 16980091061)) (node (lf 9003074085041038983332) (lf 7305658328797149446158) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391821) (lf 118760544075846) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000343173) (lf 11677491246) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 1008893184392364062) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053954476615417994) (lf 1071946881670430756) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449731119) (lf 9076545764274534137878) (lf 7449731119) (lf 7449731119))) (node (node (lf 43433863553039) (lf 94568939372588) (lf 43433863553039) (lf 43433863553039)) (node (lf 12282388627) (lf 123151745400872) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215052822) (lf 140754334695542) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577872054) (lf 1062968266563715104) (lf 16577872054) (lf 16577872054))) (node (node (lf 47832447049751) (lf 6420241635954756255760) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 864791189785149494) (lf 4362543157) (lf 4362543157)) (node (lf 1585320401457315872) (lf 127552476479496) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244301) (lf 17181229094) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 11543429164) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 738675560569667598) (lf 12819292335) (lf 12819292335)) (node (lf 16577847527) (lf 6789077440436839301140) (lf 16577847527) (lf 16577847527)) (node (lf 3391835) (lf 17181638744) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617434119) (lf 1597518) (lf 2617434119) (lf 2617434119)) (node (lf 7449468967) (lf 8264961087021922041886) (lf 7449468967) (lf 7449468967)) (node (lf 1062970472097464460) (lf 1130533259983028262) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 141303419363565) (lf 135249997512726) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 783705509597364358) (lf 1135014320561684532) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447573) (lf 9297969755648862617644) (lf 103916265447573) (lf 103916265447573)) (node (lf 761931) (lf 675614713043927048) (lf 761931) (lf 761931)) (node (lf 1693417238545760312) (lf 8781397866791225835556) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 3825393673) (lf 8264952072126085890064) (lf 3825393673) (lf 3825393673)) (node (lf 499763) (lf 8855446067257749012544) (lf 499763) (lf 499763)) (node (lf 1876163) (lf 9395503116) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 9076689898154307928120) (lf 3211559) (lf 3211559))) (node (node (lf 1026919682161262724) (lf 12080234548) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 581699) (lf 891797948303196180) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 6789140490831622602772) (lf 7315742795) (lf 7315742795)) (node (lf 3228009) (lf 8781695132953935151192) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 90119) (lf 3473789) (lf 90119) (lf 90119)) (node (lf 2751782921) (lf 138551351017536) (lf 2751782921) (lf 2751782921)) (node (lf 47834057990151) (lf 91269867290656) (lf 47834057990151) (lf 47834057990151)) (node (lf 132507057873101) (lf 8781623037976501747732) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1006739467) (lf 774706001822973982) (lf 1006739467) (lf 1006739467)) (node (lf 7583686701) (lf 864786790262095912) (lf 7583686701) (lf 7583686701)) (node (lf 51132995510293) (lf 140754334285892) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566549) (lf 828753594659684384) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731948680) (lf 9664004112) (lf 9731948680) (lf 9731948680)) (node (lf 101717107957927) (lf 8265006131814288850990) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389402717) (lf 140746615422984) (lf 8389402717) (lf 8389402717)) (node (lf 1720439936224313406) (lf 134151425392676) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 221195) (lf 100066161770526) (lf 221195) (lf 221195)) (node (lf 9224227824150015983770) (lf 738675560167014408) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852564517) (lf 82472901722126) (lf 7852564517) (lf 7852564517)) (node (lf 3522881) (lf 9076897063737167347768) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 107212048089104) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468875) (lf 15033172054) (lf 3154468875) (lf 3154468875)) (node (lf 127557845958852) (lf 1130494776941264932) (lf 127557845958852) (lf 127557845958852)) (node (lf 9298240007368016167084) (lf 1062931982679539734) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95117487743109) (lf 98966985670696) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583834129) (lf 918839882200645672) (lf 7583834129) (lf 7583834129)) (node (lf 9002984002601856041108) (lf 16510050422) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1103514964915290292) (lf 140750642249760) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 98966046916740) (lf 6715326490739862650896) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653869361651925142) (lf 7822284277342989189172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 1153012773199069192) (lf 778327) (lf 778327)) (node (lf 3449251) (lf 9076626837863919976486) (lf 3449251) (lf 3449251))) (node (node (lf 8191210140077751713934) (lf 14227767336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 828747552983023628) (lf 4362592303) (lf 4362592303)) (node (lf 7047274567) (lf 101164599672846) (lf 7047274567) (lf 7047274567)) (node (lf 3408207) (lf 134153707094086) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11074117765) (lf 13087703092) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 7084324430306089467934) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 1130538757407031332) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957436268774) (lf 8707691947592964833302) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 81604190059559036492267526) (lf 1135001675037114412) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1482805) (lf 1008922871206674472) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 8559928836122088685576) (lf 5973401685) (lf 5973401685)) (node (lf 7986913385) (lf 1062977062656868384) (lf 7986913385) (lf 7986913385))) (node (node (lf 86871553228934) (lf 8855211853688846254096) (lf 86871553228934) (lf 86871553228934)) (node (lf 466997) (lf 1008906378532208694) (lf 466997) (lf 466997)) (node (lf 1153045214564942040) (lf 135249057988616) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424537) (lf 8781695105466144456742) (lf 3424537) (lf 3424537))) (node (node (lf 1368227) (lf 98967723868206) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 891797947900542990) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 9002686729286012026900) (lf 16577781927) (lf 16577781927)) (node (lf 3375457) (lf 135255500439656) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10134560903) (lf 1335382) (lf 10134560903) (lf 10134560903)) (node (lf 96218744414351) (lf 7822284265248361283614) (lf 96218744414351) (lf 96218744414351)) (node (lf 61029271330887) (lf 140748629696550) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507124990184) (lf 9076770944255903072278) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1187857) (lf 105564055715904) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 7822284272944942678060) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810635) (lf 8707538817509052563464) (lf 1810635) (lf 1810635)) (node (lf 2072701) (lf 7305739405685070168100) (lf 2072701) (lf 2072701))) (node (node (lf 3825475605) (lf 864770298527350800) (lf 3825475605) (lf 3825475605)) (node (lf 11584834534455200006170) (lf 116554004594766) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1892547) (lf 6789140486433576091660) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 130854232637496) (lf 3457327) (lf 3457327))) (node (node (lf 88859811084653856798556166) (lf 131953475846196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 1130537656821645332) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 91269397528596) (lf 15906726059) (lf 15906726059)) (node (lf 3285391) (lf 9076870059731589120088) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 123158993305676) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503777927) (lf 107762541953056) (lf 15503777927) (lf 15503777927)) (node (lf 130307900154029) (lf 9003074038853966594068) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624254603) (lf 878307491057238046) (lf 13624254603) (lf 13624254603)) (node (lf 4362461201) (lf 1008901980485435432) (lf 4362461201) (lf 4362461201)) (node (lf 102762974708232082422267924) (lf 1071965573368102982) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 68727329169461) (lf 1062940778772611104) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659219) (lf 100065222246416) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 95663283617838) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305045) (lf 8707601867903835865096) (lf 15101305045) (lf 15101305045)) (node (lf 141303419248833) (lf 8707836070477622345764) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1302559) (lf 116558836432926) (lf 1302559) (lf 1302559)) (node (lf 8389140541) (lf 882790748243132424) (lf 8389140541) (lf 8389140541)) (node (lf 15638241477) (lf 747675606019473422) (lf 15638241477) (lf 15638241477)) (node (lf 3260741) (lf 127556503011396) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483101701) (lf 10603749406) (lf 2483101701) (lf 2483101701)) (node (lf 11745452171) (lf 138553498501216) (lf 11745452171) (lf 11745452171)) (node (lf 127557845958792) (lf 1130512369127571492) (lf 127557845958792) (lf 127557845958792)) (node (lf 9298240007367613317292) (lf 7305649325995941199894) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 774698310208405636) (lf 116561319460904) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11216124835160998084624) (lf 1008911876090232872) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 48934106488855) (lf 2097403) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986896983) (lf 14496235552) (lf 7986896983) (lf 7986896983))) (node (node (lf 954862087049461892) (lf 9297870661063897497616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515577) (lf 9298077846437966217268) (lf 1515577) (lf 1515577)) (node (lf 778271) (lf 8560117987306438590472) (lf 778271) (lf 778271)) (node (lf 3178761) (lf 108862791794726) (lf 3178761) (lf 3178761))) (node (node (lf 35736342749201) (lf 16912449576) (lf 35736342749201) (lf 35736342749201)) (node (lf 4228309023) (lf 972862741059141644) (lf 4228309023) (lf 4228309023)) (node (lf 7449927719) (lf 17181032462) (lf 7449927719) (lf 7449927719)) (node (lf 3375445) (lf 9076843028238220197958) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221798021) (lf 12886237248) (lf 13221798021) (lf 13221798021)) (node (lf 846771849111306380) (lf 783713201815928862) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 112713566560397) (lf 882796796832153638) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436235950) (lf 108861718052886) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 96216999387275) (lf 864786796906020910) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593337364) (lf 131948912230440) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288981) (lf 666607513789169672) (lf 6510288981) (lf 6510288981)) (node (lf 7986815033) (lf 140753326932000) (lf 7986815033) (lf 7986815033))) (node (node (lf 819742003734659206) (lf 783705505234534416) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 466985) (lf 9298167919530025418806) (lf 466985) (lf 466985)) (node (lf 140752589668568) (lf 1153049057083326472) (lf 140752589668568) (lf 140752589668568)) (node (lf 3473695) (lf 1153052357631524902) (lf 3473695) (lf 3473695))) (node (node (lf 88255274378863047984037892) (lf 116559910174766) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197728441) (lf 1062934733740933134) (lf 141300197728441) (lf 141300197728441)) (node (lf 7584161893) (lf 828743699054985236) (lf 7584161893) (lf 7584161893)) (node (lf 3514795) (lf 135255768875116) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 15033172035) (lf 11208351879) (lf 11208351879)) (node (lf 131404458746023) (lf 1008893184392675358) (lf 131404458746023) (lf 131404458746023)) (node (lf 12322920488879339945998) (lf 12349300792) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990771) (lf 1153051257046138902) (lf 1990771) (lf 1990771))) (node (node (lf 18143082831881) (lf 1135019269370642508) (lf 18143082831881) (lf 18143082831881)) (node (lf 9002857885867424759972) (lf 8265060173910305767468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827019) (lf 1153003977105915912) (lf 1827019) (lf 1827019)) (node (lf 1711436585126035516) (lf 8707691955289546227748) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 5973155861) (lf 8855355968876922372112) (lf 5973155861) (lf 5973155861)) (node (lf 1548443) (lf 1008922871206690900) (lf 1548443) (lf 1548443)) (node (lf 1925283) (lf 8707691942095406694412) (lf 1925283) (lf 1925283)) (node (lf 3309873) (lf 8560262128882793775160) (lf 3309873) (lf 3309873))) (node (node (lf 127005875364007) (lf 12214452278) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940565911115702338) (lf 747682760361295894) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 9224444023324234301610) (lf 8560117993903508357140) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3252619) (lf 9076870068527682142312) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 704590) (lf 31338833158153) (lf 31338833158153)) (node (lf 13356277897) (lf 127553751547936) (lf 13356277897) (lf 13356277897)) (node (lf 139104396091597) (lf 9076897043945958047764) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7453250302387237781643) (lf 107212987613214) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020234769) (lf 98961281417256) (lf 3020234769) (lf 3020234769)) (node (lf 134705007239381) (lf 15570526312) (lf 134705007239381) (lf 134705007239381)) (node (lf 134706483601589) (lf 972878680487821344) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14161207443) (lf 116557896908816) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 954858784286212142) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353237) (lf 1153011673687425032) (lf 16980353237) (lf 16980353237)) (node (lf 141303352131776) (lf 9076870031144286797860) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 86441664369572614550798350) (lf 138549069316126) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953559221) (lf 1130531058946473992) (lf 12953559221) (lf 12953559221)) (node (lf 15906676901) (lf 1062927584633028622) (lf 15906676901) (lf 15906676901)) (node (lf 3211591) (lf 17181474884) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 11544059948) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 810734797835272222) (lf 1417261) (lf 1417261)) (node (lf 5302214667) (lf 972867689868099620) (lf 5302214667) (lf 5302214667)) (node (lf 62129856700463) (lf 1153011674626949142) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 918828891648401540) (lf 810742501865848876) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 92487031301390908245950482) (lf 112155958018088) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426780905495) (lf 140754334580840) (lf 65426780905495) (lf 65426780905495)) (node (lf 65428660084791) (lf 16375513120) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 2080563207) (lf 864770297587630096) (lf 2080563207) (lf 2080563207)) (node (lf 4362543159) (lf 9298113875234985246772) (lf 4362543159) (lf 4362543159)) (node (lf 1585320401457348696) (lf 1153022668803866632) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326217) (lf 129753513033766) (lf 3326217) (lf 3326217))) (node (node (lf 6509830161) (lf 105564659515436) (lf 6509830161) (lf 6509830161)) (node (lf 516127) (lf 698139315632504846) (lf 516127) (lf 516127)) (node (lf 16040927463) (lf 9076870019049658892302) (lf 16040927463) (lf 16040927463)) (node (lf 3408215) (lf 129756868477016) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617319431) (lf 13690830915) (lf 2617319431) (lf 2617319431)) (node (lf 8707709974640019669132) (lf 7822230222052832739358) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 972868789379727398) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211053) (lf 127553416003606) (lf 7584211053) (lf 7584211053))) (node (node (lf 96217938911371) (lf 1080971124630487086) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025331) (lf 7084333445201925619756) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101272277) (lf 8707529810309797806088) (lf 15101272277) (lf 15101272277)) (node (lf 7852466233) (lf 91270471270436) (lf 7852466233) (lf 7852466233))) (node (node (lf 5972877333) (lf 9297942718657935556624) (lf 5972877333) (lf 5972877333)) (node (lf 12416630964) (lf 1080969471202017344) (lf 12416630964) (lf 12416630964)) (node (lf 106994141370981130044981282) (lf 78074720927756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 108863999754296) (lf 3227941) (lf 3227941))) (node (node (lf 125906229502117) (lf 138550143057966) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922748) (lf 85222083526676) (lf 140750441922748) (lf 140750441922748)) (node (lf 16175145189) (lf 1062930883167911956) (lf 16175145189) (lf 16175145189)) (node (lf 3260771) (lf 17181818990) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13356032135) (lf 16107044931) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260774) (lf 9298113863140357341214) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 891820488761327684) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 747687700647411744) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140957193) (lf 116554004594755) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424645268) (lf 7822230230848925761582) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056403) (lf 891787497707929608) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131228) (lf 1153029267752779812) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5973155849) (lf 1134986279256702992) (lf 5973155849) (lf 5973155849)) (node (lf 1564827) (lf 1080987063388209238) (lf 1564827) (lf 1564827)) (node (lf 1876069) (lf 129751768203276) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 9076770962947600744504) (lf 3424567) (lf 3424567))) (node (node (lf 1035923583015338118) (lf 131953610063926) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295867589) (lf 16845553686) (lf 14295867589) (lf 14295867589)) (node (lf 68727060930605) (lf 108861583835156) (lf 68727060930605) (lf 68727060930605)) (lf 3449251))))) (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 12885606464) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289221) (lf 1130538756467507222) (lf 117111747289221) (lf 117111747289221)) (node (lf 110016824881924623630434348) (lf 134150351650836) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 9731907719) (lf 89620801191966) (lf 9731907719) (lf 9731907719)) (node (lf 3154485289) (lf 1008900880973791272) (lf 3154485289) (lf 3154485289)) (node (lf 46734814781461) (lf 1071964473856475204) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566579) (lf 1062939679260966944) (lf 8389566579) (lf 8389566579))) (node (node (lf 79724123619464) (lf 138551552344150) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 864786791201767470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 1071931485487104008) (lf 1810525) (lf 1810525)) (node (lf 210014640652382) (lf 127554355527716) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1269787) (lf 94568603549726) (lf 1269787) (lf 1269787)) (node (lf 1400987) (lf 698140414741495816) (lf 1400987) (lf 1400987)) (node (lf 7315693637) (lf 9003074034455920082956) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 9003083065844430651448) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 878288798419763216) (lf 1597579) (lf 1597579)) (node (lf 7046766601) (lf 123159530176596) (lf 7046766601) (lf 7046766601)) (node (lf 14564237449) (lf 17181138976) (lf 14564237449) (lf 14564237449)) (node (lf 130307497500845) (lf 10066591766) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95117487743115) (lf 107213926793256) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362412049) (lf 100061329932328) (lf 4362412049) (lf 4362412049)) (node (lf 9003002018649834406084) (lf 16846274670) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513980628) (lf 1107986671322202144) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5704687637) (lf 711647908646338576) (lf 5704687637) (lf 5704687637)) (node (lf 135801968320663) (lf 8855446057362144362542) (lf 135801968320663) (lf 135801968320663)) (node (lf 794719) (lf 8707610875103090622472) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 8560118003799113007142) (lf 3326211) (lf 3326211))) (node (node (lf 999886538786652302) (lf 12885426216) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980091053) (lf 85221546655756) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 91268994875406) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 127556637229126) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074084997) (lf 13087653934) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 1080950779504033822) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1130534359360454692) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 7305739397988488773654) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 43433863536651) (lf 107213927071788) (lf 43433863536651) (lf 43433863536651)) (node (lf 16308953267) (lf 131948912164904) (lf 16308953267) (lf 16308953267)) (node (lf 1777753) (lf 76974940848136) (lf 1777753) (lf 1777753)) (node (lf 135805928259766) (lf 1071975465952673824) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 100615985488019) (lf 7084324422609508073488) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543157) (lf 8265006136212335362102) (lf 4362543157) (lf 4362543157)) (node (lf 1585320401323098144) (lf 129751499767816) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3211535) (lf 8560262118987189125158) (lf 3211535) (lf 3211535))) (node (node (lf 352291) (lf 123156845821996) (lf 352291) (lf 352291)) (node (lf 12819292319) (lf 747682759824424974) (lf 12819292319) (lf 12819292319)) (node (lf 16040911047) (lf 82473304375316) (lf 16040911047) (lf 16040911047)) (node (lf 3440987) (lf 129757942218856) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4764917767) (lf 14228414548) (lf 4764917767) (lf 4764917767)) (node (lf 7449468943) (lf 8855256897381701435422) (lf 7449468943) (lf 7449468943)) (node (lf 8707854107422429315212) (lf 1071947981182058534) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419363561) (lf 17181098006) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 783713206245908618) (lf 864791194952532022) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702859493557) (lf 7084369473998944649260) (lf 134702859493557) (lf 134702859493557)) (node (lf 12765570287955020955674) (lf 6789077433839769534472) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2072827) (lf 9002758795676143108132) (lf 2072827) (lf 2072827))) (node (node (lf 5972877321) (lf 9297969740255699828752) (lf 5972877321) (lf 5972877321)) (node (lf 499739) (lf 954875276960628812) (lf 499739) (lf 499739)) (node (lf 1876131) (lf 972854491231813644) (lf 1876131) (lf 1876131)) (node (lf 3227943) (lf 118759604551736) (lf 3227943) (lf 3227943))) (node (node (lf 8412526040113556504708) (lf 116560312827956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 10403086356) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 90169885884436) (lf 7315742763) (lf 7315742763)) (node (lf 3309929) (lf 9003056061838852423768) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 13690847308) (lf 7046766631) (lf 7046766631)) (node (lf 12027664488512300269574) (lf 137999849668640) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132507057873069) (lf 8707908119275567382548) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 80396297311661228071944203) (lf 783715955963707422) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 4362461225) (lf 95662746484776) (lf 4362461225) (lf 4362461225)) (node (lf 64327135043605) (lf 13288824902) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566517) (lf 11140382752) (lf 8389566517) (lf 8389566517))) (node (node (lf 9731932296) (lf 94567664025616) (lf 9731932296) (lf 9731932296)) (node (lf 101717107957911) (lf 8855301942174068244526) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820749) (lf 90169080578056) (lf 6241820749) (lf 6241820749)) (node (lf 141304224686305) (lf 135250937036836) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1302683) (lf 105563719991326) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 1130493675550572552) (lf 1548349) (lf 1548349)) (node (lf 6778560549) (lf 8559964868217642598414) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 1153056756886061112) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 1080953530431176720) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 16107044950) (lf 11745468587) (lf 11745468587)) (node (lf 118760544960648) (lf 828752501791981604) (lf 118760544960648) (lf 118760544960648)) (node (lf 8855504637150434525356) (lf 1071939182068498454) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112709673787525) (lf 107214463729704) (lf 112709673787525) (lf 112709673787525)) (node (lf 11215908652483279650832) (lf 105558351282216) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 9003002017000365523092) (lf 16846340214) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041811574325428) (lf 13288128544) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 116558232961156) (lf 7084261372214724771856) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076626847213796245654) (lf 8265006135112823734324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376054815) (lf 7305739390291907379208) (lf 6376054815) (lf 6376054815)) (node (lf 3482023) (lf 1153022670817132582) (lf 3482023) (lf 3482023))) (node (node (lf 2214846481) (lf 704552) (lf 2214846481) (lf 2214846481)) (node (lf 4362592287) (lf 882790748511567884) (lf 4362592287) (lf 4362592287)) (node (lf 7047274535) (lf 118756785979406) (lf 7047274535) (lf 7047274535)) (node (lf 3457359) (lf 135253218738246) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221601413) (lf 12215148598) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884133) (lf 8855211861385427648542) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124504285601153092) (lf 140748495478820) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1080995317913796782) (lf 8781478923887937257494) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 81605370723237347941498886) (lf 1135014320024813612) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64325255864357) (lf 1080980466318344232) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288983) (lf 9002650693891923230728) (lf 6510288983) (lf 6510288983)) (node (lf 7986913369) (lf 1071984262045827104) (lf 7986913369) (lf 7986913369))) (node (node (lf 100066162565266) (lf 9297933711458680799248) (lf 100066162565266) (lf 100066162565266)) (node (lf 4362543145) (lf 1008906378532274230) (lf 4362543145) (lf 4362543145)) (node (lf 123709958095064) (lf 17180983304) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359007) (lf 1153049059096592422) (lf 3359007) (lf 3359007))) (node (node (lf 1400995) (lf 100067235512366) (lf 1400995) (lf 1400995)) (node (lf 4362543137) (lf 10403037198) (lf 4362543137) (lf 4362543137)) (node (lf 15503777959) (lf 9076473705580984451092) (lf 15503777959) (lf 15503777959)) (node (lf 3408225) (lf 17181769832) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208302727) (lf 704579) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971431) (lf 8265006123018195828766) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197523471) (lf 140754334040102) (lf 61028197523471) (lf 61028197523471)) (node (lf 140753663541484) (lf 8707908120375079010326) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9346855575561) (lf 107215269314624) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859460757) (lf 864785692227010604) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056413) (lf 8781325793804024987656) (lf 2056413) (lf 2056413)) (node (lf 1711436585663037532) (lf 101166076067876) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 5972959253) (lf 7822284257551779889168) (lf 5972959253) (lf 5972959253)) (node (lf 1564861) (lf 131948912230478) (lf 1564861) (lf 1564861)) (node (lf 1892515) (lf 90169349013516) (lf 1892515) (lf 1892515)) (node (lf 3178801) (lf 134152767569976) (lf 3178801) (lf 3178801))) (node (node (lf 88859811120682653817520134) (lf 138550545711156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 140754333892628) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 8781397857995132813332) (lf 16040943819) (lf 16040943819)) (node (lf 3309935) (lf 9076897081329353392216) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 131955086458956) (lf 3825541157) (lf 3825541157)) (node (lf 126457193447558) (lf 138001997414432) (lf 126457193447558) (lf 126457193447558)) (node (lf 139104396091621) (lf 1153051256911921172) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 918821190502998046) (lf 11476787339) (lf 11476787339)) (node (lf 7583834159) (lf 1080959575597105192) (lf 7583834159) (lf 7583834159)) (node (lf 102762974726248130400518164) (lf 140750777180230) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 112434676543674628493180980) (lf 1071947978161569824) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013707411) (lf 105562780467216) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 1008901980485697582) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305037) (lf 8781388844198808289288) (lf 15101305037) (lf 15101305037)) (node (lf 141304157569248) (lf 9076770951952484466724) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 18144022421519) (lf 10603905054) (lf 18144022421519) (lf 18144022421519)) (node (lf 4094074925) (lf 10402988040) (lf 4094074925) (lf 4094074925)) (node (lf 15638241445) (lf 828740400520101902) (lf 15638241445) (lf 15638241445)) (node (lf 3293509) (lf 130855037943876) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 13087522846) (lf 4630585349) (lf 4630585349)) (node (lf 15772016811) (lf 138554572243056) (lf 15772016811) (lf 15772016811)) (node (lf 127557845942408) (lf 11006148635) (lf 127557845942408) (lf 127557845942408)) (node (lf 1957999) (lf 90170020102166) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 138549404860456) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466419) (lf 1080969471201902632) (lf 1466419) (lf 1466419)) (node (lf 65426915254295) (lf 1044953871208480856) (lf 65426915254295) (lf 65426915254295)) (node (lf 974935) (lf 15570108448) (lf 974935) (lf 974935))) (node (node (lf 116560313360516) (lf 774698303698042896) (lf 116560313360516) (lf 116560313360516)) (node (lf 3825655861) (lf 1008905279020580916) (lf 3825655861) (lf 3825655861)) (node (lf 15101321375) (lf 8707691939896383438856) (lf 15101321375) (lf 15101321375)) (node (lf 3211529) (lf 9076689888258703278118) (lf 3211529) (lf 3211529))) (node (node (lf 53328528793617) (lf 95669054717996) (lf 53328528793617) (lf 53328528793617)) (node (lf 516151) (lf 1062934733606715404) (lf 516151) (lf 516151)) (node (lf 7986798663) (lf 8560262105793049591822) (lf 7986798663) (lf 7986798663)) (node (lf 3391829) (lf 9003083073541012045894) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1105927) (lf 12885450816) (lf 1105927) (lf 1105927)) (node (lf 1062952877763674276) (lf 8264925058224903012382) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886871693) (lf 891803996086911014) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877742) (lf 8560181045397803286550) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 87420906365063) (lf 107214061289518) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025198314593222676) (lf 1080987063388209192) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510288981) (lf 6789068426640514777096) (lf 6510288981) (lf 6510288981)) (node (lf 7986683961) (lf 1099009158747635744) (lf 7986683961) (lf 7986683961))) (node (node (lf 2214780949) (lf 7822203192758487072784) (lf 2214780949) (lf 2214780949)) (node (lf 106115288719541) (lf 954868679756595264) (lf 106115288719541) (lf 106115288719541)) (node (lf 140752589652184) (lf 1153051256106614792) (lf 140752589652184) (lf 140752589652184)) (node (lf 3490079) (lf 1153056755678101542) (lf 3490079) (lf 3490079))) (node (node (lf 88255274414891845003001860) (lf 11677646894) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115624304824) (lf 1071941932995690510) (lf 106115624304824) (lf 106115624304824)) (node (lf 7584161833) (lf 9932374036) (lf 7584161833) (lf 7584161833)) (node (lf 3539297) (lf 17181802604) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355835527) (lf 15033983072) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 1080950779504345118) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644899552838074382) (lf 16845832248) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577896691) (lf 9076870023447705403414) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973577) (lf 13086933070) (lf 1140973577) (lf 1140973577)) (node (lf 9002857885867424759956) (lf 1135001672419491884) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056415) (lf 738665108095631368) (lf 2056415) (lf 2056415)) (node (lf 141304224719085) (lf 9002839860469435924516) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3825475593) (lf 9298077826646756917264) (lf 3825475593) (lf 3825475593)) (node (lf 2056381) (lf 1135023662652112980) (lf 2056381) (lf 2056381)) (node (lf 1990851) (lf 108861046964236) (lf 1990851) (lf 1990851)) (node (lf 3277107) (lf 8707836081472738623544) (lf 3277107) (lf 3277107))) (node (node (lf 127005338427527) (lf 116560447045686) (lf 127005338427527) (lf 127005338427527)) (node (lf 11953940561512599404548) (lf 882790749182656534) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1941613) (lf 8707691946493453205524) (lf 1941613) (lf 1941613)) (node (lf 3375481) (lf 9076897090125446414440) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335431) (lf 116561319460899) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 15033172046) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638143175) (lf 138004682096672) (lf 15638143175) (lf 15638143175)) (node (lf 139104396091565) (lf 1153055654958497812) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155085) (lf 1008895937332641822) (lf 1155085) (lf 1155085)) (node (lf 7583670313) (lf 954862082686615592) (lf 7583670313) (lf 7583670313)) (node (lf 134704738771141) (lf 16846225512) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664461525) (lf 1044936275599491104) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161436819) (lf 9664380944) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 8265096203806836424750) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353229) (lf 6789149491433807593480) (lf 16980353229) (lf 16980353229)) (node (lf 1157563658807279808) (lf 1153055656032239652) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 86441664369572064459407374) (lf 11543085096) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559213) (lf 140747891343368) (lf 12953559213) (lf 12953559213)) (node (lf 16443547845) (lf 1071934784021987342) (lf 16443547845) (lf 16443547845)) (node (lf 3227975) (lf 1153049061109858372) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 11543273516) (lf 4630683653) (lf 4630683653)) (node (lf 3020201997) (lf 819741997224230942) (lf 3020201997) (lf 3020201997)) (node (lf 15772262603) (lf 1044925283906158628) (lf 15772262603) (lf 15772262603)) (node (lf 7449960527) (lf 91269531746326) (lf 7449960527) (lf 7449960527))) (node (node (lf 1171471) (lf 819749701120606252) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 1008918473160097832) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 1130537662727225452) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 16509747232) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691241495) (lf 954842291477217296) (lf 3691241495) (lf 3691241495)) (node (lf 3825655849) (lf 1135006070466068532) (lf 3825655849) (lf 3825655849)) (node (lf 12986944728738600517664) (lf 107761266884616) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391755) (lf 130853024677926) (lf 3391755) (lf 3391755))) (node (node (lf 6510092321) (lf 112161729380396) (lf 6510092321) (lf 6510092321)) (node (lf 12953575607) (lf 698140415144149006) (lf 12953575607) (lf 12953575607)) (node (lf 16577798375) (lf 1153052356020912142) (lf 16577798375) (lf 16577798375)) (node (lf 3424599) (lf 130856380121176) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764803079) (lf 13691805772) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763625100) (lf 9297969747952281223198) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097464516) (lf 1044926383417786406) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211049) (lf 129752439291926) (lf 7584211049) (lf 7584211049))) (node (node (lf 96217938911367) (lf 1135002774548742190) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322573477) (lf 7527082324569524437036) (lf 134702322573477) (lf 134702322573477)) (node (lf 15034163412) (lf 9002677715489687502856) (lf 15034163412) (lf 15034163412)) (node (lf 7047159865) (lf 7969741127546529169444) (lf 7047159865) (lf 7047159865))) (node (node (lf 2214780937) (lf 7084360451406527102992) (lf 2214780937) (lf 2214780937)) (node (lf 12886417590) (lf 954868679890862144) (lf 12886417590) (lf 12886417590)) (node (lf 1892581) (lf 81373255860236) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 7969885253729721565240) (lf 3309861) (lf 3309861))) (node (node (lf 810742502000967812) (lf 100067638165556) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 140750441922744) (lf 738675560972320788) (lf 140750441922744) (lf 140750441922744)) (node (lf 131957033582820) (lf 1098959680723746836) (lf 131957033582820) (lf 131957033582820)) (node (lf 3309923) (lf 135256305746036) (lf 3309923) (lf 3309923)))) (node (node (node (lf 7305658333200028598407) (lf 16107724912) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071952929991475342) (lf 1080950779504410654) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 13154607172) (lf 14295916691) (lf 14295916691)) (node (lf 16577880243) (lf 828752495148040224) (lf 16577880243) (lf 16577880243))) (node (node (lf 2214731789) (lf 116561319477332) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 8264952088618760306734) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 9127067656) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345131196) (lf 108862657576996) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10330428900450144256008) (lf 9298113855443775946768) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 2056383) (lf 9298240000213807661152) (lf 2056383) (lf 2056383)) (node (lf 7315726437) (lf 134149814779916) (lf 7315726437) (lf 7315726437)) (node (lf 3359035) (lf 8707908139066776682552) (lf 3359035) (lf 3359035))) (node (node (lf 1035927981061849222) (lf 138550679928886) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15369609413) (lf 1044920335768289302) (lf 15369609413) (lf 15369609413)) (node (lf 62129722466349) (lf 118757188632596) (lf 62129722466349) (lf 62129722466349)) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 57727112241189) (lf 123158187999296) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 140754333909014) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 110016824881924623227781164) (lf 135249863294996) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 9731907717) (lf 107212987236382) (lf 9731907717) (lf 9731907717)) (node (lf 4362461229) (lf 1080958476085461032) (lf 4362461229) (lf 4362461229)) (node (lf 64327403610181) (lf 1098986071620747332) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679221) (lf 1098968476816801824) (lf 7852679221) (lf 7852679221))) (node (node (lf 79724123619464) (lf 1135039060579942512) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104703966975552176150) (lf 7822284274044454305838) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510321749) (lf 1098953083653980168) (lf 6510321749) (lf 6510321749)) (node (lf 210014640521278) (lf 129753378816036) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 253979) (lf 95668115193886) (lf 253979) (lf 253979)) (node (lf 2056363) (lf 85221278220296) (lf 2056363) (lf 2056363)) (node (lf 7315693605) (lf 1153056753933271052) (lf 7315693605) (lf 7315693605)) (node (lf 3440961) (lf 9076870042139403075640) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 774708755769425936) (lf 1335443) (lf 1335443)) (node (lf 57728185999369) (lf 131955623329876) (lf 57728185999369) (lf 57728185999369)) (node (lf 15637979273) (lf 17181925408) (lf 15637979273) (lf 15637979273)) (node (lf 139104127393965) (lf 972859988789952534) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112709673787531) (lf 95668450738216) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583834153) (lf 1008906378532012072) (lf 7583834153) (lf 7583834153)) (node (lf 8117540287063797563540) (lf 16375832692) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513980596) (lf 140749836845088) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117110136283283) (lf 6346391609265000529936) (lf 117110136283283) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 7084369478396991160372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338079) (lf 8781397851398063046664) (lf 6510338079) (lf 6510338079)) (node (lf 3350935) (lf 8707691956389057855526) (lf 3350935) (lf 3350935))) (node (node (lf 999903581552459926) (lf 13690830888) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564735) (lf 738675560435449868) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 8560036925811680657422) (lf 7449944167) (lf 7449944167)) (node (lf 3490125) (lf 129755660517446) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221568645) (lf 12080021539) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 1134993975837786142) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 1098968479434702884) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090799) (lf 101165136543766) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 43433863536647) (lf 1080958479508570156) (lf 43433863536647) (lf 43433863536647)) (node (lf 16308920467) (lf 138546787237928) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348821) (lf 6124958618387998687240) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577773750) (lf 1098997064119549984) (lf 16577773750) (lf 16577773750))) (node (node (lf 100615985488007) (lf 7527046280379342618640) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825639465) (lf 8265060179407863906358) (lf 3825639465) (lf 3825639465)) (node (lf 141302345490649) (lf 130851011411976) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244303) (lf 8781623047872106397734) (lf 3244303) (lf 3244303))) (node (node (lf 417827) (lf 131952938975276) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 828747553117241358) (lf 12819226783) (lf 12819226783)) (node (lf 16040911015) (lf 7969669061156398088212) (lf 16040911015) (lf 16040911015)) (node (lf 3473755) (lf 130857453863016) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4765048839) (lf 14227767363) (lf 4765048839) (lf 4765048839)) (node (lf 61026049777679) (lf 9297978755151535980574) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097415308) (lf 1130537658029604902) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 141303419347177) (lf 8560262110191096102934) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 783713206245908614) (lf 107214598225974) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101716973625493) (lf 819749695953223724) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827037) (lf 82472499068936) (lf 1827037) (lf 1827037)) (node (lf 2056435) (lf 9076545771971115532324) (lf 2056435) (lf 2056435))) (node (node (lf 5973155863) (lf 7084369458605781860368) (lf 5973155863) (lf 5973155863)) (node (lf 516147) (lf 8855446073854818779212) (lf 516147) (lf 516147)) (node (lf 1925351) (lf 1062926485121400844) (lf 1925351) (lf 1925351)) (node (lf 3309863) (lf 127555697705016) (lf 3309863) (lf 3309863))) (node (node (lf 1368103) (lf 12080300084) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 16845537300) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 8707601874500905631764) (lf 16040960235) (lf 16040960235)) (node (lf 3342697) (lf 9076843038133824847960) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 116561923440716) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736546106338197510) (lf 101165472088096) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127639757) (lf 9003056024455457079316) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9597722763) (lf 783713201077731358) (lf 9597722763) (lf 9597722763)) (node (lf 3154452497) (lf 954858784151683112) (lf 3154452497) (lf 3154452497)) (node (lf 102762974726248130400632900) (lf 16845946950) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564533) (lf 972868784883023904) (lf 7852564533) (lf 7852564533))) (node (node (lf 1204243) (lf 95667175669776) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 918829986730311726) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389369941) (lf 7969732104954111623176) (lf 8389369941) (lf 8389369941)) (node (lf 141304224686273) (lf 17181212708) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1269907) (lf 112160789856286) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 747682759421771784) (lf 4362575925) (lf 4362575925)) (node (lf 15906709733) (lf 8781325797102559870990) (lf 15906709733) (lf 15906709733)) (node (lf 3178821) (lf 108864805060676) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 1080971122617221136) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 16912449622) (lf 11611234443) (lf 11611234443)) (node (lf 127556637982856) (lf 882795697320525860) (lf 127556637982856) (lf 127556637982856)) (node (lf 9298240007368015970476) (lf 1107967979624333334) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112711552868493) (lf 100066497314856) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124825265393434640) (lf 954868679756480552) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 9003002018649834291348) (lf 2097179) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023543) (lf 972886377069330464) (lf 2023543) (lf 2023543))) (node (node (lf 116560313360530) (lf 8264852992934283558928) (lf 116560313360530) (lf 116560313360530)) (node (lf 9076653869361651826838) (lf 9298023803242437673012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 101164197019656) (lf 778319) (lf 778319)) (node (lf 3547567) (lf 107763280150566) (lf 3547567) (lf 3547567))) (node (node (lf 4362346527) (lf 15033172008) (lf 4362346527) (lf 4362346527)) (node (lf 532543) (lf 10403020812) (lf 532543) (lf 532543)) (node (lf 7986864231) (lf 127552879132686) (lf 7986864231) (lf 7986864231)) (node (lf 3490127) (lf 17181491270) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11074183301) (lf 13087719478) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 9297933719155262193694) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601153036) (lf 140754334023716) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1080995317913796782) (lf 9076626829067826954262) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 81605370723245044590043142) (lf 810743601377476654) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 64324987297813) (lf 1135023662652096552) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288983) (lf 9076437670186895654920) (lf 6510288983) (lf 6510288983)) (node (lf 7986913337) (lf 1099005860212703264) (lf 7986913337) (lf 7986913337))) (node (node (lf 100065692762246) (lf 6641611572038928285712) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362543145) (lf 1080963973643943990) (lf 4362543145) (lf 4362543145)) (node (lf 1153045214564942040) (lf 8781623031379431981064) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408159) (lf 9003083055948826001446) (lf 3408159) (lf 3408159))) (node (node (lf 1466531) (lf 105564793733166) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568160) (lf 16845488142) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9076870068535266164902) (lf 1153003977911222292) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440993) (lf 130857722298476) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355786375) (lf 1597526) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 9298023791147809767454) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920488879339946054) (lf 882806692436803640) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 140753663541480) (lf 9076843001849941131286) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 18143082831885) (lf 1080969474624847936) (lf 18143082831885) (lf 18143082831885)) (node (lf 134702322458773) (lf 8265006130714777223212) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810587) (lf 9002686722688942260232) (lf 1810587) (lf 1810587)) (node (lf 1711436585663037500) (lf 7969822192339821985828) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3825377289) (lf 8265006115321614434320) (lf 3825377289) (lf 3825377289)) (node (lf 1548467) (lf 138546787303502) (lf 1548467) (lf 1548467)) (node (lf 1990891) (lf 7969732107153134878732) (lf 1990891) (lf 1990891)) (node (lf 3211569) (lf 135252279214136) (lf 3211569) (lf 3211569))) (node (node (lf 88859811120685952352403462) (lf 105565330604086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 85222217744406) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 101165002326036) (lf 16040943787) (lf 16040943787)) (node (lf 3482023) (lf 1153056759033544792) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 2751766537) (lf 138552156323916) (lf 2751766537) (lf 2751766537)) (node (lf 14564253893) (lf 1269792) (lf 14564253893) (lf 14564253893)) (node (lf 132507057823949) (lf 9003083046053221351444) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624270987) (lf 86866653634590) (lf 13624270987) (lf 13624270987)) (node (lf 7583686673) (lf 1135002771930857512) (lf 7583686673) (lf 7583686673)) (node (lf 119311307530437) (lf 140754334302278) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576213) (lf 1098969576328445984) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161191059) (lf 112159850332176) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 1080959575597367342) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980386013) (lf 9002749773083725561864) (lf 16980386013) (lf 16980386013)) (node (lf 141304157569216) (lf 1153040262869221412) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 86441664234464075638292494) (lf 123155906297886) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8389107765) (lf 16845438984) (lf 8389107765) (lf 8389107765)) (node (lf 16443613413) (lf 9529720846) (lf 16443613413) (lf 16443613413)) (node (lf 3342661) (lf 134153572876356) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 1335336) (lf 2483134469) (lf 2483134469)) (node (lf 15771984011) (lf 774706000279437342) (lf 15771984011) (lf 15771984011)) (node (lf 1663051) (lf 11007123492) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 7969732112650693017622) (lf 7584211023) (lf 7584211023))) (node (node (lf 918828891648401546) (lf 138551552344104) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3691421747) (lf 1135012667535654952) (lf 3691421747) (lf 3691421747)) (node (lf 65426781003847) (lf 140754334449752) (lf 65426781003847) (lf 65426781003847)) (node (lf 974903) (lf 15838576672) (lf 974903) (lf 974903))) (node (node (lf 1237015) (lf 783705503087001616) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 954862082821095476) (lf 3825655861) (lf 3825655861)) (node (lf 1843297) (lf 9002839845076273135624) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 118758396592166) (lf 3227913) (lf 3227913))) (node (node (lf 53330676293663) (lf 98967589650476) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228243487) (lf 1098963530625744908) (lf 4228243487) (lf 4228243487)) (node (lf 7986798631) (lf 9076770939857856561166) (lf 7986798631) (lf 7986798631)) (node (lf 3424597) (lf 1153056757825585222) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1006706695) (lf 13087801408) (lf 1006706695) (lf 1006706695)) (node (lf 1062944631225090188) (lf 8855220868584682405918) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 11141341222) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974385) (lf 8781541974282720559126) (lf 1974385) (lf 1974385))) (node (node (lf 96216999387271) (lf 107214061355054) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973740197) (lf 1135030259721961512) (lf 101716973740197) (lf 101716973740197)) (node (lf 729173) (lf 81372987424776) (lf 729173) (lf 729173)) (node (lf 7852597337) (lf 140753863868448) (lf 7852597337) (lf 7852597337))) (node (node (lf 1543675913) (lf 8264925050528321617936) (lf 1543675913) (lf 1543675913)) (node (lf 105565532897460) (lf 105558888267840) (lf 105565532897460) (lf 105565532897460)) (node (lf 843877) (lf 9076870015751124008968) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 7969876246530466807864) (lf 3178789) (lf 3178789))) (node (node (lf 88255274414894044026257412) (lf 123156980039726) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151800) (lf 1130534357884059662) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282160193960349040680) (lf 972858889278324756) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162467) (lf 134156391448686) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208417415) (lf 16107044899) (lf 11208417415) (lf 11208417415)) (node (lf 131404458745999) (lf 1134993975838097438) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 1071957876786708536) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 9076897045045469675542) (lf 16443662547) (lf 16443662547))) (node (node (lf 2214731791) (lf 123156241842254) (lf 2214731791) (lf 2214731791)) (node (lf 9002839869819446395028) (lf 8855446056262632734764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826971) (lf 747672307484590088) (lf 1826971) (lf 1826971)) (node (lf 141304224653533) (lf 1153022670682914852) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5972959241) (lf 1008885487811280912) (lf 5972959241) (lf 5972959241)) (node (lf 1564851) (lf 9298167936022699835476) (lf 1564851) (lf 1564851)) (node (lf 1990819) (lf 118756651761676) (lf 1990819) (lf 1990819)) (node (lf 3391797) (lf 8781623057767711047736) (lf 3391797) (lf 3391797))) (node (node (lf 819750800901554310) (lf 12214517814) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11953940565910645915652) (lf 891797948437413910) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68726792478765) (lf 9002839851673342902292) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408249) (lf 9003083094431732973676) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597575) (lf 10939924496) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 16107044942) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564253833) (lf 134150821412896) (lf 14564253833) (lf 14564253833)) (node (lf 132507057627309) (lf 1153056754470141972) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42334217707533) (lf 1080950779504255006) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362444817) (lf 1008905279020367912) (lf 4362444817) (lf 4362444817)) (node (lf 119311307415701) (lf 15838961772) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461493) (lf 1062950674377408544) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7748434236364146507923) (lf 123154966773776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 8855392014166615818286) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826911) (lf 91268592222216) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 1153056755543883812) (lf 3187075) (lf 3187075))) (node (node (lf 105014031999119) (lf 11677319208) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980123837) (lf 140754333794312) (lf 16980123837) (lf 16980123837)) (node (lf 16443547813) (lf 1098956382188863502) (lf 16443547813) (lf 16443547813)) (node (lf 3293511) (lf 1153051260133146692) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 13087637548) (lf 4630814725) (lf 4630814725)) (node (lf 7315234853) (lf 864777994169024542) (lf 7315234853) (lf 7315234853)) (node (lf 13758980235) (lf 1130531060825522212) (lf 13758980235) (lf 13758980235)) (node (lf 61030076637231) (lf 7969741119849947774998) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 25840603766799) (lf 864785697394393132) (lf 25840603766799) (lf 25840603766799)) (node (lf 12148170899) (lf 1135019264605519912) (lf 12148170899) (lf 12148170899)) (node (lf 103366625961301253300994070) (lf 140753461534830) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577872102) (lf 2097184) (lf 16577872102) (lf 16577872102))) (node (node (lf 5838725143) (lf 79170608889872) (lf 5838725143) (lf 5838725143)) (node (lf 3825655849) (lf 9298167918430513791028) (lf 3825655849) (lf 3825655849)) (node (lf 12986944728738600517664) (lf 108860778528776) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522827) (lf 134151559610406) (lf 3522827) (lf 3522827))) (node (node (lf 53330676293649) (lf 11543363628) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953575599) (lf 85221680873486) (lf 12953575599) (lf 12953575599)) (node (lf 15638257863) (lf 1153056754067488782) (lf 15638257863) (lf 15638257863)) (node (lf 3490135) (lf 134154915053656) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2617368583) (lf 1335374) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 7084369466302363254814) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 1130531060959739942) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584194665) (lf 130851950936086) (lf 7584194665) (lf 7584194665))) (node (node (lf 6420178585566483398790) (lf 878307492533633076) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322573461) (lf 8264952087519248678956) (lf 134702322573461) (lf 134702322573461)) (node (lf 778333) (lf 9076464691784659927048) (lf 778333) (lf 778333)) (node (lf 1693418338862694456) (lf 8560036937906308562980) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 3825475607) (lf 810727102998806544) (lf 3825475607) (lf 3825475607)) (node (lf 12886417588) (lf 8855392024062220468288) (lf 12886417588) (lf 12886417588)) (node (lf 1925349) (lf 738667307118886924) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 8560181064089500958776) (lf 3326245) (lf 3326245))) (node (node (lf 1026919682631049378) (lf 105565196386356) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 140750441906360) (lf 747682760227078164) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925227) (lf 1107966880112705556) (lf 1925227) (lf 1925227)) (node (lf 3178857) (lf 17181868148) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1122313) (lf 16912769148) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260750) (lf 783720896249823272) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309182611) (lf 16845930564) (lf 16309182611) (lf 16309182611)) (node (lf 16309182643) (lf 11006148640) (lf 16309182643) (lf 16309182643))) (node (node (lf 2214731785) (lf 1008922877850550356) (lf 2214731785) (lf 2214731785)) (node (lf 31339772698647) (lf 819750794927980590) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056395) (lf 972852292208558088) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345000124) (lf 7969885242734605287460) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10330573028833030750228) (lf 9298167898639304491024) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1466539) (lf 698134917183275016) (lf 1466539) (lf 1466539)) (node (lf 7852597349) (lf 135249326424076) (lf 7852597349) (lf 7852597349)) (node (lf 3391803) (lf 9003056044246666379320) (lf 3391803) (lf 3391803))) (node (node (lf 8486322024707295297670) (lf 112163071557696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758931077) (lf 1071941933532561430) (lf 13758931077) (lf 13758931077)) (node (lf 68726792429613) (lf 127553281785876) (lf 68726792429613) (lf 68726792429613)) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3441021) (lf 548869) (lf 548869)) (node (lf 3825541159) (lf 131954281152576) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 90170355646496) (lf 1630279) (lf 1630279)) (node (lf 139104396091627) (lf 17181081620) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 79174032212100) (lf 774708756708950046) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154485265) (lf 1135001672419213352) (lf 3154485265) (lf 3154485265)) (node (lf 48933972254741) (lf 1130537660042870852) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566565) (lf 140748494503968) (lf 8389566565) (lf 8389566565))) (node (node (lf 9731948684) (lf 86871082516496) (lf 9731948684) (lf 9731948684)) (node (lf 93696104730989123407757334) (lf 864786791738638382) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321741) (lf 1107960283042938888) (lf 6510321741) (lf 6510321741)) (node (lf 210014103650366) (lf 130852890460196) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 221203) (lf 98966650126366) (lf 221203) (lf 221203)) (node (lf 2056347) (lf 137997836353544) (lf 2056347) (lf 2056347)) (node (lf 7852564549) (lf 6124994650483552600078) (lf 7852564549) (lf 7852564549)) (node (lf 3506497) (lf 1153052358839484472) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 864780748316999696) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 138552693194836) (lf 1400875) (lf 1400875)) (node (lf 15638143113) (lf 747687708499165220) (lf 15638143113) (lf 15638143113)) (node (lf 9298240007368016167116) (lf 1044917583901622294) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112711552835723) (lf 107214061027368) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583637521) (lf 1080963973643681832) (lf 7583637521) (lf 7583637521)) (node (lf 9003002018649834406036) (lf 16846323828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513849524) (lf 13153894432) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 117110136283269) (lf 6420178585559972954128) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 8264961099116549947444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376054863) (lf 9002758780282980319240) (lf 6376054863) (lf 6376054863)) (node (lf 3416479) (lf 9002839861568947552294) (lf 3416479) (lf 3416479))) (node (node (lf 999903581552459918) (lf 639016) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592311) (lf 747682759690207244) (lf 4362592311) (lf 4362592311)) (node (lf 7986815079) (lf 1153012773601722382) (lf 7986815079) (lf 7986815079)) (node (lf 3359055) (lf 130855172161606) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10000375941) (lf 12080930868) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 6420241643651337650206) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132458639373) (lf 1130537657895387172) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507192058031) (lf 7969822184643240591382) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 43433863667727) (lf 1080971124496269356) (lf 43433863667727) (lf 43433863667727)) (node (lf 8929043885775664726162) (lf 116554004594728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973401685) (lf 78074452492296) (lf 5973401685) (lf 5973401685)) (node (lf 135805928259766) (lf 140751984590880) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 819742003734659206) (lf 774698305979777040) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3825639465) (lf 100061330128950) (lf 3825639465) (lf 3825639465)) (node (lf 141302345474265) (lf 134149546344456) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391763) (lf 8707908129171172032550) (lf 3391763) (lf 3391763))) (node (node (lf 1351843) (lf 138550008840236) (lf 1351843) (lf 1351843)) (node (lf 864796144030826654) (lf 882790748645785614) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16577781959) (lf 8707538824106122330132) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 134155988795496) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 14228676692) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943849737030778894) (lf 864777995108745246) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028197556295) (lf 1130538757541249062) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153054011731837160) (lf 8781623039076013375510) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 783713206178758790) (lf 107215269249088) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025317) (lf 864785691690139692) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810643) (lf 7969669054559328321544) (lf 1810643) (lf 1810643)) (node (lf 2056427) (lf 1153012775078117412) (lf 2056427) (lf 2056427))) (node (node (lf 2214764553) (lf 8264961079325340647440) (lf 2214764553) (lf 2214764553)) (node (lf 516123) (lf 9298167931624653324364) (lf 516123) (lf 516123)) (node (lf 1990887) (lf 140746883858444) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 129754720993336) (lf 3326247) (lf 3326247))) (node (node (lf 30239724216359) (lf 123157382692916) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 1044920335634071572) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 1153011674492731412) (lf 15906726091) (lf 15906726091)) (node (lf 3309933) (lf 9003074076237361938520) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 13690912844) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736550504384708614) (lf 138001057775648) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104127639725) (lf 1153049057888632852) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476770955) (lf 864780749256523806) (lf 11476770955) (lf 11476770955)) (node (lf 7583686697) (lf 95663283355688) (lf 7583686697) (lf 7583686697)) (node (lf 102762974726248130400632852) (lf 1062958374113345606) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852433461) (lf 1044926379994693664) (lf 7852433461) (lf 7852433461))) (node (node (lf 82814444134824463330082835) (lf 98965710602256) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015777091735) (lf 954858784151945262) (lf 105015777091735) (lf 105015777091735)) (node (lf 8389369933) (lf 8560027915313891016712) (lf 8389369933) (lf 8389369933)) (node (lf 141304224555201) (lf 8560262117887677497380) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1269899) (lf 10603839518) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 1130494775062216712) (lf 4362575917) (lf 4362575917)) (node (lf 16443580645) (lf 738668406630514702) (lf 16443580645) (lf 16443580645)) (node (lf 3195205) (lf 118760409858116) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 10940039198) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 131956428636256) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874094915720) (lf 891802896575283236) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 9298226494919463764140) (lf 6789140491931134230550) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552835717) (lf 112163272884264) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124835161132302352) (lf 105558888153128) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 65426915254343) (lf 2097307) (lf 65426915254343) (lf 65426915254343)) (node (lf 974963) (lf 1107994367903711264) (lf 974963) (lf 974963))) (node (node (lf 954862087049461892) (lf 8855148803294062952464) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 8855355988668131672116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6375989279) (lf 7969822176946659196936) (lf 6375989279) (lf 6375989279)) (node (lf 3383707) (lf 1153029267886997542) (lf 3383707) (lf 3383707))) (node (node (lf 6509830175) (lf 16107044904) (lf 6509830175) (lf 6509830175)) (node (lf 4228309039) (lf 16845471756) (lf 4228309039) (lf 4228309039)) (node (lf 7449927751) (lf 130851414065166) (lf 7449927751) (lf 7449927751)) (node (lf 3539279) (lf 8560262136579375169606) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13221666949) (lf 12885426211) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884109) (lf 7084333437505344225310) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871749) (lf 828753601303609382) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957436268718) (lf 107762206408726) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 87420906365067) (lf 819750800632234030) (lf 87420906365067) (lf 87420906365067)) (node (lf 93091568025198314593337380) (lf 123151745466408) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 729175) (lf 5534689829625983565832) (lf 729175) (lf 729175)) (node (lf 7986815065) (lf 1099008059235991584) (lf 7986815065) (lf 7986815065))) (node (node (lf 100066162565254) (lf 7084333429808762830864) (lf 100066162565254) (lf 100066162565254)) (node (lf 532537) (lf 8855446061760190873654) (lf 532537) (lf 532537)) (node (lf 140752589668572) (lf 9076770936559321677832) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440927) (lf 9076870032243798425638) (lf 3440927) (lf 3440927))) (node (node (lf 29140078370853) (lf 11677581358) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744825) (lf 1044920335231418382) (lf 141300197744825) (lf 141300197744825)) (node (lf 1908841) (lf 738671705165398036) (lf 1908841) (lf 1908841)) (node (lf 3490145) (lf 134156257230956) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10134610055) (lf 15033720928) (lf 10134610055) (lf 10134610055)) (node (lf 105015105872015) (lf 86867190595614) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322848423038629232654) (lf 891813891691561016) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 140753663525096) (lf 9003074039953478221846) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1140973581) (lf 1080976073842098252) (lf 1140973581) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 8855301941074556616748) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827027) (lf 9076473698983914684424) (lf 1827027) (lf 1827027)) (node (lf 1711436585662906428) (lf 8560118002699601379364) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 5972860937) (lf 8855301925681393827856) (lf 5972860937) (lf 5972860937)) (node (lf 1548459) (lf 1080987063388209230) (lf 1548459) (lf 1548459)) (node (lf 1925315) (lf 101164465455116) (lf 1925315) (lf 1925315)) (node (lf 3244337) (lf 17181376568) (lf 3244337) (lf 3244337))) (node (node (lf 100617059360903) (lf 112162400469046) (lf 100617059360903) (lf 100617059360903)) (node (lf 55531042086981) (lf 738675561106538518) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772246187) (lf 7969822183543728963604) (lf 15772246187) (lf 15772246187)) (node (lf 3277173) (lf 9003083092232709718120) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 14227767374) (lf 7046766629) (lf 7046766629)) (node (lf 15637995717) (lf 2056224) (lf 15637995717) (lf 15637995717)) (node (lf 132507057823917) (lf 9076870022348193775636) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624500363) (lf 107212987547678) (lf 13624500363) (lf 13624500363)) (node (lf 4362444841) (lf 864790088797028392) (lf 4362444841) (lf 4362444841)) (node (lf 134704738771155) (lf 16846094424) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576181) (lf 12348489760) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013723795) (lf 9664315408) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 1135002771931119662) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832804045) (lf 9076536749378697986056) (lf 14832804045) (lf 14832804045)) (node (lf 141304157438144) (lf 1153049058962374692) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 86441664369572614550798358) (lf 131951999451166) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389107757) (lf 1044920334828765192) (lf 8389107757) (lf 8389107757)) (node (lf 15906676933) (lf 972855590743441422) (lf 15906676933) (lf 15906676933)) (node (lf 3162439) (lf 135253084520516) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 1597480) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 783713199668396062) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302231115) (lf 16845668388) (lf 5302231115) (lf 5302231115)) (node (lf 7584210991) (lf 9076536757075279380502) (lf 7584210991) (lf 7584210991))) (node (node (lf 918828891447050372) (lf 783720904101576748) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3557187603) (lf 954875276826345512) (lf 3557187603) (lf 3557187603)) (node (lf 47834326425623) (lf 1130537662458789992) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 15972810784) (lf 7986667575) (lf 7986667575))) (node (node (lf 2080563219) (lf 819734300642836496) (lf 2080563219) (lf 2080563219)) (node (lf 4362543159) (lf 8265096207105371308084) (lf 4362543159) (lf 4362543159)) (node (lf 53332555800609) (lf 9076626821371245559816) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293449) (lf 127554489745446) (lf 3293449) (lf 3293449))) (node (node (lf 4362346513) (lf 100067101294636) (lf 4362346513) (lf 4362346513)) (node (lf 516143) (lf 1130537656284774412) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 9003083042754686468110) (lf 6912794663) (lf 6912794663)) (node (lf 3359063) (lf 127557845188696) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1543577607) (lf 13691543628) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674252) (lf 9297942726354516951070) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121509793800333) (lf 16845684774) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946281) (lf 118757322850326) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96217938927759) (lf 1008901984982138926) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973740181) (lf 1135039055815114792) (lf 101716973740181) (lf 101716973740181)) (node (lf 794713) (lf 7969660047360073564168) (lf 794713) (lf 794713)) (node (lf 7852597305) (lf 6789149506826970382372) (lf 7852597305) (lf 7852597305))) (node (node (lf 3825393685) (lf 8855220860888101011472) (lf 3825393685) (lf 3825393685)) (node (lf 105565532897460) (lf 1008911876090347584) (lf 105565532897460) (lf 105565532897460)) (node (lf 876645) (lf 639588115048153100) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 1153029269094957112) (lf 3195173) (lf 3195173))) (node (node (lf 99517413499013) (lf 131953073193006) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 698140415546802196) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175145191) (lf 1044916484389994516) (lf 16175145191) (lf 16175145191)) (node (lf 3195235) (lf 135255903092846) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13355901063) (lf 16107462768) (lf 13355901063) (lf 13355901063)) (node (lf 855780147877691534) (lf 8855392005370522796062) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839167571) (lf 140749837656120) (lf 5839167571) (lf 5839167571)) (node (lf 16443662515) (lf 1153056754604359702) (lf 16443662515) (lf 16443662515))) (node (node (lf 18143082815497) (lf 131954482479182) (lf 18143082815497) (lf 18143082815497)) (node (lf 9002857884217955877012) (lf 9298167914032467279916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728715) (lf 828737101985218568) (lf 1728715) (lf 1728715)) (node (lf 141304224653501) (lf 107763145932836) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5973155873) (lf 1080943082922950672) (lf 5973155873) (lf 5973155873)) (node (lf 1564843) (lf 9298239993616737894484) (lf 1564843) (lf 1564843)) (node (lf 8929278100447367282850) (lf 127552744914956) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 9002983986652628320312) (lf 3359031) (lf 3359031))) (node (node (lf 1035927981531652258) (lf 123157516910646) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115943859833552900) (lf 10403102742) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68727060930637) (lf 9076626827968315326484) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424633) (lf 1153056760509939822) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204363) (lf 9664225296) (lf 1204363) (lf 1204363)) (node (lf 3825541129) (lf 16912449614) (lf 3825541129) (lf 3825541129)) (node (lf 15637995657) (lf 138005084799008) (lf 15637995657) (lf 15637995657)) (node (lf 139104127590605) (lf 828744798566613014) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9887797105876965343236) (lf 1080971123556745246) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583834157) (lf 1135006070465789992) (lf 7583834157) (lf 7583834157)) (node (lf 134704738771093) (lf 16846258284) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664330421) (lf 1071957873766367264) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1220629) (lf 131951059927056) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 1008901980485763118) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338135) (lf 7969741112153366380552) (lf 6510338135) (lf 6510338135)) (node (lf 3195139) (lf 7305739406784581795878) (lf 3195139) (lf 3195139))) (node (node (lf 122606218043535) (lf 12080021544) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685058221) (lf 698136016963354636) (lf 12685058221) (lf 12685058221)) (node (lf 15369543845) (lf 90169483231246) (lf 15369543845) (lf 15369543845)) (node (lf 3342663) (lf 9003083072441500418116) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 11678277678) (lf 9463472261) (lf 9463472261)) (node (lf 7315234829) (lf 86867190284318) (lf 7315234829) (lf 7315234829)) (node (lf 15772246155) (lf 1062939682415673380) (lf 15772246155) (lf 15772246155)) (node (lf 7449927759) (lf 8781397859094644441110) (lf 7449927759) (lf 7449927759))) (node (node (lf 43432789811215) (lf 918841537910636588) (lf 43432789811215) (lf 43432789811215)) (node (lf 16308936883) (lf 5772001320) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151126) (lf 140754334679156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928259766) (lf 1044953867785797664) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5838921751) (lf 1134986279256391696) (lf 5838921751) (lf 5838921751)) (node (lf 466999) (lf 9298239976024551850036) (lf 466999) (lf 466999)) (node (lf 1585320401457348640) (lf 118756383326216) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195149) (lf 135251071254566) (lf 3195149) (lf 3195149))) (node (node (lf 303139) (lf 116559775957036) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 137998239006734) (lf 12953575583) (lf 12953575583)) (node (lf 15638257831) (lf 675621310113693716) (lf 15638257831) (lf 15638257831)) (node (lf 3359067) (lf 135254426697816) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764852231) (lf 639043) (lf 4764852231) (lf 4764852231)) (node (lf 3154436111) (lf 7822239229252087496734) (lf 3154436111) (lf 3154436111)) (node (lf 1062962225558880396) (lf 1062940781927301158) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192107241) (lf 134150485868566) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 711647915559436422) (lf 954870335466537012) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103916265447589) (lf 8855247897879028072492) (lf 103916265447589) (lf 103916265447589)) (node (lf 761939) (lf 1153002877594271752) (lf 761939) (lf 761939)) (node (lf 1693418338057388088) (lf 8707610890496253411364) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 5972959255) (lf 7822230214356251344912) (lf 5972959255) (lf 5972959255)) (node (lf 516157) (lf 9298113881832055013440) (lf 516157) (lf 516157)) (node (lf 1990885) (lf 747674506507845644) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 9002902921859335503928) (lf 3162407) (lf 3162407))) (node (node (lf 1026915284114751620) (lf 112162266251316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 565315) (lf 882790749048438804) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 140747420729364) (lf 7449976939) (lf 7449976939)) (node (lf 3211625) (lf 17181884534) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2751602697) (lf 16912449603) (lf 2751602697) (lf 2751602697)) (node (lf 1071961176664227982) (lf 864785690750451752) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089987672217763986) (lf 1044942876092203076) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 9224480056519836713138) (lf 972867685371379744) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 1135023667417153620) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633159703) (lf 819750795464851502) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 1044909887320227848) (lf 1663131) (lf 1663131)) (node (lf 9445872513899808129212) (lf 9076689887159191650340) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10330573028833030750216) (lf 9298239956233342550032) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 1466523) (lf 698136016694919176) (lf 1466523) (lf 1466523)) (node (lf 7047258181) (lf 17181016076) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 9076843020541638803512) (lf 3350935) (lf 3350935))) (node (node (lf 2751782949) (lf 12885540928) (lf 2751782949) (lf 2751782949)) (node (lf 15369674949) (lf 1098963531296833558) (lf 15369674949) (lf 15369674949)) (node (lf 68726792233005) (lf 129752305074196) (lf 68726792233005) (lf 68726792233005)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p34661 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbe23b1c1c104be07a406487630e8b1fc43a25153802200340a35151801a052217cc5ab00c207aa17ac2f906da0bd2831c07920c508960a78dd102de3a620a7c16d02f237520a5c14f0032052a10dc21b044a3a0410c8e9a844b08741128e7a843733fc67b821b19e5453e0e3804903b545368a68dd51d32055c712514da29a37440b28dbea29b05c40ac8e1e8d57044409446a78a2213642a546318d56157c353462d8c621574316514b8a2a1c2c2a74b5f8d161a3c5af51498e2a15428a3c59f03c5451604680b0a28719cc35251418ca619a20d3c37106d614cc0d3513f8a2a1c5289ec3c3078a07f289dc3c1064944e62ba8028a26f04440a451358ab6157432551338b2e116431847a18f4220143d4513182ee05ac6f6512f8efe1f92827c597209d1e5e3fe8797220d44b62d485ab1e6144ae088812ea25303d407d8d588d8b1b8c38b46c18d82159c36251278c4a1c4a815c18b20561402892c3bd20f544861f385110a2610122a9c1b9224115462a984e50aa1448e18188130ef31fe43bc51218356265288fc1ab037206dc53550b1837242c288ec5330a95446e0db81ab1315446604680b2a22f063c059447988f219fa88ac08d01bd444e16b8128a223072c1168028a21f1b2465250ed80b643b2886c5b90c91442e1de83d2a21316dc883c3e108193fae7f586d70daa3de27f5cf890db63faa882c3e100ca103a3f7c7e90fdd440e15d8388a2031b343658f70a1ff013c09550fd839217142bb50fb879e1c5287cc7890e6143de08c847e92c7171403581f892bf43dc4b1868912bd43de345868f12f543d604087578eae43ce3ff87328edf1fc43b750f18baa07a4877c7890fb91dae3fe876a9af703ec6bd50e9a1b243a404050ed87c21034875c0810f2e43a63fe8730901b203440787b0a1cf006400f80dea1cb329c871c6c9195543861158276a1bf123486ec8070f6b1fe43da50db9d761b2475c46798aee1b9433c8500a1b30f840e0875f0f2e07ac35b840ea1af16e42ed480389b21c6a393c8030e4e1f2c29e47f7900e1b74394c7290fed43561ef83f2a1a71ff43cb50d1a1a23a3c0ff8e80a1a3085c1058e7883a306fc0e850cf869e24e26e0c16702b605cc6e050cd8326248a865cc1917ce059c0a98b9700d22fea5c1d0cb1706054c5c050cb82ce056c5eb50c5872a1bb280ad0150cc21654379871320924312864c1c90b8a15dc00e81fa8ceb1b9433a50c589b21a8a80ac6610b2a1bcc31486270e2a1c4c1cd8513218a152c12384f309ea193c8249015207a1a9416c8388a18f3aec75986cf1d61431638a839b0c9e412480a903d04561a9417382508ceb19d428050c39ac203bc6ca50c18d3e1bf205cc111025502d605a800f017142fe28b83f908b942f60c283b10276065a85dc185076a031c0cc46958d361a542bb50b98d661c0a85bc3970bfe1bc23c3c7cf0fa21e1a0d2c18b034942d625f905d0e9d42ce0d58996a16306dc50246ff8a361bfa857c6351fb104ce37186fd0dfe19cc2ca8576825b04b4008813287bb071c021859d05ce07821edc3dd06d60f6a390c00b0e421c7a856c07720ed42ae29f90a98e0e429e80187c8a14b1f343a4c7f90e91428e0e4831303f542862c081d0a13f16fc0fd509d8b1e176a84dc5c70ce60c5c361509985860e2284bc2bb064d425684a8f631eca1b3c7b65095a12a3edc3698fc8a12b1b6c3688fbea127007c0a4509182220532847c3e7038e0144014508d8b2e11542024bd5845609425e9cbd517a614023c9c7c70f25422e3ff8756a11319cc361475d82260e22392c7250eb902660c78098a10f170c2e58278a0ff07240fd85bf0b9610ba3a5d07f0e95406e319827c8f57406c3d550858bca1922841c1c903f9420608b8146a0ff203c3e4507d8ada1a9283dc22b04f941e628b84a4a0ef171c209c3e9082541d6830853ea0e70fa42e58412a0e307242e581fc8e831fc43a0506f873a0f623d3c80f0f4d41b633986a2a0d7144c22e50698a2a0e84833c6e30dfd41963ff878ea0c7172c0fd47b7901e1eda395c72b0f55418680787caa0bf1edc40788008f7b1f443de505d8e521eea82dc7930f8e1d6a82cc51b08c5415e1cd9036a0ab1e3c3ff87dea0a7062c0c780dea0a31a2c1ca86eea09f1794314504d8b821922825c22b04f141262b3856d0c91411e2ad855d0c9141162969016a087170435f5041a006200281fc52d0c6a1c0a81ec39b07a540ee1be8280a073072c0e683889ff73fec1e650378456095a7fdcffb0e0d40d63af87fd0f1940ce21e8500a0631b8c1d186250e011dde36586c91d7d1cbe3978777060540be80f83cca05b036c0d3502b823206923bac8050ee940a61f583ed0a01409e05781d704b1409616a9020a0470aec810c22b073e0e2280fd00f0f0540763aa87898ffa1d7a328c0c70f11193e32785650ca11e2631c8d9a81cb02fc80340e381c6005c072472d8e5a1e223eac6350a5a1ad4381471d8e3a1f542ac501b8fda20523b4c7ed0ed140662988706a02f18d43835015877a1c52809c111005140460c581a6a01f2014401500d80ce037a805c7812013203c3a550078a5e061431a83b90e0e0664802c8170ea71f443a95003901e2032800c4e108e13ffe1cc83d29ffb0e7c1294ffb901a203c3c04ff98a4214fa2a1c43b08b515062a184dd0a81) (ReplayFast.packedGroup 6 0x1ece40287b2a337195c2ea5159a2b23c02839c07920e5465608a8500a31f0f7c1fa42fd838216ac17e517187420e228b5c6550e294226075808086470c8c00286d721111cde2ca87369a17342c0025167800a1b54844d0891e1145668ac80049a171b3c78547c39a1645ac3e151598db63baa3fcc1c122cd1f0e685915923351eee3dd87f90f854566780918f1dd646c468580050446456471980770222053417d8313062e3b6478581c10b5601640f587610ece1ffc3bf878f0fca00141118415232a3bdc22183df0afe45c28bdc5ab22f546ee0398412a37315fc2d2865b0ba946c67808d0b233646c4719918f1dd600142e78111085a1274027812f05d23c248db86c91e1546de18b86c0a33b19cc2cd919ca31f463c68551818b9246028d8d1591a15461e00286550cba196c8c38f04a34f001436b86d11e123c2c33991978b921af28cac005082a3bdc2bf85a70baa1b2432a865d0cb63c347848f051e0e46362ca85e50de6189a897c739225e17528b6c65d0ba9458628b84a68c0308fc2c184490c011dae3b582ac9e0707048d3477b8052033c89b41fd901e1dec1b440059e0607f4002806d1a1601dc719841b232900160fe8f03000a01a48db8e32a2b7108c77b40059e0607f48ad8d0b22c23b6477d85b7000a45b235cc39f05ed00160378d9f00a60824079917b0ebe1ff439880810d720014780517b838208248c6516da32e342a8b0cd0b00ea465a8add16100d238cc8ad8eeaa2c3342c8c78eeaa13f16342f2865f0c5535ae2d7846b220d07f60fe8d0b1e06107c6b550638392418a73ec1c9213d12b60208086895312a427384ac9ad73bec0fe8d0b1e0646c48db8e330bc23b6421384251e023bdc6b58087008246e46f14d6b8b6e01941f080851cfa05ac6f1811122da103c3cc87ff0f1e45ec6b5803722c23c2417486aaa2f7019407f8d9f04be45ec0a651b982d639f28dbc4271e02057c73e51b59bc6054c73e516d895e45b40a651b38b1e198c86b517b8b6e070417d831703da3c2c3b3917b230546c677584271e0205dc73e51af85f60532065c0cb0e8a1e6a8d6c58f235716ec2ed51a986fa09da8d3c1e9055e1dae3b5875ea34b0dbc13b516987760c941b683d283fb45a40fe42fd85fa07aa8d1c3170295467e174835c85af0b8416b83888c03177c300519985d204b28c5c591085545de2b4856b005143a618583888e3f0f8417f9155055615568bb879c88af115c228850083fb3c0c0fe8555233e15542bc85bf0bb6087c77590a31c6643a477b85830e3e3c12874c42123291dc602d91828aab46648c58554864319dc1c4431b86360c841c445558aaa3bec02d90e90ee1461e8428f068ee346642bc8770a1d316fc2dd8ed91e16461c35c90e8a3333c142c18ef70842461a0fecf03233207f23ebc7ff0fae1562401c6f310061a8a8d0c1c903f5466610f8eeb2332467e1048ed8a33b128417486a8a337378c0b38e7ca33316fc8519197a2b238ca8cac1631e0118f600f80b683fb3c0c0fe863d231716f42c68770a3030c540fd515f87be00cc1fa51098cbe16e432650f38cbe421231ecf0303fa3bec8798ed90c7a1ae48c3463d8b6e070402d910903d209741f0808121da1ccc39887ff0ffa1f5c86c8f0b0b76462c2b686710ab218f4783865f0c99442602d83e10ece1d7c3bf87fd0f3e1cc42078081099e1ae478050f38b1a16fc3b8c71f0bb51cee8b186268e6f19cc37986a28e3f199478641fd9e0616d40fe46c384660e222f1d0f30f1d16d62de84128b6707042da82ff03d507f67828f031df60f8402d91870d72020439c87370efe1f1c3cf876503fa0bec1558ed90b663bac18a83131e16455471945b39e0616cc0b08e328bbb19cc35e45b380b61ae404087370f8e1d940fe82fb05563b6439c877f0f3e0f848c88f0b0b661acc20742ab838216dc0f541fd80b61ae404087390efe1e7c1f0807d03fa38cc8aa918083fb1cdc3e387710e661ffc3c787310ffa07f477582ab0bba3b642f0c5bf21450aae39b87c70eca1ce43bf879f0e661ffc38f87d707c230cc2dd91911db21b0c0a681c10b6e4424338801f021a156420781e90016177c2f085e30a4e097412f8d9f08e203843d4810b100a026c39d808a83fb0f843608f0b0b66436476c91950b7e07240fe825d055e0aac2fd915f07e63bda8cac3cb1cf9464619186c08d7300cc8c845dd9e1616dc0e083e10e661ce439b87ff0efe1f1c3eb879f0eca103c0f581e90d7209742ac85dd0bbe3c1c8c9c5b90ca546462108ef6a31f05cc73e518d84be07a28c5c1c10b6e07ac17d86c2a31309740735187a2d63c028c2c0470171460e1f085b3095e103a8c0c6c11e1545fe24e812aa2fb41943cc517b8efe1e7a8bcc49f05d204ba8bbc7c70ec945d6278845a8fe307040f587f103d20bec785825d22e71704821856d0c9545c601983f2a2df170436387638ada194a003d0d30fb9001603a8ed900ee3bec2db806f1b3e000c0008005000e097c3b181e903221d9c3bf879f081e12bc0a5916d862e3c2a8b5c1751cf945a607e8e7ca2cf09840f451658c52458e2b686a2a2c30f7c2c3848507e9457e685842102f23c028aec6f70711456e0ae8e7ca2b3056c73e47f185fe1fc28abc6db0daa3bac1748f08a2ab16cc25c840e865b1f1c39b432b86560dd419647f18382)) (q (ReplayFast.packedGroup 6 0x1874334477b82221dea76ec2730fb13b6676c84b11db938be2588e2ea19b091c2f48e30a1830eec1ea50bb896a14f439187ca8197017c3fe8263019542e615d82eea14317240fc509b858611e2846c2330aed29be0c984b914dd42062508404a0e315943134e31811e08da685cd0b1c6140c682390d6a05b16e487950158b1a176a363d0490d8d3c362cb840486170c2c0a64f0b85d2128a784c3bd07ad3c1e2e184129e0b14442524f018a26116a77fc12502393bee2c3918e9def097c0f44eef89e2153a775c3bf03413b7625c8f129db338d42578e3695fb2c440a08afc9daf16ec2ee4e33858204723edc7db1dde082c76b4de38a2e129427b845c9b3f144c22e8d6b89e2152a685c4b109663bfa0d1c533034530de21e8098986330bc6188500986b1d0c2bf803b0fbe41948c7480f8b52441a402c05d04be16ac0f447438afe17522aac55505551cfe1e08326813f027c39f87429007412485547ff8e220f6a3f6c3c30fd314cc80847db8442081c76e47d98b8a07e23afc59510050be603a82f8819b16ac066457b8af61d7a3e8c5e520291f3e02a917a8c03196430047c787c245523e2c11322251f0636491008f7f06fc850414f82e6053a3d6c6e321811e9629490b8833306140cc41d5837e07520e9c1bf03a50fc61ef83f087ef0f7c1fb419b830a066a0cbc185032d06560c2819483db07040f6440f87c2103a0f4c1c103d11e2e1e2902c88170f84205408b8f16022a3d1c7d10f9d1e763e887ac8eff1f443d2400b8efe002a39cc77f0e711df63e3879c8ee71fb43d14723900a1c8a1b4c80506d1043e402810e8e7b203c39e42b98fd20ae239fc7ff0e7d15663ed85588e8f1f642ac44e38f8a138a39ec7bf09c51c8e3e084e286d31df41b442b98ee60ae2087c747021d022e39e808a80171c8c0054c338de616548b249638ada18a23fec05f1ad50aae03282aa8fcb072489e47bb838e451a3cdc1c912c511e637284788f1f0fb487b46ff8dc61bfa3b3c52f21751d161de903c8e030f9c846411d831a047233fc6e50cfd08de0e5823683f307240fc41f7839207da220c3eb0881078e0e381e283c3071c0f041dd838e07720efc1c703bd07d60e481f4880b0f9c20245f18dce17c237ec6e30df91bee37186fa8df31b8c37c42c7839a0b1a23fc3ed08fd076e0e381da8347062c0d141a9831606a20d0c18b03411786371870084b701d42f041fb80f241c20f5c51b2061001e1be8377064d00160028efb000e019476c81c900be367c3e181eb00d230d461b825b03f63bac18981f501ae09bc134908107121c7e1ac839906b507ee0f580051df6001c03281fb1db1120e014856903f10be60e4814b01ae07d212dc0051df6001c0328ed90f8607ac03480870022053418981fb1dd500163e18005083a3c02002c1eb000a1b6c36786d51dd63c2c84d8f0884ab0b741c441eb800a07ac77587c31c6609540318efb083a120a12ac1eb0e3d083e12a836f04b507ae0f587c3041e3c047198063083a3bea0f5c7c3041e07ac780420f8f86083c3f88d0a841f38cc76c8061000e00142d581c10f86106477b857f041e082c06682f91e0e1d9c2e1877f0f35083e7198ed900c2001c1078f0105f60bfc78585c722cd1cde0368412841f0184107471f841e45621f9c24f07110c8e07a90cc85fb007c058420f8f8607ae20e8006819b082c3a24007800e00140f58eeb019a3c04367878e819b001c0f58eeb041e378c87780051df616a41f087c306463c2c3648f0d1e12108c77b803b019a3b64105874521b23c1c3fe878d0fba0fcc17e85d508863c1432a918c87eb179431340cd800e07ac77587c300d23bec0e480cc864707ac77591b7000d07ae0038135000a3bec2d487c318661b6c3688351067e3c0487784231dee07ec76c81eb05560fd46f141fb86460012003ce33236a38cc77d8005000e3b64105871f1e1607ec2bc857d0afe43bc7848ef71e02128433991570d5107ee77d800504161c7c78585a907c21d1478385c10f761dfc3b382ab027e103c3ce87c70fc61f92003c7c3000a001c77587f11e161b243678f091e02127c8cc4007800a3bec2d486db1e0207ec00390ef000a1b5c368875f1e123c2c7868f05093e1cda0fdd1a703f63baa811c3c120450abe3b782ae84e301ac0e489630b8a09ac138915a83f71f0c3f88f0b00d6072477d83e122aa38cc066c31303f607d42e280cd1e0d1fc603591808fcb00142d4820b0e8a175478386550b821fc43dd86578efe1d9a17ec20b22d9083e3e18041000a01a408891791e121b247858317212107ae87780050b521b5c368820f1e123c2c786849f0ce61cdc78281eb1c660bf43b3877f0fca175432b90ab1e0d07ae87787c3000a16a4034811103d642ac3fe8f070fba466a3afc22122d90c8e3688f0b0b920c8a0f5c1c10ebe46bc0f55187887a11828adc1fb21e30c241c450ef8f8600142bf915aa157170435e47bb800a16a43cdc7e5230d1d160e087448f1f46dc785474584c2196c8784489a1de1752066c25d0f86052c0a681910022021c07480d71b3e35ac235879b0e8a0332241c6db1e01103629190aa87eb00ec1f087610ece1ffc3bf878f0f3e0fcc1fa840f081a12242418527086e138c3dd84bea37f021c00780e0a30f461c2ea51bd83920c542e481f6a30307248c051b18f96) (q (ReplayFast.packedGroup 6 0x118407c823f00fa0dc41c1825702162512004cbb300562e442c282150012016c8fb4009805608542c280350eb21d0407c823f23ee00240508c81082e322a5c8c23f06e20e0c12b818d031e001484784ed09fe118c5c85307831e062c13980e6a60b1f9c3c990d4972332044dd476da1161db25c4cb9100a201145c44b919722010c61647eb8efa1faa8a9c31322a530ae0c6818b02da05546158bef0626051a96fc52525bd4c0e080890aa5ff16fc0fc52fd847e11244dd44838392120a5e9cbd304c6097c6314bd389fe13d427684fb178609845e952fb831e062c0735189831a063c8c44c5f83fe00125d9cbb306e20e0c12b818d031e317c11e823f23122e9287cc18f0316039c829825d01d243e28c4c1df038e15840144c5f86e20e0c12b8c5e991f0eac1e64c81a5fa2eb262fc18d031e20e441e8028987f2f442128c3b987607fc10a8b8c9877309c1048b8897a32f4410b820b184d2f4661d81ff18b52ece0c6818f17662f4401481c7187e08ec1b8838304ae20e25e8c3710706095c97d8c5f1766063c0c583e707d2320464780370b6e01948c48c3f0476162c0ff81d117a21d528c4c56103bd2f463c48ef703d246245e852fb831a063c0e480290ac24bec5d992ff03be30fa97fc23b10794bee97f92faa60345e43df52ff89da13fc1f38463047a22fc5d683e725fb112463d52fb8ac24bec11f883ca5f7077c5d252f9827a06523d6c51907421eb297bc5cb00f247a297ac2e703b94bce30486150aed4bc62cb859509454bbe118827ca5db0f9c1f5845a8c27141c22646078c26181c2bb52eb8d2e1a742bb52e98a464a4c853853ca5cf159c2ad86a88b6b10cc2da842aa5cb0f0c0a281a0a5c706cc05f819925c31d2c2a052df83324b763a5853ca5b7156c2b2862f0cd14b662f38440a56b11dc264848e84ff0ee495a427b84fe0ddc13d50b78a0e42da96bc50724ae42da96ac61908b54a3e295928ea5a7001c13c52618e0a48ac1a19260a5a31acc95452c18a2a4b02967c59d03bd4b362849050a5970e7483352c9873a1c3c1ec52b98a620ee435d92b8a58f01c40fa52a7a54e201a80cc3b920314b161c981cf068e0b4a961c59903bd4b063879066a57f143c37852bd873248a295dc6dd24561c1295cc141256f1c2495ad0050335406e05d901aa56701d40fa52b18b320772957c1dd0b3a16642f052ad8a1e42da167c365059d4aae1b282d0889b10dc22652a988ee131c25f52a78f6a123a952c1ef22754a8e30b92a18c1615da94fc3ad24df14a4937529d8d664a6e1d68704a53316543135297a42212fa94ac7a30ff54a4e291921ea5231ad436e480d88ee131c359848f101a1c12947c3b924dd49ce1d19272a51b144c2a5528781524a1a945d003202f14bc1dc9016a51318dc3835287814600a2942c4f108c14a0e298921ea42b143436e92150ddd4a0627b8460a4ff02b4085527d8ba61b7a180c1e5060149ce28a9272a4f717140fb527980e209f293bc47b023949d60f780d504ed49ce3859258a4e31c2c2a8526f8d661c12936c80120a149ae29780c7033549a612892678b320782932c8070ddd498e1cd9228a4c31a3c36e525f886e11c292ecd6b08c1496e0388028a413157c90452598c36419a92bc80b24ab1e8c29c52538d6a48b490f52518c3a493e0568256a49b1434828524b85d218c2363c5c10d8d49261ce9228a4370f1490d524789961502922c3b90e0a490e8028198a48310dc91d523f8c821c1a91ed00f20a148c69188a1c95272b0c3208a92a4771c1c3d58470a4730bdc91bc37d04a548d628686890ddd48ce35a8ff6a46319044eb522fa0821bba916c6dd24571ca44095229877a0f62913c3bd04f9125e24b8500a44b1aec38252238d6a04fc18152218a5a487e1d986b50e09487627784a2a437035c3f4521981ae09f290bc5bf03ed48563948806a42717fc51952118f7a205a3bfc77f1015483e2ce81dca41b201c39486e0a417110428052098ada189a903c3bb06a63ffa24fc49f0c61481602681daa40704d43568328a403164c0ee51ff818e2a4a8fec59323f7010c0ef501380de404a8fcc5b703d145c635486a3057645c28fbc03501f243d28fac2e5025947ce2c985da9df7122c77d44e388e21cac2714edd80e23b728f8c765065a02028e7c04d239d18f631e8130a3df08e408480b4a3db19dc16351eb8b26435a8f4c59f00a245528f3c1f920464682851c07521454796026859d05da07828f1c581006947862cf80510809477e2d4803123bb160489751db846e0e228ecc56d0aba1aa28ebc5810b4a196c8bc8034a11300b402a9088a25f44bc04051d58afe47428e9c05122ad47468c790d50a1611dc226877309c51fe62d887f8a39f164c8e6c2e503c1472e2c590d4a39310ec2f851c785760ca287cc08121f207a28e2c07522ad470e187835aa383172c0fc424985be09228dad0d520aa175201ac035047607428d7c59d03c1469e15d83c10651466e1cf9036a33302b422f518d808601ac8ab517b8b26077a8bcd08b0fbe17528b6c511094a459e277854aa2cb017412f85ab1e05092612481daa2b7162c0e89159a0b6463a8abc5bf0b2645568d081f903c2408c0ef51478b3e078289ec39b07a6444e1bb8256a203167c0ef50f780d2021a877c04303b5119684581d288bf117c2748464a1b3) (ReplayFast.packedGroup 6 0x2e6e0048b9b17f603543ad8b7d12112fee5cd8bd180fa4c4a5e2c57f21a92e6e03e8b9a976711ac8764bada0ea1bc25cdcb7d020a31fa5becc9d00f6443c0da8b9280f740b40da8b9300f62df410f8c7496fb06d45cd8b89172601ec0048bad00f22f140388bb308d62df25e2c21f18dd2ece10f8bc496fb2e6c5c48009036a2e4c03d8bad00e21d6c082891680f701ec0da8b93205a2df4945407b80f606d45cd8b891726002403a807700de40b498b8bd1176608246294bd184122f0a5d9c00900de0de403a838304ee1d6c2358bd30202254203dcb9b171200240da838306f2062c5d985bd0b7e16e403d827926192eb61048bac97672e6c5c48009001a45ec2c681e1003a06d45c9837906fe2ecc1948bd10bb619946344bd187060de403881f7205a09f25d9c1c70b1a0dfc27d82e70cfe4a842ed4b8980922e225cdc1b5187616fc5d98b9f17352ece0da8c3b042a16fc6258b9f8b1a4c3a5bec38306f246f493c918081db2df40768b8481ef013c65240f181e203dc5cf41b5836a01ac5d98c55040e31c25c4c599049a077a0dacbff17f60de45d9837107a613d4276837f001200fc86587591712021c0da854b084e2f448d086bd065106d68e081b517f930365e5846b194106d642a81b510e52ffe03480a097fb062c4194bfb97f630240358bb30012432c9854bfb9766081c6064bf398b230e25f7d05315fb03fc0044a6f88d629ba132c26508d62bf45284bb387060de427684fb17664624033806b00da01a413b8bf117762fd410581ff04be2fec5f7902d239e0f745fe842517ae2ffc255846b17e62c3e2458b0ea3132ecc8ef50cb849a46225d9cbb31967003401f800898b332cc1028c589767432c996930900d62eca984d32d2196021c00480ff26122ece5e884271766317c99553098eb20e0c1bc81f904fa001410b9308a65b432c9969177039230fa996c06b000a07fc62a50cb8b3207840ef824d0012019c1bc838300d609dc3ad82e5219640b45e980831219432e004806b1952432c0a9820b17b94cae62c815917b94ca61c18371031e02cc05a804904a54c9e02380b0a64b06340c781c900f200a287ac58b007a43d40e8532389fe13b40c780b50162012c22d532180ea0c4c0fa531f8a62066298ec00d01cd4c6e03880e6a63332843fc8c5498d30824634414182821aec60053178412318a98ac76720160f32989c18b261b042c07151c1831a063c042802922ff21440dd886ea27301e48e04bcf979e082c5e1510f84463262785c223183132a660c820b181132960c6917e98b708241118c5a98ff1d6c4844c4f8a624a0c80290bc8edb1db41564bad843e313a3b5c2610ed61fe23adc75b001203f407d80f516fa019c5cf475b80122e8c07780f9177a019c5c24009801231fc984875b194a07240c6818f175a010c0148837044231c48c083dd221e32a25d6cbad194a31fc76e8bcb01de1d6c1c1837104a24c4c002821722723c2a63fd30d0eb632940e48383031a0dc40c79315193231fc1f48029008609440028217133531fe9868c9919421d6c65281c9175a4c541c1818d06e2063c0c58c8b18fe2f2c06f8c15010a1d6401491a10ac220dc41e8833044209440d68c7103c20d4c42a531584724c4c8c4c04323114c4e5d6931184760012986c38306f232942df875b03f209f400484ed0392063427a818f0316037c04284270052152c986858d06e20de41ec930f8cca176a986c18b106621cc42a81b5182931de63b8c22a617301c1098c0ca21317948845177831a063c1f38045005144e60428908a11f0e0c1bc9176994b31543ad818d09da13ec0c79139041607fc1038c99000a31c40e3908f0086473c1ee802918f62f8c65284ab0916219a89cc75b031a063c89c81c70086478e41b8028a2732eb41c1837104a2001411d899a9e1706340c788a1114600a23adc38306f2063c0c591e31726322c89c930b19421d6c13c8c5501ce09840828bcb08d625423adc75b193216fc985838306f207e4785827c97ef096c8c08bf70f8e32a2985c0090eb64c268168c98a6072fd40aa8be0a3c71d6c64c800923c6199465751e3a3c6172c80a8008a5f7094431651e39726478c945c20918a9478e5d6913923c60024816802d18aa016404087310f121fe465051e38eb632625d3cba718c6314c63f8bc2a2ef09e497d4bab805a00cc5d550eb8b7e176a63bc3cb18ed41f683e8628a1133fe494587c8974b00c40168ba48ee3016c87587708eb72eb42e7818d031e1d6c847842d172645dc3adcb932272088c00291e323ae1d6c196908919414bf663c90fd185947de2b6862ea2ef0fa48bb815523bf02845fb5177831a063c0e38029009a2f8a844c02d2112020402c805701422fc49838bbaa27303e45d650fd80b6477a785c10b20a5320603280cc98ff022407780cb88d6032a636c6610b824212628c21723c530462f290fc9767063427684fb02563c2c0944b9183ae09425c4c18d031e15cc89c4759831a063c8bb47418aca18ba050c18d03160522004cc9d06e20e0c12b8bb300122e4c5d6823f008a01040508b8917be30444cd81ff0426085c0a98c5118da31fc12d8bf2814313b427f804508c64bf2004cbad001203e411f807d17660dc41c182570142320464c80510cba088c00291e30eb21dbc156825d25f64c0a050c4ff09da)))) (q (q (ReplayFast.packedGroup 6 0x2f5e1ce92c08f7701443dd4bd38a0e14fa5e8c3b90e092f2e29492249793148c29e4bc380ce09ea5e0d0b5032d2ef61bb8bbb86d6094a5dcc52b027a065a5dac5250a7e10343e486332012449405d819897671c348374bb18a661c442a74bab8a7a429c3824ba984f209f4046925a88ab0e4491a43658c4a1bfa183c44f08aa1402182c30706ca0c123f2c7e5034918f6023863c974f044c8f64ba58b32092c0ef404f809e42025d1c03d0b16463a5d0c06921212bf603585c923d124f649e82230412369249eccc50416332202bc18d031e015a39dc5950e7512260d7891c81e303c45d180eb177907a624481e88f9f01bc07342af895e2afa001c003055e2e4a39ac06715f90abe1578b7d010632cc0c6818f106a478a157c735001232cc1578c9c8e6b32cc5be8c9d00d6019c03487cf0eb60abe88b873508b20abc00247cf86f20e0c13b818b126a248c49e813d17e2097c5dd42af831e02c411c911708862df463d858b055d1f0e05686268f7f04ec5f64735831e093405842af807a0aba234c58d21d5060e01e858b03a1032e30e80b28007000c3df8c8a814343d400240038196000c0c680a1005a00bc0c18bab174a2e8421091cf17622ea439a813105da11a239ac00303060284016802f17422eac2108bb1174a473c5d484a108d31b645da4183814200c40028b89193902865d3873500b6032c5be87c303060284040873121a62f2c3fe8ca0830732745c481c9013606340c7818b00e2445401480e907ce016c5be80810e62434c39990650306328463d80050b5e472c2c590ed081e10dc23491d08f87016c1c18379031609e43e780e301d21f0a3e7cbcb0f9e31525d3c0030b722eca39acc9d000640b402d8b7d0eb602043988789193a000c2c68bd10e6a16fc5d385af0bb6199465e4ba7981a43b25cdc07d02151cd62038ba717a647e2157d0d520b60742065c00d00060e0c1bc8b9b0b7e2ee40658c9d00061efc5cd800d16fa063c0c5905301ce03a412e8bc10cca19540158c9300b62f0c0408c77055e1cd25e1c05b001a0024023802b04b62f0c39890d317ed2f0e040805b26052f062df901519392ee60018b9b0b7e2ece8798c9c97372e6c3df8c9d00062df4816800d18a600ac631908f0b5e2f0c0798bb2973732740018b7d205a0794015800d211e2f2c3e7c05903ca03cc3e1c0810e621e2498c47bf800616f464e8b9f195d0cb63328c32819b048c48740cb84fa07e202bc1c7009200a2001cc99173601f464e818f000600ac01980310199000e0018b9b00ae032c19683e9264a012c63d40cb96fa014c03c80ca80af000c5be80570f7e014c065c073019631523dfc057065b315402c8b7d0b5643e4065cbcb01e647c43e7405780060fa45cd8079264a011c02b80e901e6032c8298bb881971efc1f49325009201e42bf8b7d19420cb42d2865b0fbe30d484580ca8f7f01e498380a181e62f2a02bcb7d00060fa49928b9b008e01242bf805700f201f464e80a10e6641948458bdf065a4c1c00291ef0f7d02861f49325008e01242bf805700f202040509307065b46e465040a180aa2f2a02bc00d0fbe1f8c832908b065a463c0408057019602845eb40cb978e30aa001cb9b00fa327400180cb005600cc018802f0f86116421647c3831e02dc1268c2d17b6165c202849d086103365fe80b7049a1f0a065c07d16fa32740c78bc9019603a405980b117be08e41268795019a1f0a065cbc901362df464e818f1916016c040873320ca422c5ef80b704721efc5e080ca97bf110c5fa4bc9993a17945be800d008e2f845ef844301562f248328bf5978a2ff25f0c049008e012c006809b16fa13fc27a84ed09f608e40548bc920ca422c3df8c31185a2f0407e8c0697932f240c6818b0e660204079905302922ee40aa8bba9793063c0c5805b00b201546298bc904e603725efc049008e012c04d8b7d031602d40748bdf0e66020402d805900ae2f846298bf502da454c6374bdf96fa32748458bfb17be4bf461686550b02074c31582cd0b2a32125fdd08b20ca2df42bf918f17822f846178bc78246074a5e0cb7d0306016c2d4808121da1cc48698bff081d033639287be80072e6c00180e9191632842d48b7d193a196c0668bfd222e02d4015804b009208e46168581260103362d4805b01362df40c1803323721f7c3ee906521a6441c207846908ce4752001cb9b16fa06340c580cd0392000c5e08c910b4a196c5e391b90afe1f7c3f19065065a463c040848100a6015c5fa8147062631bc0b6918517c12f1e5be8c9d031a063c63c83e7009600a45fd805323b92f0604d8b7d193a060c0c7805b0b5243b404087330e620cb4832908b21a61f8c2078bc1184e2ffc6418bc708b21efc11c80b697ff149c2bf8bff21a9309e293809b0306012c0248c83188215fc8e58bff886e47425e0cb7d193a196c8dc90fd0196012c02492fc81972ff40c780b7049a0012001c1c9193a06340c7802b000600cc0188bc717f6032c5e0807100520f9c63d4bfb89fe13d427684fb031e30c45fd8c78978f063c6418bfb18812f060c78bc717822fee22c8765849a02da066cbfb1736328402c8b7d193a063c32d87f9019a1dac3b2857f04720cb4040802b016e2ff622c8c7a97f72e6c5be8c9d18a6318c32d90fd1712309a5e8c00907060de4038827917a1) (ReplayFast.packedGroup 6 0x32a2879c2f10b3243ca9a5c39724694d2640b8708a68f40941c44c07817a301a63cc3b918f14d16020812aa683146c30c85e0a673205c3a98bb8a66f01bc0a3533580ce021a984c04b22894bf61df9010a57f145c22d4fff877e3ffa93dc4f909d612925e0c52b178148ee38c906698df31bc55882a716c1475e995803f257d432687b932b00d60cba785c5d70cd1199e296923a8c07019c035827683e707cc99b42db86fa0b6c12941f7869e0d4455841f3935a07cc0fb8603077a08ac6a8860f0c4217cc931870d06a61b8c5be902114c20afc33390d721924342333c1f303ee180c1de822b1aa217cc5be86e3190a498c386835301d209e4892866700e24cac9a34d518dc60e7c63a825309da0b9c2f0460383e6180c5488d510e1a4c926a8c60303ee0d4c1cf83d9077e4ce2301c60314d529861cf82d52669180e3018bb303e5180e0fb81f306ee0f3c301861b14d5180e1cf86030df507de3a281f694a715a42b786488ccf08ac2df906f073e435c81681d904a50ebe1df83d683ef0e7c97e81f714820a3452941f783ee0ebc9038a60875f07cc1cf870d07aa0eec580828d154907de0f982fb076207dc54881990a621d4c40b83af0e1a186c35a87090c6619aa0fbc2fb1aa207cc0fb927b0b7e29ac386861b0ccd2d5e2dd93090d7d29ae14682a7164507ce8eb81f31e160ef41e28a6b07822d0c35a8b57180d4cf610f822304123c8a997c17f0e9d4c5e3208d9aa5c71ad47c551ed8d66301a785d33703e60eec1df9339051a2c046278a529aa335448f6833d1d2d354698b931325c532a623b8bc083e7475c0f98a048c8b354410b8d1883e74d2499e835319524cbc11580e90c8a07cc2df9341267201fc5c293448c8b0e7c997933d07b20d4c65481c904564684837801d00d626b438986450cc63c2c5c25349a65e32a499e818b06a608ac07489ad267e07cc2df9341268f01fc9a2cb8719fe408410b82d519e54d061cf932b26814cfe8518cc9034132a61cf83d9267e4cbc115827720960e7c07487130cc2198c8cd8253222a071c00e8645195226b2944c3b925114d0e694820b1aa14d065c88086a67f4cf4997818b20960e7c1ec87130456198460b8c74a67b1d14997533b85760c9299cca41189e2a920bfc74902fd4cde8eb8a04a66b09141c4533399ea07fc67940cb81960942998c1a500de4042997c9d5051a26b2996c07f19f54cae01f8086a64b0a541468ad2a63301a40a3531794824c4e35a8c06a61f0df4128530d8d460bda971d2e314a529865308b00a51711fc2804a61969e4c1c530420da51608641068e78a51733d41008cf2875f2a445698aa514820ebc945530b876e49ba984c55f0bb52dbe3208b6ea5c7079c97151bf80ce46fa983c3b525154c0e034814ca6031de41825289845609dc82580bb0c664a2498f52fd877e0f4a97cc06b21414bd613e82770b8a4b0603591a08c8b30e43228647258230ba971c33d1d114b0637290b4a57f005c05952a180820bd2945c63703324a268029018a50b14a46135279878a408261cc6171871496e09d8302a48b14c485e523f827e1aec1825225857a0444177521587221bba612c6c51849181611583a10c361784301c2e704a5155e30285570c0531061cf8c4105dd480e30e820e8dff186437f51f98c3a094a8f7c52d247d47b654880bd1481478e1d58c7898c7318c40c51df97a2480c0cb51dd839a432a8ebc2a31359406e80c901b263d47562729284a3a31b9c1178388833314c40cc51cb831a0af4810510181b644023bfc68909aa4852226d2ad0efe11322d0c6150b412d5e05f8b569b27364c9638e88a383075c88c51bd865246e603a81f8a3131a8c1794c838a2e320a8c2c3f908bd113628785ff0899459601180dea2a71794129511786fa0dbc1c18ef6a21f0df41b782f0a203036401450fd834a40ac0a650f9846641ba87ac2bf0cfd43ce17882f3009a077a578c5f915e143b62878a10a1970af401450b5873e408481c82bf0aed2f0e0358bc2a11f1a0417b508d8e6e0034022841308614206151829d150541be13c8cc904f9409621d843d046d3fae27684ff2646118277dc04b08653bde81c908d07110e9e1d583a714c13696024917a999301c48d04cc5857e0e2265ec3e707d210a20ccc0bd033132ce1c49039045e15da63ac39f18e932be0ec820e994b0694808806f01c1328602584049933007c0a64c938d463b5239bc4330e6e10a2648c06b03e93216115839f000640941284c8387f2116a63cc0bf0a5e066263bc1d7041d31d61298c7185aa0e22637c2a305522b4a226c09d089931a611791c898c71cb41e64c5987860e2262ac4f708b5314e2fb92be989708ac7fe45a187f61682620c37d04b130e61cf81d9186308ac1294c2f8c8a191c2bb4c2d8a424b8a615c20b22c9309e1db9288891306ac2444bef80e22fba606c52b25f1301e29892448617085c8eb4189843a43f20c3c1170615017602e8ef6821f061c087408b8312022a15cc1c505712f462988bd097970ecc5e54bff807a472a5fec06523f12fee2ce92f497ef00ec77d4bf580d244da5f8c59303c109260248248900b082c40247c780c61f1a5f0c3bf0fd1190e23586590b5e098c2ef8642974f3fac36486d10d9e3dda3c5c18b0f150b7616e8ba6809f166c0274bdf87d24c925edc0512201)) (q (ReplayFast.packedGroup 6 0x41baa27c535289d3bfe23d8efea8b7141c48a543b857e50eaa0fc215000931660c58c58a0ab186c9cd45b184c216c2492c1cb04a5248ea0f8923054624924a1c5090a0a23fa491c94312452f162f980028e871d0c82a8bc4a8b308f411d8d78a2c716548b1862ea8af163c2c982f0a8ab016413082090b6316c47815453a3c20bc2a28c5070a0a2832a27c4890a6a154c483544d8d6a27d216dc39f05b5512e1d092eb0bc1509e1bb81a49757148c5d540fb81f6509a68dd33d2896082c1108d1aa8974cf469082071a61512628d845a9a3f0af468f51f78abe47da68fc381057e4a2a686d4491a3e07fc6865449842a082476d5447815600a277fc2bd1dfd511609284aaa887158c2b8862ea88316648fd47418ab61d02a1fc0f319f550f62848507142924964928297283d50ee34c8478a5e3049c0434499a5e218ba24bc499092d50e62cb8668a86f0bd4179839f03bd32ce1cf8cb2a86b14242828a26a4730e7c91c5433835e06ec4c554319d7e16a47564ca18b2e3282a0ec2bd05ed28ee02082f6867350741a68339147550be1c78391138d50b61b582ee81d736546b080eb19f54b7629292dd032d31c616f8c70a85714d40dd90b1122550a62cd86a2a84f358407c8cfaa84b0df41b782f6946b01bc038933a92870a7451a49339266250a865d03921960e229a6c26304be3a4a56cc0f31a7d250e56c8943269a29fa56ccad915120a644a74933a83624caa11c5670ab61a8aa10d42328420a441518a36a847249c495828b12455086527828d147940be22a8391205d507e51e8a49053224aaa0eca3d067a29729a6c283050e24e28c4c535223e06bc0dd892a948f291c51b82851469291e1458297148d25069a69188926b1e8c2a049339266250414b8934a8370a7414882a314f9506626b86de9933005c64c4933850a0a2c4994943851a0a0c4a14303a006402411583c10605505e2b985610d514e460d69390a71b4e34828541597b64ac48a7845ea827146434a86fca8234104378540f87120c2413b540d839e3bcaa05cc0d099e4cbe09e932e8e9f0ec43a74b758b3a1a9259bcb3716ea2cf259bc68b166d5026037814883c716640f147bb8f76078c2cc845a81bb037499b4b2b86920d3c5954d5b998635d40b78d5a81f703f407d8cc2a6bf019c9af80dea6c3003c9b05407801e003406f42c783c200642af82c6a77f4ecc98153678086021a06ec01f0032037257bc52d01822bda920c52d0c6a4902942c4cf250a1acc2e9922ba4561b7a637c603010d29ae637936724c629aa384c3b30e1106661db8198a7330f049df520fa41e4ac48a787bb240a4e6259bc689166d4ce690792b10df52d9e2fc8b66a56b0e4437846798b8e19e292fc1232569491692f92448e9f1d3c3bc8b64a4bf1d3c3bc86b516c9496e287905096cf1a2c3764b65856a0ccc92d4af78c82497a3b1c5670ec52bd61dc933924dd2bc65788b6715ee17ec5bd4af195ea17dc5784af596ca2bd21b2c3a306c950161d18388a807145c280845109552dd63478b74a80319dc35253ff874618949d881eaa7230ee49c853fd85860c9a9fdc3c120953fee1d68ffaa7f311f433f53f7878a15ac2b8864926f14fd66d880f31a954fce6bf80f91a954fc62b585710c914fbe00f801101654fb6804900306054fae38992628e1314a438453e98246288a9f3c39518a52dbe5b78b2327cb18d45894b6f8c6e2dba9f1c03f0165448e09f9122a7c30efc9efc39b07b14f761d693d2a7b71e049ecd00324dd4f5e2de8576a7ab0efc5d953d386860f329e8c36f07a5448e1d986bb22462f2a83ec59520f94f3e2cc93c0a79b07bc13b53cb85820e229e4c6330f494f1e1159037278b094c9e1c04917e14f0602181e0a77f402480191df06fa0c0a9dec58f0bb6159c352501b8b26083a664c5bf19910c0e1dc901a85a30ad440888130eea1de439482d10606056436e53bb8ab61a929dcc117058d4ede0289146a76b163c35253b38022006404353b184ae094c992c049235d29ae9928a6b15214ebe010801301654eb69a08718a757012402382eea7530f141e953a7877a2eca9d2c00d02554e8e1d090f30bc14e8613e827900e244527c5c6c11f154e7e011801501614e7629883b9032d4e6e1d0869f26ff14642f0531f87724c7a0f9d37f03e54e6628b846309ee12aa9cbc04508bd4e569bb804305dd48362e9920d24694e4e2c786a30ace176a9c8c3cd201649129c7c3992215483626a868924192d962ff8b64a71b137c25f538b8b26163c17a538980d639f29c3cbdb08bd4e1631980bb04f54e0e1fc84aaa7030fe483c537f853226b29bec29915614dee03a827aa6f3072c0e48278a48740641dc853124854dde177934d03bd4dd62cc86288e131aec38446c38dce1b0a9b9c26922754dc62c685db26df15943144145828a050c014536da6ca01d413b4cc58dca33129b5c04700920bd29b4c6b513ed4d9e9b38a8305422b4a9b3c299054e2bd29b2c27d04ee4d8e2e291a099e733fc67a820519e54d8600680e083e707cc4e1535f801e021a9aed32b007e005c0584b7189aa2dc29adc6830e394d6690884baa6af1d3c9aac74902f94d4e2ae86a2a6a314a435d8bcb099211dc09f9296a3bf14c41dc91dea69f200491a51dfa012400c8ef534d85de16741794c5985763162654c52b0992) (q (ReplayFast.packedGroup 6 0xac602180ff22310ab607f932a800331f415685930562000408f94bf038e0c8ca59927b16ea31cc0b6842717290c8e08f86e70dca13ac37184f90956329c245857b159a22c42fb85770bae2b2a156c2b10002047ca5f84eb0dc613e4156859d0956326c2d48ca709162b3455b85f718690ab664d85a90562000437286e30cba0ab2158c001297e1b9c37286e3193e16643138655298a326c2d482ad986a120424586a3194d00065f291e509f213ac1e584a309020134a5f81c7194e161c0008c9b0b26473c5f88aa9193e0ab42248baf05622e5402d803322be1e5439c808101d203cca318bcc855b1b9c37286e3115e13642bb8cb10bae1c4a000cbe523ca13e427583cb094652fc24086d7193e16a48f28ca70b0e0134279837b0cba17543ef87dd0fc241943c490d30ede457ca56918f172a2ebc00082b1101e0c8c17280e901fe481460b9011179a08e4a4382ad09b2031c52043cb97ca0f2c2034aa98b262a5637386e3298a189a203d1e5194e1b9c1c286e506f61b8c0e384070b26473c55488b50aee16fc2dc8c5704f2328c1308a9495531b9c3728cb1294e175c2bb86891161101e203842c87970f2c5f2457b957a1a2455b43cba3ea52fc8f28ca718e60ac436c8c9685631b5c8f2804d0562109c64d42b198e6327c1b9837b0dc616a42bd865d0fba1f843c4876f064603a41e98c1707962ad455485ff05610c8e279837b010e019c0358069179a4044605832317f152b601b94ac8daf479465386e70dc616643138cbf18e6531436b8c9aa98b199465854c388ce1cf2a60d3b3025d47363718712997f01348e64cb999721b2465f535ba6b61e32a5fc4fd09d611745c4845aa97b154ca27891ca97742c4a15891ca7af071c2c993d6960f190458354b98dca465aa5bc6e50b8e1af25bac6e50dc60b9c5ba54b58cb21daa13fc53104fd4f5e37386e507d24f5aa59c6e50dc61a8aa58c6d7194d52be2cf86e50dc652aaa56c44921a952ae24d86a2a9531acc57f48e58d662392a53c37306f61b8c1e98714a94b50cc4ca81ad1409528e65586d118e552862a586c4a8bf156c35e4d6d8dce1b940e383e70b3e15da2bdc57b0dae32ea605cc0b100a2efa5d6c5b703fe017480e81828fdf0e743f741d1847a07424bfc23d1ad91f9618987e492e717dc5d6497192e625fc2ff897092e717ec2fc897283d316ac0f44e7999e608741088e78a69314c41db87670c821d4c9a446f9875a142437c545b8c6e10329d2c61d0cd54c9e1cb85f917594c9629983bf03494c161739324a20b10ec23047eb8b6e4412300c449006e4c1430046438ffa1fac3214f159cf63a241018cf683ab00f40ea4ef99df23c6c2428f148403080468e512380d607e281ac01927493f56056820e950f17ec5434dd789ae15026e7cdcf1baa375c10a842719a12f2609d83b125b91fbe38786fc8f230ad489146f987222f245d587cb0fa6403c39692150d9a0f32349c7f7242919c61e687870a8117461ce870d0dfd155e48b8557123e141448c945f0a12516c28385030df2244ca5183f90ce21a4c2dc864f0b8617042e2825d12361acc7e48fab1f2e3cfc2e885d307e240d45fe46938aae247c31a86931f7614dc75b46938aae247c31a84df09ba1384261891b0d661e947eb8813102a205c360905d0e561e8c1dd84bf08e2150409a80bb0342513a338c91907f2247c48b8635073a1a6c40e8821264e183431286f30c9215dc7ea8f930ce2161c1f887910fde1a4c16494a0a947516ca2f83650a0a24643d694a1921e242c4849415293f073c00247bd8f7a1fea37cc9170aae247ca2f945b0df20d9414f890a8df3245c2ab83c90a6a1c622abd45f0aae242c37c870d12260a5c48453ff8a821e1c9ee46f9a8be141448c945b0c32135c485939b121e140c37c8fc10936512422f843d0162012400281cf1211155e26b945f28b60d9438689130a0a246430c939b121e0d0c0f586810aae4ffc486949f23dd4ffe1d186191861155e282891928be516c30c939b121e0d943868913068607ac11c86550a12141ca5085570c8224343f3c22b27fd155e7e68fbb1ed2155c24d83dd0fce3e4c6a287930b0600cc1fb54a1a8be516c1b2870d12260eb428289190c324e6c487834303d61a0426e86330e0e527e40987290dba5276359891aa937429c2a05327a892117c2a184f7087a1a5425581eb264d472630691c88d37187c34d85e0a933147c265853ca54f493434892a6a92f01c497f54958772066aa49c3b71755430e89490c2a8ef06b4a3b50ed8a1243b28f7c3b723dd4fe62c790ea858b0b149fc54918706000c2f9837104ad523e0188004976b0ee45da4ba9a6f22ea2406c52910191dee037877a975b14245d65261875a4982a46c4011dfe00a2a45c21703fe3cdaa44c1af1065521e0d78980a153148c854853ca907520c05b5485872e1bbaa41c01f0255520628488809a1f088410f82131a1d51fe5e58988a8fb005c00680b6a8f7219c3448880a8f3166c202547787562ee2a3ac0f301de330aa39c017001a02c2650c459194150fea1f8d94846b08d42f84ad995b236aaa38c3a10bc151be291929aa8db0dd41b582f0a8d711246b05469822a04aaa33c1ff042a3472492c1c7124947061cf82532382095aa32c3ad0819518e9b59118a8c3024c1c4545f8a122482a2ec37d0576) (ReplayFast.packedGroup 6 0xc32e8c1890533a9ca358eb49047208c2b48027003a15cc35e882902921acc09e8c011cee300c55b8712905b227c416890103562bd2472c6b511c943960008252a1c7315c1388744a1c300041c2837304a543062b7856107d60f9c9cf845d08be41fe28d8628a0b34164716840d077220ca82cc821036620ca805c1b910413e76a3b900b191d240e09e89028f0f1e1c1e64f57813a359a7a1d23d0f953cbe3e485409e2b142428388f0912f148429288969df7414426b92569dc70f9c1f68eaf8a2e12aa754c31707b538b6283885a9c434a543704d818002455237dc3a30c361bea68ac3a324b133062e786e09133146c44c4cbd8ac215cc35286a91973146465ac70d0c364b2a618c61b186132561df8c898e260f62602c70d0f592fae80f8c8e973b0eb45ce4bc186a64302424c39910912ebe3598bc0973b0e349ed93dc961f0d1ca0648fd9dc6082468a48df87d60f9c31280ad20b10bc634482f090930aec1a982f28af70aec1a983bb064904be097857b1092009c00a812b1c0d212646f856f0ac20f9c433883d091605a40918f57109223f442a81bb10e6145428988810c5e216c2ff8f9c91fb15a400e83e7073248a41a98843106e468442681e71e5d237e46f8c1f10e64f8447dc1bb10a9237e28a947a8af70f9c7548027002a04ac433848b1bbd04be09790290af6308a3e3c86d027a20ca2bdc18b0a9e307a178c68b11bd04be0978481004e00541f38c89091604ac5f5412f91f600041b98381004e0054178812f11be04ac17b42f187ce32240008c4d007a161c1f48c9506e60e042b48027003a15cc1f684ab11fa0b24178857b0d7a1e343ca8cc121a61c943e381d3180a32e40a68313084e31ac1018b9c91fb009c00a8128825f00046268027002a0b24166812f17d523ee1f38c8907da128c65a8485196a0d3447d88fc841b083478a48f387764f7a46ad0a70a7122661f583e725a92216937870711aa1904479434d910a14445d785510e161c4442a886d110220dc43383910d660d343bf4891906606b442a4885975e154465e87110b9e44745878899112222141d6834d19631acc93788130e52133c36f4b0f975e1544385911d161e32ac5d78711004e00740a488eb0d6604f42678e68995707144818b7f8d663aea477c5150dc60fac1f688ee91cf18d444b86370362234c93188e681e33cec2358da281db414c07880ed16fd30d6011801d01be21844198c351041326e2b085690bb530d631a80bf1b5d23be0c58c34917f22fc47785ff118d22fe2fb85f9117d324e3b78e249903085c0ff8f4298fb0ec49224c738dc61c5262bc3bd21c1161600e916483a316140e84bad847a2eb261ac5330a0123ae47581ad1131307ea448872983b081c79a48ff84763602470c8ff0d1e2382605c87b110215bc2b0885b0c4e17dc7e84369878a40420e2c6e9038a302c2b0857306d22adc26c86a328f6307a1b4c369175d302e2a885610ae61364a3d8c9286d33af437481c5182e0da455b87110ac20fa400a83e7085610a48fe81e110c2215441b8391075a0d341e68781200647bc9108843204621325bac51325d90da655b83e907ce0da421486631d6d0da61f48eab16ea2f94002858b07d2007400a83e7004610ac21486651d6a18046b0886108d6365407f9115223a144c05941c589ea15842b986a728f61a8c60e41c3838607141b44bf9a00647ba5f2cc15182e2adc75e4bdf878a06925d7c5690ac20f9c2ed873696eb0f9c7534b0f8ad215cc35e4ab78a8e15148144aa987320f6247dc4cb11f52a5600e8015010d23d627b92be87ef122c1fb48d7807e3bea3b5c65b0ed522c69888d7491370c34878481b8ab61594315480f824626a23f7d07f07824bfa3f5c3970bf2142437847e18b2a1bcc8a1476d847e52d201ac58904761db401a476f8ede38842598eae8edf12c42578e2c8e3b3ac43678eba8daf3afc1108e988d6314442a5467987b60f4c1ce87128bbf085c1098e9a8b5f085c1098f648afb23d444d80c711ad15ee01e918e89f314543f7440780a200045ef92f68003101c64b80011ada4edc2bd8c7305ce329c36a86cb09f115ee36986db09f332ac2dd8c9a880f13e42038c9a89f310840004407880e31cca5894af0001101e0008d6d276e0b9c20385c921ca00046b684070b7e326a203c001080e108464d4407880e000465593b705ce1b24653440780024edc17380011ada17042dd85c7191a329c62b8c9b194615f464043cb815a041a1c3c4f309d65282158c4d703761be2108c21100b207a2000c001191a4f5c64d82b1000232349eb8c9b07d21b9c27e838709e613ac0e3859d0cf22dd4a5142b1994e1b24a5b8caa800300041588c9b0796329c111822104162e546398c570fe2438a1e5c22304422e541ee8c72856352fc2c98a950b2631f400094bf0dce0e14372837b09d613e40e38c9f0796328c2d785df080e15dc2dd85bf1956315c2bd8baf04f209841048207172a31cc15883dd239e2f346538be5095611ac587457b8382160c1f094ad0f1a434c38e86b10fd5101e00a917b193e0f2c65185df0b5e31f42c18001297e0f841c2837309d61b8c27c8257080e31cc8e7930517ca12ac653848b17ee23fc40d935a880f00741c2837b043e081c5ca8c57056209f497f43cb8796198c65843cb8dce4432191c5c50ca5))))) (q (q (q (ReplayFast.packedGroup 6 0x414445547fd85e21ff239cc2f11186054439c8872909b23549494739a902402c26b92e910990bc60a8887311860bc439c852309ae520429e87c902a221cc8019293240e213239cc15110e6230ca4488810a12148c24183ed8e72205c3d188be85e3054443988c3004e0054094830b197a239c26b839b07d20f9c4639489077e0f4c19883ed05e2120c39c881309b61ca4660842887db21cc2919489004e005409484d707ce0fb425584e51802235439c48e787ce0fb428184ab1285231e0a888730a460c2c405853d0f92400c463883310c247bc42180d72249231e0a888730a4614f43e490030616202c1dc92df203202ec89288430c822182461c30b1016186c386866a917f135c29c486786a6471a41ec83d1de2087c688483d8426085469947db8d663fa2268c7db0426085c0ff8f22861720f4268830b0ffb0544805887286170c2c43d829b106d0c2e185815110e61344a4483eb07ce174444083970906142439c9003100222fc88686ee89070efc405856901ae09f4775827b06de120a39cc86123de210a268c30b02a221cc1f583e70e72117422f90bf0a06146c2f9852310ce1344461853c8e734e7c39c887b10c200542b081df10161ff45298eb7104711ac6ca47fd87d20f9c07f842d1d7a0014332823d1d691ce6185865521820c2c32a88c70886202c2b083e9002a0f9c7538eab1d6e208c0748bff007a1e343ca90d30e721ff46ca80ff19f6016c14d8080918f0fac1f3845d11e2117a461c7cb201e220445fc6f1072e20f2393c7270de120b610980048617158400a830b1047077c002430b905a208c405830b117e3f1411e88c70c6a230a45fc30b104608f432e88c6861720b42b78561104618ac7e1880b1f9a005401180b7061635e2416cc9b104705444398015004602dc4738823152a19944168015004602dc26b880b07ce3e3c7dc8fbb117e35d254ac8e7104600540a88873004602dc41684d71f81239e54a8821002a008c05b80fa9197084c69648bf8b061802436c269113520b6213810a9047202c2b785610cda19a4386862e8f8f0edc32080c10ccd120e85183d284cb000411e800482a315bc2b0834d02a21c4438785470a8a09943148b75117e327464f902884cb09941cd880b069a05442a285470e2215a401184830be6000c814837b294e1f1c9928ca52146412a3e3c80b186a20b2241cf1516ea4ca41eb902884cb0e6c1a681510a8a151c38787110ade158478a80ad0c4e0f5c55b818b06f209941e943d7870a4392132c151079e1c44387856f0ac20d342a385451e2a02b4313880b07d20f9c13290e12096449455b90eb17de10b2132c34d02a200740118545079e1c44387856f0ac2151c78a80ad0c4e0e6c2b48027002a15cc35e814904ca23941a9848303c248dc19742658ad215cc35e8c0a82a3009c00e815107364f841ec83bb028e239a0a8c1510a2a158440585130ade18bc33588ca82a30f5c47280270f8e23bc00e81510ad215cc35e924904c90f5e1a687c709f20e741dd83d706a61364a0b47c790c2208c5d8834d10da32343e38a53104206ac4194a5387d23aaa436c80b10462ec42b78561004e007400a802301ce498c914866b07b618bc1c58399066204a4529888110ce21b4359877e991b202c08484270cd91f1e013801d029232343e38d88991b009c00e8149101611ac3e38e5c979b3234651846b179932361f48c8c904715bc2b48561004e00742b9854f0a661af465581491046189c47388bf0f8e39c2473c5690ae61af41cd926307b20eec6de482390f6202c1a6856f0ac20fac1f38b7508ba18a4056882311ce3f6273bc0ad08b936f64728265803a15a4841802301ce202c1f48ff71f6a39dc6de82651ea546d6a338004a0b341049564ee38a1a11dc09192a69a430f0c0d24a538ac215cc3528ee2920308540ff82171a41202e82c8a53101621cc4808711069a13648aac5610ae61a8ca3d8fdca0b3294c405887312021c442b78569073a46d2480c855101621cc1a6890117ca224440588730ade15a490d86529e2b0074004902906e60e14457c00104a104be0978ed4914722bc45a85ff1145240648081b710412406405887317ca0d32405c633101624044108e2d1e2a06f4a324f1590aa15bc2b486531e2a0efc480880b14a615bc2b093a720b219849ef862ea0b3008c00a80b307ce402c414885a9e2b2404405863320b12406405923d1e2a18cc2b78569002a008c8aa8855120252240c583bf0ca6300406b84f3020e042405b90e38736438a480c633101648f478a915510aa15bc2b48015004610341dc88330ca6305c06b81070212240405b523d901618cc716923d22aa215291eca530e1a3af49ea9488a40b06cc0cc4bc187322f028dad2290ca5459678b820b1dcd457e2918702a2ab0eb40dd840c9017294c44c880b0a4618cc1f583e711021424206853f06be1f2c80786ef0de244362f992bf28f543c62bf803d042e46d2405c8810a12294c29183e907ce43c42f9861d0cbe20f41cb86f10852202c2619254a1e30fac1f3845b08be43c4056900aa1e313942b78569273e194c1b49488a0ff02ec921436981ae0da2600c0d720212416a08901891c30dbc189827685e30bc447048f18ade158483f862a919715bc2b086290a263f4c45fc8bf120a232c2fd88f092030e6c60a90e2913f) (ReplayFast.packedGroup 6 0x231239fc1c9039a1cfa671c87d0bf220e2660c3ad249a407c01341978a5604f40cb4cbd9072027442b4cb39db2342c77e4cab90a206c440e48c991721a2c4644ca990720a744284ca391521a2c4594c9f847e08ec7414c9d9cf607fc744428187820a024b8c5bd2375252ea3a8cc701f235624a4c6b512cd1b363668f730d963e02366c6cd0da63f9a4a2c971128a25242fb894a993709f44788276991b09f49bc8a5287af00041c283d704a2198447b4017802e00340594c5d877e4b2261ac2bb254930be7518e990d9e3a6a60fc5331641306e1e287e8982708cc8e44c11827a133496e4c0b878a035c0d0474b8b1e41b2262cc790e963fe2178c4c505e130069928b7517c1160e115858297df08ac83d858384ee40dc2c182508f1714cc3c54197835a0eac9ab819697cb0d3c1c88bcd835a3e725dfc3a10df92eee1d68baa976b04f46544ba986263242125c24504960e225c7c2090ff12dd6046804700292cfe5ed944108bd2cc61158bbb20952cbe282853c9643144c2a74b1180963284202859b0bc12b862f380910881005600a901295bf0054a464adb802a32ca55bc01528952a5e00a91dc952b00548654a6b802a504a0a2c0150289294e00a91009287005485a4903802a3bda47dc015222d23de00a8ba880af005402b48f1802a3042477c015254523ae00a8c2e8c0f005430348e5802a4bca46fc01525d5237600a92868ef700543bd48d9802a444234ac0150d2904ce00a81328aef00542bb4029802a00a2469c71314d51c9e28485230e4d0c8e3738322916b304c60d846b177d229e28692a69147428419481f4913341045e84897912e226456d85f715bd22662ff85f9165d225e5988ae10bf62cfa448c34f0efd0cde19b939091171634442c6650c51220e1f689c29103000410b820b185121ce37286e30b3652aa430c21703fe317242dc88311160a0c443426584ca327a22ec001070a13f41b984eb0dc6117497d485583fe08545c74837906e190431a8b20906f2c4431b8b6a906716ec35e4823802a0f0411582bb2046472c0c79491275600a451a93cc90430df41b782ee901701445ed919b228d1d9e00a80a5288d1b163628e1f19ee05546e846c59b82334c0a98ce28c870d241a78a968c03203c4cf45858b0a2b242668ac68b0b134c2648ace8b0700542cc8c108ae7005402b80088adf00448a845698ce64ff22b0cfb91aea11247c74483890633fc1048e8e8907088c1058cf487db06bc4c143eba3de40143b343e9871a4ffa1f3c4b91d590d3635992608617429c92342f18d6614a423b85050a721f2480187b70e0a1c0c25d836729850546344850d101900560a88855002a0a8c41b41c59d6e208c7554015802a2082097c0d7078a41ea013c38d27a5008e1e29218803b235461340158046007400a834d084e202c336880b069a1c2c0e28ab7004e2f3443040278e160d342a28547084e202c2b7856107d60f9c07f86691e2a41ac3174023802a0d345f2801507da054438a815111de224200ac151004e1c6400e887302a2009c38b8483025e109c26186c5113238b40a8880b002a008c33485f30dea186c0019029016e1474083853d01761f24804900310aa0eb498f883301ae2212097c3e907ce10a4332880b07d20f9c75b8eab1d4e3ad42c186011ac203fc3218d94804f21cc1788ebc803b007443982f11d7a0c2c00e8e97004e05441f483e70e321c5c216842b0cca216a013c151069e0d2446e401d861605442b48027003a15cc1a6812f0dc623bc0a486bd0b0a2adc1bf837911220ca44728eba8b0b04bc18585150a9e13d42b48573069a1af4013801d11de052437183e907ce10b426c801502560fb42c286fd282e3aec472832b0576455c17745858ad215cc35e836d06d60ca44728d071d4605b46ee412f87d20f9c216834d09b215842b986a30b0a220409783ed869a05441f68890910305442b485730a661af475e8fdf0d6623aa43dc4eb09e6153a2c2c34d02a2005401181c5156e0dcc38a866502160f5c5ba80b6838b0544013801d0316052444881c51066240c5f6430b82a215a41f4801d07ce0d74185842d08561614332810910f61c2c5ba88810316035c55b81f906e60f5c00091b51146327a440c5690ae61af40a88891195521ee0a8871710b74e6c26d458587ce0fa421585851d7a05442b4857311d61af43598fde8b0b3af41f6848385e221ca1f6c4d911de4552185c5690ac20fa41f385db08590bc647d815185e20544439852307d90bc6178858506160544405912501ae307a1f6c48302a20fb443948438ba63fc2178c48302a221cc17888970a7e1f24801887b061620cc6138bb51085120e2c2830b02a221cc284850710b6237c44042f185e21614185815110e6148c47888df1c5a14fc3e49003116a202c2b485610bb6120c46c88d3114e18d42e98eca916b309c45a48f182a20c2c9f082f10e25239e1dc8bb9118f133497048b5a3de23da433c3bb10cd16160a888732016161445a48c386a6425a45ac15110e621ec6eb87c92006210c455c523184d21ee178887a8b0b0bc4185839b02a2202c2b4801d077a08ac39c8585031646841ec83d30e261b8c44d458590160c2c2c291248ffb0edca2d4739877a412a178c7fd003a0bc400a8739010e481c0a888731186148ca4088210a7e1f2c807932d116a)) (q (ReplayFast.packedGroup 6 0x22ce0e488b3118307fc10b8f4a916f357c120856b0ac607240e385db06b643441e1864b90a206b441742418ad6158c0e481c7048220d42ed864b079e1342325c6e30503339c0a34241873a0f6492483bb0aea15ac35f85710c962fcc919884a816702cc40e40ed8c362492059c28101da03a445b8241016522de43781bd10a1090614081c7048232a412cc3a3186109060748013004230f4120885d018220fa120c25901d2006c0108241197a03846ab424184b203a42b8856b0036071c010861901c236646c78d570482194c45b9317118109660e581c70746186c12c4c47877a339a622cd9104c2366a621c2e906ad09963598d848167004c0108c4d0166099261fc3c1065d03b6076870b187e1454074801b0042153c2998d88850330fc62340ed988630fc07486e30026072c00d81cd18920a041dd839d0712021c07642818036008407480df27e231140e481cb050131360e581c7188e09941d1825098934fc400d802101d2310c06f8c3f0dc607240e581cd001209ec62383c7280a0992623c1cb038e0e741288146988b341c3284c43987e03a437181cb039a062c6ac8c43071206748614c4381d214cc010836b27ee329261fc0e90026008461ec0b10167335c0594bf3907e18dc43b465190ee20fc417865110b92fae28a911c88b724945cf845a978b2f144924bcfa7e209e2434c533034920661e4887d07220d3c5e783ad10d249bc40b88190ea61cb4a3b83cd105e342c40e921b107e0a2c41a4bcf90fa0f248bf85ab10dd2ede2868689098e1a4a47ec39106862fac82848eda0c25262467c6b10a224872464cc9f1aca08fc11e8d5c918b149485e48bb8a124852456c4d725d1229626786b70db9228698f93852031222e45d8c4f110d22164178c4f1095220680792cc90c7149426b88618a1214f242dc1c903960f1445c482b8a461c1a412c4d3165d16ae26b86f884cb09944628825053e20aa132c82711da0a8445e41478aea09941dd856b0d7e16ac1de83bf074a072400d8025028e216c2988861114a1ad409d8e4104be098495b48618392071c35a813b1c6e07fc72045ab84ca0eec42545858a1252122bec641018e4ae2165c26304c2369a132c2cb0b0a09942be82cb0dc6158c2ba86a50b0a0dcc1ec88610e2619542d585711116116c65145ab8dc615c40e481c7188e319411d823d176e32eca21888b0886116465b8c870b5643c2430c2cb06e60f642c2856305961b8c2b887110c5209922c2c1c70afa158c2ba82cb0dc61a944648c47039231940ff88a08afb0b2c1b983d30afa0d4c41a82cb0aea15ac35f85630bb607240e3858518d607fc62645858dc615c42b181c90396071c331888504f216146218c291892098435a88ce8b0b07240ff8c6718c21ad411e88ba8afb0b2c254c83508b707240e3888110c230f2165c1c90026072c00d81cd00420b2c1ce83890006002469385f3016e2f5c2e8845b2736311466980ff04ee006c00480ff000617cc27f818b0392512421184a909ae16142be8bce895307240e38bf31069116e16580130042006c0e581cd073a0e2400480b700060e7427685f30bc2158c2ba86a909fe0fe4a2442cb8ac615d416588ad1ae220e422d839907a21a946de88fd084a109c2548863108d23f62f9866f19c621da254c425084e12a222dc2cb0be6004c0e5801b039a00841c484ed09fe002405b845b1b82158c2ba86a50be613fc00d800909da004c01080b708b623f40e481c7187e328a6e0c563002600942ba81cd038e0fe4095930c9b7b004c01281289ae320e41e98399039215d40e3883509a24ed442381cf038e0d1c6bc8ef29abf071c0e484d1188b15ac2b185da91fb071c47e8c4499a7071c0e48c3b106923f611e8838915b20d40e381c923690b2e0019039059622b2466ccd311f922e606b8276915b15d42b183990d4a20e441a88ad1af207240e381cf11f90b2e001903911720e642b18013004a15d416583d1119a1a942128427025222b441c84a910c7071c41a8863039e3be2466c00320720e6445c82cb07a222b4466883891b73b6c1058f0e919b20d40e788b38392071c8b248ad8732211a454cef1047635c2165c2cb07b622a42b885630392071c26888851de207fc79248a987b615c42b181c9039615d445488b30d4a1a2c7938f810c52198413c8f8304c22292165c56b039215d40e681c7059613444548335115a1af419342cb87b615c42b18575110a4ed40098025038e04a40b482cb108d22e61cc88350ad6158c0e481cb038e43442ed88db1172357c741865f050609e44664d5f9172071c0e490d10026072c01281ff04760a0c7488d5f119a197c47b48db838e0724868856b0ac6072c2ba86a50bb636f434588c9039e3a0c32f828304f2236a6dec1c9038e3a540ff8e84859737cc70882cb1bc9365626888349b13037c8614d798d1621f2693c01300360084058800899cf072c0e6839b124a2f141c44cd78c4a0e8c4924cd3842a07fc693414f829e05ac0ba817719a5053e0a78d2f02d2335a0a7c14f02ce37ba667cccf19ce056c0b38dc499cf333c66b815319cd333e0b5817502be333a6bac17302b6391a065c39b0026072c0e38021019624926acc533003600840d181a5078a0382685c1b710a1341e0748cab105d33fe289925c99e739e46798e8f04063a02462c29d0552) (q (ReplayFast.packedGroup 6 0x4f7a1b1c52d06c6152440087a70f422f8405d846e8f4312f44184549897a20c429986a7246a2192225c52d07c20f8c31a846c850f214c25e8c5d089649cc4448287274e2232225cc5d097a225462e84bd113a2f5c2f9870f0a2a112c449836505422222225c52d07be0f841f188790a9218d4285844a8a9312f441888650a661522225c44b0f4211b2647c6350ccd11be1f083e308dd12f643583e1099e32a425e47b98722323a25ec18507ca0f8c29584cf0e461ee425e4cbb869e40ba65bc73d269d32ae1ef83e50d12143486f8454995332a45c544bb8e4612ea654d05d10264a3a25ec3e507c204f425e44bb8f7212ea652c07f068a0602249c3992205124624884df0925320664080c1017a29ca640cb15017e295246dcc8111b5328e121861298031afc0d448c784560db41608253206e01240144195817e06cc46381948f8f29ac27087c697930f8c1f287229717137c26e84bb8d6612ea306c60d06412dd628a85e0966301948c1917d17452bf62998adf828a069255bc3ad07221be428483cd0da61b64917946e94d70edc320840c94a7187482b48ef8e363af2475c209042a3b92474c4b3095e390a472c3752075238e06b827a91bf390c72684af1c8d11e633f847909ce13dc23091e091bb16542f3832091a3085c0e9401380262bf2447c0131715221e0098b74906b004c60048238026208a3b3c0130ecd00560098014904f004c56f477b80262ada39fc01314d5051600981448d7f004c5294695802623ba325c01311d5181e00991768b67004c3034577802623922bac01311bd15ae00988dc8ac7004c3bd445b80261a52099c01302650c8600985768053004c0144281835e2f220e4c24b03bd018603085b2838f0c8437e414780a22f3a009c0130502192a009c147039220d40e384d10b9e209c2b585630bb6004c33286630e7e4de459883a5077a0f144718887052e23a20a3c1c9106a071c26888270ad6158c2ba85db0cc6004c9bc83c10d7d004e009845b0472051a22dc88f11a220d414180128503209c41a856b028e0e6c22d8827079e0a02447c835052e004a445c2151a51216e1048d18904f209c0a382390025209e41a81c9038e192c413820704263b9a413c8350392071c77a81ff1e55192e41a8013052e0a64141882711a2216c447835b0782192c44548e3906a0d2c19d88e291d332c44744c9f8d6e3aea643c533229531c6288854989b21522635c6b51d7531a63598f1c98cf11544009003253d31961e28c3c98c319b42f2866e989b075c54b4c4980d6010c2ce8d80988f0c7c18c8388988b012488c4c3185b250023b2c0490ec91cee379873a97e715b431540dd80de2fcc06e4c2985d20d62610c59f197d2fce070819d28c12fbe284868b0fee41425e7c2e7235d127624e8ca0978b0044006814c971f0c4c184811c9717063446e949096cf4edc22f4b65930206b44d145af8b5e001257ec3c1045609dc0f786e307462bf446e818d27952bf61d186e3078208aca48909917dd092e000824a95c3148c94e4a61831649e21fbc03b07ed1e461998790924b000457e48fb8002474a461c001238922f60009156916701645c74885808243da43ec39b1e1121de1dd88c28d37146c34d41d58b160752437c58f2285217629894948ae30ddc2b8485780024632428c45315c1212e2c993c0908f1844634483f800230a219ac00117150b4619a82d0907300fc864482fa66243f240ec3c1281d0dfe1bf8d1e90330dd4a2e480987262d9a3c3c33f24451dce0008a608ca335b48f44613800231c21d8c3b116c915c61c288fa89530eec5d94241858619fa0e6c65b154d03b68f2820e819714244d840b388f61292012c7870a79006e1d18625249d004e41c801301da02ca009c0cb1072006c009839b1861004e6188013004a20fc91483bd07ae311a0e5c71127c1006e065801b1072072c41781cd17e620fa0e6c1cd107d072e0e481cb06d62f3c41f41cda7ee0732065c83901960904328885081670e8c5e280b2848320e412080ed874603b2165c0ad2405090640c8839019621420e6ccab1032223a059c1cb039a02cc61e40cb873624942f980030196090433281c9039607340e384a907120f3c6ca4241838e072c1cd892504a2032c30e93af07b20eec42581c9038e20d40f388b31dce197c10a82cb01fe34a2065c39b048220bc065401b907215c400d839b124a22f430942cb859636ec12f8f508c27184c903856b0aea212c44286bf0d6a0efc61082808c2721f40e581c70736094404d89250be6158c2ba883f108e0e54065882f015a215c28786f110121dcc6bc86a5103a21bc309885c903b1c4476a40cb903a032c14a8876803720e400d8925074630c640c8850803720e44288c310036206261ec6e3280930c630d8818917b186c00d4571917a20e40e4857110a21ce4623839b0dc6438441786611d792fce0e4873901964fc22b8c8390ae215ac0e48bf30e72032c3244bf390a222f641c81c710320e8c618801a916f143c95a488b8392072c45b4887828e22f444381c9039606b444583c1116f09e413b863320fd20be2b885630396071c12887c3124902ce45b88348037006c12088510166216c41f8651852621da00dc5710ad60724324801b04f602ec43b885d200e20ba010d34d1889006e00d802101ce15c42b586490ca1) (ReplayFast.packedGroup 6 0x3f9e68d913908613ed61be811d11b1307660e8f6281db189407681ea9f3b10c4215859121ad3e0e7b2820b1e413e061ac83d29ee7196c75b4f53a59a26c27a8cda901e634b27a1c04500821292793c9d920a227226cecd9d01e63412622d057188a094a58bc0bd162d3bde9e282569d0b3a1410f8ef69e473afc1058e8c81df03bc6d84f158dca18448704219a66a03ea100c005040234b41018f20840308641004f0f84560e6c9349056844b08946688cf702e233f229dc53b14a93c262ad90709dfb081c7454ef99df23f0c32d8fcc9df3196432e8fc4962f02fc58b475d831a1d7277bc2071a3934a61038d28994b095c2cc82508a771f1c53944d38246134c652853a9d2b031c4b44a4f949e3a545334a4f817e03045274ef5885201142184ee78bae19b2772c39f204d31562738c549db70a2c4864ed985520a444eb4ed58a361dea765d3b10bc13b1e2848a089d4714145004e95817a2c0a748c403015e117a747c2a305222672477c53511dd31961158c649d130d5c5928ea49c6f38dc0538028819b033448c4c418d2a0c840ec8c409d0b34b41048f20809b095c107804d11b12d7e04a8440964b0d3c19f8b24965b0d5c7524b2586922c92594cb5f165a1a245944aa1867e2a82741c633215139e615d832e8c23188c30883209c6f38dc0144e71875a009a217cbf1276e10ba077c0ef1afd123e344848e98030f146004e43a76e46bc2514e3791b230da716c6210d51377630d90369b8b0b0461e4dc186ee4cc446c4dbd8ba626026ddc69521c1369e3448d9b867e494a63cc1af124d222e4458ee6980f36642978beb073a31e430d86fb11e6301c81b8f09260a0962603cd9b1236264c4e9944d180d366e5f58d9927c131e66cc8beb24c614d46cc852f06ca357463c4d9992362fac297870d193d36568538dd697e7157c5f94d91a14e22aa6c7c89b11f2192c13c4d89808253026c2c01f0226476a652d0a5194936068ef87c896e3135c5b84d7989ae3ac26b8c64b0cd535b615d8c3f83e230fa6b3c3f909b210aa43fc87f04ed35960f582590746186481b804918d646ba646c0b5191a359a6afc2c1065d35762838a0e9ab31884307832096831ad45a04d578d6a2d3265eccbd1455327e64f8a2a9a4f0a1c4e94d1f8d6a2a8a426c52310993466980881292c7157c4b14d0b802e4452683c68b0d122cd2673c3fd08bd2b9635a8ae499c71b04a268eba99af174c1a386e099a7274c4fa81e7135531e663c8a2a99571ad4a544c8d941e02744e04c7994521ff44e9452f8a5e28b25c5c52d1ff523e637290988a5f14bc5c5891a8faf400c143d1ef1431002e143800a8ab30a1c2ac474d850e1f5a3a3c2870e8d1c8614387208ddb1ad45a3452f8a5e280a17ec2fd0291199e1de839b045643a43a2452f91f232ac388891b0cce22344c981ab143214bc1dc8c790e9a1d4c80788170e0e18cc33585f30c3a27041cb86ed189e1a2c4fa8bc113c9199e47c8cab0e22246c5078c8d132606ac1dc8a19017e0f9421b844d13a6199c4e083bd0c660e6c43e822b251244949d0807120a6037c81b8251001e185c3b981e0991b1c441df93df191932f615089c0995728ac64f891a995342f44fa4c9f854e26aa646ca19089a2702635c3c5031618741cf822b1872466c66290e1015e192c8e58c8c97df10a42e3873691f323e45f5c91b14062e2e15189aa9697217c5a548f991f228a21f2c3e515ed23e65c58a2d123606e4284852309ae23e4974884113e92f261a48bee971728b45c5891a91f3142483a88f89717274c28481b9171525ce1ca8972971729ac50c48f9a0a22792476c4d70a1220c2463d2c703ea01d477548bb87862bf404687e8913b1a5446342cf859e1c1244ac0bb18ad1d3e3a790bc9127136c763488d8a262ec218cc31910ff045c43f488986ba0caa012c34f004921c6284887090ff01d40a648798c6a5192430c7810f9220041e688610db222ea438d075255921ae3e48bd290cb1c3c931485f8d8231aa42cc2e71ff9214e2ec866e90830d4c9c7483b8f5240421f0c6cb0ddd0a1e14383e1099621aa418cf430a79207ea4d901687cb1cac40a91ee87630ec43bc83e48f57148496b43e187c221aa3d4c0d3019e00a21f1c0d325c90f8614387a910a60f841f18b8b20ba204c3d547b18a1223b482844bb8d6612ea3d5c5070a12216443f85d110f21acc81f885e850f0a1c438449183ce0c12246c12309210f8e1f18367091912ee1a486dc87cb204c5e843e387ca0f841f1852909751e8638783648a9b1454387854c89231a3c24845498d3e07aa25ec5132239112e28a870b0a990f7e17d87a0850f0a1c25e83df0a9221fc3d58895089649c444e444b875a112a3d5c3df0a922fac43f47a9875a12323d0c6c1193d152614383ad098621ac246c3e507c215221efc28707ca0f841ef84c309b20eb424688f90a931acc937852926b1123614384c31955112e82287ab08950f7e1ef8511223a1e821efc28710d621942638caa86c70edc333428790a612f4143883118ba21fa143c4bd1062214c14383df07ca2f8440f80d710be21043d4850d0a921a242468bf90f610a1e143885310fe12f41b1850d10621ea629986a710c90d8e1b1885e8a93131c435436387ca0f8c29683630e7a2f2440087a90a92112c1cb87a1077e21e441d846f8e22)))) (q (q (ReplayFast.packedGroup 6 0x1c8a84bc3bf0a3e062c2838a1d212e14e44eb87c906d2302c80184f30cce4394519839d07a60c4c3d2863311c5428e14d89a696ff0c5c5bf428794061cf409c8507050e21344fa42879456062c1438369181613cc33389c117930a6c4d5486b877e08ac3d9473d8272148c283886b099a2bfc29c87c920061e9c4cb898f207e411431a84370e792ade29184cd0a0e2bfc29c87c90f4e400c4c78997086e40fc822863506ce42ec236486b8f5628ac4c98507211228623d5c1af13251cfe3598bc882731eac291813914061334a1985070d6621ac4e683c501ae14e438187c90c661cfc87e486b899a141c43547ab8f5604e23d9c0d726da302a3d5c1af0f664e9c3d584cd156e035c8be8c0b2146326487850a38d66141c85186330e05428e605802311c60dbc189910a956f13349d381af0a0e26643598bc9130e481c85e47ab932628b48be84d714321eac4e047b38a0e0a1c3d993d5099a147c28390a3156e481c46a90f2a21b079c91f50f397964c2c4e550a38a3e141c92b4ab78a3e141c793886b91aa4c2a3d9c1af130a4c2c4088813201e1de43d9898720a21e444cc84a913111ece0d786b3240e262409f833f0f630c140f39486850f141c4e984d70a462354143473f8f4e400c06b83c50a0e41ec4ff8633086e1c1c8af873d88da0d9c25a873c82732adc28381390a46135c5018c110a7a1acc97483c501ae1f243e587cd13da400c80787290f4a18cc83d802311c6428c1be836f03e207bc4d1835128321b742e786810cd216cc39f90f3062646040d484ef0cfd1cfe4d189b913ba4ac4a4f41398a0e04e41b493d522fa14746059177099a14f43e490030d661e9475d86332322238a09cc52301d2141c3d88139099a2bfc29e89830f96403c95691108273148c1de86550a0e264c4e0910d189e0ee426b8a2d13ea103496f853d073a1c3431980bb0f961f345e0827b04fa1dd43d987490e5227940f8823302721cfc51047b1877a141c115886b099a2bfc974898910824e9c4c387b1133121ae4358992a3073314325517f8d822dfa8becc0b06d213cc06b83c50316315c83d866700ea191c8d0487193f621c44db5177945a270429188709a4f2bfca3f4c119406262c57fc3b918212ade2838ab709ae2bfc9ea917695ff135c291853d0f92400c57f8af52616261257fc5230a7a1f248018d26956f2adc360850709ae148c974853d0f92400c5bf8aff23de2d1a8bbca0310c2273255bc5070a46135c29e87c90f96400c8078ab714064c2c4e64ab7a40e3c9c985828690c31acca494783876a30421f0c391075a148c37c8ab710c21e0c801900f07c251ba8bac1bb0ce1455e1c789baa2ab403c3f54ae7846243c2440c8810f9527be42689ee95c71ca4a0c47d595c61f545734d61813a35828a9c49304d215ea8a8c84d1221451e2b58586a287148c1d68024a25f14d49f551038782440a773c911013a26da6d1cda312150b0e3238ee68303034406a802882fb000416141398692048c0c0813902f90ce61ad83391d49449e1c78982a22f0d747528d5186a2190a642d1cb1aa217cc3108003190a33142b580d5193544469d3899890d74fb4435510d89ae141c43182810f921f2c80792ad259a26dc4da83532731305660a8c74a2034fb493650fda5de43c60838109007e02da652c22b17aa524465280011b1d43a648589210f56245a872ca1d0f56271286fc1af131931e60dc8c78a19706bc4c250c983722432860c70d073a1bec30d8257260a094a381c52311aa1c0a85ec84d1311134e2fd92128923242c4cd89bf09a626d219dc33b09213cee1bb8bb29e6f271c80792cd1369368e96b8920995f185c6574225844a098c1308da28bdf17bc22042079e6e081c7b246ef8dde36be1ca898694a351f408045ef8bde0e22262c63514a1089679d825f1b5d06ce0d984c4839316640e4414f829e089285bc521264d23462c088d089270eec2494afd87862bf2771c4c91dc5218e0d788629ce306ec7384ddd8362478a2c3c3a31bb90ab603382ac87ef161c1fb501381d2404a803c74504560ef4a48839b200d0f5e1bd83d698eb438463a48a5867e2292608c1af1821208e1cf88228ed7082c3b5448d8746186c2f043ef8152042a169c5090722009626b802483030e4c1a4868f0246123436e86e105a60604962803d07de169c89750b5845a08bc22050a79b62097c7a0467189ae0d3c33850a59b2a47ba851ca09216e26e284cc56b020d425e2839061876e190446a8706909b135c426495192ee18dc4a8443f8c6e2d6211ac43f0469409e34f84aa858708ac16142c7858e4d9244ec003113a52427f1d0270ca53cae5d38fe29a7318c48304d299a523cac1048d389a53087c6945083a916001283fc045080941d6759820b1d154186066812d20c141c68448950a0c3257c6ed4f4b844608247a54f178446085478b4f15845607c478a889aa083352c73181551c0d40ee32e8fd2a0730ff4216502991b20942813c22f22a5407e1dd88f8858707bc161857307111b0e8928c5706121b0a622c22b0736311237ac6f50c1e482a361c3bd045630f436186470e251b0e1de822b07361b0c1c486490cc2438280dc61d224d404e001875b113b17cc99442c3858607c444e500b83de315a53cc68f14f1401e3098250a00b058472b4ff98b1a406a7fbc4e522e9) (ReplayFast.packedGroup 6 0x96c47143638e5e2a4455d8363158121de1a982bb28ae176c87585bb10ed3b9e0a18767020d0cce1998ee69eaf48ac81f42d185a21c127a9cb1303ce2b0279bc5d319613c9e2678d609d9b3b344e14f0f989e27da773c349164d3b3614d89ac8e5f18dc9f2436186c21cba765c9d5050626b25b8c4cf16e13b16119904c9b8b0e8491d4dbb88be1184201843d0051368e30f8ed49b1f46a41974d618d6648b498542bf86ea0df415f8c9a9abb0a5c4d64d27802602ec9208a1a969727dc1ef8b4a99734b9c84e4cb78566423a271c5290d664aa482f9234896f149c2714473896e11ca654c5150e1e153a482c50f1209318e04680e6891f11dc2474c4588ee32da55bd05924dd1b0e115839b03161b0c80f8c450cc22adc34a4c17913a08ac1de839b194a407c68593a1103a191c6dd4c118a22129a2d9c6970b65301689293a1280e3c3a5e9cc6325352eee15d82f6941f1c3c92447779d761ddc76286cf1d9927be1d189ee94170b6c9d84621874618842c785e093fb0d74881835a93df4e6c765487184560f046e24363886e0d8a3fed0e322491386266852307661aec1b384df175512fe09c84bf13de06ec4fe44bf90e20b3c09c87fd099a0efc2918a130d66282c31a903f0e06204c40a84e109be417439584bf08e204d405d81a093df1ff4167813914261334505895b8d66526c81f49298a321a7c9d148af8c6a1acc38148798296453239fc84b041d0d9e5e5813f06cd140e409905d255111b6266873e8727135c41842cf82720b3c0dd83931aba50f4a2883ad08da41548ab834f18c62b82236c1bb173a277a1c9c2cf037604e42368a0e859f04e443c850309ba3574a1e945113fa13341ce8c0519721c3437e89df13761a04359834907261b743f987f5134a400c3ba81cf059d21e63fe8871027221e44fe920713dd224e118802890f321e49ea89fc90f3133450a873f13bd21c63fe813921be2bd44c647fd8272283a3d3c04729051d1e09f813d14b91cf609f86bb25510f561b783d48ddf0d4c85c4507827e04f449444b58692256a18dc39f045622bc5304139827206ec1e48507063603a42368bea863704e40dd850708da0c6a15cc2b90e8d0c6e18d813913820a5c4d5431b863604e40dd8507096a1bbc236850712361cf429181bb0a0e28ac5e994650ffa1f2431989d3201204bc65489928e7b06ec29a905516e251345dd46ef896a0c6c09c81bb0a0e11b437789ab054a28aa377c60513560a2c4e946058dc6408c41184ed0c0912d609c84b50a0e06ec23644b5875a148c0dd82d314590c6e09c81bb0a0e11b418d449190f2278218dc31b13c911b626686b317750c6e0dd8507071a450a132c7190f5a224a09cc31b0272099429a94bb016a244c6b089b8863704e41328beb0a0e148c2668535297614f43e4900308da3af438b83a3031614d46128bcb13da1acc98587a507863aec31989cd04560c6c13c446d8a0e30421b3c6bb252d099609c846d0dde09940dc84cd0a46141c29c87c90f96400c3d3930b21924e9c60b426588da141c29184cd0a7a1f248018bcb096a02d439e83671dce26dc13282a113f1099638686c104c90d9e39e80b509220d9c14c82a1135d0d9e2838523099a14f43e487a720060d9c3e544918e1a3d5c283839d0e1a266c29184cd0a7a1f3439486b306a21b743408bc10dfa1464248473d8a0e148c266853d0f92400c3e587a7182e141c29184cd0a7a1f248018bcb1222242c1ce870d12122f044879339293d1bbe09c84b508da133437781b921d11bbe09c846d0a0e148c266853d0f92400c5e584b50dde21c21b3c9c506ce26f2377c46d096a481c29184cd0a0e14f46d187cb201e3cdc96b82991ea627aa25ac6ef08da12d40dc8d26896b11b429184cd0a0e14e43e4900317961e9c3e5873d0dde12d40c58d8f1e4e425c4fc4f2784560e6c80f93c9224a1ce462281f11ab1363e23686ef0a46133428385390f921e9c80187cb1b1e1ff41b389ce9b1f148c26685390f92400c98589d69a4f148c26685070a721f243d39003182e1f2a39ec6ef08da133429185070a721f243e590030f4e1cf40dc8c17923e0d9c48b473d88da148c26685070a721f248018bcb0dde12d439e8d2713f6148c28385390f92400c1df8c169a4f141c4fc87fd13951cf6377912f08da1bbc39e8523099a141c29c87c920064c2c4b9c9d7054e267239ec5230e7a210448f892112e6243a39ec507123e1ff448646ef88da133425a83bf0a46141c29c87c90f96400c8078bcb0dde06e45d989111242481c39e4c17845649bc3d2835f0c661c9c13e85f318892ade0f887388e7b4b3448746ef88da45fc25a83bf07360f641e98bb308da062c29a92070dde08ac3618c450c2e305c6c746ef8a0e148c26685390f96403c3e4900326163c9a236c91b037211b225ad44f08da2adc2838523289e133429e87c920062bfc69385070a46513c29e87cb201e0eec9038bb313321bbc345898688db246c6cc8c0719190a1e09f86b7097d04e614384cd0a3e1cf409c850708da281c29c87c90f96400c3d3836713fd11b6266851f0a0e11b425a85390f921f2c80187a71796425e1b389f0896b147c28389f911aa2f2a236c51f0316141c84b85390f921f2c80187a711560d9c4e78369181613cc33390a313790d9e21b8635207e411423684b506ce)) (q (ReplayFast.packedGroup 6 0x17445bc4c778d6628aa5bcc4d716f2148c50e8c659b2229c2178cc370a6a12fc56f84d717d631944b582f112d131961db81b916f22d4c35985051755311619f929091ab142446a4c378a4614bc2668c3723de205c3d18a70986f30dc0dc8916986f14bc26686b3186e524a620d21f13e130de2848a1e96f306e43e34b1391562872538c5410a7221860dc85568f5b07ac31290a31fa916ae27e9346845b02b430e918481db03b44e480ed13c206ec85241bd89962182076c1bd045a03b425f45878d8232ac75d40ed8b0e06ec1e48535075a2b7c4e8850522860e3c4d980ed1635161e0dd85aa86cb3bfc092811922c108b611681bc859f0a4c14589ae845b08b425f42b18d66355a116c2b1079214d411687190f5a0d945bc422d859e30dc158861b14e241541d080ad0a3607ac92891d508c232bc34b858705b60ddc117822d09ee0c8458985d7028a4364319828b135626a418089a0986f0b3c158861927362de62918b78980314140124b7996f2141414289be96f306ec1d48025081a0e3c32089bc85630ac41d481bb0a460b4c5b7c29314650ac61e485350e2e0ac41678b67873e18749d292510cde08bc8c942b1850a0ac44e34b4f81a61ea43b38ce68523050c77f40ed874202b40f582cb24a203b434b82e7045e31042eb84d705212b861168c3685233a0c86c41bd852224340de941b180e06f457092469657273c17889d0964714148a145ab8b56276258fc50913d50a4614883c917d6132c48b85570d6619043814ae18f92400c5704b1b8a3618946e24b09807e451256fc3a10d3e4eb43d64ad3a9324f643e44acf8e2e3e2a548c0ad0c3a2d9c16547b78d161b743f987f50f6e403c9c64a0b876a49aa3a6c63b0c7e1d3239ec3c315bd1c262868c448e0f34cc74e81671be51bee03790930f9d1b7e6ea8dbf02c63342246c07702910d8e007931c866702140418028864b13c40d240139aba004c84b80130a3635740f58625015a0c9400d820f06fa0ddc1168363273629c417382ed03ee475423084f71626051419943639aba004c0568625041e4edc8cc43259aba004c1b28719058f0e8c0568625206e494412cc22d0203042c083808301cd004e6ae83a30dc60964009818b020208ac01180d7078a3194662858304ee472c054856b0b8a01d46ac8c0114161394a3841018026062c12c8d5d07460b1c1df93d507a6193c9038331064a2dbc08088c706c61a7c9cd877305ee0df415e825101521ea436086b516123d3c12f8db886c7231c5b7864f06c637ac749816b09b63d12080cd5d07460b1c00983bf07a60cc412c920727aa062c37182d705ca12349cd8125024e091c3d4810117423baa246cb6f064a193c81a81f506c63b842468217042a3d24692842716e23d12246cb6f15920c04567436396de0c947a983b30a5a1c1c409872906c62c8c58d8a910ba61ad426a86de86c7079c12f836315a50c965808b4f051e2a92180c73d24221c22163cd5d002609641d186e303ee0c943d682c70c361bec68a830109192c4e08e87a90351161e8f280b9284e094a180ca7118b208b4180858694e302a463b4587845a0f0c27284e7028a3ed406981a886030f0c8f2820f0152051418042c783ee0b1a192c1f71aba096438c9055064a12361ad833393ee1b0435a84db16e23de2192c013031609646ae83a30dc60aec1e18c5923a208b41998575091a075c5e78145238e1724192448d84b2004c1e18d5d03160e8c15d91d1066615d434b86e318b208b430d820f015205142468e7921563b5c334448d8b7e1714334430185760ba409591c706020c92199c6e30746316411683c30576415430d848d09ce139419981d7028a06a40698fb505ca228c1924333841e48e405480b90349004e12c8d5d07461b8c009833304564e3c1de8c848667004c6ae8f3b145e26b414789d48027265400994a51e1d0ad62e08320802709646ae8013240e0ad2180c0192141004e37180132046035444742b5a94a3b344ca42599aba09642c393a7056a08ac0c5802301ae3194605904900264ee215ac9e7162609642c38d5d274e0ccc4fb8a11056a0ecc35a8b79076229c48229241102602ec3bc830118ad2c4e12c8587274e28446ae8a2f132a0ee4693458793ce161c4fb87911451161e6ae82590776161c38693de96132c7c5488b2316261acc26785d31ead161e6ae825907460eec1e98331058f28bc4ea89ad250a28a212ccd5d16122cac85d89f704b2529482689e684b3161c12c8049217608ac0c580d7078a0b1c6324b2b96122cac76583570e3227dc7c394a51d113e1e6ae822b0046412482192e29d97357400980d70e32529488b4b61828a06a2584ca051aba2c2430d83a313ce28a429484cf0d663b2c930868126fe288a584cb2b0e3242f45b08b090c6e193c1ae8f86a17b28bc14989d4a177004c06a9147111e21c2851c2e70cf1425e31280ad041e07ac89e83dd0215423e2ad904720dd27be28c89ee9e771c341ed8f3b21813b2e1d68a290d66133c765505f8156042a766c9d507d6286a765d26f10261ca41a786dc9abb35744e1473d8a521cf26aececd1aba1c349248eca9abb35745024bb587721acc5da4dbb8a3236ea82cc0d125dd413663e89949b7718643b38dba9dcf0f0c1f18ee703413b367668a2e96f31e445bc4ac1a29e43bc080472fa062) (q (ReplayFast.packedGroup 6 0xf4c19880eb01ae31ac064935d277e0c9485f40c980aa03b426182c90196022438683c507320f4c19880eb01b6036406b8c6b0a3e062c0bf91450d7e03ec8c290bf1dfe155c33284fd019214f413487c90906400c0cf417f81120fe402a82c901960f14360943b088619540158bc5034a3fdc3328577085a168c83984831d661d0c75340eb81da0b24065805518d6147c1e29011034213bc278813501d6042403e8ba12702130c0bf853d0a120f7c4fd417f82fe1f32093c2171d6503ae64c8bc5016242fa04fc0d70aea1c5a02acebd097e14d438c82c90196062c29a91cd00aa027c8a983c501d6145c77f86bf024e100c0d284ef204e1c4a0cfcbcb126d03ae07684d70a6a136c16480cb013e036c02a86c11c4a3aec25c8ead20e63c1c4b88f231d1a3b0c75f82ff0399027e77580558592032c04f83990592032c1e2853500aa1ec49038713178a1a74075869f27364b0c17b8ba1021103ae16480cb078a481c34e8bc50f664e3c39788ef0a6a136c26b80b91d5a50c475f8d9700be03ac99f826b0ab63b0c0ef846b0cb639fc10b8ac281d73afc0748399079209744718e8d1e46411c78181df0cba0bdc6198ec081930e6454a84931789027e06d819f078a14d49039091029a022438985170dc61a7c3b4902a811314d426d8d7880ab0e64076851f0592032c1e2853500aa21fc198835325fa3bac27787130d8204d45e28c99277e1a7c9cd85490d3602c496190f509ae326c075837d0aae0bdc29e811f26aa1f3202ac4d70a6a136c22182c901960f140c8818b04ba21fc1a98eeb1b2e1c4c9df8cfd15b20154115862518e9015602a8c99178a02e40588dd51ac600bc044809f019121fe16480cb07324ea234ec37d10fd03b6076920719c503b625f82c901962fac07680d70aea0b6c5918a028aeb0e8430c93410d3a1a5c3258c1304f619a42df857491df035c1e2907311c609dc82490470b8615c2076c0ed11dd1ec606b83c5031608ac1cf812f015a33142c1478384560e7c5c841bd991a006c00e80cb2866481c0d78989076e49bc359813f067e204c3bc87b081973234065801d03790ea62708a64837b2bd490384e11311032e5b78c8d003600740de8c9507521e0c14580ca875306f464a83a90a3e0b4c4cc41bd899a12fc1d093410d3e06f41d48a69027a1e0c26f8bae94d306f41d4884d15a506f60de83b517721d4c40b930a837b29a428281bc96df323400d801d01da325465587830a122dba655c293132d32567638783131529762708a5c81db14d40764c8d803a1eac00e801b13260fac50c4c89991a246a642c3eb143931e61f58a1e98cb1f24801822c9883148c4c88da7131130de9038a64965f1f1c4c74a738c8218dc5394b2387c228b2582c0c7017a25e2538c08d005125ce2848998918b194c2dc866e909b14144c842db8a1228b20d9c1b3139d06562e884be8037272400e81950036432c25f85d1130a23144ec83bb05760d4c6c08862803700740ca90cb109a14d44c2801b0e262f04462401b89ae12fc53885490c4a07ac00d8fd505b60ddc1738973118929c653888c505760d4c4944a7189ae23141dd82bb06a625ce29289d11b022cba462cc4f1395213663c884d1309228e451857a909b135c2928a71077214943e4900920062314382939d0d5a04d443389ca832b00740ca84bf139a14d4a52884d160a2612426c535294a21344e682c70c324e6c4d989d1071e2c8a426c535109a52944e68973160b14941d582d313b125ce52a82a5146d213625f8535294a21342a481eb0d0225cc4eb82a5133925ce26b8b0b160a2a242918b2f06a2174c710484d939a1eb64d9829f13ad065600e91891266301ca10851f027a24340ca89ce84cb0914121845e81db135c132401d803a03b44268973139212fc4e68399077e14d464483bf0a6a1eb44eb89b3053626724b9c84d003a25cc486484d803a30dc4e493d513b2481c4e58509109930de00e80ed13992de62b393ba803b00745bc89e9051e267a5bccb7927aa00744f089e513d6190426586b30a121c0a5bcc01d01da27725a0d48513692c4e26890ef1a3523560dc890e8ed313dc3b447a3867a49f23cec12721711da628b9382887f190421f46f18d662d02206c76702150bc63d1879d200214e2116d1ef1625007607682f1097e007429183bf0a6a08b42e887ad240e17443b486f1050613342e8840d23de205c3d189a106ce137c45f4769938a0a3c4cd440d876e28744d383510ba632c450c422d873214d464a8523097e0efc1cc920707a60cc4206864123de204c40a905d0ed208b446a826793620a0c4e3422d87320efc1e98331240e0edc1169251015a187411391d5020e069405d813504ce334c5bc820b19612de696889a891ab47bc4098779077e0f4c198852311aa27044cd910d136d235637884cd11aa47ba5b3c68913511bc614189aa881b31044d389f11026079c3bc923f1431007625f8535003a0e8456f8a01081a2c6c50382891371103628283b70a464d0434089ff0c8247bc206881320ba280c793815d25a1007625f85230a6a2824284871709ae1bc400e8a068de314240c58b6713720e5c501930b1022403c91a85850de2280434085f3230a0fe464180a51fee13dc27e9403024a2d3c199810885e303b461b82f1097e17442918b79123e135c6324b79897e) (ReplayFast.packedGroup 6 0xd9e294836690a7185442948ad8a524b4244cca9128291e0e054878290e30634438401b80362bea0dec2c9037921e60538ae08273110c09c46f58dc61bd2430c18d1b09071e37281c687af0dcc1eb4859a8b20012426c1cf13011fde957949e8d9b1b347e847eba29e43bc08547d5a4de2702262ca7309891eb63d6823f12fd1eb647f8f108f573d547bb848b1bdd1d0e084888702151cbe4f1889924691c0e804885c8df3085c10a8d408d5f3f0c7c884491aed1a861dc8c8e8b5b16b400d469da006181680b8a188b5b2e744e94537937214dc4ee45218a4214e229bd415293e268a292c5c72375132e2ab891f122e132c45744dd9cc23efc2588faa86cb2544320863512ad0b3e8bf891a833f2f2c4ed4103859e1eb204fc025013e12fc08185351106067c0d78972833f14d4a5282c9037a521c9d381af0536265a081c025013e218416481bd004a067c1cc8103013e14dc28484df09ba14d49038365145a0d9c4fd436581ae302c1e2818b0d3e181408483652605067e012809f0a12067c0dd8a08833f040c29a8ade8207009404f85370a0a137c26e81bb1d46481c510836713e5027e140809f2856009204fc4bf059206f414080250a6a529406b81031dce1b0404f819f287603b2081c2c9037a14d40128281294a035c60580990a4a051405580850205149601285350502148c38c819f15be06ec29288be833f1b040cf81bb0de114963e487cb2006403c29287d515dd16ae2b885f08a7b0694350874285030b240de85ab0a7a481c60583bd01ae2f1436087b3193204d41cc910b06620da427884e509de148c91480e903160f242d6865527aa04245d090f109ae1a7435982811906238c330942504f61a040f286870df227ea140c6b30a6a136c6da86af13f60a0437cc585136d1abe5e58687102630ac571469d938228b4a2689f51b4e1614510868127051a1e68c8bca8b5b0b240de85ab240e0ef429e8c0b178a1b0406b83992452442c0c585350e5e1c4c30284d7097e24dc0ef86870d6616b47f28f13042e26ba343c6c1145651342d646058d3a2f1464c84db0d3e4e6c0e482f7024a2e848488a6914a116b67f2865b0e0516ae01292070372454229ec025059206f42d693a70b56481c29e87ab0296132c3028eff097e19c604c8a688c0b31044cc45ad859206f4012839922160cc4903853d290e265c4c487ab17961aec4098729099649f22d5d44f004916163fb94848a7b06bc012452594121fac50343a9817a47b219cc4ff0b550bae1da8ad285a730b450f42818d1227ca12ac909052e242a113c2a3053a266a0fec06f26f5070e3688e96826f0bac12a40cb8442087c6a04055853e0a6c49c4025897e00941cf82c9019608ac02a8535026e494430e8c071dca40dc7fe90e10386089c38b81fc844f30e411583bd271e21048e5861305ce0b5436088f709f619fc32541c3845618747fe839f2682152430282e705da136c43c4137897e00941cf82c9019608ac29a81370e26498c0e18c07184a07f68bf8c232205070e0e185350592032c01284bf026e1c4c931839f045602b4a4882510002440c4fe8ea5069e135c763828113d9070e29a82c90196015401284bf026e1c4c931839f0456070c603851f184a308c8818a5d07520eb416941c38592032c02a802524c60e7c11580ad292209440009103067104de1158b1b03d6189442c938e804b12fc26b81fd004a070c37c8c4f0592032c4f683c113720b2409b80ca804b07f4627822703fa0ee40e18a3b0592032c29a80250a4a2b7ca1786708a4b14141dc89bf071e19c2012cc4f0772149496f90a9004a02ec319942f071e304c30c89b704f607c476a42b9878207bc73c4227838614d41138adf1411089e0fe83b9038628ec16480cb14123a8c30c92dd21522eac09a86330d5a304c4f68d6d1da907f60fe81c300aa1be44c541fd83860154113853515be29b44b981fc844f21344c581fd875a148c8938024826f1424292853d0f92400c5e886af0f96403c1408397290a1c9c34385f5026d070e26b92070592032c1de8b23115a1494284853d0f92400c5e890190f96403c14086af13e226dc31d83970b0a1a1c09bd003201206141dc93ed273a40645e88227026e16b40e182b903f922b69038b230a12015445689889647481c5918a3b0ba2313c4fd4b239476174402a897309ae4ba461b4a3b94763af256cc005042a352a04cc23101a210f4052809894d30ccc084810b01aa1d9a51dc5351476481c38c4a3b8d823aec8bf8d1f15ca0a6c6ab49378ab615746d146498a86192247ad0e72811238e96788e2918323048b2447b88f65112477c3f90851238e28b82d505ca07245ed88f50955224e84391ba90ff1164083476989ce4a023a1c1a1034a45148ea46a1a3aa012c7fb4645855a4e5a2d1c3c526da06822bac29d1509100e78b864487bf010c51d43259e964d0a17fc08726ce4a8202ac0551d790b666ef816d1a1107361e2818b045630e41cf9183025d067e29a84db09ae3fb20bfc6a105b2240a076c2c30aee214c6b8405580aa12fa075c89326c9032672b84b91f410226035808680ab022429a8055240e032202ac0890a6a0154064cadf0e2d015604480550592032c63583c507320f4c386833101d6035c06d80c907f216d49ae92f11bc5032616480cb0112015438683c50732)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27843e49003136a0e5c26687270bea17f409c884526961e9434189e30c7e0e32175c1b305a60b1c06093a7163e301c25f8aff09c218744c389db05b743841d442d3836627740d982d3163e0f844f542d38366243c169829d13690b4e0d984bf058e03046038d6508110b1e0d9890f13d20a9c4cf42338be60b6a0d9c4d70366217c8bf89f483670b1c11982d303650b6e0569056836712fc060819f03662662061c0c300090b4e16384bf0182064411982eb103e1c6444c82cb000a06cc0614233858e12fc06083930466067c4c9423385a612fc16d839d0d3603042918f2f07721b8c1e0900920064fb438288a106fa0e0c11986ad03e2240c22d909a8727030416384bf033e12fc16d85d115ea265c1a486b30a821f343948dbd28310b6e16383e9097e03040f4853685a70b6c06082c7097e174416981e913822f2451542db85a6148c50183ad1442220450142d3858e12fc0608af5033e16b2163c2c705a60b6c4fd84e10a5d0b4e16982db8a12148c41842d3858e0e4c16989c712420a644d842d3897e148c0608c0705a6062c1f88c570e7202ec31982db143d0fc61cd8f150e890b4e490899907720b4a1c9c3e90a460b1c4768a08858f0e4c06093a707e2132c64f853b10ea27141a486b30a8228743e487cd058e400c39486850d1a1e94a0c874d0c7e1f7c14c85d48a7715043e490030d660a9c81f89a6899703043f384be87e30e4c0ca83b58996246a1c9c3e9097e2fac2a087cd0e521f2480183930692213c22186b309761e94a0c86850d1a27fc2d2863b071b15643c9838c8753062c1e0822b0736415c1c480af014e0b0435f900b00510e4e29a84db1d610e3624083f907e23a9a163c4d70d661b7449a87fa845b08ac1e088f90c9608ac1e088f9209607c40be869504a50306163822d018200740d989d8858f0e3411682c7032a273c266895b13ad0e3611689d285e3002c4e742db85e2205c3d242c78182007416383ad071a45d2163c22d1399099e5858635160508b6163822d032a030413387c705d60072133c22d058e065413380ab07260b6c53543938182007411682c7032a0baa133c5230aae14fc3e4900304cd0b1e06082c700390bae0d98a1e858f375c3e487d320061cb48f78e7113fd099e8f78916818303044c280c1037a261c0d980c1037a261c29180c104ce262c1c683411ff619044c74267876e030417584c51b2a20aa060c0c111ce274a060c3eb018206f43d889e0818303041f5822d143e12fc1f585d1058e27fc14289bc845b365411640c18182099c4c242eb832a2662133c0c1165e241a0d9c5090a460e4a060c26701820bac4ec850903650bae133852f05d6142457f42eb84ce31e2060c90d037a099c1f5897901822572133c53b05d6065413342eb8a760bac1d48beb0e1a174464443a9876a0ea44a342eb980e0ea41758c0691030e34600453b9102249c29d8881130a365445549278a46220449789271b2a309a4abc753102e49ba4a3c55715a522064a389d7110203944e789479102481480487c91bad220644089570aae41c2440c2eb07d625dc60383eb0512251a175c55705d5218e4da90b713c102f649880bd14ad0ade58b82b68243293c09045ad8b5a264238cc719146521363e59155136920961158c048f7706bc4c347b18182263a38cc9970183220443140bd818202f453a463986b20f6a28fc57708c1137e359944c856f2c144ac41bf80d20522090c94f1d2a24aa087c84d130503160918a008187271c4f581cf1361002e055864f0a3214d40058713215d002e25f8517090202ac3278519003a06f4266851f0f6218e438c839d07f23e4c35d92af000a06fc5d1803d0f2a08b48308811102e137c17880bb018a030c775800b026a0adc090810e8e3302ac29a8719215d1ec631a83490d661e944ce88130ba62b8a35dc6252331146600e846d003a02ac25f8a3313ae26bc1a48f270d0207ac14189c4898312fc3d8809e83d302b431283a3206d067e06b8ee6815702ac0cf81e9004a102657a898683d312fc0d781e90a120a0625f8535294a261c14081bc83d314d40d085d12949067e25f80ab003a0b2c04f80d704ba133432a851f06d2302c773819f13c213942788135178a276c40987bb0d761de482e8729000a130419f8d9b247e16242049419040a07a2055c46d01550c2e1a48d60834306bc4cc40ab8616068425f80ab032a2bd42708519133102ae18581a1097e266c055861913dd16b628f88250a0a16b2055c4bf01ae0f1404c851f09c22e744f680ab14023a8c41285ad8d1e46c492f430b834216b40ca830b13b116b60d085ac93df2e74504499b95ea2e744c545ad84ce0c2e185930a84cf16b44e641a1897e06bc0d082670ba226644bfc7910a33035c77389fa84cf06ec25f943301ae1e4477389ec83430b2425f81a10ba22a4413389d8834306ec50481bb099a12fc28f8619286627341a48f2726161e443478519102e27b4500836b07c627fc6dd86410286068405d82f0815746141fc80ab1fee2d82140c28112e702b4803495181a63bac0348108898b29cc2628a5491ff1acc68f461b8c3627ba165c61d05962264056919a8a331a0434785e10a322802343c6bb0d0d0d36263834c91c706bc4cb4287899e0a1a36fcccf0dbd22fe1e092d2915f521c4d64877873221da247c50d091d) (ReplayFast.packedGroup 6 0x204c3bc905d0e524aa44df851105f60e641438787114a053423a82b30d02049417b8bdb09550d8635a83b30d1231143bf83610fe520ae2d6882b09b227044df884d827a4a3c422d211115920ae41589b9061627144e084cf0d6626f431a88319f76200c7df482b835a2bd44e043ab8756255ca3b430b8b5a1c44185881f89b21542185c9c1137e11dc2d6871109aa0d9c4db8bc1136a1a3c771830b138e4e9c4d947e785360f9a3dfc1cf06d11d6e64184f10d4d1cd62ad936e8c934214324463f937617e450a463b938a134c5094579827a04fc53141db831a062c0ed818101aa1cd40048047029208465c18bd9170a05545f641db86e20ef41e980030be60e0c0c68371077a076c44e949104a602bc15693050ae623dc0378071042221040ec82e5260a000c2f9818b0af218fc3378711297a120c31d463f9706227c24189ae8af313ec86b864b0d8243d2108d491015e000c2f9838306e2094c0c684fb04ba4f1c9db81e102521f9c75785790c02000c5ee8be71702197410841db8c7e414c006807100ce51cc0ed8c3b18fd18fe0c7818b06a6037c0c5818d266e000c2f9837100e2019ca398b930c7e2f5c40a875b000617cc7f589448c7f062ca5e863b0412302231dc18b297a18fc3df863a8fcf30ec3f3800d0ae5205638892288ff700242b987f787060dc400185f304a64c8a3f3cc3b17e2316c5cb820b17191f6e1c0800105dd1c8e88f81ad0e451f5e3608d368fa735140ad8e5c8f9b133c3ed47078e0e1f34680816919b11f360b681731bb11f2e1cd91f88f9352ec0f947c7873e0e2454a8c4d01520db498747c1815a187422f47bd9d761b2c76947bb940e31744cb8c5d145604f43598bc10f63052c3608e608017002c9f440138016004a3d2c00b16951e4e00588d28f23002c4a4477580162cda3a6c00b15e107ce00581f283ef002c0fb43a780160e9a396c00b12cd1c9e0058b7a8e47002c4b6471980162c02384c00b164d1c160058b448dbb002c5a146bf80162d4234dc00b14511a5600589948d1b002c56e468580162582341c00b1679190e0058a9c8c83002c541463f8016290231dc00b154917f60058ab08beb002c56a45ad8016270a2d2c00b142115660058a228aaf002c48e454180162b2229fc00b135914ee0058aba8a73002c50d453780162d2229ac00b12f9148e0058b328a430edc920451b86ba190c3008b651ba1146603b8069085914267768e2f1dd1141610b82151731133621884cd08590b6616c8ea489af257c26b44e1940e06b44cb44d7819a386a266c4d923c1132e04680ff27c5130650481ad133112fe2f98617000608b225dc00f001a1e0c07344918c9611ce2b8827c88db1adc26392a90f7a1e8a22dc58d07e910fe37286e7064110de147828b12dd10261b5911287db002c4fb43e9801628c21f3c00b145d0f8600589d4847f22a411e823f1ad10ed674c8cf702c6387a0c2c00b1409031e287852b030a10dc8f78811102a205c391872b0ea6031a1d4c0731e0d0e4e3b783e71d750e362898e7686d3002c4f340c78a52282c32080c708e50d361d5931486070c0c3c0431b8ad6042a178c3f919061bcc25142eb869a2702169c2d314b21a2452d42d38d1629e2163c2c71e562e9c7be86d31fe50b1e34087c1174e3f9436c8f7e850314342c24267801642020f4c00b15da4df44b641bd837a2b343458a9a837b1a243478a9e837703f407a8cca8373197c77b41b380162554496934912e906be35286172761068629581850e1104e635983b9257502ae263845521ba123a04fcbf308fd00960059368803b11dc26388a6801700940dd8025001614240d9801d034206bc04f87bb13c2279405584cd027227a44268520813f12fc4b9809e835f148c2848efa834300741de80250a6a513c0c581a111aa027c115874524c631d480d84be803b142401281af037206f400e8280837b11b44e992cd0fae20020dcc025037a23540d0c6e9034106ce00580250a6a50aca5281b313ba11b450141a188da14ba005c0250372002a0cac43f04cd002e0058195124202ac51641958016065400589130156280a0cfc4bb0fe61fd4801877525561c12005c025033e248425f81a1036627ac005897f1459002e50f89d9145a00940d08523099a002ca1a9060833f0b1c1da82d3076a12fc0f4809f073a442c1ac82eb033e12fa175c025097e07a41f6809f0f760e7428d85350fee22ba169c2d305d628ac4e9828f13550bae17582f116550bae2668523076e319429c8519003a141417583451e6d0bae4d4800b134d0b4e012853511c622bc14790ca858f009429a8913294a06cc4ee82c713da1e4450142c7804a14d4a5284bf09ae280c4ff819f004a14d4a528523139a002c7519060836713040de40c184560e7c18d8c4d04a1009601280c08273302c1b484f303160e32060c1390366030405589e4818306cc16389eb027203044f482d313ba0bac4c3818b06d2218c2798c0b071b199c43542eb83660b1c58f908913c10b4e0d982c7163e1242163c1b3027212fc06081e9136a0b1c4f485d113ba0eb41c79174858f06cc09c80c1058e27741de839d05a6279460583d309c22dfc4ed42d38366135c4c381b3103e2782163c1b3018204e425f81e9053e26d209cc1b313ca06cc16982c7032a27ac1758b1f29321f2c8078b41097e)) (q (ReplayFast.packedGroup 6 0x302c34a813d0d3514ee09686310016376a13fc0230662481c1b4844b0d35008e90383c10a760f6c885874506da0dbc1ce83290046489c09a80bb020617fc13f869510ba1d4c40b928f0d3509fe38886410cf2261c13f89e08cf3202414d88010e062602320c99710ba1d4c40b928f145517fe1f48711146617fc13f8a45053629322ffcaf305362b1213fc27f202d14ee1ed83c1240e442c1b6839d07360c9c0f88273158214ec2ff853f0c821a3433c874c8d1b1efc346829b13d11efe1a28e7b039e040a3a6c7e71105190656086631dce00142ef87bf110517fe38885130212412482390310c921a9421182c68a77481c1e0910b06da0c9c139839b15820e741c586330c8214ec38885ff0e9a40c44bb474d8c66442c1c5839d073614ec38885ff0c761b3614d81028bff1b342fcc5ff0bf22a1c55e45f98bf217dc54045ff94262a142ff8ad68d9b486c3668a1315ae241452146cda436260480c8811201e26c462989a48a7714fc90383c122160db4193827307362b041ce853b0e9a190441e89792366109c366497995821d344bb453ba2160e741cd8641240e0f041b6832704e62b04331853b0a7e25de1a88f7b042e3bc229dc53b240e2b042d749758bbe3a041108e7a92e70f0493a400784d6001a320c6610c5914ee2fa86410bfe14ea4b7c3c11b1d194e2f287410ca525b62de92da92cf059c0ad8dcc92c3337c0a98cf0818b03144ee44ab92422464255891089af18c409684d692bb257c70d461f8c6204b4066895f1be9071e37e9067038e38b204ec09d0205183630f860c8e271c4c152853e8e271c4c0c2495b80260fa2389c01307d21954374871327c2040c14d853e92af391469681631ec525264a48ac292ab18d431b8a8a929347fc52145eb8bd611824a3c901000925161c889b091032204509493585a606b4594492f8ba61382496c98f124f06b44ff41978ede065a10ecec31a06058c715420396ca23e41018ceb02be3532101c15b02ea38d4101821d1c7a39942c890ea923b38ac76181651d3d242e08988f9898a06b40ca4113822605dc0ae8e6682273dd40af8e4a809f013c0898eff28a523b62538f0d16e9139e273916691c70d7447148e9947a2a241f58aaa91cf0d3c55048e39aa21b12444ce79111123861cf8bba91ab0bdc15d835a91a723a47b048af895e12c4736451b825a146a455ce2911563402456c49b28f122ae0aa8dd8915304f4501479d873e075c3ce48a78d8223fc75d42ef86b60bba36fcccf0dbd22860bc8e248dbf1b7c450815502de3892450ccfd02b2338244fd139292e10c2440c6370c6a2c32427c7a9034513a62748eee908b13a46b547fd988e4aca2beca07056628aa0a0c14114550cee5128689146505060d5891f035a284c2be884f140e04f40c8870f14660ee4359928f156e204c40b882b0ef21d4c42e9207135e02ec4fc814b0d820cec0848c0302821ff44eb457d835a281c1cc8bc1245228744fc857d13ad0ace07482b2901b211493743ab875a49bc409905d115a131c29486b3101a055c95d42b385660eac4cb472793d2048c51242b3923e0f9c159845514490ace2648c670d660acc23a813513f20f0c43480130e4d21d61d68bd290d70d2422548638e1e2f0242fc515177d19e660580d7077e004c389867911c20f62427c0130e251f563898aa88f6f154489f854a8ddb1acc3764639955218e21b0c2eb06c20a2408145218b6a0ede025810a86c3195422a8be1019e034c992813518ba0efc175853303160e6c1e983310a42152c0c384c30faa02b408587b70666021421184fd0286044422f838906b20724a12868106c20edc6b0852d25760a3c68f43619ac22db45b48361168d1f560c583bf07364c945f080d307a6061c8e885330a964f8422a80cf08821edc2b58835028640ac1ac800121c21cec17b47b782160ccc211902b08ba4382290d3e124361954327845517c2033c05d8c5d264a0bac28985470f6e0ab4199808502861b043ea85211e121c045cf87368a43083c8f085208fab18dc3e6828f157114862b084d5099e14845b447b7a7c2151c28984eb077e0e6c1e9845517c2034c992921b0316042c2b580a9106a045c0a183890b6a0d64866824328f248e2349c42302150bae90d82eb13a2115629986a685d7115417585330f6e1a4c0d247b7a4360f0c31a830113951a4e09a854d8d6622b4908903e89570cfc1b0447588ee0d9a22ad21b13a50bae90d89ce82070a1c2d682eb1056260c2998103137215344e39325026a0d244e0844b8a521acc26787b6820720ac4c185ad0896115490d810288ab112c42789c488970eb417582870b5a20ac4c1853308964a344e389bb0a1e414440090030fa90bae2d684d9137e0a1c09189c10a520a1c41589830b5a0bac00e89b918ba271a143c28708ea271c4de89b90b5a20ac4c185330956242c90d89b323de204480784550d4e26fa23ac475050e26e42d6882b13061c2c4e286932436213e154890a8d2726cc23a8287137216b438582931389140e344850d0d2511d64de8503138e16b441589830956242c90d89b3050e26e429991ef1022403c22a84748a0720ac4c185ad0a6614542a744ab850e089c4dc447598e226fa159c5290a064a6a143c9b5050e481c4db42878b5a20ac4c189b513821acc2948be1264a01bc09a83b31796) (q (ReplayFast.packedGroup 6 0x155a00dc3e700364f5434a40278026155a00dc3e70322009c4ad833b297a06cc298801b0e5a1a143c8874e80374e9c0d985d1033231f435a801b2692148a0ccc7050e3206643a8872b15ee14da0d9d3a7032207cc3c881b286771afc4ad8535035607cc19d4027804e004c50481ad189e1afa19dcc7d0d05009e25080270dba0644391872d03e61c241a08b2c804f064419d84750e46128436e872d074e07cc38480270f0240246ee8536894306443918c4e88eb004c38b833b87ce1c341f4426d86fa4dca119c3c318b206940a18dc082830b741de92c90d6205041ff871100461fac1ac863104660cec4f442338c5a134a0a0c10b07fe0b743588711077a4b240118233098618b490d842309a6284c414814114ee29ec23a8a6284670e649c783ff077a4b2435887110c5a042c16e921b0046041c11984e701a203541998085057a1284279826c89430af4273862d0a9613ac136ca9504d209b43b7814b023a0b94269874d084a12843d688db1509128636086e7028223242508eba8edf106420f862d1df21d36509856110520504373c4d514ed0ffe3a2822b0d621c441de92c90046423c1ac83ff200e1b9c3e190e087ff0ef4011822b0d621c44847874505ba4b241ac91cb0f06401c0958181015a23dc97a936d07ea084463a436da1d61ce216ec36d0e8a08ac1cd83bd2592008c28884d90d4e139c27984f507120ffc25282dd119d0ffe1ff84010f8a30c4253436d89b20db4118874d0212042c06a85b508020fe405b474d8046486c1de836d06de0f4c118814b06b23bfc19944a18ede2b921b6c4a1077a486c011814b0e9a3bfc1b6474d8e9a042c08380d106651d36011921b02961d341de84a128fa4d9407f84d90dbd1d36011921b0e9a052c77f86708e9b19c4011921b029612841de836da4ee0db47c044a18a221ac438883bd2592008c25080990e9a01043018029024a04543ad907d0fe6136425147f38e6a413c837474d89b21d323f3cfd10f7f19647eb474d8942042406a810b0ece045409283bd0a221ac438892c90eb644cc83e84a289431d341de92c90d621c442888023020e042c44986c100820604092811509b20d643df84a1084a0b1a3dfc4a3277a10a23a6c3bd0046011ca3e80b701a24d92397c8c902051ac60118679877a18e2269c6550d82137c0818fd109a618fa2ffc4df1d751616345838b8d1e289a1b8cdc902b6336a19ac15b19b10c2e2af945e80470ef418583350ffe1d141c583712592008c90387eb0bba16143458a328bbb2de42ee458582062c3c4d744978d161a3c5bb433b820626bc19d8b0e866b0c2c01183bd062a0cd4237880320950cd6081920706161fac1b8921b0cf2161424b8711066a2c842a8851d0bfe260224bc33106160e2c90d9207092d161633c833106160e2c90d9207092e0dc433c868b06620c2c01186ad0e22154426185850a1e0cd44d2467986e2481c185838b0fd6008c18b83bd259226c40e78a330e2219e47438e39025a054c6f34335a40e0c2c3f58023062a1c4419a438b8caa0c2c1de92c900461ac418a88030e720e2c2dd87351df10e2e32a838a8e0709dc762827a8d630ef418583d306de1d1432a92c90046200c13c81f107171af42af89630bb63be21b8d207133e481c1c589e906e21d143664371a40e0e2c185921b06620dc21c5c30b077a4b2490d80230d5a481c40a838b13d6261c33c872e8d3b10fc48146798d3a0c2a19ac6790aa2109c460430ba40e0da490383350d622a4444c830b293e14fa358c5a512b61ac492d427f866a008c1de827f27a21d32358c0230d5a0ef4381836f0e9a200480186b08e9b302c8c888b88e072004801833500461ab41de83d304fe1ac65e88694866b0cd4225895a8c87177c73d43358a7e1f9c081410f86920d4432140c3907e082419a40238046004c08783e880470ef4964810f004628cc1de92c9021e481c23787eb0185008e08783bd259226c41de92c9021e008c90d83310d611b861208b3a8d6326641208a2c8d3b1c4440f468d8a2a004a13fc0d704fe45f47738ae68cf30c949008605911607fc42d444b8dd24faa13fc3c101ae3bac18988b88467063c0ed90f0821f008c198920704fe486c0878711092e112c1198605130236bc906899084672044409900f0e5219e4081868d0d164f9c92690c504662832346c99f13c6174c26a86890dc119e6404934b13c518161dc904513c2285c4d383952419112e9038023066209fc90d810f0e220dc413f920700460cc490d810f0e22125c1e883c10d16112c4c989ab0ba60a6c081822b12e6223c33c86e109861ac42798605103a226c40b80bb25121d4c0af885c8cf3486c4c9869d0fe5112e26786790896260233cc68b0ba60a6c66b81030fea08ac80790c50be64ec49e386b31fe5125e4f48997089628aa087c27f2436008c198920724c6040c08787eb06e2125c4c089ab089704f42254497839e0a6c63b8f1c86e327a44cf898713ca09061dc8f36821f09fc931810324361ba49038551021e261c1b889df164213bc120437187722adc4f2410fa40e008c13f92630fd615441e083d906e60dc4081921b092e043c29885fe8c831804701449789d21ba43458f1b0c62125c28e81030bfe043c6348992848303b426c8631048117fe34584c306620ee495d86b3293e26aa13fc27f026a) (ReplayFast.packedGroup 6 0x8ac06b868d09de151483386fd021602a42b5824d10e2071c61e826f029604746218247041a229a123c74d16c9071e1d18375057a071a0c0c4d90025028600984d9014104c6262813d106d028602786bb00261a341d186e30302065c050832b0262178437e85f30c1e15140018441021614041238c3d0cfa11fa098c68d009e0604050832b01ce01cc216862126361f3c0099273032e0d8c964837902621aa43398677065e15221bcc42d092a3b5c75d8e790e5a1bc4149858681430284195c0a3021502861d28181032e0d8c00992730f9e039c98d805300e61674050821d07761c3c36083310c9e1a043a6832b0fa6131441b813d09be3982195c6c11d7614ac68f40a1878e1674027842d0cea1a5c00992730d1a18841bc804f0d7603a411c86e3092a176c8d68565065611fc2208bcf0a0215143a680a08ceb004c346804f085a188493992e70bb5028675380a119f5125632784948b3b1a34027842d0c420de41ba86bb002649cc1d184f90bc21bf42a283c702161bd4126859d28d20bdc1ae459da3560caa24ac8f90fa5065e00f801901cd060602786bb00261a341d186e30316317429980cf01a6042c2a7856b01522bf40c0819706ea067424a85e1049a1bd408a82f70a930d5c24dcb250d89125634683a30dc61bcc129859d05da140433a81150d520c46173827f0d890bb627b8441023a0bb48ec41978316004c61e811710d106061bb90b52055013e027849509360602027c197043a013c084421d80261c3c1ed404f809e0606085868d074602b4588404f80261a3488e821d097608749cd8013032e152434f868d223a49cc1d186e3021617cc00180a31712091c0a7946d110e013c54a8a35030209fc327890b0769087600981970d1a44741d193b70406053c6a8856312ad080e0548202832f065c085420397aa0d8a0cbc68d0eea07ac1d18b110152125400984f90212139c4768197030221c40928356832f04243ba83a3092a07ac054868d0026139c47688870bc2091c12680a3223a17cc00184f901ce01cc00992730c9e047c19887c5187a0f1c1888203043a065441b81970989125634683a30bc217cc00186fd03d6004c2a2810b01462c4424a86f48eeb1a341d18775093649fc588810a8eeb1a341d1810b015a2c4434f835d0edf004c38785508ea325544a4474f8cb63da23a6c605179e34a2396c6f10566355a391c3510e451cae56882b315651c8e1a78ab28e370d445b247179a8a3adc0b38e008e1b34fc0b28ce48ddf004c37746ff8d1a1454377453da0e646ec13b453b8eea14ea25fc22b0c2e12fc06c8c9a85b7187416d45359bea3a840b38d3489431c4435841f78cc63c1c21840eb8c6218040de8df4801707dc3d286c1015e035c32a801b0dd214bc2ab83c507da14d48948bcb0766036c40987790e52002c1cc9367095a1282005c6e900164efc0d2400b89e242fc00540af815e1864075853d0a661a1e38b80250d823f7a29ec0af0c3a035c1e286ff034903ae057861d111a035ca3983c50a7a00fc58480b1003e03aa29ec6c1004a035c07e855683ef195406b85570d0e07da005c359025a002a19dcf071e16104a057c0d7078a02bc29e833b17d609fc38685330fd21d6c8a586c101b20ab40588c6b0c3e1c6635980fc8677035c1e2874506751c3632a81f780361ba40fb453d81ae0f141ac8c6b06771bfc29e40af81ae0f140578bc50a7907de0fb833a801718c43ba810f001637d237fcc99178a02c2343c7c906ad03f607e8eba81f303e46b745378d821acc7b6423f847e040a26dc93b127e319c49c433b804a2b3a143c80b041d09fe1a888e6839b0e8438586fe828b01dc78340d7a436051413f80250d82035c26d8b711f7d035e0e6833124361c4c0a2827f01ae0f9c8be83c5202213c46058135193243c431c8c830cc209ec0f283ed0d0e1a6a0e6d21b028a09fc1e283d306de0cea0a2cc0b039a2f140a241cda4361c4c1f380d71dce1c340e682c900261c641f485a50d3614dc1434719a4360612386d21b06d2486c00983e92436302c09a886b0d350516605921b00261c5c0fb870d028a0d6c0128f8a8e1b302c06b83c5193208c413b83131edd1c261b48b9d03091bbe2ab86ef0dd2006c382c2a70a7d1bbe2ab81f3240e52ea295c5290d66133c95d41398a5604e225bc477096d0b461d982d0833f0d2426786b30a52067a373c61d0cdd1b763598bea8d7f386c70e86c91c1d0276487809d13bd1ad604e8a0c8d3304f409d8aa28d0b07c4866889a8017002c1b446838a521acc1a788748b4706b4483412fa0e6096c218825b062601d498192c11752052c9d9936305f204bc90d84290e26004c1f3866910fe1d0229bc3ad156d0db61cd93c7205a16341b64535804a03f607e8d488a470aec1dd88a2867b0cf429f44d382160424051931a82ff1a640bf44a1914a32dc3c3449787321bba23ac49713d10d0644787c6866f52941a08369030a1a5419b829702050cde0c2834b181e07cc2ab801307d20e4414583e110460cdc1f64341830a1a54a528341074e0b240c2834b00260fa447e8ea5052e43b438d8a9110550e9e164835c86830a8c2ab433b877a1eca0f3c3ed03ce0f82133c53f051a0f82013c22b2382168a00dc3e9004e006c0f4c185054614fa04bc097071106ce13381e88037006c1f4419983e6)))) (q (q (ReplayFast.packedGroup 6 0x73e374810306ea040c1f783690aae14fc0e78005241e154c29d437586ea155a200c369047214fc3f5949e837706ec6ce43e587da04ec34a42d18f26155a148c6fb0211030e42a80c2850f12c47584231877a08ac1cd91252742076ca03903704a2184c93341b386d646920ccc0e9021f043c2ab90b101f206ca087c2d1004f155c809810f297a0efc29f85a5033218e41188291050e401c013938f23ae328c33281af8df200120ccd207050d043e87686e90aae404c0cc810f0f4a0eec1f2839b06d223cc133868b0456407c88081af0d2a1b0c7b543e58b5a155a168c655003612a41f442878aae52f42d283bf17660fa414e8231050e0a4214ec0250a720fb41b4868b0a5a0e5416842918a720f941f04287a7c21b0c3a242318a721694226810281e703cc6a442198ada38c466241e9878208ac30141b381d206cca038d0b043106ce07490c323ae50fa07cc1b30532040c0d982a303d203e424087b50a6e12cc0c584c724e612fc5049023025a2774062869124e612043bd41b393460a7408182a90f6a062c25981b3204612fc4d741b383d20aa407c8537135e49cc4d88cc1133d03e60d982a3030a06cc1518a0109661ed411881b304560a8c1e1853d098e13641158533078603a46388287052235442a080f908023a4477a842b23ae1cfa07cc0e918de03a46b380f922323d422a0c6650cc210c477a8089209512fe1e183730dca1f1a148c18b0522408c3ce83d6850f08ac1e1818b06ba31d41cf8cc5097d08c621b81b2844f0a1c22f41b39346089c3e481b3046249cc4d841b38f921ed40d985410bfa17d411582a90c360f9a3e4c0e90f922faa075c12d01d51f264d183910a6e1a0a3e3c4bf21c11ed674787b48a6f14dc0db87b48a6f03a4a5d8c1b01b212cc1e18533034a03a45f5818b036e131c4d18299020649cc29b822d873e30e41164537836e282409a84dd90d62772259c35b0a6d032626e80c9096612bc728453781d22fac13f85368f232ab43448ab48f0f1e443c347c5886e089c4d146d19d7630bc36986d11d7d16b62d682990a7d1f0e9ef839b06ee3bda2f7c08d20d516ce2d985ee84630aa44d740b1846208ac058467b8cf61af23ddcd7b1d711ed64e6828d13451ece0748ed9048d15d62ba82a3054e0a6457745758aea0a841548a7e8aeb15d455947ad99c212e467c47918552265a3c3ca07054e28f22aac555081d098e07180e100de4c9212fc78704c6097c71f47879b0e09846c6478391be1e0c7ad84b91ef11e0e25888d28f031e04734815b1a9d1e0675d817502be33ba3bdc6311bb51dd657a852e85fb15bca3982fc8e9f409471884608e9b2f6c7808b8920d51cb6869840e8e271a040de839917820534848941c8d271a4c8cc44d39922134a386d139242e32442164397872e040a37fcbf90a710cde19b853e8dfb3f047db865d1f7231b47df86c90fa23ef237ac555220d1bbe204907a856b19cc15a46c5883245b20d8c981121206c44d145298ba62422263ca07054e268a21bc2990205095612a8912852b3b6c4844247898e091c49c8437129d091e12382951511131e5598247123d0e8e29486b310e90de61d1837882a3131c0a846bb8e9e3d92101c203280d14f6843853c8a470d4c291469f92ce25820d9c0e903651a361d6880c886f0a3421b445b8cbe116a33ec5bf23e519de8a580128ceb1bfc3bd4621a4e2004a0e6c1cd0ddd183e1b987da86c30d8438945ef90be1bba175c2eb0e25178650780128b47321c009459d8dfe51c22a4c023182d05f61e0817c89770f0465244b5887e2b6a15bc43f128502f615b80bc89370d8c0cb812a809f013c4ab4495854a0a7c1498a7c891f36645f592cb0a5d0fbe2ab855303310ec61f6869506d200941d843a3915e399425c8fe487270e4c64943799ca63ebc2598fb086bf17bc280415182a2123c344850d06be1ed493243758b4a113429c432b8cd23be448f4311910e053a07cc0f91a590bce1a784b4848f0a8c12342ef800a085469642eda236168c4894247854e0a34585423385160a9458e41c39fc23afc7328faf1b6629bc7f2418180d24c0c3f6814882f301bc46c4015802a004c1d1817918ba13e4654821d25920f74277837506ee0eec128814b010615ac614811c82f305e4009868d223a06020bcc2470026005493983a30dc602140418427111e070c176864f05de05e429982f304661d3a177c2ef0a660bcc7b2823384fe08cc6a842f386ba08cc1ad42ef8c9e23e47e242ed81ae08ac4fe8b650e3624bc7b241c3849a200c3278ebb045627f40e18e9b04fe408c6a8424d9ee63aca123c01324e615f400983c90e1e087496487bb07760d62120c56b2051083604a8106838f275c64289968303004c93985510e1e06042be82a5130226ac5b28af4830315f44d18a0313160d441204179925e2d92068c5d31fc1013e38681792009005600a868d009e10cc310801324e603442de85da81a3013c2158015802a0422050c5cb0b7e10b200ac3ef002a028406a80d100260ffc06b802910e206041ab814b0935060605080d501a200a4438801500260e8c1ff80d7152e052c1ad82ef06220bca00ac1c70302028406a888f01a208ac06b804f0d76004c34683a30dc604b425d8a9700520054a3485010882179c5ba82ed04a5071e0c080a101aa223c00983a307fe) (ReplayFast.packedGroup 6 0x20fe35988eb1202345a41ece4109623cca41ccc81123d16ae190864b0b5503d607a8eb2897f12fc10a81ff1a451cbe107872e906b144c0c790328d6b1ad4347809c905721640814495802a0e849bb4289892a29fc1448a888913508c624400b8912002a225c44b00150eae1d5800a83330664005438f871e002a40fd06900150c16182800a87df0fbc00543ed87da002a362c6c500151d363a6800a903b3c14005426384c6002a3d0c7a100151286250800a83030604005481b9e02002a40bcc1100150ffe1ff800a8283050400542dd85ba002a40acc5d00151d6e3ad800a901b213c00548099b3e002a274c4e90015139e273800a90032114005445588aa002a3dbc7b700151ffe431800a8feb21a400544cd899a002a25ec4bd00150e361c6800a8fe732a400547ed90ca002a0e5c1cb00151fa6446800a88df11bc00547db9176002a3eacafd00151f26946800a8f8f31c400547b999fe002a3d2c8cf00151e7641a800a8f171e2c0054793983e002a3c0cc1b00151dee43d800a8ef34c9400544f989f2002a3a9d2c900151d165f0800a8e7f2ec4005471397ae002a388d27300151c3e3f4800a8e17452400541a38346002a384c7ff00151c16890800a834f069c00546ffa23a002a37cd14b00151a9e353800a8deb41ac00545458a8a002a26cc4d900151446288800a8d871c2c00545338a66002a34dc71100151a56387800a8aa31544005454f8a9e002a2a5c54b0015151e2a3800a8a2b145400545138a26002a343c81b002a3c22192c5f300062304192804324ce0aec0e44647883a0ea61d481088c7f35441ae86ba8c7740ec7e545eb8016171428988f10bd60c8230dd1bb20e609ea2f1cbff0bc60ec230cc1bd1ed517f600585130b7244242a1864c8bf711a413d45f58016144c2dc86488bdf002c0858427084a367a2d6c00b0a22390a2d2c3b7085909563e282548aeb0a5c489455986a603320bfc00b110e05fa2abc00b077e14cc998932517ae37947088cd9042a1c4a24ec49d06c9154e17484a326890aa61548bea8a9301b478342a98a7e1b040a586b31c9a1d1c15485788a832fac0a586c10f0514fe35985071c9914ee01e915a8a73359c005453782a637fa298d073085914b60bb8e228a2f0e6417b450d9e124052263c4d1279e346a25fcd1104123b7a25dc8c50cd509d613a810683f7485c0fd43b7808a0eda0fdc1fb192210c2254ccfb02ba34b21cac13f027a29940a88a5e837750fc0dd81ab05a5067e51c8a45072a1a2c0cf43b5876a05d46ba43b580fa0ed40b088a0893b06ac2624489812a17ba23dc59720fd118e4a5832a80ab15d40818055123d1136306859c88973aa4992440d804e3fea200c54910f90fc603286f487db1c2c1f6862087df0f0c1f18ee710d2033c0a1833308190fb630c84e91e02108433743eb875225b48dd43e980e610b21f3c10919420d1a1f2c425287241fa1afc7811d75044e089891c812f025c1af43e1a64234840fa43b98e0e34cc443815b1c9106260c48f7c848f091c152891e876710b424e843080b3082402c91f111650ec6018821501010d261a489dc8757144c1318095011a118a1c7cbe1034e2dd438a438b8cb21c5a1c1c3b919610da639384751c210d1e33683a908590cfe50181ad13250cf626a8024866f23541ae4335956606b452143119cd6056c764430587f213646cf43039caa399c2578e7285b742b4839832685a3264451e8a3f18ce291214ec38b13d5025e04b850083e70014a47803d1a75079e062812d165237d20f2c6c11d7633cc47f41cf99322f1405b419b934626c44d489ab16ce14341d541998a660f0c3f481a502862d3a0c2cd5502b6059c7398e17206a42420bfc1110301043e31d81030bf618fa057c8ab015e059c0a98ce8815f0cd46e34027871e040a012c991035a280200dc0ff0621004e0d6839111222642005c00b004e52940098331066d004e05780270d2a14e4012801307d2006c081800b030a0fac3dc830307c102be012801300161a1a013c02501ae0f840058185051614fa012c00b0aae00940f987090d35009600594ba803714fc00582970309002e01383ed067a002c01383ed0a7214b490f88130ef214fc0f3923f0d35002e00d800b1002400c01383ed244214e200dc02700360fa400987050aad002e00581030e8a0cc401383ed02fe00941d98199200e02bc34a83e5250614c440988170ef21d4c182819b03ca2252057c0d7015e043a0ccc027053905fe005844b0205002e37483bd00160f9c40487d506d1002e0bf869501ae155c0cc8027001505fe0c8817f004e0ec20bfc02707da0cfc09d81cf09120ef41cc938f004a4ab49a592830b4a156440988170a2e1de43a9830510ba079405d827704f60e0c1c2864702fe19c41fc847a839f1e94013c53f004e12a40098557054e0f9a013c02707d2073c16d83e100460b4216dc02707d2073c1f3828f0a7d099e21e8100804f14fc013801300460fa490383e10d360da41a38374804f155c013853f054e099c9d383e6804f155c29f83e9054e099c2d683e705b6009a1bac68b1e4d073e0e783750206481c2004375839e008c1f0920706d22a4487690510dfe20020e7c6950aae0fbc1b481cf0aa614fc03f837507c20fac29c437587360eec1e992890456440425d8315061243b441c8b8507e1)) (q (ReplayFast.packedGroup 6 0x4b9c27c41018a5e4fd4347409381260e6c1ff8109020e00fc05181010002164c9e182430dc2481c20f869b235640c42ed842701061d6454a814b079e1f5c08941018126042408380ad084a028c1ff8015073604042c286e10d361a7c21380830666094c97f837d0272047c0bf825f277a1e94096425f8212107c9038eff16ae1f5c181884f04be274a427ceb702be3eea181c39506051f5e06488368273109c2738425103a04e49c985168273109c21284e7103a0cc420f93bd000a08bc3eb8837098a133c09c47d79b6e3ecc7cf8f4d175a3fd2370c4270aa11a7e2c6869b0ead16161cd870907a62ef42c68756845f16144f1868913d5024e049808d012a039c039805301c603fc98d87cf06c608bc90386e10fae4054447869b09b2126c360869e8faf1b8404a80e301260d8c04687cf263603fc073805300e608bc90380ad032e43843eb888f0d361f0c26c916f09361a7e34f85fe8faf176c3eb855f0aba1644220883d08551b8604a80e301260d8c04687cf263603fc073805300e608bc90380ad032e159c2b285bb08821b8487087d7107a137c1af483d89b215142a3903504224a2a3ebc86b206a41023e1c69b0cd51b8605687c2845f02b41cd8bf1045e1b8477b87c38bae1a1a370c22f0b76156c2b3839b02020054074837d06ee4334197846f0d4a02bc37087c30fce1f5c41b8a93196634340ff883c8faf3c646aa8f4f03fe00c23e1d1b511fd1b867e888ff0c17343436588cc845f02b41178377219a11bc2ed80af231508be117801507363bdc2f9858d0006189c1908709203e0d62117c39b045e3bdc3059014820316e47f1409581260e6c1ff83bd03b608ac9d08095205a4f1a04ac22b077a4e3c8168c7481270e6c04983ff0456501c128900717e1024e1cd80e302023fe408580950126095c3708757084e223a3abc6870bb51b86212838c8d1f052c283949d06ca39ca06fcbff20b60752038c07101bd0ec60b683b0865703ec195463d918218022abc5d1196a02d229bc351219d12fe2998779034a0f0c1ad827f0fad0ee60d5899287170d746a88cf6870714cc2a743698a6e15f2169c6b3067d0a7680e88d0843f2abc09e8a3c815f13640578189084e087c14e871306ba354432e8f64853b18c414e865d1f8d0a760de829d06d20d8416983450ba61a3c345838316e50a760de829d0c750da60de82a516510a762e983510caa1c541b082d30dc20e0c683421f8312109c26c821f0cde1b0c34d863106ba35441b48f6b165206f414e8b39166a2f94145899101ae2be214ec68905390da66a8835d0c623dac345829c843f13642be87130c6204b442741d1806200120c4c4d9025a07440c484d9071626bc393821f042a0da4389801506ba1fac6f0438b83a20624057838b206219746fe81671d6507460c480af09b222bc0e8810902160e2c66a83b91dba18049e191b483a31c9c0e8863108ea336a1dcc65d1a810ec6696886919f50da6318884e83a31c4c2be418989b203a432a836902120ee420a84210cde19a4361869b031100c601881d10eae0ec20c4c631276e3b741ae8d51267a06f47af81891de50ee61b484d90212042c1dc87130d3618c4335866f09d23b743e193c3103646d40de86010c7a380a1dcc35d1aa205b474b80470ac6056c722416d82da37b40b98dd282db059c0b68e9686d31364085810905d61284389869b0c6219bc9e194971a8e18140de42eb86ba354469642939a0a14d40b48cda815f22bc25f810b015e0bac14983b9097e1c54188cd531c26059c76842eb897e0c42149c4bf05261a6c274866f021210843e1808d103602da149c4bf05d502be26c83b90c6212fc0248293015e0bae1ae8706815f136434d80af0ade22942ab4293815212fc26c829306d222ca149c4d9077218c425f80c51c2211d4594829305d622ce2b780ae915f136409640c5818a1c9c29bc29f02050ee638984bf06ba3544085810907723a7225fc4bf0e260d746a88f66897f13642138537010a3f0c3188fcf037a088409684bf08ea19bc34d835d1ecd12fe32a84bf0c7514de3188fcf1f8606f4110820b0a6e11d477c8edd1e7114de334866f1dba1a6c1ae8f24897f1a041c784bf0d2a00541ae851b21de25da25fc681071e12fc0a58536897f11d477c81bd054a2ca4011879b226a0784002821703fe3d1a188c71309b218c408581091a8622bc0968707097e0c4411181bc915f3b3c0b3815b1c2239bc023912a86d31c4c318879d06c20da225fc4d90e2618c425f8fce86230c44764888702ce382a25fc1090216136438993c3037a0d640119497097d22964528d42915736949c348a582ce3ad229bceb50a6e396a451c15d1d75228670c81531ce922661c88a2c90eb21d44fa489587821c0a448c35d1cf20d6a447c69b0aa1223638a939b06b9222e0b48eb0879b0eb401383cc9107144c83c8f43022200a243fc119030104ce28a813290f71304344802490eb04fc09d899290e304fc09e898890d713642a8486982d23352432cdfd02d23d92431c1810f5206fa42fcbf51742010441d44dd898213740d6886b130d20ee1e1814310750dd64878375124100d6130803490bb059c0a98cec90b7420c112899c841b214410692d884830ac47b642038406090242cc991035a2d7242ace5902a637f2427c4750e4e380a422c1691bf5) (q (ReplayFast.packedGroup 6 0xd960f880230a26117c37a85770c1a13c438a854e81bf18fc164829b042e037c7cd428186a21aea132c425050209941b2827b271216fc1e0847286cb0ab437a84f10aa50a062c68ff70aa5099632585f48017002c80641018a260c8421d851e8087010c080800520e6522a129c96b14121a24359828083d7132401241d98a260762080c4170b7a144c08081d98642150c30485da8203106c20b806d8b1a3fdc3e4405785da33ca021c04317b6015c1218459114a01b40a393b705be30841fe83fb082a1064203800102021fec0a286de8203029c05681eb0b86171c20887590cd22a54385873910920efc1e780e70201015e0218bdb07f60764208805683b3144c19086112209015e02188a500da0ff420a8419080e104c78387590f722f6c0a38c21276e0b541fe83f90002113c3b9861d00ae007c43c847f106a14cc08580e30e720386176848280af07ac014805707761c2a02bc51300ae04640a585330a01015e273811c8087229403681d90ab6104465f80570be62e245be86f509ee10f407084330086021c8fd8333279e12f415e811d0ee60c3c0a540e18ab6104402b8b89197e172c2e385c3108e10740708bfb04a613e43eb937484a7042c07d85750205075e085805481c32e2437a843d09ee17cc5be90d90c4a03841ae835b03ae1dcc1878e330051038693f87390a5e038449e8745129620e41b286b31085015e65f845f103631540248057087a07840ef802905aa328c08e8249861e094c1ad41d9908e229403680010a260c842cc845f1fee206c12484ff0a96107420991bb03b241cc326826518ae27f2326c5990c9a117a0ecc513114a01b442383210b32117c7fb854b2376104c20e913903b21936084947283b3166422f8847015a07641ae87b30e8a24f43268ef91071211e2898846914b144c2de84170b260c84423c43b0a862e2437a406d914a01b445680ad108e3f9c20c8808915b20043a6484780da229405682270c22172c68d8801108d01b6456806d26cd22b64528433080e346a453c6b31a6d229620e90731a35211e3a6806d08320e349b347fb8642211c0ef47b38d361b9a123c7b3048d00260c680090ece1fea282c505000921d66878005042a085c698485d87d610c23ddc4f9045e2332089c113202a49fc39a4509825a04821b8c22f10ba0dc2266c50909991bb609d86ec83f302d405b86b1009602840fc46ed8d820ac467742b58b2a0ad20d8c1b1114d1ad631886c1056211d47ed469f88ea1eea31bd0730861168e91886350c6e273a1d1d02300a906de2d183a30d3e06dc3f4881503961cfc1df852f0a222aa435986b508961b0235ac631016a3f6c6be86b512bd06de1d181b717d627fc34188750e22009a2d1c3a3074a263c57a8a18874b263c0d58916874722b450b83a507462294261869f13fe287c38486b10d120cc44e78d6114310e961d183a5143e319c50c43a5915a285a1d1c5150d3e153c28e88a509860e8c3848bb309f20cc41d283bb0d021bb495d43a3915a1c442d1892d115e0d3c01383a3143122be5338b53176a2d52456c69f10d522962a8869f914a1a6c50c869f18ce27fa34fc69f142d06de4ff81b7122d1a7e34d869f08aa24b234fc6c30d3e22b443a8b6c915b1a7c1c88683143122963618a1e90eb1a0c1c88a1e90e706ac48c4869899e20da417ce9702be3912389c4d514410f561bb83d48aa7109c3e444a58a2210942a984a48df33c7c1048d2a8ce3005484f90310cc616e42d980af0c4118ee389909d0b3a0d722d6c663206114260ad815319b9133667781671b950dfe1f3842106fd0f9e26c8ca086ff0dfc02583e70b360fec2668887021113360a588e1091b02dca3e909286ff012c0c585330212023403788870f522a5c1bf811908ae02dc4569238880710b4201818b0a66042c08485a5011a01bc44387a9152e0dfc08c845709b21012201c42d02160f9e0a582bb240e15bc26c840501720dfc1f38545052219c40c6811908ad0f9e33784030c761caa1bfc37307cd01de26c810b0ade01dc1bf84cc80ef00040a582bb0ade01dc2469137003e0dfc05b801504860d0418794372846104a1bfc0ad03bd0666299819906fe04240ce882f06e600041f3c87305ed092e34d866f07ce042a0f1c0af0ade092c0f144dd85e60d266a88e9685e70d7417983490216041c26e86c30e2218842138b650cda3b7458944dd86920bcc19f8d51020e0d7437c84d90a1217745bc91bb0f0604d426e450989b2042c04286a709de16b419f88170f4a047c5fa8425083214244348e471ee204f410b819e90d30cfc0af84dc8df318c449a8f6a86930bb4179c35d0a661a9c37c886903cf18c40f382f3036e0d220f3c63103ce06dc30f48698a661be4353863106ba042c04280d7020e3544075812d019e079c39e86c109be37dc14589d102462722320c46b1b510d8e23d870119420d8c0824121837a190205ec0bd02422f94281899086930d240f3484fa11a1c0439b450fa0e6104c03b832e8a17143c285897a85af0b5c09645ab8aee16aa41dc58b22b2075240fc20f23362fc23ebc69b0cd91b868bc81d28d3f1a6c4ff45b38b66207a2c2c6950aa10a1e1438eaa8af321c443a413b8af22d3409d8a7a860714cc690425f878620ec0d24253877e052a09cc9eb0246289a059c511024a02ca089d0151e12) (ReplayFast.packedGroup 6 0xc2416b811c8133275c141810280db108c0138007008a02b403686950c9e021c5c487352246420a043c0af1df2481c158813b02963982036c0070846011405280ad0106002426c8085004e010c289806d015e150c40d874f086a13f409b8675126e0e8432791fb152a173477c83c7061a06d2036c0830ece002404280070a261d7c5c484530e2a151426c86e30dee1404327946902360bdc31f857c808b099c37a4027884a109c4048027084e001c21285fd0086144c2a584e70aa213cc27a8ff723562e248668005008a020c05680a50ece4bfc036814b17ea220c08b832d01320c9c04383bb106e0cfc1098e9e81332e7c187915d0e69021e19383bb0426327401284c90f5501b60218007084a17f421385510a26152c01391ab008a02b47fb8b9f0e6a1a5437980c9106e0cfc3de8ec2808b4ecc6cc81bf072612743e64027884e109403640138bae17640ec4007800e108c0438007004e01141658bdb01ae004c021826511de0fec325835b0cd215dc0f881a8810f001c013804505962f6c13284d108460fe41fd80ed0c961b0c33486a30aee172416340458366009c04c8007008a010c132842307f60ccc04381cd049a03d4120810703b607a48684241800e108c0e680f500860994043824d055a09ec0f4c12f072628aa0d9c02701ae004c00383f9067a06ca0e6c0f50366001c2118801010e009c04c833307f60fe406b8013008a010c13281cd08b2041c0ed8975067e05dc26486bb10b1076e3fd80df04de17320e6c51308c23be40568bdb036b13844ba41b3800e108c043802701ae004c13281b3004e001c211808701320ccc1fd801304ca06d2038c8db09ce0af408e80d70eba09a4002821700e1070e659821706f106d61ad870b0782304c06f832103e2236a0d9c6d70502138207ac027000e0fe421180d70026099407a81a917b6005438540f5810e001c1fd8423002617241908c130e15021e013808300120264199800707f6108c132851301ea0f0416080df010e170419090850d3a10ec23082ad036600148c887f1042e084c4178f70810f001c013809906660f0406f842307f6020c00483f901ae004c13281a90b8a10fc00282170426021c5fa83130bbe3dc40b58df08353236c19e90d081eb001c013809908460ccc04180d726c61b1c009826501ea2f6c06f80ad04e903d60a5804321a2032419f40df80024edc8e58bda810f4d8c13582c10652139c16b8b8e804f004c003804500860224043933508460fec13d80690c9609ec5f580c9112a410a009c007008a010c13283bd00260224043933508460fec0138c5700d2077c3818005042e0de465e891a80270ef4003804304ca144c06b85e105ba008c25083ff17b6108c1fd80831002002c0a586c108c20ab4002821706f2004c038c3790e26070a009c71326c6236a005d04f0c521cd487c40078086099421484d90026001c0138071055a076c005845f0dea11743bc8815277e13a4333920718661b3434f891e80e3001c013801304ca037c0388217000a4d9c8fd90471785037e1de822b224a0e6c301932b0b0501c69d98745037e1b3448f829901ea32f4525813d1b15009e34d80ec800f004c132800708be00fc156932b0f02022413d8519004e42ac4b7402786b609fc5f584b30a0e3912003c265000e004c013806726ce420a013c04304ca10a40038027002613640d9807106b60f0415d80df010e0f7c2ca86a30de60c9206fc265000e01c41ad827b004e146485582b880e3001c13d81b300260994268944117124d9c0f4861d0b06146413f86c1078a0aa2013c35d098d001e0da801300d64cac37a84fd00e2037c0e6800706de326c30a862300a9001e132801300d607341ae9367000a4cac37a84fd09e209040d48027277e46440038c4684830bb42ef41cd9aa20d7499593b3078a0f040df84dd0d820aa206fc06b095a4d9c06f82f51042165464d82bf2859037e1ad81f1204615dc02a4071802601ac99586f509e2022400784ad26ce06d40218265085213640388edd04d209bc01380df06b607c43f240df89fa0bd42ca88dd22e21a8c2e4827f039a1aec120402786ba354431f802705e6190a013c0f9123d004e02182650852035c009814b0106002404c8333010a136401383bd09421b0406f8359152e0d9462a881b023a13f417282d7210609ac77c840782760ac4730436584ca004c1ff84a10bc2021496187352582420a06fc3ff094217849c780af16261cd4960402781ae004c0a5835b04fe009c36086f11d7639343a3833e804f004c0218265085209fc1ad80d70296009c06f82a509c1037e70f82a50275009e06b84d9059603b4361802701be26445e68a2081bf1b041cb887109be3932009c0830012026419980d7010a010c132842909b20f0401182c101be072440d9199015e10d48fd8937026e06dc334863303420a6c1a58365072e2e2c26086b300250e5e19f83ad205e28b21b2c02517150a6e13e802513222bd45ad427d940621344c541a1872e50bc50441378afa0a9414d8a4915d22bac50483970341037e13290830782020c00480990666010c132842909b207c41b282ad01be12442d0857707da18c462a881b0cd213f41358137171e16ba06fc365055a00140f885130c92008c1e0804304ca10a4221827d0ae2037c49b860d015d037e38a80df0af9))))) (q (q (q (ReplayFast.packedGroup 6 0x1b04203801d928e3b7477c40138026007426c80070842044c006835d06b601ec0c081bb018606a40da858d2356070c73c83c3004e144c08581090a9e029422980e7032e20f20e1c78f038614cc14841c38a261404428810a8377044c006835d003a001c87589370e2a2b620c0c421022600341ad801d000e070c81881bb0302073418a80a1202a1f9a0e6c0072369070e08986dc8377044c006835d003a001c0dd893721d646d20ddc7151a95044e210801d09b2001c289811310ee1b0481881bb236a02843868e7d1992405484e844d103207f43a2848f0a2e047c1ca81c3293a01fc67241c38fce060467741bb822621dc00e8007021233248da411389b2001c65c84f90376044c05741bb89b232e427c81bb038614bc419801d000e010c09687bb039a096c03f80fd06e21eb20e6c6cd123d06ee1b681c309b232e427c801d0b9e130c003812d0f76096ca4b877906e206ec0668dce8387001c26c812d076103ce2978351114d007607981c30b26004c2ed85bb21ae19f421080f3000e2e240e682450c4a042c37a843d16fa0004003801d0352091a00ec52f09b21ce4131874512961a3c48f8493051e03344a68959003a254a0e6cb890b26004c2ed800703ba077c39a81cd00aa1b3443b881503022f1437641cd800e042a079c5f30b26004c21085db21ae03cc22f85bb1b4a1efc289845f015a1acc24740138842004a079c593000e10842ed867d21ae117c2dd81b52786369443b8739015a0ac41d58181123e03cc66641c38b2600045be84210026117c33e91ab278636947e88243015a070c153949c83870ac424981b58086001c216807b0352091c8cc88ab236901ee27f807b103506a6003800d06ba0d6c1e080c305764084021842d0352117c6d291b4835300341ae835b0782001c06182bb2042075c00380430a7210ac006835b06ba0aec1e0842d0b1a46ac197878f018640842898da508a61404013c5450c0900360da8027000e010c00681a9038607c40f7800903b207320d4c007008606a42e281ef001207340d481d98cfa507a0e6c42d0ca221d20e1c3c11a36080445f82790b2616ec2b8400d800e3a1400380430a72070c875867d25fe006400681cd1aa20bba0e6c12b2715070e32781b5000e010c21688750386042c0c080cb0d75070e5ed80ad048d06d600381b51d0a032c33e882c836b001c69641a99a3647ac100418180fe247a013c27f000e010c0c081a9004e34ac37c8223042a3d7433e8ee88353001c02185391f3a069c81690d7015e163c2c9913528da4e2c8878201206a09cc9b241a7800e010c21688751a360fec5ed80ad0bd5009e0d38e85004e1aec5b582b316b1069e7b486411a5a3a141118cc91ec90606259891f054a25944b48007008614e44b5891f17d6149c09f846c804f19f41774007804e069c9d98007237e06040d141a7804e14cc00380430a261bfc0d48085084e108c0d9801f0e7a32440da8117034e0d6c38f8745077e1b0432782ad0b9a117c37a86110671069e28986ff010a06cc08b853310be108c21384d103860ab405681a7272a2c4a0e1c18b020e117c0ce81c8836b1e4c3bc81a30e2a0d6c1568015167e13420d9c863101906a6013800702771fa428986ff07de109c2118c9106b61f04268884723f651042ad914080d70e5c13e40278366020c013806b000e010c28983ed02760ab437d80e7008a0c148c3842307f61874a20888f0d4606a419f90d125f21dda0d4c1a903d60e4c97c90d08353236c97c81c28277009c0d983ed00d606dc0038043020e04ec05681a1085223bc45684590cd21e6c0d441a18342136414d834b075a06d44c88025179a4c5458c41b5869606841cb8bcd148d06ce013800700d604ec07a942105da2bd205ec6b306a202f209dc7d70d361e6c3d9885323f6420a07acbeb0ba214ba035c4250025009e0038043004e01ac07a93b3037e10a41fc864f0aa2366409d85a31f7504ee2648991027a21cc71140f581ea010c013806b08520fe4003864f049a3be422c81070df6126c09b815f02d6370a09bce5702a604c470440f581ea020c021802700d610a41fd8ef5000e28ac09b86fb0c9e133c09d92f903ea0de41c9821709c232cc29193b68277010c46d8f23276e1fec27085cd0a461b0209bc00700d6010c013842907f203d451581b3029606d409d84c9026e2ea41a88f62836b010c21483fb07f2001c3b792070d46133c09b89e908ea2ea41a28f768367020c004842907f63bd40d992f903ea0de410b8221000a1e0c5ed8cbf061a0c240568e37023a07243b441b3826e10a209dc23316b904de26788db07962f6a035c06d0a2601ac2a7802708463fdc27486f5171200fc04488c080d713640368027000e04dc03590ab049a06cc85592f9276606fc34a86c106161274836857b045e174c7f7406b826e01b46cc84d9276606fc0038027027609340d98695036a01ac89181f5095a508c29186b3045e22820dacef9008617343089441210506ce176824c8277001c327413780da03d600391bf004e010c48f8839218600fc044864f1b5a0a341058b1501e23682036c423004e001c03692f92156011405680991df22e24841406d800e108c03680450106002400384d90846009c28980ad0ece153c3bd84e909de3fdc3a690cd000a1b34093948b09c20f6c5d481f5061a) (ReplayFast.packedGroup 6 0x28c3859227013226ba051c76f0af9024631686870de61dbc39b84130b2e18ac2b686bd01920cfc3bb4087820e042401f8037084e1514043801f014606cc048869b0fe618b4080409189b20424043801f020e028c048818f006e15142a38427022a140423f855f0ace15b408d862b015e19d438a411b8cd219dc8fb411589b20424043801f268a041c01f81b30146023c213803707021b8c1bd837300021c5447b8669036e458c0d082f70241021e08480370a8a151c20e84d9084e041c01f8333016e063404386690fae185c5c4820d049e0454280837b0e1e060208ac015023611f408a86a30d720cdc0ab41818212109c0438669020e00fc05b8617036e1f5c00a841d09b21b9435188b509b221ec6534087820e042401f80b7002a021c7848b8903020ffc89183ff0212109c42d408782120ccc2138ef9010e04640d1857d020304040574087820e042401f80b721c2109c00a8333031a00dc2a2854709b21404220856d0aba159435186bd071e021c0c0c01502121c5401b411d85aa0b9408e41579aa2044a094c69b135d044e0db8f590c823da2080c087240e1b02079c5810dc1038609584a5025103761d3883a81871d843cc81ed081e3cd42578f3e806f00dc2a8405f836e030c5b5403781d2021421384d90846037401b8cad1f963e642d4805f1b6203fc2b184e910c63af46bf8e070dea05a47b780e11e82082c03289a5135626a4223844509163f741ee8005047631443b58755096e1e5a02fc0370176041c0bf84231f32381c01d80bb084e3f2c2bf803701ba0214041887f10c63af40b48f6f00be1d543c68bf7231e3f7409183dd11a2001202fc05f0b521e248698805220e3d042358b8f26c63f62070c119171e0be201bc0dd0846109c73180e1017603fc0318fcb1f323af46bf80f30afe054c01b8e07020243543ca872518a2001417280f5015d04062bf85a9195a111c22284491fa603d400282170476314429d87552116434c3ef9107081e175432d84b681eb166465f40e19cc6109c0d180e11f9636c475e8f41214e064c1058a370d622d92070c42701ba398c07980830fe20382079cebd02ba3dba070c1a31cc6038425c8fde81c3038475e833f0d6204c43278fd881c319b43ec84a1067e3af206ec41d1f59030e55f82a516a9019e03383e8817b19c422d40a5a65e303203dc6350749015e2f282b480ab22a44c5404d97d613e429740358caa35146a38d1d006a330a021c3910086264a009c6210025010e35984e302a2055c3bf4013911e262c4cc888f00262644633833f075a32ea009c0130722223c02186831325010e1a78511075a139c19f929f0a5632c440886810b9e403c25384a3024a0fe44c68ab7116e040c2f9839f0086042c041804c8087028c2b58333021201cc2184013930e0d0c34583ad0a56264a006cd51071601fc30f400b905a0bba004c4fb0cfd001e00580070012004c021843108561644875927f17b646d2005c0070012010c21584310b22004c0058f9d21d600341ad824727f6015200ecd491a7e12bc69e4013800e002402184310bae10ac2c8810108a216ac190857707fa14e400585510d7a198c36185f10ff650a41be837706de004c19b801d0172224200ec431206a4bfa009c201237a07ea005c0090a261bfc44780070012010c21583fd001614e42a8842b0d2a50a4009842b0b2243ac8d586df06be013c8e7860a802710ac2c890eb029621dc21787ba8017001c0048043086100260038043002610b4004801d07f6004c003800b01ea1f5c34d87b3215619bc5ed88f1107d002e0038013014a002400e83fb008640e426c805700f602f406190ff206a439c9b181f5244e0ef489280b10ea6002c23140c3a40e04b205ec0bd000e004c0d740bd8012001c26c8013003a015c052807b017a0fec5ed93b70f4214bc35188490d82006406182d501ba0ef4108902081bb038c327943f0d1d030e36087a10a5e001c079938f00fe193c34740bd829601d418c8313226e21d45ed93b70ffe0e6c4a0407b89b2062c29987790e8a1e3c76e830708ae0caa02bc00700260294004801d07f6251c68d8bdb276e32fc16f82d506a61b0402b818b0ef21d1453080dc80af052c241801989be1332004c01d0026001c03d80e1000e004c00c80a5001a0d741ad801d00120e8c1234009801207bc123401980f600740098007017a015c05e801d0026001c00c90d90cd221d42bb835b03e224ca00cc0bd003a0fec00984d90c9623c42f587d90646006423f866f0fee151422b40bd80f600741fd801309b2001c0008bdb017a030c32585eb0fb2006403a90350dce11fc2a2821108ad030e30e80130cd102f630e80130cd21c445f5801309b2130c003864b01c602f449e40a58002141203dc533000e004c021903909b2144c2a7807b001a31cc1ad83c30faa06943c7883480f714cc0c583fb000e004c021903909b201ec30e8bdb10ea14141ad830707861e3c0d2407b8026001c28986690c9601ec68d835b0fb6461c3ea407b9dba17148dc81a2803b004c26c8007003a092c085807b08b20fbc334835b034d01ee003801309b2007412581b707f60fb40858459015a19a432581a0804f14cc12f401d804e004c003810b021211640568bdb003a15f2013c3fb0026001c021927f02122f6c085887508b202bc20183530ef2)) (q (ReplayFast.packedGroup 6 0x151426c80d7004e0f841ad90830e7e0d845658a9315a20c045534033805600b426c842d19f6042c2d281af022601dc125803186c226ba016c001005600bc124802d021600dc04180850846218c2a28547030e072422f8119015e0b7c04b402d849200b2017c18f031a0ccc5c9402d971202bc98280491946184c0ef808f0abe157405b8e31000e035c0a591a3240e044c86d8eb2805700e403e8115005600b4084810b005e00c4216807707ce062c0ce818906fe328c5ed403180fa0424037810b04b600c4024917b278615cc65183cf238500c603e810b0212221c0b085b7038201bc04d80bb00b603a4a4791b501020404399873105f61e24869814d17fa103c883810d0a4e1c8421c822901161ebc02c8470805f00ac0168115018e00e402d807d01d2388c0b38dc3005e10848e78005291e085401881571cb602845cf402f818e00b471181671b8601f408581150072016c0748e590766088c0c48e5b05ca0742016c0c7005a395c0ba8e22805b0454097807d086210ac0158039005a00bc8da948f0b2203a41ad869b02123e748d5810b11fe221c38b80591e7d00be2c880510e0a1bfc0a5402d825e01f417d830f062e015c019948f005a00bc8e78d5b17c605a49db4057862e0c3c0978591236a4edc02891cf028e2f6c02b84fb023205a430981790209015e40b90f5000e1012015c02b0aa100ce07481011e6a1dc479f402b822a031c01c811b0066049403e810b0212016c02b819d110e058409082fb004e00ac02491b50201048631c835a8067046c2108115018e00e402d8b9b024a05541ad82fb02da393c71d8121006604020b6c35b05f60d74210830f1e8205b4104810180b603a4080416da91e00cc63d8169994636920b0cde902ce3a2a0abc0e901021ccc8458e4f1c7600c42f1818300b2396c2218239213e39720aac07d00ae042435886fa80af108403e80e91c9e38ec0908e230066016404081670fa61ccc6e1902d2116015c0c44125818e045408d825b1cc504861048e3a82370454063803900b601f4074842d0236398c7e5814b00ee088c17d83131afe3d040168100823714cc3c9810902160edc067825f016e4f841ad407789b232840c4837f0b3e01da08ac0c7023605cc08a8e228237031c722811580fa0424085888702d9031e063815b02c23a5a080d1f1055503764369496818f040426c80c7042a00140ad815501b904060638215000a04d403e8114818f04d403e80c7291e00bc08081158862473c36f410189b2056c06ed1f51ba5031e0ad81631d6205540ad80391ba6136402d80e901021ccc845812d00af0b2417482e5000a23440e9858b0b123f1c2108f94807300e469e81091d56042c0ad81671ca2221c6fc40398072109c7d180571eb2031c10582171e6200143f883dd1f561b247d440c780ae3d6401c80371d56151426c8085018e39440a98df902261fcc080924b1f563ea406e88fe82270d6c0138b64820300dc01c8eab018e39440a98df900ae3d642a284d90fe6492c3608fa901bb481c0de40c780ae3d6401b80390a8a217c06391b71f55031e01c84d9006e37e42118f8d0076015c7ac84271f46169c3648fa907ba001440780f30cb619747d387d11f49015e01c80371d5615140b4815d1bf2217c7284039818e3e8c7d080390d9e3eaa01cc0c71f4610a47d0808301ba3ea408082c9022646048ce83dd225a420c6fc8005007203cc32d865d1f4e015c7d241138db63d62080c0dd1f5219cc06384290b3600dc35286a90fc21dbc361888d1aa23d6206ec0c71f461b547d040c79f4200dc08081131bf2037406380050b26212c1738fa902b239443658fab23560c5c34d835a81bb3e842128f8d022637e4243803b02020214041803719164bfc9c485bf117a008c5cf80051f4a08f406e411382023e8404191cf000a031c3f892ff27123eac011919f0d963ea2063c101084a3cc40ff80c682033d6401b81152366044c0808fa6822b3d647d086d91f51044e2c78037236610947d08115022616ec8d6886f0ce619940598321046a0cca089c1131f4104563a581138da63eaa080c0370ede1b0c3798fa50cb21c8a063cf8d1f4204046fc80c7090212147d4924b0ede467a063c0c7000a10a401b8f8d0a7608e411d823d1ae63e9407f902d0b1a19943ab85fb08a6139c11293710a260bc45464101818e001421480371f1a3e8408f84870a7608ec11e8d731f4a03fc816858d0cca1d5c2fd84e7044a41e454640c788523e848e78df902d63aaa051c3e7086102469908109020e068c1db80370106448c6488423084a181c2ad85650e0a152c279809107a20d4c342889b276e023c11b8fd5013102460848423076e448c2ad87050a9614742b384252642068c08383310122116400380ad0cd23be45498b65081a2aca048c10908460edc891855b0e0a152c2b28425006e4c840d1907f01461a1c36180910c5d028e08480370cd22232010c02113390266043803f0cd2041c0488b8910b5024627981070cd2093c0848083213243342f98003111e139c83984d30ffa10a444d8e3307ca044c0928d50807f021c0838109007e00540488b890d0e1c2c1ff912310b5024601f8015021200dc77c8a130e2a3be400a83ff0e8a28745158a3313ae031c4cb403f810e042401b8107010600fc878801f011e06cc43180911df2) (q (ReplayFast.packedGroup 6 0x26c01b835b062e009c3f88715002a2f6c841811300da388c2588ad08137023c016801d08621fc477a8429006a00e418588030e0a1bfc360920700460c5c0f09083012611ac23384c50d422a4a049ce5d02be3ada047c02d003a10c43f886ad1dea00d401c80e91f6e3cd4032820b011e0f24418820b0cb616c2047c02d02263ac200ec035005a00e400e8037012602ac04d91ab0b76163404740ab884a1dbc8188fbb08d636ac07f85ef0a1a05042b0888081370074212802d01263e3c01c80ab00ca16dc04d8037006a0d741ad82c905f61c5481880151f7647f41308005018607fc2c5803d08c9024e00e8037010a00d405980050b262fc40ef91ab21ae005438a803507fe481c04983610562133c41b8fd6816702ac00e803500c202cc18b8b568167133c01c80ab00ca16dc207879f0cae00d40ff80570ff20bec81888ff1fad018601c80650b6e133c207879f0cae109405984d51662393c0ff80608167133c01c84d500ca16dc207879920ca10940598ba31f2d02ce0328b5705f607fc02b40ab813600740168f35018e02cc05580048167473c05940c79c76057c74540ab805a3cd401a8039084a3cb404280ab0b7203c42b180b39d1605ac6f440ab807a427480a8f3d1e72121411e883b05920b343558de8813700d400e803701064e242df92ff202a008c047c63b0e290076016802b1a7e0074672815f19f5015e2db8554803b00b42158591003a052c5e287050dfd007601c802b005a04bc68e80650b6e10ac17d831700ae00742aa4035805a00ac01c8051086210ac2a880551a7e19943318d431a8a11ac663803519f605ac0af8cd5110e339201acd45111e0d6c1758b95005e03a4661808f0dbe0b9417482e1000a03748da8034811f03a409780571a3a01943b640559a7e34b40bb8cfa80a300dc3618085005a223c01c84e700a20154758808f1d2e0d6c01380130136388c09e815900d6374c17282e9000a3ae436586d51d763acc18a842501c23a2c05981ff158d026e74b8eb1062e04bc75d8e8b095e1b2c75c89ab07ba317a047c08504fe05c40b280271ba62fd47114055805a02144478055010209fc013871a80ab00b4042888f06b6009c00981ad011e0c5c19f8055099e395a047c02d111e0cfc16984cf1f7d02060428f63226220bc02cc11110c501464478d5106ba3d8c74b882f226205fc179402d805601446a58039005600b40288ce50102016469684d90a8a33ec085815319aa011c12f812d02a6335490382e5067e12e46a48315236a2d92040c3310951016636084df1a910146016803700a20164040808f0a8a136436088ff1eda39841ad81530d321de43f98097872a28fa047ce971c460d6c34c877913010206016805100b2109c047808101563a5a040c6c109be3db47308fc902a6085c0408e04811f109c057835901350206172800480b31b0402c835111fd01664518e6080a300dc2a28427010a00b412f8051066201643f9920707761a6c0119169207a02bc39a912280b31c6c7118eb304420d3c10f4051806e02142a2825f0846109c01684d9005600bc01c805100b2023c04b81131c463a9c75980630afe16a404080c70caa175416887dd027a1cb2063c02d006e02142a2825f00a2025c0408714812f00b401b8039005600bc02c808f00a202142a2825f084e136405580970d8624bc42a40ab824e3acc83a80050fe20f7486d409790f60cfc2608025012e396472f821707ba001204bc153027a02ac4c5408f9c8a3a5c0a98dec80b3014401b80850a8a097c2138059011e025c057835d01374f3c2d74097884e136404b8e970b5e21ec8f28f6a812f109c26c919f05ca0014093887b042e3f1a047c051006e02142a2825f0a8e109c26c86e3002a1b0c04783a1268a51a400f8501012e467c172859d2106179c3f8830d10c20b1443681f10c1a43c204bcf65125e3a5a047c35d0fd616ba02cc051006e02142a2825f00b2020600a86c30e5601b65b281031c460a7c10f4059806e108c213808509b201641648b65268a51a474b8ea71d6604742d48005007a45ac079405989b20d7424f861880a300dc042854504be13643f992070d36008c05793cf00b204b40284059884e420c891856700da3c22028c037240e15143f984d900b603aa016c4d9005a01440408037010a1514431885f022e016474b8ded011e097c5b2821d240e03aa047c4d90986052c30084951ffe26ac4d089b11352268c35b850280b300b404080370a8a217c02884d900b209fc0a58709102a3ffc1b086b480b31364045821d240e0162045c34f134502063a183b080a300b40158051000a16bc21388ca80a300b426c802b005e01440408037010a108c2a2886310be045c045822104163a5c790808f02960c7c0f18495240e21ec2448f6a811f035c013870c811721947594081819634b2028c4271d0a01d446192ff01ae15ba016c02b005e00e4016842704b609240288081236901461248427005e0144040c10b00ef05a49e140518492109c12d8d1d00ca108469d800503e6042c084888719aa00cc3b082ab0ff20bec6a285ad024100ce2c5906521162f1c8c7402d807200b400284d9006600dc04180850846218c2a2811100a2052c17d83132106016c089835d1d4e3a2c75982c9007a0a74155405b8fe60d4c02cc601037a18c470140518a8e) (ReplayFast.packedGroup 6 0xed413f882f1a5d00be016827f06b60202015c02b005b0f8c01380850a41006e084801b021500ae06b8455178a1b0405c835b00563aec2c386f1051623fa015c4df0d8209fc015816b1ef100ae360803880231bfc1c184550a66062c01780af025a0834008802b006600b400a877906c21cec904878f0e4e11d45f48500802300bc22a83830022009c36080350d361b0c1ab8b250c62137c1178f88806b1bfc0088027005e02bc3608455025a0e0c39d8035002a1a541ab8b25018a00e626f8df6806b1b0422a812d0e2a0d84393847505623862017c3830a66062c017801f00220af401d810b016e00541cf8039006a1c541df8fff0f3a40ac8e88ca30d724a648704035807200bc008801f0076042c05b839f004e0e0c34d803d0eca0d6c9128034807b14cc0c590e10a02046401a4039805e007c01d81090072110201dc6ff083a007201ac011004e0af422a853303161fd43bc836b06f60d6c280946908fa12544a0402f805e02140d9402f806a00bc019810901a60cec00e4035805e00cc01a86ff01ae193c0438b5f007315948dd801c806b00bc1c184550a66062c38a86e30b3a140434b847e80670e0c0158015005a1c52017c779240e25440a6402d8dfe0e0c3308087019e034c199831a8057083437f838308aa14cc0c5802b0d8619943308741010e033c8dd87a906661692015c62d0dc6027c280401d803a00b401c802f026a00ac214803302ca057c258882f02b2374c6108005024e2afa019c02d005610a401c802f00c600747588fb702ba054c2d48f631bf6441c610877d000a1f8c10b85810baa1bf432d8fba805700b401781350072018c00e802b006634fc758842502ba054c7c78f631bf6473c0028035019204fc3f88f350b6e07fc1f84035800a00f42c5840b0f3241948458bff231e110c240812d0592075411c87a7116100ce01c802f00c604d400e802b02ca057c258882f02b233ec6e9840b00a210948e787991d4e001483280610b1600f48c78e8b090a4fe475c402f805a00ac01a802f19ca395c711805102d6370c0198425239e00140308e3b0fe24fe406487a50e2500ce01a802f005a395c711816b1b8600742148e591842001410b84cf157d00be00e802d007204bc0278f350b6e46dc7df802f1f6e082c1f886b7157d00be027802d005634fc0428863022237ec00e8039025e3cd403285b7220e1e7c32b879920ca00bc21282491f1e00ec02a80ff00b200140ff803280b33e3c1ee808f10961dcc7de856107ed01560838dab00ee317c02e404f805a04bc2a8801d005600bc01c804f02d63a2c8db8ebb095e0154083805f157e0f3c83a81ff00ee001202ac039009e05ac016802b19f646dc75d84af025e3a2c08f84e7003a00bc07f8abf20ea07fc21285ef000a092440e8ea7011e212c3b9848710522d8a027c02b009e0424085888719a9013e042805900a200b40978de9009e07fc10580051bfa164c1ee91ab1c061b2c702404f803a00e4016812f1bd201942db91070f3e195c02883f117fa1fe417d825d1c0245cc1578e04806b00b42a8802b00aa00d46968f631d2e014403a9130806b00b42a8802b006a34fc758805100ea211201ac02d0aa200ac0b8817719f6374c0288074803b00b400e8035009e0156722852d1cad013e016801d009e00e44d58287096205747b14035805600740368035005a015403a80711ec644c474b4075810a01d422a80b880eb044404293190d5602e490382bb0e2a0054494405580560074016805480e301c44458dfa80e305c40bb8dd2809f00ac00e802d005e013c21484310b5e01c4492909480e33e0c1108206809f01c400e802d005600bc048804f10ae307404081771df9013e000802d005600bc215804f1d0a4edc03a85bf23cd024600e802b000a232c0168213010101c600e802d005601c4048882d011f47f404740919a5a02060408e96811f2f6c2154071805a10a45ed85ae80db00dc6a5401d8122023c016801d0862020c77a8429006a01b429984550dfe035c25e83e10a2a1c0432790831df217e45498fcc80db00b4036808f000a007401a80710c9e026ca45812f019220dc0498fba813700d4038864f005a00740368091218e026c0558ad115261f32055c02d003a10c401b83cf0ede00d4038864f085201b404890c7005600bc77c87352266165c314862d087e041c2f483050df60b5c0648713026d026e144833480e300b400e806d218e3bd404d80ab005a0074218803700da023c00290c7291604bc064833f07a20f3c16e802320b21c4c1ac8333192e01c2055c02d006a00742148431006e01b40478005218e3bd4015802f208e1c142a584f30156522c097827101920f4419f40ab805a3bd404dc02d02260b74011814b11fe03243898fbe8123023c04d809107fe312c1ae4091805a0074218808f0136083c07f8429006a193c048885a81370054016801d086210a401a8597013603fc05683f5007d026e016801d011e10a477a85970e0a1bfc01a809b0456096204dc02d002a10c401b825107a21c52047c06d005a0074218803701063bd42148035005600bc9db8c2107ba167c5ed82d50e0a005437f809b011e43ec0e4409b815a139c253907e811f4edc16a8bdb0b3e0b7c405840908f2095c32784b511b217340cb809080db00b400e84311dea10a401a8039011e)))) (q (q (ReplayFast.packedGroup 6 0x1d44262940b106d00b60148cfa804300a401b8d08802b00a401d802106ba0e841ad82fb002a14540168331005200e400885510c42152c02986f30a3a01544749441079a0cdc3c2811f0e9205ec098840c804300c42a88039004219843274021805a011400e9073004101160088331005a00c41ad82fb00a6015c02a803901fe007420c91bb008a1a1c4748013128a2f3202bca8f155e2afc51f889906990156008810918c6042a029c0290072014c041810919fa010c44f807319c233d467c84b100ad00c6016801109b20b4401888e8805b0cc401480390022015426184d906b60d7402e805b00be2e2408380bb005a02944c88985051609f202fc05d00b6109c26c8039002243443cd91230ace156c2b29423000e18bc470849b010d0176014803900220424085808d17124c6c999405b802a00e401b842728821b0c86880592245015601c855100b6021402a80150d864b0c02c8b9f2246434202ac05500b700a401c81090216227c5c4933280ab015438540598ace001c3434055810601542a584e70aa200e400886650cc20d7402c805b0ace15940038499073e02640cb820307ba0b9440b405b89ce448c39b90d11842051c40b405980721544332808500b2448c39b90d108f651045d2824524a101662b3855b2846001c83f8bef0eed01562a8803900221394288851306c61edc332884f17de508c3bb4051a8da443c13c4029805201f4027c10912e2007201ac627071a18a2014c035009e01f40858109011a00e40088055086210cc46b8073194200a407382dd104e41dc02883550769015601a804f00fa042c084808d007200441f38067085a039c83b805507820cbc1be889280ab01f4084810b00720f9c033842d20ee17fa028c3c11abd00d603e810b007200d431b83e70a6100d601a8469007100d601c8665006a1542027c07d0216042401c8011110e010c1f3814b009e02841899073085a405433282d8809f01f4084806f002200e402181490232042c04687cf02960f0401188510be6000c027851300a209e41c285010a8a0154126866d0af9015601c807d006a010a028c10b07ce191c216865f0be9013e085804307ce042404680110f9e012432380bd08590126008814b078215bc825848c8087139c2a881090216023400887cf00de221c2da814b08b2328401183c1029e205c09786f30e2a07dc825866510b900e6021810b021200e47588cfb02c605bc71188871ba5010e01c8083003a107c75990770e3900e601c803a807b06dc50e403b803a107467d403980fa00e420a801c8073042401a80af085a019c323833b20e641dc77c84831d760ac4903872a806b106c00e4031869e2bd4016c06b144100ae1e481ad1322010c260402791fe398434c8096802300443c9802d0792009c38a801506d1009e0168011097a00ac01387930986035c22a86c3006200d401c834f020600ec5db847706ce27ea01dc28513a100e63598030806b004425e80ad0c3a1a4a018c0110f261b0c01684bd0056009c261845509be0d3c5168503144100b600884bd0056009c360879301ae00b432787630cc61984323869b000e1bc401a8031155d00d675d80110056144c299818b0212042c21687a908a200d43fa84cd06f6465201ac4bd015e144c22a80b9033100b600880d7005a00d43f485a2806b00b4008802b004e1b0406b81950de219540db8b070062042406980e903ea09fc1ad8d3728aa3ca2018c7930d86035c22a813b04fe1e447938a88805b004401580270d8200b4378827f06b63e12016c011097a00ac01386c101ae11543f4836105623aec0c280391922109c7a7820b1fe100ae042905e8023004428a80d700560efc016864f111e1a6c9ef8653155202ba016c02b077e004428a8455005a00d401c810b0f3a00c434d87c327be2aa48b181bd0c023852018c02b005a00c201cc361025200da01ac02d00560d8406b8035006e1a6c5494035805a00ac1b080d7021600d44478a92806b00ac3ce877900221154299854707b64f8402d81ce805b00ac3a280cf12a2004401a8039021600b401d80a9007a151c0fc91b4807b00e4015802d0e8a035c44f91b4807700ac01c802d02161d1406783bf0022035c01380b7118e18e4237854710d2343201cc02b01ae00dc34d85a2806b00ac1b087790022115401a8037010a151c34d802701720ac43608ebb1c2e05ac7f4403592a21de406b802d00764c8497f8874805b042c3a280cf12a20efc22a818b009247845c480b70b6a02bc651903c8057004428a802b0a8e00dc084810b0072009c05480350c5a00b400e403b8076082410a8ee08077344c0ff8d24806b00440158547006e042c01c8027009200d428a8455015e00ec9b58313006e18140cd403b805602bc01c801109d6062c22a80d70a2a151c01b810b0212033c01a819d110e009c02480a9007631641db942305c646ec383842d27161a8c2b684bb021d00ee1b78237284a08649a94039802200ac2a380370212042c01a8887033a034c06784eb01ae062c0e7814d022e00e405783410076193c360831109be1efc2be403b8cd617b425d4039a19a0fca01ac7f507860d6c008802b0a8e00dc3fa83c30d82042405d80d704fe00bc0198d931d76082447f40338d82137c0ad8e4c805f137c25f402d806e105420d8346805700b4015802f06b6) (ReplayFast.packedGroup 6 0x2fac011801d27664d7c0df80210cc21d6c711813d00210086010827a803b000c00e8023001a0064002835b07820d74176800b005a08ac30e8c751832088c484402d800600740068beb06b60bb4361800b0052248c2418223027a0c4c713401d8006008c0068beb06ba0d6c19882ed0d8600145c38b85204600a400e8103052e130c26c82528047000c00c800506b60f041ae800d05da1f14115861d1829008683981c4803b000c00c800d17d61b0c01480070ace0d741ad82bb000a0f04176800b100242343a6801d0a1e0e4c87b8430803b000c006800b06b60bb418a90d08033006400dc00304a90066001835d06b6001444e80192046003c00f83d680274d7c07d400d80061b0c00285330f162f7c3c086a7026a003407c80210036040c5f584cf0025006e001800501b20f140c5822b0032187c61c839f018233143519462803300141ad822d06b9003607c80030d8600345f585330f92130c0028bdf026a1a9c01081030027006c129400d800614cc35380050f1618741138c6b26560d746a881e7001a03aa005c00b12e200143c080030016107c20b841b000a0bb42a888010cc6199440d827b287e245403c87ef105241ec05a400b800606dc00582ed002607143318ebc8027000c0058019084e004c26c82ed0bb2175c21f8005280e439c47a812b11c6084481181df228a4104332872e8033000c00582ed036e00142a8866300320714a0390e7016223dc1e080228033000c00585510cca198c00280190dde095200cc0030aa21994002935f280e10ac40f880b1055002e00e866500160d74002818b0bb2175c21f835b20460064047802d1056000c156930908550066001800b06b614cc002842717d62f7c00c83170e31002e005842701f20062005c003003a1994002802d01b612f4005802f26ce083c01880f9004100be016800501b612f4005802f003a19940c5842b11f6083c01880fb0041002e00182ad27de002c215402f803a198c00283c50a6617642eb904b04f2023c2b8802f0f9200c60018665016a08fa017c0051aa209fc2b48050803b000c5f585330f8e00145ef813501f20072016c781000900ae0018005078241cc01588f5028a239416d402ba0e600141e088892276171c33d40238006008a014c00312461f1449c8be5127d009e00187c50206244c14b84da8027000c5f580130361008e1ad827f0a81001600180050a66008c0e587e90e7e205434d83db077e02d4288933107c2154419886391552112c09686310a5e009407d83751219009621390ef0c7a1afa011c7b50006244c00182948043000c29b401980062fac26c8019026a0076489801b80061a3448c4019800614cc0d283c306b609fc1678033005d001600180e3003a001400c851517660eec167855721850066001801d0036001407180030d36136400c943f2186109c8eb86e726b9006600182cf178234e2002c003000a007434d801b09b214bc00c8bc10296398c0a983948033000c00e869b00360f6c26c812d06b208bc31883bb27be006417e935d06e10066001869b07b6038c86185591c350016001801d0d360f6c07185150e222ecc27c83bb04922fec1ac86c10b660ba42eb855709be00643eb90c30f360014484891b0a0e39041028fc8803b000c176800312661c4400e401b8aa21b0c34d801b003b000c3ba94208037000c2a8869b05d90056001800d0a35004e001835b04fe1b040a588a700fe14fa008c003132224c4633892a8017012c53840038042004c084810b011a004400180e700e60072001c02307820094015801302120354008814905820b6c014810b110e0054001800b0c1e2d9438d91cb0035002e01183c10056002c009810901aa00440a4818d0582078c00a8d51004a0bbc001801116c9006e6d282ee8017009401180150026042c00180110aa200b400d8b65004e0e1c4118da50015006e01280150026354400d402d8aa2009401183c100260424021826d04f218dc2df8b9e804b0094015c0230026042406a802b003900a600a80130052009a015c3c1082641dc29e837d187d009600180110026042c0118313002a00b4496833f09b20094024813500561534270402b87da00aa016c013008600540138013009d009e00180110cd200b200dc01b12ad008e008814b0006005419f86c109be21c473040158026000c00886b10d2a0b7401183ff02961b0426f8015099a4e3c09640158026042c001801102961b0426f84cd023e04b41748015008e51a43d390f5000d0056360814b004d004e00a8083006e004400e841d00620cec34d8013010641dc839841d0006004419f8b65035a1c6c267827d05a6280446d8f7901ea1b12018c01d0106104c0018011006200d402c8b64806b00c40018011005900c600e8083082615942ad9077083a200420c80370006004434a80351df2206c509803f01fe050435785610b461bec0af86cf1ce500ae0018011004a00ac13e402d9df21382010c021003900a608580a30859000e00e8029004233ec20c8002804315241d44003800641cc13d85251d76186c01c8037083a03fc40486870d860fac9fd84de800700b40018015883e0072001c01d005a000c041841d20ee1b42001c0390be6000c00a80210d360f3c0168085006201645cf912321a251043b9926680630054010869b0c9e0cc401480111d6e)) (q (ReplayFast.packedGroup 6 0x8c00e8980800b00340038005240e0052002c009000a012c00680070d2a047c0cf801d0045001e006879d000600ea002c00510d604b2002c86b000a00341a9903521221de400a4005801a0e641d7886b206a44dc9c785230029000e00c8007003a00240068005001e13e400880030c02067a008c011000a003c006884900290046002800d009e011c02080590af60052007c0170022177400784d90b0a0032008c00d002e1b043398005232e00442bd400f801a005c3608673001e006c8cb857a8037003400b800f07321b041dd8673000a06fc2b78069063a2fd418b801f031a183c54a89410d2a0f52007d2e7001d005e002801100320034002801510ce18c428a86950035003e31891d9073a1a5409940078012008c002c00d000e205400c8004800f00343bc81350e8a20540c5800f0032015c15683fd0c8a1bd4024803700aa13f49038667004e014c0038a990a9a2a6a007c019001a1d14265881500ae003c01580170c6200fc02e822f1b05005e00687450ef2011c02b83bf006a00e424b8bc4801f003c0068745002e401c0314017804e00744cf40138d660182006c00900ca005a004c00d002600240124013801a01140094009805e00240c8800d00be00b498980290782490c31980130086040c420805a801b00bc0198009801200bc3748af50091002650f8009001a00f4081802f00621fb44e7400d9432249c57a4009804200f2002c005001a0022001c0030099005e00b800880cb03e400440638006098a030c0fd0011017e00281c680bb000c04e405b8006209202cc0030111015e001933480ab000c8df4053800a258a005c00b1b8101460019360809f000c6c4404b80063662024c0030a5d011e0018884808b0a8c00440438532002201fc005112d00ee07d80088073000c9b3403780064efa01ac00b266100ce072800880634c1c004402f83560022016c0bf001100ae002862c805300144fc4027800a27a2012c005140d008e002899680430a84004401d854e002200dc00b0a9d00260018009099e246a004c00b0d4e0014001801d00121a5400d8915123e142c01085f712321a2437588070e5231144889207019a054448d4021800600740048695124100262a8800b0f8e007400483bb0ea6002c00e87c70012481c00580030f8e135a004c003098600740048779102a04d4255401d8006244c00280030039006e00280030036007648f82a51211006e0028003123e006c00e891b004213644b5884d12560c0c09a854d12d1008600587c8803b002c3e4800b000613643f9801d06a6257c3188003025a0334701401d800a000c48f852900161fcc00184d9240e257c318801d0c3e04b40668ddb084e05cc149401d80060334001895f0c6204b4706401b8006244400580050006247c3e486a70986246ca4e8bcb26a2204c39487a31275006600586a68013000ca4e8008802f00143c34013800a26ba006c2c9025a18c40068139002d00360068a25054e26a2006c69102460b24318812d1c05002e0018019000a247c009800b0a6601ec7ec80030a66001400c891f001601ec00680130a8a1f3418580030a66002c0068005123e01ec00987cd099e24248d580d08033002c0d580050a6642cc15389808027003440186b3099e004a006c003001614cc1dc891a8017000c005800d0a5e0e7400c83bb1b320f6200cc533002b137c004400d801a151475e400d899e3ac2005c003001a2fac0058af4801b001400685330f0d004e7df85451fbd00360018533120d002e001853305d900262bc87b0800b0014005869b077a004c3f4800d07361ecc529822b10fa4e9404a80a704ee1f2c0dc80ed02fa0b9c16a80770d820022006c00b0d36003433c8004801b002c34d8bc1003200540068600802b002c34d8bc1086e005200cc00b0d362f0400680130ba218c40968017845e380a00ac003001a002c00985d10d36135a009c003002e004c005869b001a00645e0812d019a0054318895c80330014005869b0cf1005e001800500160ef434d80b5002e08ac43e81cb080208c49b1911504ed005600293a70015004e002800b0d36003400a8013102a4af4318401580161a6c9f98003002a002c34d935f01dd004e00180132185005600580050d3600341de877903960f6c95e85510c7203ec1898317025a0092006c00b0d3621aa005c00d10d6007400c835d06b600141e0800d0016153c276801500350076001801d00320d741ad82bb000a0f0427984f52042009c5f5401d800a00641ae800d058616ca00cc01901160d4400cc00d1edd005661c82c318c20ada008c003276606fa006c0030032004400682ed0d86002c0028beb002a00740158431085a136401081ef03e200a48d3830b297241b401680f720461944011402d8422194417a402980060074002802103de0064005800d002200ac21884d9085a0f0400a8beb05da1b0c2b780b90292183c8e580df0047086c01440218032002c0068011003a00ac21884d9002a0aec00283c10d8644ec193856f01720c2c8369436802b000c00c8011001a0bb40058015086210cc0159063276e079200ac0030032004400682ed0d86136400a40198006004400682ed276606fc00e801906910076001800d17d60bb48bf4019800600141e091a7186a4cec8cb867305fd0046001800d05da1b0c0db80050032) (q (ReplayFast.packedGroup 2 0x1de400183130022000c9db81dd2402156c209842c800300240068007102a0eec01a877902861d140c5839b07a60c4c0c3801500020e24333805100150056318800d000600463dd8508801f0cc41a8800e800b18c40028003045e14d2007c631000a000c30080eb037a336c0b98dda8013481c00640078012) (ReplayFast.packedGroup 1 0x1001a001c36088150092000c0094001803200340038815001200040078004800300040068007102a002431883bb006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34661 : (runProg 6 (evenMask 217) (s34661,get4 s34661 0) p34661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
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
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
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
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h40 h60 h63 h64 h76 h78 h80 h84 h88 h100 h103 h104 h107 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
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
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34661 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z991,(R (R Z5141 u14 14) u78 78),Z991,Z991⟩,⟨(R u100 Z1753 100),Z6286,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2757,(R (R Z7268 u40 40) u104 104),Z2757,Z2757⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z4184 u14 14) u78 78),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1200,(R Z5318 u84 84),Z1200,Z1200⟩,⟨Z2136,Z6550,Z2136,Z2136⟩,⟨Z2946,(R Z7405 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4680 u107 107),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1382,Z5527,Z1382,Z1382⟩,⟨(R u109 Z2328 109),(R Z6788 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,(R (R Z7539 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u12 Z591 12),(R (R (R Z5057 u14 14) u78 78) u84 84),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R u93 Z1495 93),Z5962,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2526 49),Z7017,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3614,Z7724,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3980 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1007 24),(R (R (R Z5172 u14 14) u78 78) u107 107),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u100 Z1858 100),(R Z6344 u80 80),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2778,(R Z7298 u80 80),Z2778,Z2778⟩⟩,⟨⟨Z270,(R Z4254 u84 84),Z270,Z270⟩,⟨(R u24 Z1217 24),(R Z5352 u84 84),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2182,(R (R Z6614 u40 40) u104 104),Z2182,Z2182⟩,⟨Z2992,(R Z7441 u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z4766 u14 14) u78 78),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1404,(R Z5573 u107 107),Z1404,Z1404⟩,⟨(R u45 Z2384 45),Z6812,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3320,(R (R Z7580 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z5076 u14 14) u78 78) u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1533 93),Z6034,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2574,Z7098,Z2574,Z2574⟩,⟨Z3672,(R (R Z7769 u40 40) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4135 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R Z5203 u84 84),Z1114,Z1114⟩,⟨(R Z1920 u103 103),Z6386,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2807 63),Z7330,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z310,(R Z4338 u103 103),Z310,Z310⟩,⟨(R u93 Z1292 93),(R (R Z5392 u84 84) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2214,(R Z6712 u64 64),Z2214,Z2214⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R Z7469 u80 80),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z531,Z4799,Z531,Z531⟩,⟨(R u12 Z1425 12),(R Z5657 u107 107),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R Z2460 u40 40) u64 64),(R (R Z6857 u40 40) u104 104),(R (R Z2460 u40 40) u64 64),(R (R Z2460 u40 40) u64 64)⟩,⟨Z3375,(R (R (R Z7611 u40 40) u64 64) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5096 u14 14) u78 78) u107 107),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z6114,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2612 113),Z7177,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3735,(R (R (R Z7802 u40 40) u64 64) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1155 24),Z5253,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1974 u104 104),Z6432,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2868,(R (R Z7375 u40 40) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R Z349 u103 103),Z4464,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1345,Z5441,Z1345,Z1345⟩,⟨(R u45 Z2299 45),(R Z6764 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7497,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u12 Z573 12),Z4833,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1469 29),Z5743,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2509 113),(R (R (R Z6938 u40 40) u80 80) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3500,Z7703,Z3500,Z3500⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5119 u14 14) u78 78) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6198,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2687 49),Z7204,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3795,Z7819,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3877,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z995 24),(R (R Z5146 u14 14) u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1783,(R Z6298 u80 80),Z1783,Z1783⟩,⟨Z2763,Z7274,Z2763,Z2763⟩⟩,⟨⟨(R u1 Z195 1),Z4195,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1205 24),(R Z5329 u84 84),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2154,(R Z6568 u64 64),Z2154,Z2154⟩,⟨(R u60 Z2958 60),(R Z7412 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z4752 u14 14) u78 78) u84 84),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1388,Z5537,Z1388,Z1388⟩,⟨(R u45 Z2332 45),(R (R Z6792 u64 64) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7543 u40 40) u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5061 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1499 93),Z5974,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2531 49),(R (R Z7060 u40 40) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3619,Z7730,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4028 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1056 29),(R (R (R Z5178 u14 14) u78 78) u107 107),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R u100 Z1865 100) u104 104),Z6352,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2782,(R Z7302 u80 80),Z2782,Z2782⟩⟩,⟨⟨Z285,(R Z4262 u84 84),Z285,Z285⟩,⟨(R u24 Z1221 24),(R Z5364 u84 84),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2186,(R (R Z6622 u40 40) u104 104),Z2186,Z2186⟩,⟨(R Z2996 u124 124),(R (R Z7452 u64 64) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4772,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1409,Z5601,Z1409,Z1409⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6817 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3333,Z7586,Z3333,Z3333⟩⟩,⟨⟨Z776,(R (R (R Z5081 u14 14) u78 78) u84 84),Z776,Z776⟩,⟨(R u29 Z1555 29),Z6058,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2578 49),(R (R Z7120 u40 40) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3682,(R (R Z7773 u40 40) u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4140 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,Z5211,Z1138,Z1138⟩,⟨Z1943,Z6396,Z1943,Z1943⟩,⟨(R (R Z2834 u103 103) u127 127),Z7348,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z321,Z4362,Z321,Z321⟩,⟨Z1307,(R Z5398 u84 84),Z1307,Z1307⟩,⟨(R u12 Z2246 12),Z6742,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u60 Z3054 60),(R Z7474 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z4809,(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5682 u103 103),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R Z2482 u104 104),(R (R Z6861 u40 40) u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3434,Z7619,Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5102 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z6134,Z1606,Z1606⟩,⟨(R u113 Z2616 113),Z7185,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3758,(R (R Z7806 u40 40) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4166 u14 14) u78 78) u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1186,Z5261,Z1186,Z1186⟩,⟨Z1994,(R Z6446 u64 64),Z1994,Z1994⟩,⟨(R (R Z2889 u88 88) u104 104),Z7381,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z353,(R Z4530 u107 107),Z353,Z353⟩,⟨Z1349,Z5457,Z1349,Z1349⟩,⟨(R u109 Z2315 109),Z6774,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3158,Z7513,Z3158,Z3158⟩⟩,⟨⟨(R u12 Z577 12),(R Z4851 u103 103),(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5817 u103 103) u107 107),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2513 113),Z6948,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3540,(R (R Z7708 u40 40) u104 104),Z3540,Z3540⟩⟩,⟨⟨Z959,(R (R Z5123 u14 14) u78 78),Z959,Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6224,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2714 113),(R (R Z7219 u40 40) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3823,Z7828,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,(R (R Z5160 u14 14) u78 78),Z999,Z999⟩,⟨(R u100 Z1801 100),(R Z6310 u80 80),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2770,Z7284,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z227 65),Z4212,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1209 24),(R Z5335 u84 84),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2160,Z6586,Z2160,Z2160⟩,⟨Z2965,(R Z7418 u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4756 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,(R (R Z5560 u103 103) u107 107),Z1393,Z1393⟩,⟨(R u109 Z2356 109),Z6801,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3310,Z7547,Z3310,Z3310⟩⟩,⟨⟨Z724,(R (R Z5066 u14 14) u78 78),Z724,Z724⟩,⟨(R u29 Z1504 29),Z5990,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2551 113),(R Z7069 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3637,(R (R Z7742 u40 40) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4123 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),(R (R Z5185 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u100 Z1869 100) u104 104),Z6368,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2786,Z7311,Z2786,Z2786⟩⟩,⟨⟨(R Z294 u78 78),(R Z4288 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u24 Z1227 24),(R Z5368 u84 84),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2198,(R (R (R Z6628 u40 40) u64 64) u104 104),Z2198,Z2198⟩,⟨(R u60 Z3002 60),(R (R (R Z7461 u40 40) u80 80) u104 104),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4782,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1413,Z5623,Z1413,Z1413⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6833,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3351,(R (R Z7597 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z785,(R (R (R Z5086 u14 14) u78 78) u84 84),Z785,Z785⟩,⟨(R u29 Z1565 29),Z6074,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2588 49),(R (R (R Z7151 u40 40) u64 64) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3707,Z7785,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4146 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1142 u88 88),(R Z5227 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1957,Z6410,Z1957,Z1957⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7362 u40 40) u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z329,Z4378,Z329,Z329⟩,⟨Z1330,(R (R Z5404 u84 84) u107 107),Z1330,Z1330⟩,⟨(R u60 Z2254 60),(R Z6749 u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3061 60),(R (R Z7482 u64 64) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z564 u107 107),(R Z4818 u103 103),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5700,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6873 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3464,(R Z7629 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z906,(R (R Z5108 u14 14) u78 78),Z906,Z906⟩,⟨Z1645,Z6150,Z1645,Z1645⟩,⟨(R u60 Z2639 60),(R Z7191 u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3763,(R (R Z7810 u40 40) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4171 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1192,(R Z5287 u103 103),Z1192,Z1192⟩,⟨(R Z2001 u40 40),(R (R Z6502 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2893,(R Z7391 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z358,Z4616,Z358,Z358⟩,⟨Z1355,Z5476,Z1355,Z1355⟩,⟨(R u109 Z2319 109),(R Z6778 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7517,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z581 12),Z4872,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1487 93),(R Z5838 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2517 113),Z6987,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3550,Z7712,Z3550,Z3550⟩⟩,⟨⟨Z980,(R (R (R Z5130 u14 14) u78 78) u103 103),Z980,Z980⟩,⟨(R Z1733 u36 36),Z6242,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2731,Z7242,Z2731,Z2731⟩,⟨Z3854,Z7838,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,(R (R (R (R Z5166 u14 14) u78 78) u103 103) u107 107),Z1003,Z1003⟩,⟨(R u100 Z1848 100),(R Z6326 u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2774,Z7290,Z2774,Z2774⟩⟩,⟨⟨Z244,(R Z4232 u107 107),Z244,Z244⟩,⟨(R u24 Z1213 24),(R (R Z5344 u84 84) u103 103),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2174,(R (R Z6606 u40 40) u104 104),Z2174,Z2174⟩,⟨Z2982,(R Z7437 u80 80),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4761 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,(R Z5566 u107 107),Z1400,Z1400⟩,⟨(R u109 Z2361 109),(R Z6805 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7562,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z748,(R (R Z5071 u14 14) u78 78),Z748,Z748⟩,⟨(R u93 Z1527 93),Z6008,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2555 113),(R Z7077 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3644,(R (R (R Z7747 u40 40) u64 64) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4130 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,(R Z5195 u84 84),Z1095,Z1095⟩,⟨(R u45 Z1886 45),Z6374,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2797,(R Z7319 u64 64),Z2797,Z2797⟩⟩,⟨⟨(R Z299 u78 78),Z4318,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1278,(R (R Z5384 u84 84) u107 107),Z1278,Z1278⟩,⟨Z2209,(R Z6672 u64 64),Z2209,Z2209⟩,⟨Z3015,(R (R (R Z7465 u40 40) u80 80) u104 104),Z3015,Z3015⟩⟩,⟨⟨(R u12 Z517 12),(R Z4788 u84 84),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u60 Z1420 60),Z5636,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6838 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3359,(R (R Z7607 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u12 Z795 12),(R (R Z5091 u14 14) u78 78),(R u12 Z795 12),(R u12 Z795 12)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6102,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2602 113),Z7168,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3718,(R (R Z7798 u40 40) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4155 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1146,Z5240,Z1146,Z1146⟩,⟨Z1969,Z6422,Z1969,Z1969⟩,⟨(R u24 Z2844 24),(R (R Z7371 u40 40) u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z340,Z4408,Z340,Z340⟩,⟨Z1337,Z5420,Z1337,Z1337⟩,⟨(R u100 Z2279 100),Z6759,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u60 Z3068 60),(R (R Z7493 u40 40) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u12 Z569 12),Z4824,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5728 u103 103),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2505 49),(R (R Z6893 u40 40) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3491,(R (R Z7697 u40 40) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z927,(R (R Z5113 u14 14) u78 78),Z927,Z927⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6174 u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u100 Z2666 100),(R Z7197 u80 80),(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3771,(R (R (R Z7814 u40 40) u64 64) u104 104),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4175 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1196 u88 88),Z5296,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),Z6534,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),(R Z7398 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4651 u107 107),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1359,Z5514,Z1359,Z1359⟩,⟨(R u109 Z2323 109),(R Z6784 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3205,(R Z7530 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u12 Z585 12),(R Z4881 u103 103),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1491 93),(R Z5853 u107 107),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2522,(R (R Z7011 u40 40) u104 104),Z2522,Z2522⟩,⟨Z3575,Z7716,Z3575,Z3575⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5134 u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u100 Z1749 100),(R (R Z6264 u40 40) u104 104),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2749,(R (R Z7257 u40 40) u104 104),Z2749,Z2749⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z992,(R (R (R Z5142 u14 14) u78 78) u107 107),Z992,Z992⟩,⟨Z1756,Z6288,Z1756,Z1756⟩,⟨Z2758,(R (R Z7269 u40 40) u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u100 Z174 100),(R Z4190 u84 84),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u24 Z1202 24),(R Z5322 u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2145,Z6554,Z2145,Z2145⟩,⟨(R u60 Z2947 60),(R Z7406 u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4688 u107 107),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1383,(R Z5534 u103 103),Z1383,Z1383⟩,⟨Z2329,(R Z6789 u80 80),Z2329,Z2329⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7540 u40 40) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z618,(R (R Z5058 u14 14) u78 78),Z618,Z618⟩,⟨(R u93 Z1496 93),Z5966,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2528 49),Z7028,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3615,Z7727,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3984,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1008 24),(R (R Z5173 u14 14) u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u100 Z1859 100),(R (R Z6346 u64 64) u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2779,(R (R (R Z7299 u40 40) u80 80) u104 104),Z2779,Z2779⟩⟩,⟨⟨Z276,(R Z4256 u84 84),Z276,Z276⟩,⟨(R u24 Z1218 24),(R (R Z5357 u84 84) u107 107),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2183,(R (R Z6616 u40 40) u104 104),Z2183,Z2183⟩,⟨(R Z2993 u124 124),(R Z7442 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4768 u84 84),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1406,Z5577,Z1406,Z1406⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6813,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3327,Z7582,Z3327,Z3327⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5077 u14 14) u78 78) u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1535 93),(R Z6042 u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2575,(R (R Z7099 u40 40) u104 104),Z2575,Z2575⟩,⟨Z3675,(R (R Z7770 u40 40) u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4136 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,(R Z5204 u84 84),Z1127,Z1127⟩,⟨Z1924,Z6388,Z1924,Z1924⟩,⟨Z2810,Z7344,Z2810,Z2810⟩⟩,⟨⟨Z316,(R Z4340 u103 103),Z316,Z316⟩,⟨(R u93 Z1293 93),(R (R Z5393 u84 84) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2242,(R (R Z6723 u40 40) u104 104),Z2242,Z2242⟩,⟨(R (R Z3049 u107 107) u124 124),(R Z7470 u80 80),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨Z550,Z4802,Z550,Z550⟩,⟨(R u60 Z1426 60),Z5658,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2461 u40 40) u64 64),(R (R Z6858 u40 40) u104 104),(R (R Z2461 u40 40) u64 64),(R (R Z2461 u40 40) u64 64)⟩,⟨Z3384,Z7612,Z3384,Z3384⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5097 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),Z6118,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2613 113),(R (R Z7180 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3737,(R (R Z7803 u40 40) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4162 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1158 24),Z5254,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1975,Z6434,Z1975,Z1975⟩,⟨Z2871,(R (R (R Z7376 u40 40) u64 64) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R Z350 u103 103),Z4470,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1346,Z5443,Z1346,Z1346⟩,⟨(R (R u45 Z2312 45) u61 61),Z6768,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7498,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z574 12),Z4836,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1471 29),(R Z5796 u107 107),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2510 113),(R Z6939 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3501,(R (R Z7705 u40 40) u104 104),Z3501,Z3501⟩⟩,⟨⟨Z934,(R (R Z5120 u14 14) u78 78),Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6202 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2688 49),(R (R Z7207 u40 40) u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3799,Z7820,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z996 24),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1787 u36 36),(R Z6300 u80 80),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2764,Z7278,Z2764,Z2764⟩⟩,⟨⟨Z218,Z4198,Z218,Z218⟩,⟨(R u24 Z1206 24),(R (R Z5332 u84 84) u103 103),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2156,(R (R Z6570 u40 40) u104 104),Z2156,Z2156⟩,⟨(R u60 Z2959 60),(R (R (R Z7415 u40 40) u80 80) u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4753 u14 14) u78 78),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1389,Z5538,Z1389,Z1389⟩,⟨(R u45 Z2334 45),(R (R Z6798 u40 40) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3304,(R (R Z7544 u40 40) u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5062 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,Z5976,Z1500,Z1500⟩,⟨(R u49 Z2532 49),Z7062,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3620,(R Z7732 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z4034,Z35,Z35⟩,⟨(R u93 Z1070 93),(R (R (R Z5179 u14 14) u78 78) u107 107),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6358,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2783,(R Z7303 u80 80),Z2783,Z2783⟩⟩,⟨⟨Z286,(R Z4264 u84 84),Z286,Z286⟩,⟨(R u24 Z1222 24),(R (R Z5365 u84 84) u103 103),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2187,(R (R Z6624 u40 40) u104 104),Z2187,Z2187⟩,⟨(R Z2998 u124 124),(R (R (R Z7453 u40 40) u80 80) u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4773,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1410,Z5603,Z1410,Z1410⟩,⟨(R u45 Z2395 45),Z6830,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3335,(R Z7587 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z782 12),(R (R (R (R Z5082 u14 14) u78 78) u84 84) u107 107),(R u12 Z782 12),(R u12 Z782 12)⟩,⟨(R u29 Z1556 29),Z6062,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2579 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3684,(R (R Z7774 u40 40) u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4142 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1139,Z5218,Z1139,Z1139⟩,⟨(R Z1945 u40 40),(R Z6398 u64 64),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2835 u127 127),Z7349,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z323,Z4364,Z323,Z323⟩,⟨Z1322,(R Z5399 u84 84),Z1322,Z1322⟩,⟨(R u60 Z2248 60),Z6745,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3055 60),(R Z7475 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R Z561 u76 76) u107 107),Z4811,(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨(R u12 Z1430 12),(R Z5693 u107 107),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R Z6862 u40 40) u64 64) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3460,(R Z7622 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5103 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u24 Z1623 24),(R (R Z6138 u40 40) u104 104),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2617 113),Z7186,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3759,(R (R (R Z7807 u40 40) u64 64) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4167 u14 14) u78 78) u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1187,Z5263,Z1187,Z1187⟩,⟨Z1996,(R Z6448 u64 64),Z1996,Z1996⟩,⟨(R (R Z2890 u88 88) u104 104),Z7383,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z354,(R Z4532 u107 107),Z354,Z354⟩,⟨Z1352,(R Z5458 u107 107),Z1352,Z1352⟩,⟨(R u109 Z2316 109),Z6775,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7514 u40 40) u104 104),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z578 12),Z4852,(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R u93 Z1484 93),(R (R Z5824 u103 103) u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2514 113),(R (R Z6951 u40 40) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3545,(R (R Z7709 u40 40) u104 104),Z3545,Z3545⟩⟩,⟨⟨Z960,(R (R Z5125 u14 14) u78 78),Z960,Z960⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6232 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2719 113),Z7223,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3824,Z7830,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1000 24),(R (R Z5161 u14 14) u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z6316 u80 80),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2771,(R Z7286 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z232 65),Z4219,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1210 24),(R Z5336 u84 84),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2162,(R Z6598 u64 64),Z2162,Z2162⟩,⟨Z2971,(R Z7419 u80 80),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4757 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R Z5561 u103 103),Z1394,Z1394⟩,⟨(R u109 Z2357 109),Z6802,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7550,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z729,(R (R (R Z5067 u14 14) u78 78) u107 107),Z729,Z729⟩,⟨(R u29 Z1505 29),(R (R Z5998 u40 40) u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2552 113),(R Z7071 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3639,(R (R Z7744 u40 40) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4124 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),(R (R Z5188 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u100 Z1870 100) u104 104),(R (R Z6369 u40 40) u104 104),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2787,(R (R Z7312 u40 40) u104 104),Z2787,Z2787⟩⟩,⟨⟨(R Z295 u78 78),(R Z4306 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1254,(R Z5369 u84 84),Z1254,Z1254⟩,⟨Z2199,Z6630,Z2199,Z2199⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z7462 u40 40) u80 80) u104 104),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4784 u84 84),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u12 Z1416 12),(R Z5627 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2412 109),Z6834,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3352,Z7603,Z3352,Z3352⟩⟩,⟨⟨Z786,(R (R Z5088 u14 14) u78 78),Z786,Z786⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6082,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2589 49),Z7152,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3708,Z7791,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4147 u14 14) u78 78),Z88,Z88⟩,⟨(R Z1143 u88 88),Z5230,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1960,Z6414,Z1960,Z1960⟩,⟨(R (R Z2839 u103 103) u127 127),Z7364,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z331,(R Z4392 u103 103),Z331,Z331⟩,⟨Z1333,(R Z5408 u84 84),Z1333,Z1333⟩,⟨(R u12 Z2255 12),Z6753,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u60 Z3062 60),(R Z7483 u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u12 Z566 12),Z4819,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1440,(R Z5725 u103 103),Z1440,Z1440⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6877 u64 64),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3465,(R Z7632 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z907,(R (R (R Z5109 u14 14) u78 78) u107 107),Z907,Z907⟩,⟨(R (R Z1653 u80 80) u88 88),Z6154,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u60 Z2646 60),(R (R (R Z7194 u40 40) u80 80) u104 104),(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3764,(R (R (R Z7811 u40 40) u64 64) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4172 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,(R Z5288 u103 103),Z1193,Z1193⟩,⟨Z2003,(R (R Z6504 u40 40) u104 104),Z2003,Z2003⟩,⟨(R u113 Z2921 113),Z7393,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4628 u103 103) u107 107),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1356,(R Z5486 u103 103),Z1356,Z1356⟩,⟨(R u109 Z2320 109),(R Z6779 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3195,Z7519,Z3195,Z3195⟩⟩,⟨⟨(R u12 Z582 12),Z4874,(R u12 Z582 12),(R u12 Z582 12)⟩,⟨(R u93 Z1488 93),(R Z5841 u107 107),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2518 113),(R (R Z7001 u40 40) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3559,Z7713,Z3559,Z3559⟩⟩,⟨⟨Z981,(R (R Z5131 u14 14) u78 78),Z981,Z981⟩,⟨(R Z1735 u36 36),Z6254,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2734,Z7243,Z2734,Z2734⟩,⟨Z3858,Z7840,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3946,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1004,Z1004⟩,⟨(R u100 Z1852 100),(R Z6336 u80 80),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2775,(R Z7291 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z247,Z4234,Z247,Z247⟩,⟨(R u24 Z1214 24),(R Z5345 u84 84),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2176,(R (R Z6608 u40 40) u104 104),Z2176,Z2176⟩,⟨Z2989,(R Z7438 u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4762 u14 14) u78 78) u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1401,Z5567,Z1401,Z1401⟩,⟨(R u109 Z2363 109),Z6807,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3316 u124 124),(R Z7565 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z750,(R (R (R Z5073 u14 14) u78 78) u84 84),Z750,Z750⟩,⟨(R u93 Z1528 93),(R Z6026 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2556 113),(R Z7078 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3645,(R Z7758 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4131 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1107 24),(R Z5196 u84 84),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z1905 109),Z6378,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z2801 63),(R (R Z7324 u40 40) u104 104),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z300,Z4322,Z300,Z300⟩,⟨(R u93 Z1281 93),(R Z5385 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2210,Z6680,Z2210,Z2210⟩,⟨(R u63 Z3018 63),(R (R (R Z7466 u40 40) u80 80) u104 104),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4792 u84 84),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u12 Z1421 12),(R Z5641 u107 107),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R Z2457 u40 40),(R (R Z6840 u40 40) u104 104),(R Z2457 u40 40),(R Z2457 u40 40)⟩,⟨Z3363,(R (R Z7608 u40 40) u104 104),Z3363,Z3363⟩⟩,⟨⟨(R u12 Z796 12),(R (R Z5093 u14 14) u78 78),(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R u93 Z1580 93),Z6106,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2603 113),(R Z7169 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3719,(R (R Z7799 u40 40) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4156 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1147 u88 88),Z5245,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1971 u104 104),Z6426,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u24 Z2847 24),(R (R Z7372 u40 40) u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z343,Z4414,Z343,Z343⟩,⟨Z1342,Z5434,Z1342,Z1342⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),Z6761,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,⟨(R u60 Z3072 60),Z7494,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u12 Z570 12),Z4827,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5732 u107 107),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2506 113),(R (R Z6909 u40 40) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,Z7698,Z3495,Z3495⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5115 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6178,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7199 u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3773,(R (R Z7815 u40 40) u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4176 u14 14) u78 78),Z139,Z139⟩,⟨(R Z1197 u88 88),(R Z5299 u107 107),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z6538 u40 40) u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2934 113),(R Z7400 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u24 Z367 24),(R Z4652 u107 107),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1360,Z5516,Z1360,Z1360⟩,⟨(R u109 Z2324 109),(R (R (R Z6785 u40 40) u80 80) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3206,(R (R Z7531 u40 40) u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u12 Z586 12),Z4887,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u93 Z1492 93),Z5864,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2523 49),(R (R Z7013 u40 40) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3589,Z7718,Z3589,Z3589⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5136 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u100 Z1750 100),Z6270,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2750,(R (R Z7265 u40 40) u104 104),Z2750,Z2750⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z993,(R (R Z5143 u14 14) u78 78),Z993,Z993⟩,⟨Z1763,(R Z6292 u64 64),Z1763,Z1763⟩,⟨Z2760,(R (R Z7270 u40 40) u104 104),Z2760,Z2760⟩⟩,⟨⟨(R u100 Z180 100),(R Z4192 u84 84),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u24 Z1203 24),(R Z5323 u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2150,Z6558,Z2150,Z2150⟩,⟨(R u60 Z2950 60),(R Z7408 u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4716,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1384,Z5535,Z1384,Z1384⟩,⟨(R u45 Z2330 45),(R Z6790 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7541 u40 40) u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5059 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),(R Z5970 u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2529 49),(R Z7036 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3616,Z7728,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3990,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1009,(R (R Z5174 u14 14) u78 78),Z1009,Z1009⟩,⟨(R u100 Z1860 100),(R (R Z6348 u64 64) u80 80),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2780,(R Z7300 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z277,(R Z4258 u84 84),Z277,Z277⟩,⟨(R u24 Z1219 24),(R Z5358 u84 84),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2184,(R (R Z6618 u40 40) u104 104),Z2184,Z2184⟩,⟨(R Z2994 u124 124),(R (R Z7443 u64 64) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z495,Z4769,Z495,Z495⟩,⟨Z1407,Z5587,Z1407,Z1407⟩,⟨(R u45 Z2386 45),Z6814,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3328,Z7583,Z3328,Z3328⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5079 u14 14) u78 78) u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1553,Z6046,Z1553,Z1553⟩,⟨(R u49 Z2576 49),Z7101,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3677,(R (R Z7771 u40 40) u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4137 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,(R Z5206 u84 84),Z1128,Z1128⟩,⟨Z1931,Z6390,Z1931,Z1931⟩,⟨Z2817,(R (R Z7345 u40 40) u104 104),Z2817,Z2817⟩⟩,⟨⟨Z319,Z4354,Z319,Z319⟩,⟨(R u93 Z1299 93),(R (R Z5395 u84 84) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2243,Z6735,Z2243,Z2243⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R Z7471 u80 80),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z555,Z4804,Z555,Z555⟩,⟨(R u12 Z1427 12),Z5675,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2467,(R (R Z6859 u40 40) u104 104),Z2467,Z2467⟩,⟨Z3385,Z7614,Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5098 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),Z6126,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2614 113),Z7181,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3738,(R (R Z7804 u40 40) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4163 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,Z5256,Z1167,Z1167⟩,⟨(R Z1976 u104 104),Z6440,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2877,Z7377,Z2877,Z2877⟩⟩,⟨⟨(R Z351 u103 103),(R Z4492 u107 107),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1347,(R Z5448 u107 107),Z1347,Z1347⟩,⟨(R u109 Z2313 109),(R (R Z6771 u40 40) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7499,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z575 12),Z4838,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1473 29),Z5807,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2511 113),(R Z6941 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3505,(R (R Z7706 u40 40) u104 104),Z3505,Z3505⟩⟩,⟨⟨Z936,(R (R (R Z5121 u14 14) u78 78) u107 107),Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6204 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2708 113),Z7210,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3800,Z7821,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z997,(R (R Z5158 u14 14) u78 78),Z997,Z997⟩,⟨(R Z1788 u36 36),(R Z6306 u80 80),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2768,Z7280,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),Z4199,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1207 24),(R Z5333 u84 84),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2157,(R (R Z6572 u40 40) u104 104),Z2157,Z2157⟩,⟨(R u60 Z2961 60),(R Z7416 u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z406,(R (R Z4754 u14 14) u78 78),Z406,Z406⟩,⟨Z1391,(R Z5551 u103 103),Z1391,Z1391⟩,⟨(R u45 Z2335 45),Z6799,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3305,(R (R (R Z7545 u40 40) u64 64) u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5064 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),Z5978,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2549 113),Z7064,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3632,(R (R Z7733 u40 40) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4036,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z5181 u14 14) u78 78) u107 107),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6362,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2784,(R Z7305 u80 80),Z2784,Z2784⟩⟩,⟨⟨Z289,(R Z4266 u84 84),Z289,Z289⟩,⟨(R u24 Z1224 24),(R Z5366 u84 84),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2188,(R (R (R Z6625 u40 40) u64 64) u104 104),Z2188,Z2188⟩,⟨Z2999,(R Z7454 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4779,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1411,Z5606,Z1411,Z1411⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z6831 u40 40) u104 104),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3339,(R (R Z7589 u40 40) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z783 12),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u12 Z783 12),(R u12 Z783 12)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z6070 u40 40) u104 104),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2586 49),(R (R Z7146 u40 40) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3686,(R (R (R Z7775 u40 40) u64 64) u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4144 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,Z5220,Z1140,Z1140⟩,⟨(R Z1948 u40 40),(R Z6400 u64 64),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2836 u103 103),Z7351,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z325,Z4370,Z325,Z325⟩,⟨Z1327,(R Z5401 u84 84),Z1327,Z1327⟩,⟨(R u12 Z2249 12),Z6746,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 Z3056 60),(R Z7476 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4813,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u60 Z1431 60),(R Z5694 u107 107),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2484 u80 80),Z6865,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3462,Z7627,Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5104 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1629 u64 64),(R (R Z6140 u40 40) u104 104),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2626,(R Z7187 u64 64),Z2626,Z2626⟩,⟨Z3760,(R (R Z7808 u40 40) u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4168 u14 14) u78 78) u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1190,Z5266,Z1190,Z1190⟩,⟨(R Z1998 u40 40),Z6494,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7386,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z355,Z4538,Z355,Z355⟩,⟨Z1353,Z5459,Z1353,Z1353⟩,⟨(R u109 Z2317 109),Z6776,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7515,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z579 12),Z4854,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1485 93),(R (R Z5826 u103 103) u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2515 113),Z6952,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3546,(R (R Z7710 u40 40) u104 104),Z3546,Z3546⟩⟩,⟨⟨Z962,(R (R Z5127 u14 14) u78 78),Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6234 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2720 113),(R (R Z7240 u40 40) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3830,(R Z7832 u64 64),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1001 24),(R (R Z5163 u14 14) u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u100 Z1846 100),(R (R (R Z6318 u40 40) u80 80) u104 104),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2772,Z7287,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z233 65),(R Z4223 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1211 24),(R Z5338 u84 84),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2164,(R Z6600 u64 64),Z2164,Z2164⟩,⟨Z2978,(R Z7420 u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4759 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,(R Z5562 u103 103),Z1395,Z1395⟩,⟨(R u109 Z2358 109),Z6803,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7551 u64 64),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z746,(R (R Z5068 u14 14) u78 78),Z746,Z746⟩,⟨(R u29 Z1507 29),(R (R Z6000 u40 40) u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2553 113),(R (R (R Z7074 u40 40) u80 80) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3641,(R (R Z7745 u40 40) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1088 93),(R Z5193 u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1871,(R (R Z6370 u40 40) u104 104),Z1871,Z1871⟩,⟨(R u63 Z2795 63),Z7313,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4308 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1255 29),(R Z5371 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2203,(R Z6652 u64 64),Z2203,Z2203⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R (R Z7463 u40 40) u80 80) u104 104),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z512,(R Z4785 u84 84),Z512,Z512⟩,⟨(R u60 Z1417 60),(R Z5632 u107 107),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2435,Z6836,Z2435,Z2435⟩,⟨Z3353,(R (R Z7605 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z787,(R (R Z5089 u14 14) u78 78),Z787,Z787⟩,⟨(R u29 Z1567 29),Z6090,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2590 49),Z7156,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3710,(R Z7796 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4148 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1144 u88 88),Z5231,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1967,(R (R Z6418 u40 40) u104 104),Z1967,Z1967⟩,⟨Z2840,Z7366,Z2840,Z2840⟩⟩,⟨⟨Z332,(R Z4400 u107 107),Z332,Z332⟩,⟨Z1335,(R Z5410 u84 84),Z1335,Z1335⟩,⟨(R u60 (R u12 Z2258 12) 60),(R (R Z6756 u40 40) u104 104),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u60 Z3066 60),(R (R Z7487 u64 64) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u12 Z567 12),Z4821,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5726 u103 103) u107 107),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u49 Z2490 49),Z6879,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3488,Z7690,Z3488,Z3488⟩⟩,⟨⟨Z908,(R (R Z5110 u14 14) u78 78),Z908,Z908⟩,⟨(R Z1654 u88 88),Z6156,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2651 u36 36),(R Z7195 u80 80),(R Z2651 u36 36),(R Z2651 u36 36)⟩,⟨Z3765,(R (R Z7812 u40 40) u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4173 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1194,(R Z5290 u103 103),Z1194,Z1194⟩,⟨Z2083,Z6518,Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z7395,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u24 Z361 24),(R Z4630 u103 103),(R u24 Z361 24),(R u24 Z361 24)⟩,⟨Z1357,Z5499,Z1357,Z1357⟩,⟨(R u109 Z2321 109),(R Z6780 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3198,(R Z7521 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u12 Z583 12),(R Z4878 u103 103),(R u12 Z583 12),(R u12 Z583 12)⟩,⟨(R u93 Z1489 93),Z5845,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2519 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3564,Z7714,Z3564,Z3564⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z5132 u14 14) u78 78) u107 107),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1736 u36 36),Z6258,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2743,Z7245,Z2743,Z2743⟩,⟨Z3859,Z7843,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3978 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,(R (R (R Z5168 u14 14) u78 78) u103 103),Z1005,Z1005⟩,⟨(R u100 Z1853 100),(R Z6338 u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2776,(R Z7292 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z263,Z4239,Z263,Z263⟩,⟨(R u24 Z1215 24),(R Z5347 u84 84),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2177,(R (R Z6610 u40 40) u104 104),Z2177,Z2177⟩,⟨Z2990,(R Z7439 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z455,(R (R Z4763 u14 14) u78 78),Z455,Z455⟩,⟨Z1402,Z5568,Z1402,Z1402⟩,⟨Z2382,(R (R Z6810 u40 40) u104 104),Z2382,Z2382⟩,⟨Z3318,(R Z7566 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z767,(R (R (R Z5074 u14 14) u78 78) u84 84),Z767,Z767⟩,⟨(R u93 Z1530 93),(R Z6028 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2557 113),(R Z7079 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3649,(R Z7762 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4132 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1108 24),(R Z5197 u84 84),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z1906 109),Z6380,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2803,Z7325,Z2803,Z2803⟩⟩,⟨⟨Z308,Z4326,Z308,Z308⟩,⟨(R u93 Z1286 93),(R Z5388 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2211,(R Z6698 u64 64),Z2211,Z2211⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R (R Z7467 u40 40) u64 64) u80 80) u104 104),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4793 u84 84) u107 107),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u60 Z1422 60),Z5645,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2458 u64 64),(R (R Z6848 u40 40) u104 104),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3370,(R (R Z7609 u40 40) u104 104),Z3370,Z3370⟩⟩,⟨⟨Z797,(R (R (R Z5094 u14 14) u78 78) u103 103),Z797,Z797⟩,⟨(R u93 Z1581 93),(R Z6110 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2604 113),(R Z7172 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3722,(R (R Z7800 u40 40) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,Z5247,Z1148,Z1148⟩,⟨(R Z1972 u104 104),Z6428,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u24 Z2853 24),(R (R Z7373 u40 40) u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z347,Z4428,Z347,Z347⟩,⟨Z1343,Z5438,Z1343,Z1343⟩,⟨(R u45 Z2297 45),Z6762,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7495,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u12 Z571 12),(R Z4830 u103 103),(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5734,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2507 113),(R Z6932 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3496,Z7699,Z3496,Z3496⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5116 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6182,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2681,(R Z7200 u80 80),Z2681,Z2681⟩,⟨Z3793,(R (R (R Z7816 u40 40) u64 64) u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4182 u14 14) u78 78),Z141,Z141⟩,⟨(R Z1198 u88 88),(R Z5313 u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z6540 u40 40) u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2939 113),(R (R (R Z7403 u40 40) u80 80) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u24 Z370 24),Z4656,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1368,(R Z5524 u103 103),Z1368,Z1368⟩,⟨(R u109 Z2325 109),(R Z6786 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3207,Z7532,Z3207,Z3207⟩⟩,⟨⟨(R u12 Z588 12),Z4896,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R u93 Z1493 93),Z5954,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2524 49),(R (R Z7014 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3591,Z7720,Z3591,Z3591⟩⟩,⟨⟨Z988,(R (R Z5139 u14 14) u78 78),Z988,Z988⟩,⟨(R u100 Z1751 100),Z6278,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2752,(R (R Z7266 u40 40) u104 104),Z2752,Z2752⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z994 24),(R (R Z5144 u14 14) u78 78),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1765,(R Z6294 u80 80),Z1765,Z1765⟩,⟨Z2762,(R (R (R Z7271 u40 40) u64 64) u104 104),Z2762,Z2762⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4194,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u24 Z1204 24),(R Z5325 u84 84),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2151,Z6560,Z2151,Z2151⟩,⟨(R u60 Z2957 60),(R (R Z7410 u64 64) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4751 u14 14) u78 78),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1385,(R Z5536 u107 107),Z1385,Z1385⟩,⟨(R u45 Z2331 45),(R Z6791 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7542 u40 40) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5060 u14 14) u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1498 93),(R Z5972 u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2530 49),Z7055,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3618,(R Z7729 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1042,(R (R Z5176 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u100 Z1864 100),Z6350,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2781,(R Z7301 u80 80),Z2781,Z2781⟩⟩,⟨⟨Z283,(R Z4260 u84 84),Z283,Z283⟩,⟨(R u24 Z1220 24),(R Z5359 u84 84),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2185,(R (R Z6620 u40 40) u104 104),Z2185,Z2185⟩,⟨(R Z2995 u124 124),(R (R (R Z7445 u40 40) u80 80) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z505,Z4770,Z505,Z505⟩,⟨Z1408,Z5593,Z1408,Z1408⟩,⟨(R u45 Z2393 45),Z6815,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3331,Z7585,Z3331,Z3331⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R (R Z5080 u14 14) u78 78) u84 84) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1554 29),Z6050,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2577 49),(R Z7106 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3680,(R (R Z7772 u40 40) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4138 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1131,Z5208,Z1131,Z1131⟩,⟨Z1942,Z6392,Z1942,Z1942⟩,⟨Z2820,Z7346,Z2820,Z2820⟩⟩,⟨⟨Z320,Z4356,Z320,Z320⟩,⟨Z1304,(R (R Z5397 u84 84) u107 107),Z1304,Z1304⟩,⟨(R u60 Z2245 60),(R (R Z6740 u40 40) u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3051 u107 107) u127 127),(R (R Z7473 u64 64) u80 80),(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4805 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u60 Z1428 60),(R (R Z5681 u103 103) u107 107),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2473,(R (R Z6860 u40 40) u104 104),Z2473,Z2473⟩,⟨Z3403,Z7618,Z3403,Z3403⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5100 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1604 u127 127),Z6130,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2615 113),Z7183,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3756,(R (R Z7805 u40 40) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4164 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1174,(R Z5260 u103 103),Z1174,Z1174⟩,⟨Z1989,Z6444,Z1989,Z1989⟩,⟨(R Z2888 u88 88),Z7379,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4524 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1348,(R Z5456 u103 103),Z1348,Z1348⟩,⟨(R u109 Z2314 109),Z6772,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7500 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z576 12),Z4844,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u29 Z1475 29),Z5809,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2512 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3506,(R (R Z7707 u40 40) u104 104),Z3506,Z3506⟩⟩,⟨⟨Z941,(R (R Z5122 u14 14) u78 78),Z941,Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6210,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2713 113),(R Z7214 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3816,Z7824,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z998,(R (R (R Z5159 u14 14) u78 78) u107 107),Z998,Z998⟩,⟨(R Z1789 u36 36),(R Z6308 u80 80),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2769,(R Z7282 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),Z4210,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1208 24),(R (R Z5334 u84 84) u107 107),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2159,Z6582,Z2159,Z2159⟩,⟨(R u60 Z2962 60),(R Z7417 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z429,(R (R Z4755 u14 14) u78 78),Z429,Z429⟩,⟨Z1392,(R Z5559 u103 103),Z1392,Z1392⟩,⟨(R u45 Z2337 45),Z6800,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3306,Z7546,Z3306,Z3306⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),Z5980,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2550 113),(R Z7068 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3633,(R (R Z7741 u40 40) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4122 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),(R (R Z5183 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1868 100),Z6366,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2785,Z7309,Z2785,Z2785⟩⟩,⟨⟨Z292,(R Z4280 u84 84),Z292,Z292⟩,⟨(R u24 Z1226 24),(R (R Z5367 u84 84) u107 107),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2197,(R (R (R Z6626 u40 40) u64 64) u104 104),Z2197,Z2197⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7459 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z509 u76 76),Z4780,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1412,Z5621,Z1412,Z1412⟩,⟨(R u45 Z2397 45),Z6832,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3341,(R Z7596 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z784 12),(R (R (R Z5084 u14 14) u78 78) u84 84),(R u12 Z784 12),(R u12 Z784 12)⟩,⟨(R u29 Z1564 29),(R (R Z6072 u40 40) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2587 49),(R (R Z7148 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3688,Z7776,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4145 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1141,Z5224,Z1141,Z1141⟩,⟨Z1956,Z6406,Z1956,Z1956⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7354 u40 40) u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z328,Z4374,Z328,Z328⟩,⟨Z1329,(R (R Z5403 u84 84) u107 107),Z1329,Z1329⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6748,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z3060 60),(R Z7480 u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R Z563 u76 76) u107 107),Z4815,(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5698,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6867,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3463,Z7628,Z3463,Z3463⟩⟩,⟨⟨Z894,(R (R (R Z5107 u14 14) u78 78) u103 103),Z894,Z894⟩,⟨Z1639,Z6146,Z1639,Z1639⟩,⟨Z2628,(R Z7188 u80 80),Z2628,Z2628⟩,⟨Z3762,(R (R Z7809 u40 40) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4170 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1191,(R (R Z5286 u103 103) u107 107),Z1191,Z1191⟩,⟨(R Z1999 u40 40),Z6498,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7389,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u24 Z356 24),Z4608,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1354,Z5460,Z1354,Z1354⟩,⟨(R u109 Z2318 109),Z6777,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7516,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4855,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1486 93),(R Z5828 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2516 113),(R (R Z6984 u40 40) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3547,(R (R (R Z7711 u40 40) u64 64) u104 104),Z3547,Z3547⟩⟩,⟨⟨Z979,(R (R Z5129 u14 14) u78 78),Z979,Z979⟩,⟨Z1729,Z6238,Z1729,Z1729⟩,⟨(R u113 Z2726 113),Z7241,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3847,Z7837,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1002 24),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u100 Z1847 100),(R (R (R Z6320 u40 40) u80 80) u104 104),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2773,Z7288,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z239 65),(R Z4224 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1212 24),(R Z5341 u84 84),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2165,(R (R Z6604 u40 40) u104 104),Z2165,Z2165⟩,⟨Z2979,(R (R (R Z7436 u40 40) u80 80) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,(R Z5564 u103 103),Z1396,Z1396⟩,⟨(R u109 Z2360 109),Z6804,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7556 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z747,(R (R Z5069 u14 14) u78 78),Z747,Z747⟩,⟨(R u29 Z1509 29),Z6006,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2554 113),(R Z7075 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3642,(R (R Z7746 u40 40) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1091,(R Z5194 u84 84),Z1091,Z1091⟩,⟨(R u45 Z1873 45),(R (R Z6372 u40 40) u104 104),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2796 63),Z7318,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z298 u78 78),Z4314,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1260 29),(R Z5383 u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2204,Z6664,Z2204,Z2204⟩,⟨(R u60 Z3009 60),(R (R (R Z7464 u40 40) u80 80) u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4787 u84 84),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u12 Z1419 12),Z5633,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2448,Z6837,Z2448,Z2448⟩,⟨Z3357,(R (R Z7606 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u12 Z794 12),(R (R Z5090 u14 14) u78 78),(R u12 Z794 12),(R u12 Z794 12)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6092,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2591 49),Z7167,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3716,(R (R Z7797 u40 40) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4154 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1145 u88 88),Z5233,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1968,(R (R Z6420 u40 40) u104 104),Z1968,Z1968⟩,⟨Z2841,(R (R Z7370 u40 40) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z334,Z4402,Z334,Z334⟩,⟨Z1336,(R Z5413 u84 84),Z1336,Z1336⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6757,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3067 60),Z7490,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u12 Z568 12),Z4822,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5727 u103 103),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u49 Z2491 49),(R Z6886 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3489,(R Z7696 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z926,(R (R Z5111 u14 14) u78 78),Z926,Z926⟩,⟨(R Z1655 u80 80),Z6170,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u100 Z2660 100),(R Z7196 u80 80),(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3767,(R (R Z7813 u40 40) u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4174 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1195 u88 88),Z5294,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2084 45),(R Z6530 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2928 113),(R Z7397 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z364,(R Z4636 u103 103),Z364,Z364⟩,⟨Z1358,Z5501,Z1358,Z1358⟩,⟨(R u109 Z2322 109),(R Z6782 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3199,(R (R Z7523 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u12 Z584 12),(R Z4879 u103 103),(R u12 Z584 12),(R u12 Z584 12)⟩,⟨(R u93 Z1490 93),Z5848,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2521 113),(R (R Z7010 u40 40) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3572,Z7715,Z3572,Z3572⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z5133 u14 14) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1737,(R (R Z6262 u40 40) u104 104),Z1737,Z1737⟩,⟨Z2748,Z7246,Z2748,Z2748⟩,⟨Z3860,(R Z7851 u64 64),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3979 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1006 24),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u100 Z1854 100),(R Z6340 u80 80),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2777,(R Z7296 u80 80),Z2777,Z2777⟩⟩,⟨⟨(R Z269 u14 14),Z4240,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u24 Z1216 24),(R Z5350 u84 84),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2178,(R (R Z6612 u40 40) u104 104),Z2178,Z2178⟩,⟨Z2991,(R Z7440 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z459,(R (R Z4764 u14 14) u78 78),Z459,Z459⟩,⟨Z1403,(R Z5572 u107 107),Z1403,Z1403⟩,⟨(R u45 Z2383 45),Z6811,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3319,Z7579,Z3319,Z3319⟩⟩,⟨⟨Z768,(R (R (R Z5075 u14 14) u78 78) u84 84),Z768,Z768⟩,⟨(R u93 Z1531 93),Z6030,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2558 113),(R (R Z7087 u40 40) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3651,Z7763,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4134 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1111 24),(R (R Z5202 u84 84) u107 107),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z1917 109),Z6382,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u63 Z2804 63),Z7328,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z309,Z4336,Z309,Z309⟩,⟨(R u93 Z1287 93),(R (R (R Z5391 u84 84) u103 103) u107 107),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2212,(R Z6708 u64 64),Z2212,Z2212⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7468 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4797 u84 84),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5648,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R (R Z2459 u40 40) u64 64),(R (R Z6856 u40 40) u104 104),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3373,(R (R Z7610 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5095 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1582 93),(R Z6112 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2605 113),(R Z7173 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3733,(R (R Z7801 u40 40) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1154 24),Z5251,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1973 u104 104),Z6430,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2867,(R (R Z7374 u40 40) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z348 u103 103),Z4444,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1344,Z5439,Z1344,Z1344⟩,⟨(R u45 Z2298 45),(R Z6763 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7496,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u12 Z572 12),Z4831,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R u29 Z1468 29),Z5736,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2508 113),(R Z6933 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3498,Z7702,Z3498,Z3498⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5118 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6194,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2682 49),(R (R Z7201 u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3794,(R (R (R Z7817 u40 40) u64 64) u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4183 u14 14) u78 78),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1199 u88 88),(R Z5316 u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2133 u107 107),Z6546,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2942,(R Z7404 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z380,Z4668,Z380,Z380⟩,⟨Z1380,(R Z5526 u107 107),Z1380,Z1380⟩,⟨(R u109 Z2326 109),(R Z6787 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3208,Z7537,Z3208,Z3208⟩⟩,⟨⟨(R u12 Z590 12),Z4899,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R u93 Z1494 93),Z5958,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2525 49),(R (R (R Z7015 u40 40) u64 64) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3613,Z7721,Z3613,Z3613⟩⟩,⟨⟨(R u24 Z990 24),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u100 Z1752 100),Z6282,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2754,(R (R Z7267 u40 40) u104 104),Z2754,Z2754⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34661 ok34661)
