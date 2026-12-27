import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s38550 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 91269397528596) (lf 57349)) (node (lf 972878684850667668) (lf 684626311821590544) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 417835) (lf 8265006128515753967656) (lf 417835) (lf 417835)) (node (lf 876645) (lf 15838961772) (lf 876645) (lf 876645))) (node (node (lf 1122313) (lf 3228003) (lf 17181229094) (lf 1122313)) (node (lf 56628003282983) (lf 6198808653873847435288) (lf 56628003282983) (lf 56628003282983)) (node (lf 1614019) (lf 900818886352879668) (lf 1614019) (lf 1614019)) (node (lf 7584161895) (lf 1071957876786708536) (lf 7584161895) (lf 7584161895))) (node (node (lf 11610988677) (lf 810731500307120152) (lf 8560118002699601379364) (lf 11610988677)) (node (lf 59926403964941) (lf 6420178592157042720796) (lf 59926403964941) (lf 59926403964941)) (node (lf 1486246156182241290) (lf 1130522262853320712) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 7584161873) (lf 1130538762373087342) (lf 7584161873) (lf 7584161873))) (node (node (lf 83417800140907063963435012) (lf 878307491996762156) (lf 7969885260326791331908) (lf 83417800140907063963435012)) (node (lf 31339638579221) (lf 7084324430306089467934) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348761) (lf 1130538755930636302) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986864191) (lf 8560181037701221892104) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 1597579) (lf 3391803) (lf 9076843000750429503508) (lf 1597579)) (node (lf 10478164998020038606860) (lf 711647909585862672) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056347) (lf 8855220876281263800364) (lf 2056347) (lf 2056347)) (node (lf 1990851) (lf 882795697320525860) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111943) (lf 3342703) (lf 130855037943876) (lf 110512261111943)) (node (lf 31338833174565) (lf 8264852997332330070040) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027664485213765386246) (lf 900825483422728246) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1049465172316979368) (lf 1098986071620747332) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96216999387271) (lf 774708756574732316) (lf 9003056033251550101540) (lf 96216999387271)) (node (lf 3154436111) (lf 6641602571436743295004) (lf 3154436111) (lf 3154436111)) (node (lf 130856783495310) (lf 10403020812) (lf 130856783495310) (lf 130856783495310)) (node (lf 16577880243) (lf 9002677715489687502856) (lf 16577880243) (lf 16577880243))) (node (node (lf 17044108140563) (lf 864790095440904244) (lf 1153040265016705092) (lf 17044108140563)) (node (lf 134702322458773) (lf 8264952079822667284510) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159866572952) (lf 1044920335634071572) (lf 123159866572952) (lf 123159866572952)) (node (lf 3219847) (lf 9076842994153359736840) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 8781388851895389683734) (lf 9463472261)) (node (lf 999886538786652302) (lf 774698304369164304) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685058221) (lf 109962706092076) (lf 12685058221) (lf 12685058221)) (node (lf 15638241477) (lf 140754334023716) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454317793767399556) (lf 3383707) (lf 16375513168) (lf 7379454317793767399556)) (node (lf 7046897705) (lf 8855211858086892765208) (lf 7046897705) (lf 7046897705)) (node (lf 48933703852103) (lf 117660629778496) (lf 48933703852103) (lf 48933703852103)) (node (lf 13429734148749317144620) (lf 1130537660177088582) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 44531361898509) (lf 1080953531236483100) (lf 1107976775717748774) (lf 44531361898509)) (node (lf 1071961176664227982) (lf 7896017197248293535772) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 1130531059214909452) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 134149546344456) (lf 974935) (lf 974935))) (node (node (lf 118208171532435) (lf 117660831105078) (lf 9003074066341757288518) (lf 118208171532435)) (node (lf 65424633159703) (lf 117658348077086) (lf 65424633159703) (lf 65424633159703)) (node (lf 794717) (lf 1130512368188047382) (lf 794717) (lf 794717)) (node (lf 3195149) (lf 9002839847275296391180) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543626759) (lf 3424599) (lf 118758262374436) (lf 1543626759)) (node (lf 88255274378863047984037892) (lf 864770297587744784) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 963865983540707374) (lf 12819226783) (lf 12819226783)) (node (lf 7986798663) (lf 1130537658029604902) (lf 7986798663) (lf 7986798663))) (node (node (lf 9887652997286160605194) (lf 810737552788455440) (lf 17181802604) (lf 9887652997286160605194)) (node (lf 8560118005452542083208) (lf 1008889885857595416) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135164195684672269221896) (lf 698136016694919176) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175194343) (lf 1044953871208480856) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 13087522846) (lf 9002902921859335503928) (lf 1543675923)) (node (lf 7583670289) (lf 8265105201110486532124) (lf 7583670289) (lf 7583670289)) (node (lf 122610110881991) (lf 1130504671069667342) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986683961) (lf 9002758780282980319240) (lf 7986683961) (lf 7986683961))) (node (node (lf 48929945329673) (lf 13423108168) (lf 140753863868496) (lf 48929945329673)) (node (lf 3825639465) (lf 7379481348182792060968) (lf 3825639465) (lf 3825639465)) (node (lf 1827031) (lf 16845684774) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 6125057700878335901710) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 129752305074196) (lf 77978150488493595035746308)) (node (lf 1269787) (lf 7895891089861657165840) (lf 1269787) (lf 1269787)) (node (lf 1548459) (lf 8855337967672552390696) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 16375832692) (lf 1892581) (lf 1892581))) (node (node (lf 40134926016521) (lf 3178857) (lf 118759604551736) (lf 40134926016521)) (node (lf 88859811120682653817520134) (lf 7084252369413516525592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1459221259681833026) (lf 1080962874132054068) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7047028777) (lf 140749837656120) (lf 7047028777) (lf 7047028777))) (node (node (lf 17043571204107) (lf 900809545872900120) (lf 7969876235535350530084) (lf 17043571204107)) (node (lf 95119232770189) (lf 86871887822876) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906611341) (lf 1071941932593037320) (lf 15906611341) (lf 15906611341)) (node (lf 141303419363561) (lf 140753998405750) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 99516339626131) (lf 963877534184423468) (lf 9076689904751377694788) (lf 99516339626131)) (node (lf 64325255864357) (lf 8264916051025648255006) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288969) (lf 738675560972320788) (lf 6510288969) (lf 6510288969)) (node (lf 210014103650366) (lf 972852292208951304) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1089541) (lf 3375425) (lf 108861718052886) (lf 1089541)) (node (lf 990878240020267148) (lf 8855148803294062952464) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575917) (lf 7896017206044386557996) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 972867689868099620) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001325701) (lf 3424633) (lf 13288210502) (lf 92919001325701)) (node (lf 2751782921) (lf 7379454317788934766616) (lf 2751782921) (lf 2751782921)) (node (lf 14430052551) (lf 13422362678) (lf 14430052551) (lf 14430052551)) (node (lf 7315742763) (lf 140750642962500) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745239183) (lf 810733698323603484) (lf 7231952430489609371686) (lf 11745239183)) (node (lf 61026049810471) (lf 7895981168451274506268) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192721) (lf 747682759690207244) (lf 62128917192721) (lf 62128917192721)) (node (lf 958579) (lf 7305586267904576503816) (lf 958579) (lf 958579))) (node (node (lf 47832447000599) (lf 12080144436) (lf 972886377069412422) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 10603642910) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765570287955020955674) (lf 1130537656821645332) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3350935) (lf 7969633027961332547596) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3408201) (lf 7231952421693516349462) (lf 10000375941)) (node (lf 303139) (lf 8855211853688846254096) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 123156845821996) (lf 4362592311) (lf 4362592311)) (node (lf 15906676901) (lf 891803996086911014) (lf 15906676901) (lf 15906676901))) (node (node (lf 5033287691) (lf 3539327) (lf 129756868477016) (lf 5033287691)) (node (lf 92919941079177) (lf 8264925054926368129048) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964745) (lf 8855401031261475225664) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177957) (lf 140754334302278) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140957193) (lf 878296495940796446) (lf 8707908129171172032550) (lf 1140957193)) (node (lf 7583686701) (lf 10469425180) (lf 7583686701) (lf 7583686701)) (node (lf 48934106488855) (lf 1098963530625744908) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 6789140484234552836104) (lf 7986667575) (lf 7986667575))) (node (node (lf 963857191877664914) (lf 900825483422728227) (lf 1108004263508508752) (lf 963857191877664914)) (node (lf 93696104730989123407757334) (lf 8855401012569777553438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304989) (lf 1044920335768289302) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 90169483231246) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764917767) (lf 3440987) (lf 134151425392676) (lf 4764917767)) (node (lf 125905692598437) (lf 1008885487811084304) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744825) (lf 105564793733166) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040927463) (lf 140754334040102) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731940491) (lf 9663963152) (lf 17181868148) (lf 9731940491)) (node (lf 3154485291) (lf 7896071238244798824472) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906183) (lf 738675560167014408) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911023) (lf 1130537661385048152) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 783718705078321192) (lf 1071957873766563896) (lf 10134659219)) (node (lf 7583834129) (lf 6420223629252828135454) (lf 7583834129) (lf 7583834129)) (node (lf 135804250415255) (lf 85221681266702) (lf 135804250415255) (lf 135804250415255)) (node (lf 7047159865) (lf 828737103596027912) (lf 7047159865) (lf 7047159865))) (node (node (lf 84122774184073) (lf 963880284506996808) (lf 9076843038133824847960) (lf 84122774184073)) (node (lf 3825541145) (lf 8855220874082240544808) (lf 3825541145) (lf 3825541145)) (node (lf 12986944728738600517712) (lf 13154607172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359007) (lf 7969732108252646506510) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3326259) (lf 17181081620) (lf 1335429)) (node (lf 1286299) (lf 7084252365015470014480) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 8265105207707556298792) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 16846340214) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605869319544422404) (lf 3342697) (lf 134152767569976) (lf 79791760605869319544422404)) (node (lf 127005338427527) (lf 8264843990133075312664) (lf 127005338427527) (lf 127005338427527)) (node (lf 1459221259480481796) (lf 8265006135112823734324) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 128108608430249) (lf 107762542051396) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81604190059559036492267526) (lf 10201096216) (lf 7969885242734605287460) (lf 81604190059559036492267526)) (node (lf 846771849111306380) (lf 6346436651858344083484) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15839494284) (lf 1107970729612066824) (lf 15839494284) (lf 15839494284)) (node (lf 140753663541484) (lf 9076428662987640897544) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 99516339626117) (lf 95668450803758) (lf 1062957271447371844) (lf 99516339626117)) (node (lf 93091568025198314593337380) (lf 95668115193886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509769) (lf 828747553519894548) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248944320) (lf 1098953083654373384) (lf 17248944320) (lf 17248944320)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 135249997512726) (lf 4630585349)) (node (lf 1302559) (lf 7084306408210998558736) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 11543167020) (lf 4094074909) (lf 4094074909)) (node (lf 7852630117) (lf 1130533259848810532) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187435657) (lf 3219847) (lf 130855172161606) (lf 110511187435657)) (node (lf 57727112241161) (lf 6420241640352802766872) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503909063) (lf 15033172022) (lf 15503909063) (lf 15503909063)) (node (lf 16040943787) (lf 972886381565771846) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911367) (lf 900809546141335580) (lf 9076626837863919976486) (lf 96217938911367)) (node (lf 131403384971407) (lf 95667980976156) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513271053890756624) (lf 882790748511567884) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16443654372) (lf 91268592222216) (lf 16443654372) (lf 16443654372))) (node (node (lf 47830836371463) (lf 105557613084726) (lf 1098987168514834502) (lf 47830836371463)) (node (lf 31339772796951) (lf 7379562407478526738462) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810587) (lf 738675561106538518) (lf 1810587) (lf 1810587)) (node (lf 3514795) (lf 101164465455116) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 3293515) (lf 1153049058022850582) (lf 13221666949)) (node (lf 1351843) (lf 95667175669776) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 8855446056262632734764) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 972868789379727398) (lf 1892455) (lf 1892455))) (node (node (lf 765696608578928779) (lf 734173610343907344) (lf 17181638744) (lf 765696608578928779)) (node (lf 128104447402121) (lf 98966247473176) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 131954818023496) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080994218402152620) (lf 138004279394384) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 79724190736521) (lf 89620801306654) (lf 1153055656166457382) (lf 79724190736521)) (node (lf 4362461201) (lf 105563585773596) (lf 4362461201) (lf 4362461201)) (node (lf 103367511432038939215151174) (lf 140747891376140) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805928259798) (lf 9002749773083725561864) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1253401) (lf 12886237248) (lf 1099005860212703312) (lf 1253401)) (node (lf 3825655861) (lf 774711498508697640) (lf 3825655861) (lf 3825655861)) (node (lf 794719) (lf 1130534358420930582) (lf 794719) (lf 794719)) (node (lf 3195157) (lf 9530114062) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 107763280150566) (lf 11208302727)) (node (lf 125906229502117) (lf 8855301925681393827856) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 109962840309806) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577847527) (lf 1130512370469748792) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321394720901) (lf 1080953530431176720) (lf 7305658340891777351716) (lf 86321394720901)) (node (lf 15772000427) (lf 7896107267041817853976) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 828747552714588168) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856946257) (lf 1130534363923857512) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161436819) (lf 900812295390167080) (lf 8560262128882793775160) (lf 14161436819)) (node (lf 1466419) (lf 7379454321087469649950) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1044920335231418382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693417238545760312) (lf 7305793433487435923464) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 119307280507017) (lf 15033172035) (lf 1153051262549065832) (lf 119307280507017)) (node (lf 106115288604825) (lf 8264952085320225423400) (lf 106115288604825) (lf 106115288604825)) (node (lf 1585320401323098192) (lf 16845946950) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522847) (lf 9076536752677232869390) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 8560181044298291658772) (lf 1335431)) (node (lf 1286173) (lf 6198817656675055681552) (lf 1286173) (lf 1286173)) (node (lf 1466523) (lf 7379481350381815316524) (lf 1466523) (lf 1466523)) (node (lf 1892515) (lf 747687708499165220) (lf 1892515) (lf 1892515))) (node (node (lf 92918464454791) (lf 3211631) (lf 13153992772) (lf 92918464454791)) (node (lf 1035920284480454790) (lf 711652307632373784) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15369543813) (lf 123157382692916) (lf 15369543813) (lf 15369543813)) (node (lf 132506789159081) (lf 1130531062973005892) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 87420906365067) (lf 1080953530968047640) (lf 8560262117887677497380) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 92369446043676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15973728454) (lf 698136016963354636) (lf 15973728454) (lf 15973728454)) (node (lf 16577896691) (lf 81372987424776) (lf 16577896691) (lf 16577896691))) (node (node (lf 810731505810817156) (lf 900815593925050414) (lf 140750642348100) (lf 810731505810817156)) (node (lf 103916265447589) (lf 7084360459103108497438) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159866687688) (lf 891797948303196180) (lf 123159866687688) (lf 123159866687688)) (node (lf 141303352131776) (lf 8707836055084459556872) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 7231862349700968775702) (lf 2483200005)) (node (lf 10551960982613777367054) (lf 8264898028930557345808) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 499741) (lf 105564659515436) (lf 499741) (lf 499741)) (node (lf 7852564517) (lf 1130537657895387172) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379382255801213173892) (lf 3441021) (lf 14496235600) (lf 7379382255801213173892)) (node (lf 31338833158153) (lf 7379472332187444281368) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 1080987063388209206) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742765) (lf 1130533262130511942) (lf 7315742765) (lf 7315742765))) (node (node (lf 6420178585566483398790) (lf 13087506460) (lf 8560181054193896308774) (lf 6420178585566483398790)) (node (lf 855780147877691534) (lf 810733698457960476) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 85221547048972) (lf 16309215443) (lf 16309215443)) (node (lf 16443539636) (lf 9127460872) (lf 16443539636) (lf 16443539636))) (node (node (lf 118207768879251) (lf 548918) (lf 1153040265150922822) (lf 118207768879251)) (node (lf 65424767508519) (lf 8855301933377975222302) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056403) (lf 1130504671606538262) (lf 2056403) (lf 2056403)) (node (lf 3227913) (lf 135249326424076) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 101166076067876) (lf 1006706695)) (node (lf 1351717) (lf 810727101388193808) (lf 1351717) (lf 1351717)) (node (lf 516143) (lf 8264952088618760306734) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 1130533259983028262) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957921293) (lf 774698305241579536) (lf 135255500439656) (lf 24740957921293)) (node (lf 128105521160329) (lf 864774695634255896) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333810761) (lf 131956428636256) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449960495) (lf 138005084799056) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731948684) (lf 900809546275553310) (lf 9002893914660080746552) (lf 9731948684)) (node (lf 3020234769) (lf 109961632350236) (lf 3020234769) (lf 3020234769)) (node (lf 103367511432038389123694614) (lf 16845488142) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986913369) (lf 7305658325498614562824) (lf 7986913369) (lf 7986913369))) (node (node (lf 31337759301641) (lf 1008911880586788928) (lf 1099008059235991632) (lf 31337759301641)) (node (lf 3825655849) (lf 7895981175048344272936) (lf 3825655849) (lf 3825655849)) (node (lf 778271) (lf 140747891458070) (lf 778271) (lf 778271)) (node (lf 3277079) (lf 130851414065166) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 127554489745446) (lf 13355835527)) (node (lf 8412526037914533249156) (lf 117657408552976) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 8265105211006091182126) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 1130522266074546232) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537279629) (lf 756694357796782104) (lf 9076545771971115532324) (lf 10537279629)) (node (lf 1417261) (lf 8265105198911463276568) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 891797947497889800) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584211025) (lf 1130537662727225452) (lf 7584211025) (lf 7584211025))) (node (node (lf 29139004465171) (lf 878297596391964716) (lf 9003074058645175894072) (lf 29139004465171)) (node (lf 16308936883) (lf 8855193846986918133790) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061472918) (lf 1130534357884059662) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 208914994790460) (lf 9002893888271801679880) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 119309428007061) (lf 16107724912) (lf 9003083094431732973676) (lf 119309428007061)) (node (lf 105565532782744) (lf 963862685005824040) (lf 105565532782744) (lf 105565532782744)) (node (lf 140752589668572) (lf 14496784472) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309861) (lf 8707908115977032499214) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 101165002326036) (lf 90117)) (node (lf 7969822186296669536392) (lf 7084234350616960499728) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11584834534455200006170) (lf 109962437656616) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 876647) (lf 16846258284) (lf 876647) (lf 876647))) (node (node (lf 40133315338247) (lf 3260771) (lf 107764488110136) (lf 40133315338247)) (node (lf 88858040197222780681601030) (lf 6420169582758764707864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630403) (lf 12080037940) (lf 1630403) (lf 1630403)) (node (lf 7584161865) (lf 1130534360702631992) (lf 7584161865) (lf 7584161865))) (node (node (lf 11611119757) (lf 89620398653464) (lf 9002839860469435924516) (lf 11611119757)) (node (lf 3020201997) (lf 6641539521041959993372) (lf 3020201997) (lf 3020201997)) (node (lf 15906611397) (lf 1044920334828765192) (lf 15906611397) (lf 15906611397)) (node (lf 13577312605488510992464) (lf 140753461534830) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10182836929063844724740) (lf 900814494413422636) (lf 8560181070686570725444) (lf 10182836929063844724740)) (node (lf 64324987412517) (lf 7379472335485979164702) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401673) (lf 140747891392526) (lf 5973401673) (lf 5973401673)) (node (lf 210014640652382) (lf 8707754990291166740488) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1335443) (lf 3506491) (lf 1153055654958497812) (lf 1335443)) (node (lf 85837127663780156267462668) (lf 7084261372214724771856) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150015983770) (lf 7084360466799689891884) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990819) (lf 1130511269615927332) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432581) (lf 3408241) (lf 134153572876356) (lf 84122371432581)) (node (lf 22542605918217) (lf 6641584554839210524696) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736542807803314182) (lf 12885426230) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080992019110232232) (lf 1130537660042870852) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9731956871) (lf 878296495806578716) (lf 9076843009546522525732) (lf 9731956871)) (node (lf 7449468967) (lf 7084324429206577840156) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192777) (lf 16845471756) (lf 62128917192777) (lf 62128917192777)) (node (lf 16309182643) (lf 82472499068936) (lf 16309182643) (lf 16309182643))) (node (node (lf 47830433718291) (lf 900818892459933748) (lf 8707908145663846449220) (lf 47830433718291)) (node (lf 6936804533563976614036) (lf 8855247890182446678046) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778333) (lf 1130533258775068692) (lf 778333) (lf 778333)) (node (lf 3227907) (lf 1153049057083326472) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 9076536757075279380502) (lf 10000343173)) (node (lf 999903581552459926) (lf 7084324422609508073488) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058205) (lf 8265042159511796252716) (lf 12685058205) (lf 12685058205)) (node (lf 15638241445) (lf 1130504672680280102) (lf 15638241445) (lf 15638241445))) (node (node (lf 1138699) (lf 3408255) (lf 16509747280) (lf 1138699)) (node (lf 7046766601) (lf 7084333434206809341976) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874311) (lf 123158187999296) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175177963) (lf 1107994370387132486) (lf 16175177963) (lf 16175177963))) (node (node (lf 1140973577) (lf 1080971123422527516) (lf 8560262118987189125158) (lf 1140973577)) (node (lf 3154485289) (lf 8264952078723155656732) (lf 3154485289) (lf 3154485289)) (node (lf 48934106587207) (lf 1130533258238197772) (lf 48934106587207) (lf 48934106587207)) (node (lf 974903) (lf 135249057988616) (lf 974903) (lf 974903))) (node (node (lf 118208171532423) (lf 123151745204259) (lf 1044953867785797712) (lf 118208171532423)) (node (lf 93696104730989123407855654) (lf 123155906297886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321693) (lf 85222218137622) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 140746884251660) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 127554355527716) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 900799095143579664) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105565935485086) (lf 1008901980485500974) (lf 105565935485086) (lf 105565935485086)) (node (lf 7986798631) (lf 1107976778201088038) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887652997286160605188) (lf 89619861782544) (lf 135255903092846) (lf 9887652997286160605188)) (node (lf 1044936279962468488) (lf 1080947480969265176) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119310502125765) (lf 698139315229851656) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507192058031) (lf 1130533263338471512) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3422724115) (lf 963877533244899358) (lf 972878680488017976) (lf 3422724115)) (node (lf 4362412049) (lf 8855401011470265925660) (lf 4362412049) (lf 4362412049)) (node (lf 122610110881943) (lf 882790748645785614) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852597337) (lf 1153012773199069192) (lf 7852597337) (lf 7852597337))) (node (node (lf 48932092846101) (lf 13422362691) (lf 140753998102608) (lf 48932092846101)) (node (lf 3825639449) (lf 95668786282536) (lf 3825639449) (lf 3825639449)) (node (lf 14967038111) (lf 12349300792) (lf 14967038111) (lf 14967038111)) (node (lf 3440925) (lf 6789140487533087719438) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 130851816718356) (lf 1106053)) (node (lf 237595) (lf 8855121781696298680336) (lf 237595) (lf 237595)) (node (lf 1548443) (lf 117659019165736) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 16846323828) (lf 1925349) (lf 1925349))) (node (node (lf 79790579942186610048679940) (lf 3211625) (lf 127555697705016) (lf 79790579942186610048679940)) (node (lf 88859811120685952352403462) (lf 7379400274593406222360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1459205866317692932) (lf 7379562419573154644020) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 108807456308923179341512744) (lf 140754334187576) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 25840603766799) (lf 900803493190197272) (lf 8560172045895129923620) (lf 25840603766799)) (node (lf 130303739125925) (lf 7895918118056491204636) (lf 130303739125925) (lf 130303739125925)) (node (lf 15839494340) (lf 1130534357481406472) (lf 15839494340) (lf 15839494340)) (node (lf 141303419347177) (lf 140754334695542) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 86321931657349) (lf 1008900885470511148) (lf 1153030369411907652) (lf 86321931657349)) (node (lf 64325255864341) (lf 8855211861385427648542) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287234073) (lf 1130493676355878932) (lf 53332287234073) (lf 53332287234073)) (node (lf 1720439936224313406) (lf 1044909887320621064) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 872488965) (lf 3408193) (lf 10066984982) (lf 872488965)) (node (lf 990895282651873428) (lf 6346436645261274316816) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575901) (lf 8264952087519248678956) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 1130522264732368932) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370117) (lf 3449251) (lf 118760544075846) (lf 110511187370117)) (node (lf 7046766631) (lf 92369177608216) (lf 7046766631) (lf 7046766631)) (node (lf 15503794375) (lf 963880277192015926) (lf 15503794375) (lf 15503794375)) (node (lf 7449960523) (lf 140754334285892) (lf 7449960523) (lf 7449960523))) (node (node (lf 96217938911371) (lf 810737553593761820) (lf 7969822193439333613606) (lf 96217938911371)) (node (lf 61026049777679) (lf 8264916049926136627228) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513271053890756680) (lf 1130494775330652172) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7852679221) (lf 675614716265152520) (lf 7852679221) (lf 7852679221))) (node (node (lf 30238650327059) (lf 1008905279020367907) (lf 1044943972181082182) (lf 30238650327059)) (node (lf 9002857884217955877012) (lf 963857187447685150) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 1130538756333289492) (lf 1827037) (lf 1827037)) (node (lf 3375365) (lf 6051207673089068548108) (lf 3375365) (lf 3375365)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 1107967979624726550) (lf 11074117765)) (node (lf 319523) (lf 783705503623921680) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 131952938975276) (lf 4362592303) (lf 4362592303)) (node (lf 16443547845) (lf 1130512369261789222) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 734170311808974864) (lf 130856380121176) (lf 9597722763)) (node (lf 128104447402149) (lf 810731499434704920) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 8855446067257749012544) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057823917) (lf 118757658394704) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361882121) (lf 783715955963707422) (lf 9003056034351061729318) (lf 44531361882121)) (node (lf 4362461225) (lf 963856087936057372) (lf 4362461225) (lf 4362461225)) (node (lf 65426915254295) (lf 1130537656284774412) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805928259798) (lf 7305649318299359805448) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 963853893275631750) (lf 900825489529700416) (lf 140751984590928) (lf 963853893275631750)) (node (lf 1515577) (lf 8855446048566051340318) (lf 1515577) (lf 1515577)) (node (lf 1810589) (lf 1130531059885998102) (lf 1810589) (lf 1810589)) (node (lf 3244303) (lf 91268994875406) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 135250937036836) (lf 4765048839)) (node (lf 99517145063557) (lf 1080943082922754064) (lf 99517145063557) (lf 99517145063557)) (node (lf 141300197728441) (lf 7896071250339426730030) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577798375) (lf 882806692436803640) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049483) (lf 9664225296) (lf 17181884534) (lf 95118293049483)) (node (lf 90068884478223274941366282) (lf 8265006119719660945432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125705) (lf 1130493675550572552) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080995317913796782) (lf 1130538760896692312) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161191059) (lf 810740302842593320) (lf 1098979471933440056) (lf 14161191059)) (node (lf 11216124825265393434640) (lf 6641584558137745408030) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 135804116164807) (lf 137998239399950) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693418338862825528) (lf 7969822176946659196936) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 101715094462613) (lf 1080973872671359048) (lf 1153056759033544792) (lf 101715094462613)) (node (lf 106115288703145) (lf 7084360464600666636328) (lf 106115288703145) (lf 106115288703145)) (node (lf 1585320401457348696) (lf 16845930564) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408159) (lf 8560027918612425900046) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 9002839851673342902292) (lf 1597573)) (node (lf 1302683) (lf 7379400270195359711248) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 8855401018067335692328) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 2097179) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605869320014209030) (lf 3244397) (lf 135252279214136) (lf 79791760605869320014209030)) (node (lf 783718705347707014) (lf 6198817661073102192664) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15369576645) (lf 8855301945472603127860) (lf 15369576645) (lf 15369576645)) (node (lf 132506789388489) (lf 138001863278660) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961376916589078724614) (lf 963853888912908312) (lf 8560181053094384680996) (lf 9961376916589078724614)) (node (lf 1062952877763674276) (lf 6420223628153316507676) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14966907023) (lf 1130538755527983112) (lf 14966907023) (lf 14966907023)) (node (lf 140753663541480) (lf 1152998479547695112) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 6641530511650192507012) (lf 95662008352814) (lf 1071964470836330564) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 7895990176750040891422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622509721) (lf 1130504671472320532) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248813248) (lf 1107960283043332104) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 17181098006) (lf 1409392645)) (node (lf 10551960965571011592206) (lf 7379454313390888255504) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 499765) (lf 963864884029079596) (lf 499765) (lf 499765)) (node (lf 7315693637) (lf 1071946881670430756) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261177481) (lf 3375485) (lf 134153707094086) (lf 110512261177481)) (node (lf 3825541157) (lf 6641602569237720039448) (lf 3825541157) (lf 3825541157)) (node (lf 14430036103) (lf 16107044918) (lf 14430036103) (lf 14430036103)) (node (lf 1126030764565946538) (lf 1130522267014070342) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 10671480967) (lf 900827138327379996) (lf 1153022670817132582) (lf 10671480967)) (node (lf 105015105872015) (lf 7895990175650529263644) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396716473473078722576) (lf 1130511268005314572) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 134706416615604) (lf 101164197019656) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 47832447049751) (lf 109962102112310) (lf 1107994367903793222) (lf 47832447049751)) (node (lf 65424767508531) (lf 105563719991326) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827027) (lf 1130493676490096662) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 9395896332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3342667) (lf 1153052356557783062) (lf 13221798021)) (node (lf 1368227) (lf 7895990169053459496976) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 7084360467899201519662) (lf 4228309023) (lf 4228309023)) (node (lf 7449944167) (lf 1130522264866586662) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 756694357259911184) (lf 129757942218856) (lf 1155085)) (node (lf 101716168319113) (lf 7896017195049270280216) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745221) (lf 8855446071655795523656) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 138004547862608) (lf 1957999) (lf 1957999))) (node (node (lf 79724123619464) (lf 864780749256523806) (lf 1153056755678101542) (lf 79724123619464)) (node (lf 7583834159) (lf 7896071240443822080028) (lf 7583834159) (lf 7583834159)) (node (lf 103366625961301253300994070) (lf 698140415144149006) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577773782) (lf 1153011673687425032) (lf 16577773782) (lf 16577773782))) (node (node (lf 13745439023113) (lf 12885450816) (lf 1108013059601662032) (lf 13745439023113)) (node (lf 35737953558569) (lf 7084324435803647606824) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510338079) (lf 1098963531296833558) (lf 6510338079) (lf 6510338079)) (node (lf 3277077) (lf 118756785979406) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 108862791794726) (lf 13355786375)) (node (lf 6641602578041397330052) (lf 109960827043856) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140750441922748) (lf 117659421818926) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040911047) (lf 101165472284728) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743109) (lf 1080971122617221136) (lf 7969741127546529169444) (lf 95117487743109)) (node (lf 11745452171) (lf 117657945423896) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 1130504670667014152) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211053) (lf 1130537662458789992) (lf 7584211053) (lf 7584211053))) (node (node (lf 7748434236364146507923) (lf 11275624488) (lf 9003056044246666379320) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 92369580261406) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 1130531059349127182) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056435) (lf 882780299124572168) (lf 2056435) (lf 2056435))) (node (node (lf 119309428007063) (lf 15033983072) (lf 9076897090125446414440) (lf 119309428007063)) (node (lf 105565532881064) (lf 864783491727278120) (lf 105565532881064) (lf 105565532881064)) (node (lf 141302345490649) (lf 1269840) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178789) (lf 8707691943194918322190) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 9002902902068126203924) (lf 1597575)) (node (lf 10478020865789331144716) (lf 6346391609265000529936) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056371) (lf 95669054717996) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 1130494776941264932) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499207) (lf 3244399) (lf 118760409858116) (lf 110510650499207)) (node (lf 1035923583015338118) (lf 7379409281792660979736) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026930679425286276) (lf 131953475846196) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992019110461640) (lf 1130533261996294212) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 96216999387275) (lf 734173611149213724) (lf 9002983975657512042532) (lf 96216999387275)) (node (lf 1062952877763625100) (lf 7895963154052764991516) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14899789966) (lf 698139315498287116) (lf 14899789966) (lf 14899789966)) (node (lf 16443662547) (lf 7305577260705321746440) (lf 16443662547) (lf 16443662547))) (node (node (lf 810733704834072708) (lf 1008901984982138926) (lf 8560262135479863541828) (lf 810733704834072708)) (node (lf 101716973625493) (lf 7379508364282998194206) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866687640) (lf 1130512368053829652) (lf 123159866687640) (lf 123159866687640)) (node (lf 3162371) (lf 8707908112678497615880) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 7305649325995941199894) (lf 4630683653)) (node (lf 86441664369572064459407374) (lf 8855193839290336739344) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 7896071249239915102252) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 1107975678689460260) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454313395251101828) (lf 3506557) (lf 15570108496) (lf 7379454313395251101828)) (node (lf 57728185999397) (lf 94568200896536) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964805) (lf 109964048269376) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584194661) (lf 1071965573368102982) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187857) (lf 963856087935901724) (lf 972868784883367974) (lf 1187857)) (node (lf 1071961176664260774) (lf 7084360458003596869660) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 137998105182220) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 118756383326216) (lf 2023543) (lf 2023543))) (node (node (lf 87421443301511) (lf 1597494) (lf 8707908146763358076998) (lf 87421443301511)) (node (lf 65424767508503) (lf 109961766567966) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728667) (lf 882790749182656534) (lf 1728667) (lf 1728667)) (node (lf 3293449) (lf 17181016076) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543577607) (lf 3342673) (lf 107763145932836) (lf 1543577607)) (node (lf 29140078370853) (lf 7379508356586416799760) (lf 29140078370853) (lf 29140078370853)) (node (lf 516127) (lf 864786790262161454) (lf 516127) (lf 516127)) (node (lf 7986864231) (lf 1071947981182058534) (lf 7986864231) (lf 7986864231))) (node (node (lf 80999653353768227677749252) (lf 878296495001272336) (lf 17181769832) (lf 80999653353768227677749252)) (node (lf 828755251310133384) (lf 900803493190090776) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933703852041) (lf 8855446079352376918102) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927727) (lf 135250333057104) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731948680) (lf 900806791725080606) (lf 891813886658396216) (lf 9731948680)) (node (lf 7583670313) (lf 117658213859356) (lf 7583670313) (lf 7583670313)) (node (lf 119311441748167) (lf 738675560569667598) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913337) (lf 747672310303211528) (lf 7986913337) (lf 7986913337))) (node (node (lf 48929945346057) (lf 1008913531800387648) (lf 140753326932048) (lf 48929945346057)) (node (lf 3825655833) (lf 8264916056523206393896) (lf 3825655833) (lf 3825655833)) (node (lf 15101321431) (lf 11007123492) (lf 15101321431) (lf 15101321431)) (node (lf 3375385) (lf 134149948997646) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 129753513033766) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 123154966773776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 8855401021365870575662) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 1044936279022436408) (lf 15503777959) (lf 15503777959))) (node (node (lf 11611021453) (lf 774708756306296856) (lf 1153012775078117412) (lf 11611021453)) (node (lf 3020251173) (lf 8855401009271242670104) (lf 3020251173) (lf 3020251173)) (node (lf 1044945627757707400) (lf 1130512367248523272) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722695761) (lf 1099009161364930670) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944596496389) (lf 810742501865848876) (lf 9076897063737167347768) (lf 15944596496389)) (node (lf 16308920467) (lf 6420241643651337650206) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 1098963530759962638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208914994659388) (lf 9076680864566774104072) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 119309428007049) (lf 6198790635077291409424) (lf 9076897093423981297774) (lf 119309428007049)) (node (lf 864792845361676440) (lf 1008898681950617640) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 140752589668568) (lf 16846094424) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326245) (lf 9003074035555431710734) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 9932767252) (lf 90119)) (node (lf 972878684850667656) (lf 7379382255796850196496) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564861) (lf 7896107275837910876200) (lf 1564861) (lf 1564861)) (node (lf 843843) (lf 15973179502) (lf 843843) (lf 843843))) (node (node (lf 22541666230281) (lf 3342691) (lf 108863999754296) (lf 22541666230281)) (node (lf 88859811120685952419553314) (lf 6641530511643681980440) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1728707) (lf 963869282075590708) (lf 1728707) (lf 1728707)) (node (lf 7584161833) (lf 1130537659237564472) (lf 7584161833) (lf 7584161833))) (node (node (lf 6346382602072256233604) (lf 83567380447256) (lf 1153022670682914852) (lf 6346382602072256233604)) (node (lf 7315234853) (lf 711654506655629340) (lf 7315234853) (lf 7315234853)) (node (lf 14832672909) (lf 1130531058946473992) (lf 14832672909) (lf 14832672909)) (node (lf 132507192107241) (lf 1130538762775740532) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86321931657363) (lf 11543273516) (lf 8707755023276515573828) (lf 86321931657363)) (node (lf 64324987412501) (lf 94568603549726) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106505241) (lf 10403086356) (lf 48934106505241) (lf 48934106505241)) (node (lf 210014640652350) (lf 9002902895471056437256) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1597587) (lf 3522875) (lf 90170020102166) (lf 1597587)) (node (lf 121506572181645) (lf 7379409277394614468624) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548349) (lf 7379508371979579588652) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 891802896575283236) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92918464454789) (lf 3482023) (lf 135253084520516) (lf 92918464454789)) (node (lf 57727112241189) (lf 756688303906160664) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217821732469624815622) (lf 963875879145439286) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992018976014504) (lf 1107993270875504708) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 96217938927759) (lf 783715955829489692) (lf 9076897052742051069988) (lf 96217938927759)) (node (lf 7449468943) (lf 7379472334386467536924) (lf 7449468943) (lf 7449468943)) (node (lf 53331750363153) (lf 738675560435449868) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056519836713138) (lf 6124994647185017716744) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30238650343447) (lf 12080021539) (lf 9076843027138708570180) (lf 30238650343447)) (node (lf 9002857885867424759972) (lf 864777994169139230) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761939) (lf 1071941933398343700) (lf 761939) (lf 761939)) (node (lf 3260675) (lf 1153056753664835592) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 7305658333195195957270) (lf 11074084997)) (node (lf 999903581552459918) (lf 7379472327789397770256) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12684992669) (lf 8855337969871575646252) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 882796796832153638) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739467) (lf 3441023) (lf 2097232) (lf 1006739467)) (node (lf 57728185999369) (lf 95667712540696) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453641) (lf 131954281152576) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057873069) (lf 1130538759688732742) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361898505) (lf 756694358199435294) (lf 9002983976757023670310) (lf 44531361898505)) (node (lf 4362461229) (lf 864776894657511452) (lf 4362461229) (lf 4362461229)) (node (lf 48934106587159) (lf 1071941932861472780) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986667575) (lf 17180983304) (lf 7986667575) (lf 7986667575))) (node (node (lf 711652314142883974) (lf 123156241842230) (lf 1062968266563715152) (lf 711652314142883974)) (node (lf 93696104730989123407855638) (lf 131951999451166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761885) (lf 972862741730230294) (lf 761885) (lf 761885)) (node (lf 3326221) (lf 9003074034455920082956) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 129753378816036) (lf 4764852231)) (node (lf 99517413531813) (lf 9664118800) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 1080959575597170734) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 1130538757541249062) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 864780748316999696) (lf 17181818990) (lf 86321394720907)) (node (lf 1044936279962452104) (lf 7379562404179991855128) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595147973) (lf 10402988040) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194287) (lf 1071975468972752984) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422740499) (lf 774711505823563816) (lf 1044936275599687736) (lf 3422740499)) (node (lf 7583834153) (lf 8855446047466539712540) (lf 7583834153) (lf 7583834153)) (node (lf 135804250415303) (lf 891797947900542990) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852597305) (lf 7231952413996934955016) (lf 7852597305) (lf 7852597305))) (node (node (lf 48932092846089) (lf 13423370312) (lf 8707908156658962727000) (lf 48932092846089)) (node (lf 4362543145) (lf 7895990182247599030312) (lf 4362543145) (lf 4362543145)) (node (lf 1826975) (lf 16845832248) (lf 1826975) (lf 1826975)) (node (lf 3490077) (lf 7231862345302922264590) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 134150351650836) (lf 1138821)) (node (lf 253979) (lf 5829873768000938803216) (lf 253979) (lf 253979)) (node (lf 2056381) (lf 123156577386536) (lf 2056381) (lf 2056381)) (node (lf 1990885) (lf 16509747227) (lf 1990885) (lf 1990885))) (node (node (lf 79791760533807327459983364) (lf 3228009) (lf 129754720993336) (lf 79791760533807327459983364)) (node (lf 96218610196615) (lf 85772107743256) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953940559313576148996) (lf 105565196386356) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789404873) (lf 891820488761327684) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 25840603750411) (lf 10200834072) (lf 9002893903664964468772) (lf 25840603750411)) (node (lf 130303739125901) (lf 8264852999531353325596) (lf 130303739125901) (lf 130303739125901)) (node (lf 14765555852) (lf 1098963530357309448) (lf 14765555852) (lf 14765555852)) (node (lf 1153054011731837160) (lf 76974940848136) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 99516339658901) (lf 1080958479508570156) (lf 972885277557784644) (lf 99516339658901)) (node (lf 64324987297813) (lf 783713200205316126) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288921) (lf 747682760227078164) (lf 6510288921) (lf 6510288921)) (node (lf 141303419248833) (lf 1062924286098538504) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 118757322850326) (lf 1409359877)) (node (lf 990895282651873420) (lf 6420223621556246741008) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 532541) (lf 8855247897879028072492) (lf 532541) (lf 532541)) (node (lf 7047258181) (lf 1044925283906158628) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261111941) (lf 3539321) (lf 127556637229126) (lf 110512261111941)) (node (lf 31338833174537) (lf 7895963151853741735960) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512007) (lf 1080973869248479286) (lf 13490512007) (lf 13490512007)) (node (lf 16040960235) (lf 108862053679174) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671480971) (lf 85766403702812) (lf 8560118003799113007142) (lf 10671480971)) (node (lf 96218744414351) (lf 8855211860285916020764) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513262256791027728) (lf 828747552983023628) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 958565) (lf 8559964864919107715080) (lf 958565) (lf 958565))) (node (node (lf 47830836371475) (lf 1008905283517022260) (lf 1062958370958999622) (lf 47830836371475)) (node (lf 9002857885867424645268) (lf 1008893184392478750) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810643) (lf 10403102742) (lf 1810643) (lf 1810643)) (node (lf 3416479) (lf 90169349013516) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 3244363) (lf 140747555340310) (lf 13221601413)) (node (lf 352291) (lf 7084333429808762830864) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 8265105209906579554348) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 91269867634726) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 734172510832263184) (lf 134154915053656) (lf 11476770955)) (node (lf 101716168335497) (lf 7084360455804573614104) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933703852101) (lf 117661166649416) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177901) (lf 138003205521488) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957261) (lf 878297595452440606) (lf 1153049059096592422) (lf 5435957261)) (node (lf 3154452497) (lf 1008892084880850972) (lf 3154452497) (lf 3154452497)) (node (lf 65426781003799) (lf 1107970729880502284) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577872102) (lf 7969732104954111623176) (lf 16577872102) (lf 16577872102))) (node (node (lf 963857191877664902) (lf 900825483422752832) (lf 1062977062656868432) (lf 963857191877664902)) (node (lf 35737953558581) (lf 6420241649148895789096) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 1130533258909286422) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 101164599672846) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 17181212708) (lf 9597689991)) (node (lf 125906229469349) (lf 105562780467216) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115624304824) (lf 8265006131814288850990) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257863) (lf 1130511270958104632) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537246859) (lf 13087408144) (lf 6789149506826970382372) (lf 10537246859)) (node (lf 11745468587) (lf 8855301930079440338968) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 747682759421771784) (lf 128106595147913) (lf 128106595147913)) (node (lf 1974385) (lf 1130533264412213352) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 92369915920424) (lf 1107986671322398776) (lf 12013723795)) (node (lf 11216124835161132302352) (lf 756691602441043998) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 118211661586583) (lf 972862741193359374) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693418338862694456) (lf 8560117987306438590472) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 119307280507029) (lf 14362001475) (lf 8781713156148537688168) (lf 119307280507029)) (node (lf 106115288703129) (lf 7379508369780556333096) (lf 106115288703129) (lf 106115288703129)) (node (lf 1585320401457348688) (lf 13288128539) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440927) (lf 8781388847497343172622) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 9002893894868871446548) (lf 1138823)) (node (lf 1269907) (lf 85771570872336) (lf 1269907) (lf 1269907)) (node (lf 2056383) (lf 8855446054063609479208) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 2097307) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605869320014209028) (lf 3342701) (lf 17181376568) (lf 79791760605869320014209028)) (node (lf 1035923583082487970) (lf 6420178589958019465240) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 13490495621) (lf 109963242962996) (lf 13490495621) (lf 13490495621)) (node (lf 132506789388457) (lf 972885282054144068) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961448974183116652550) (lf 1008889885857439768) (lf 9002902910864219226148) (lf 9961448974183116652550)) (node (lf 1062944631225090188) (lf 756690502929416220) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040648847) (lf 140747891343368) (lf 16040648847) (lf 16040648847)) (node (lf 140753663525096) (lf 78074452492296) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 702645114753925252) (lf 864786796906020910) (lf 1098986069003206724) (lf 702645114753925252)) (node (lf 101716973740197) (lf 8264925058224903012382) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441666201) (lf 882790749048438804) (lf 119311441666201) (lf 119311441666201)) (node (lf 141303352131776) (lf 140746615816200) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 6125057705276382412822) (lf 2483134469)) (node (lf 10551960982613777399830) (lf 92368640737296) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 1008900880973873196) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 1130534359360454692) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261243017) (lf 3391869) (lf 135253218738246) (lf 110512261243017)) (node (lf 2751766537) (lf 774702702415675416) (lf 2751766537) (lf 2751766537)) (node (lf 8486466154191170060422) (lf 1008923970718318646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 1044943975603830854) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 10940022812) (lf 7969876236634862157862) (lf 11745222791)) (node (lf 131403384938639) (lf 8264925057125391384604) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 891797947766325260) (lf 1728595) (lf 1728595)) (node (lf 16443654324) (lf 107761266884616) (lf 16443654324) (lf 16443654324))) (node (node (lf 84023517546404981246148614) (lf 109964249595958) (lf 140750776565830) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 7896071241543333707806) (lf 34638441930791) (lf 34638441930791)) (node (lf 2056415) (lf 747682760361295894) (lf 2056415) (lf 2056415)) (node (lf 3178761) (lf 129751768203276) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7231862348606289805445) (lf 3178833) (lf 1153056754604359702) (lf 7231862348606289805445)) (node (lf 1400995) (lf 8264925050528321617936) (lf 1400995) (lf 1400995)) (node (lf 516151) (lf 98967723868206) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 1044926383417786406) (lf 7986815079) (lf 7986815079))) (node (node (lf 15944059559947) (lf 878294295977984016) (lf 130857453863016) (lf 15944059559947)) (node (lf 128105521160357) (lf 8264952076524132401176) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166948361) (lf 123159664394326) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211051) (lf 130852286480464) (lf 7584211051) (lf 7584211051))) (node (node (lf 79724123619464) (lf 864777994370547742) (lf 7305793459875714990136) (lf 79724123619464)) (node (lf 7583686673) (lf 8265006121918684200988) (lf 7583686673) (lf 7583686673)) (node (lf 103367511432038939215151126) (lf 1130485979371716622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928259798) (lf 6789149491433807593480) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 31337759301653) (lf 963875879145439267) (lf 140753058463824) (lf 31337759301653)) (node (lf 35737953558553) (lf 7379472340983537303592) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 1130537656955863062) (lf 778327) (lf 778327)) (node (lf 3162391) (lf 127552879132686) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10134610055) (lf 3440993) (lf 11140726822) (lf 10134610055)) (node (lf 8412526040113757855906) (lf 7896107262643771342864) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140750441922744) (lf 123156980039726) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040911015) (lf 138001057972280) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940485) (lf 734172511369134104) (lf 8560036937906308562980) (lf 9731940485)) (node (lf 15772016811) (lf 123155503644696) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 882790748243132424) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129856913489) (lf 1130538761970434152) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 1080956280485314600) (lf 1153049060304551992) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 7895963155152276619294) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571222) (lf 1130533258372415502) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056427) (lf 7969876220142187741192) (lf 2056427) (lf 2056427))) (node (node (lf 101715094446217) (lf 16107044899) (lf 1153055660595642472) (lf 101715094446217)) (node (lf 105565532881048) (lf 900812289283113000) (lf 105565532881048) (lf 105565532881048)) (node (lf 141302345474265) (lf 2056272) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195173) (lf 9002839848374808018958) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 1044916484390387732) (lf 1204363)) (node (lf 10478164980977407000588) (lf 6420178585559972954128) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1400987) (lf 7895990184446622285868) (lf 1400987) (lf 1400987)) (node (lf 1925315) (lf 828752501791981604) (lf 1925315) (lf 1925315))) (node (node (lf 92919001325703) (lf 3285391) (lf 127556503011396) (lf 92919001325703)) (node (lf 1384489) (lf 86871619387416) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 8265105214304626065460) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461608) (lf 1071964473856475204) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9731956875) (lf 878288799225069596) (lf 9076770951952484466724) (lf 9731956875)) (node (lf 1433647) (lf 8264898035527627112476) (lf 1433647) (lf 1433647)) (node (lf 15973531790) (lf 1130484879725854732) (lf 15973531790) (lf 15973531790)) (node (lf 16443662515) (lf 666607517010395144) (lf 16443662515) (lf 16443662515))) (node (node (lf 810733705035423876) (lf 1080959579020197934) (lf 8707836088069808390212) (lf 810733705035423876)) (node (lf 134702591025317) (lf 98966650126366) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311374549144) (lf 85222083919892) (lf 119311374549144) (lf 119311374549144)) (node (lf 3187075) (lf 8781695088973470040072) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 7969732112650693017622) (lf 4630814725)) (node (lf 105014031999119) (lf 6420241635954756255760) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559213) (lf 8265006130714777223212) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 1130538757407031332) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454317793297612932) (lf 3539325) (lf 15838576720) (lf 7379454317793297612932)) (node (lf 57727112224777) (lf 7895981166252251250712) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 7896107289032050409536) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584194605) (lf 1130534361642156102) (lf 7584194605) (lf 7584194605))) (node (node (lf 9346855575561) (lf 963856087936163868) (lf 1044926379995037734) (lf 9346855575561)) (node (lf 1071952929991475342) (lf 7379508363183486566428) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309182611) (lf 972862741059141644) (lf 16309182611) (lf 16309182611)) (node (lf 974963) (lf 127552476479496) (lf 974963) (lf 974963))) (node (node (lf 118208171548823) (lf 117653515976739) (lf 9003056051943247773766) (lf 118208171548823)) (node (lf 65424633258023) (lf 7896107270340352737310) (lf 65424633258023) (lf 65424633258023)) (node (lf 1126021967398977690) (lf 1130511268676403222) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3326217) (lf 738667310071709708) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3342675) (lf 108862657576996) (lf 2617319431)) (node (lf 88253503491431971867082756) (lf 98965710602256) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575599) (lf 900815587817996334) (lf 12953575599) (lf 12953575599)) (node (lf 7449927751) (lf 1130534359494672422) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887580933094851559428) (lf 783715955024183312) (lf 134156257230956) (lf 9887580933094851559428)) (node (lf 1044936279962468516) (lf 10200989720) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874249) (lf 698134917183275016) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503521126143666995246) (lf 138005219033168) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9731932296) (lf 900827138461597726) (lf 8560181064089500958776) (lf 9731932296)) (node (lf 4362444817) (lf 123155772080156) (lf 4362444817) (lf 4362444817)) (node (lf 135804250415315) (lf 1130493675953225742) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986815065) (lf 7969741112153366380552) (lf 7986815065) (lf 7986815065))) (node (node (lf 48932092846103) (lf 1080969474624847936) (lf 1099009158747635792) (lf 48932092846103)) (node (lf 35737953542169) (lf 6641611585233067819048) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843423) (lf 16845668388) (lf 1843423) (lf 1843423)) (node (lf 3490073) (lf 135249460641806) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 134151559610406) (lf 13355901063)) (node (lf 1368103) (lf 131951059927056) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 8855446057362144362542) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 1130531062167699512) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049477) (lf 783715955561054232) (lf 7305739405685070168100) (lf 95118293049477)) (node (lf 3020251149) (lf 6198817663272125448220) (lf 3020251149) (lf 3020251149)) (node (lf 1044953874296258696) (lf 85221278613512) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7584194665) (lf 1130537662861443182) (lf 7584194665) (lf 7584194665))) (node (node (lf 29139004497941) (lf 94568939175980) (lf 1153055657374416952) (lf 29139004497941)) (node (lf 1089970077883973778) (lf 6641602572536254922782) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1777753) (lf 1130537656418992142) (lf 1777753) (lf 1777753)) (node (lf 208914457788476) (lf 891787498379329544) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 828746454143238280) (lf 6420151563962208682000) (lf 1153056760509939822) (lf 828746454143238280)) (node (lf 516157) (lf 105564391079976) (lf 516157) (lf 516157)) (node (lf 140752589652184) (lf 15570526312) (lf 140752589652184) (lf 140752589652184)) (node (lf 3162407) (lf 82473304375316) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155659) (lf 3326251) (lf 118757188632596) (lf 155659)) (node (lf 972878684850651272) (lf 83572547584016) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548467) (lf 8265042157312772997160) (lf 1548467) (lf 1548467)) (node (lf 106994141370981130044981282) (lf 16846274670) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 40133852274697) (lf 3424615) (lf 12348686392) (lf 40133852274697)) (node (lf 88859811084653856798556166) (lf 702645108377616408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 1008905279020384308) (lf 1613893) (lf 1613893)) (node (lf 62129453998121) (lf 1130538758749208632) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1171471) (lf 864780748853870616) (lf 7305793448880598712356) (lf 1171471)) (node (lf 7315234829) (lf 7084261378811794538524) (lf 7315234829) (lf 7315234829)) (node (lf 15906414733) (lf 1130533257969762312) (lf 15906414733) (lf 15906414733)) (node (lf 141303419363565) (lf 140754334679156) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 99516071190675) (lf 963864884028997667) (lf 9002902928456405270596) (lf 99516071190675)) (node (lf 31339638464533) (lf 7895981169550786134046) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401625) (lf 16845537300) (lf 5973401625) (lf 5973401625)) (node (lf 210014640521278) (lf 9076689871766028861448) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 101165136543766) (lf 7158066364012550996100)) (node (lf 846763051944411276) (lf 86871082516496) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575925) (lf 98967589650476) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 1130512369127571492) (lf 1876069) (lf 1876069))) (node (node (lf 110510650499205) (lf 3252619) (lf 17181474884) (lf 110510650499205)) (node (lf 3825541159) (lf 7084306412609045069848) (lf 3825541159) (lf 3825541159)) (node (lf 12027736550504384708614) (lf 1008911876090232886) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 1130538759554515012) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671497359) (lf 878297595318222876) (lf 1153055656032239652) (lf 10671497359)) (node (lf 25841409253391) (lf 94568469331996) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843385361) (lf 1130493675819008012) (lf 62127843385361) (lf 62127843385361)) (node (lf 2007157) (lf 7231799291609604079624) (lf 2007157) (lf 2007157))) (node (node (lf 47830836387863) (lf 12080930868) (lf 9003074065242245660740) (lf 47830836387863)) (node (lf 9002857885867424759956) (lf 900806791724974110) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778267) (lf 1130534358286712852) (lf 778267) (lf 778267)) (node (lf 3326211) (lf 78074720927756) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 9076545764274534137878) (lf 13221568645)) (node (lf 8191210140077751713934) (lf 94567664025616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 117659287601196) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 1130511269750145062) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885787659) (lf 3506559) (lf 127557845188696) (lf 2885787659)) (node (lf 101716168335525) (lf 7895990173451506008088) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745223) (lf 8265105220901695832128) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726061) (lf 140750777180230) (lf 15906726061) (lf 15906726061))) (node (node (lf 5435957263) (lf 774708756708950046) (lf 9076770953051996094502) (lf 5435957263)) (node (lf 3154485265) (lf 900805692213346332) (lf 3154485265) (lf 3154485265)) (node (lf 65426915254343) (lf 1130534357749841932) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896983) (lf 6125057697579801018376) (lf 7986896983) (lf 7986896983))) (node (node (lf 7895918115861830975622) (lf 131952334995510) (lf 1071975465952673872) (lf 7895918115861830975622)) (node (lf 93696104703966975552176150) (lf 8265105202209998159902) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1843421) (lf 1130522263792844822) (lf 1843421) (lf 1843421)) (node (lf 3162383) (lf 82472901722126) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 130852890460196) (lf 2617434119)) (node (lf 95119098552453) (lf 963849490866290704) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702584) (lf 7379562416274619760686) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 108203214782563847118569510) (lf 140748629696550) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 95117487743115) (lf 864770297789153296) (lf 135256305746036) (lf 95117487743115)) (node (lf 1400875) (lf 105563317338136) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 16845438984) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943791) (lf 1130534362850115672) (lf 16040943791) (lf 16040943791))) (node (node (lf 82814444134824463330082835) (lf 878296496611885096) (lf 1062950674377605176) (lf 82814444134824463330082835)) (node (lf 7583637521) (lf 6346436652957855711262) (lf 7583637521) (lf 7583637521)) (node (lf 119311441649815) (lf 1130512367651176462) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852466233) (lf 7305739390291907379208) (lf 7852466233) (lf 7852466233))) (node (node (lf 10330573028832560971784) (lf 963880277192015939) (lf 9003056061838852423768) (lf 10330573028832560971784)) (node (lf 4362543129) (lf 8264925063722461151272) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 13153894427) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 7305649321597894688782) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 135249863294996) (lf 1204357)) (node (lf 221203) (lf 6641530507245635469328) (lf 221203) (lf 221203)) (node (lf 1564851) (lf 131952670539816) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 16510050422) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605864921497911300) (lf 3309929) (lf 130854232637496) (lf 79791760605864921497911300)) (node (lf 127005338443943) (lf 7895909108658213191704) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953940559313576148996) (lf 7896071253637961613364) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789404841) (lf 1130512371275055172) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 25840603750407) (lf 10939990040) (lf 9076680879959936892964) (lf 25840603750407)) (node (lf 130303739076749) (lf 8855148809891132719132) (lf 130303739076749) (lf 130303739076749)) (node (lf 15839297676) (lf 1130537656016338952) (lf 15839297676) (lf 15839297676)) (node (lf 132507124990184) (lf 7969624018563054534664) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 99516071190661) (lf 810743601377476654) (lf 1044942872669454404) (lf 99516071190661)) (node (lf 93089501971846011145191444) (lf 7084333437505344225310) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973286937) (lf 1130494775867523092) (lf 5973286937) (lf 5973286937)) (node (lf 17248944352) (lf 1071931485487497224) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 129752439291926) (lf 2483101701)) (node (lf 8117414155484147122316) (lf 756683905859649552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 864785690750533676) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 1130531060825522212) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001391241) (lf 3187075) (lf 129755660517446) (lf 92919001391241)) (node (lf 57728185999399) (lf 8264898033328603856920) (lf 57728185999399) (lf 57728185999399)) (node (lf 118210990497927) (lf 14362001462) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726059) (lf 138001997496390) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222795) (lf 864780749122306076) (lf 8707691956389057855526) (lf 11745222795)) (node (lf 131403384971431) (lf 7084333436405832597532) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513271052884049936) (lf 1130504670935449612) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 958517) (lf 90169080578056) (lf 958517) (lf 958517))) (node (node (lf 30238650327047) (lf 1080962877555081268) (lf 1071965570347958342) (lf 30238650327047)) (node (lf 31339772796967) (lf 1080950779504148510) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056413) (lf 16845553686) (lf 2056413) (lf 2056413)) (node (lf 3449251) (lf 91268860657676) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3260747) (lf 9076843001849941131286) (lf 11074183301)) (node (lf 417827) (lf 7379481334988652527632) (lf 417827) (lf 417827)) (node (lf 532543) (lf 8855401020266358947884) (lf 532543) (lf 532543)) (node (lf 15369543845) (lf 137999850012710) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 878287698908119056) (lf 135254426697816) (lf 11476787339)) (node (lf 128105521160359) (lf 7379508360984463310872) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 123158724870216) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676909) (lf 127553751547984) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957257) (lf 810737553727979550) (lf 9076897053841562697766) (lf 5435957257)) (node (lf 7583686697) (lf 7379562406379015110684) (lf 7583686697) (lf 7583686697)) (node (lf 65426780905495) (lf 1130538755796418572) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577872086) (lf 8560027915313891016712) (lf 16577872086) (lf 16577872086))) (node (node (lf 963857191810515078) (lf 900827140743299136) (lf 1071984262045827152) (lf 963857191810515078)) (node (lf 31339772813337) (lf 6641602578033813061672) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338135) (lf 1071941933532561430) (lf 6510338135) (lf 6510338135)) (node (lf 3490067) (lf 108861181181966) (lf 3490067) (lf 3490067)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 101166210285606) (lf 10134560903)) (node (lf 99517413499013) (lf 8265006115321614434320) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 8855301942174068244526) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 891813891691561016) (lf 15638257831) (lf 15638257831))) (node (node (lf 11610988683) (lf 1080943082922598416) (lf 7231871364596804927524) (lf 11610988683)) (node (lf 11611234443) (lf 109961363914776) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 1130494775062216712) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129856946281) (lf 1071984265065775208) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161207443) (lf 864783498371137576) (lf 140749837041720) (lf 14161207443)) (node (lf 11216124835160998084624) (lf 7084306415907579953182) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 135804116066455) (lf 1130522263255973902) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338057388088) (lf 1153022668803866632) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 101715094462601) (lf 14362894422) (lf 9003074085033454960744) (lf 101715094462601)) (node (lf 101716973658265) (lf 98967321215016) (lf 101716973658265) (lf 101716973658265)) (node (lf 1585320401457315920) (lf 13288824902) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490079) (lf 9002749776382260445198) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 891794095449096212) (lf 1204359)) (node (lf 1269899) (lf 8855139796094808195088) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 7084333445201925619756) (lf 1466539) (lf 1466539)) (node (lf 1892547) (lf 2097403) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432583) (lf 3162479) (lf 108864805060676) (lf 84122371432583)) (node (lf 8486285992611741450374) (lf 6641539518842936737816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907571875973) (lf 117659824472116) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108474212521) (lf 1044942876092203076) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961448981879765196806) (lf 1008895936929988632) (lf 9076689887159191650340) (lf 9961448981879765196806)) (node (lf 1062952877763674252) (lf 7379454319987958022172) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040845455) (lf 140754333794312) (lf 16040845455) (lf 16040845455)) (node (lf 7986913395) (lf 7969633025762309292040) (lf 7986913395) (lf 7986913395))) (node (node (lf 810733705035423890) (lf 878307492130979886) (lf 1107993268392165444) (lf 810733705035423890)) (node (lf 101716973740181) (lf 810734797969588254) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622395033) (lf 1130511268542185492) (lf 123709622395033) (lf 123709622395033)) (node (lf 141303352131776) (lf 8560262102494514708488) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 6789140491931134230550) (lf 4630618117)) (node (lf 10551960982613777399822) (lf 7895963147455695224848) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499757) (lf 1080958476085542956) (lf 499757) (lf 499757)) (node (lf 7852564549) (lf 1098968479434702884) (lf 7852564549) (lf 7852564549))) (node (node (lf 6198790635083801870468) (lf 3416479) (lf 17181491270) (lf 6198790635083801870468)) (node (lf 7046766629) (lf 7084324427007554584600) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 1080981565829988406) (lf 1646665) (lf 1646665)) (node (lf 7584194667) (lf 1130531063107223622) (lf 7584194667) (lf 7584194667))) (node (node (lf 11745353871) (lf 10469531676) (lf 8560172046994641551398) (lf 11745353871)) (node (lf 131404458745999) (lf 8855220867485170778140) (lf 131404458745999) (lf 131404458745999)) (node (lf 12470512451469747699730) (lf 1130512367516958732) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 134706416615604) (lf 108860778528776) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 87421443301523) (lf 1335350) (lf 8560262136579375169606) (lf 87421443301523)) (node (lf 31339772698647) (lf 8265006123018195828766) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826971) (lf 1130494776001740822) (lf 1826971) (lf 1826971)) (node (lf 3211529) (lf 134149814779916) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3211601) (lf 91270471270436) (lf 1105927)) (node (lf 1466531) (lf 8855220860888101011472) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 7896017207143898185774) (lf 4228243487) (lf 4228243487)) (node (lf 7047274567) (lf 1130531060959739942) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957888523) (lf 774708755769425936) (lf 134155988795496) (lf 24740957888523)) (node (lf 128104447385737) (lf 8855247886883911794712) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 131955757547606) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584210991) (lf 138004682096720) (lf 7584210991) (lf 7584210991))) (node (node (lf 79724123619464) (lf 900806791724818462) (lf 7969876246530466807864) (lf 79724123619464)) (node (lf 4362444841) (lf 8855301932278463594524) (lf 4362444841) (lf 4362444841)) (node (lf 103367511432038939215052822) (lf 10403037198) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986913385) (lf 7231871349203642138632) (lf 7986913385) (lf 7986913385))) (node (node (lf 48929945346069) (lf 963875879145463872) (lf 1071986461069115472) (lf 48929945346069)) (node (lf 4362543159) (lf 94569274638376) (lf 4362543159) (lf 4362543159)) (node (lf 6376054815) (lf 1130538756467507222) (lf 6376054815) (lf 6376054815)) (node (lf 3211543) (lf 129751902421006) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 118758396592166) (lf 11208351879)) (node (lf 8412490009117514285188) (lf 8855337954478412857360) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441906360) (lf 131953073193006) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577781959) (lf 972878684984377400) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293082253) (lf 734173610880778264) (lf 9002758795676143108132) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 131951596797976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296258756) (lf 1130511267736879112) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584211049) (lf 1130534364192292972) (lf 7584211049) (lf 7584211049))) (node (node (lf 15944596496403) (lf 783720904101576748) (lf 8781713129760258621496) (lf 15944596496403)) (node (lf 12148170899) (lf 8264898036627138740254) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 1071941932995690510) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 208914994790492) (lf 8707745983091911983112) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 119307280490633) (lf 16107044931) (lf 1153056760107286632) (lf 119307280490633)) (node (lf 101716906541208) (lf 11274731560) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709958095064) (lf 14496235547) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227941) (lf 140747018469390) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 1098959680724140052) (lf 1335435)) (node (lf 10478164998020038606868) (lf 6641539514444890226704) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056363) (lf 8264925065921484406828) (lf 2056363) (lf 2056363)) (node (lf 1925283) (lf 1130504672546062372) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370119) (lf 3309935) (lf 129755526299716) (lf 110511187370119)) (node (lf 2751782949) (lf 7895918115857467949080) (lf 2751782949) (lf 2751782949)) (node (lf 12027736550504451858498) (lf 8855401024664405458996) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 8855486620552901755048) (lf 1130534361507938372) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 87420906365063) (lf 756694358065217564) (lf 8707908128071660404772) (lf 87420906365063)) (node (lf 3154468903) (lf 6420241642551826022428) (lf 3154468903) (lf 3154468903)) (node (lf 15973728398) (lf 698140415009931276) (lf 15973728398) (lf 15973728398)) (node (lf 16577880275) (lf 8559955857719852957704) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 98966985687092) (lf 8781623064364780814404) (lf 1237015)) (node (lf 134702591025301) (lf 7896017198347805163550) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008925627905540248) (lf 972862741596012564) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195139) (lf 9003056017858387312648) (lf 3195139) (lf 3195139)))) (node (node (node (lf 78582687194285503361908741) (lf 3162439) (lf 8560027923010472411158) (lf 78582687194285503361908741)) (node (lf 855771350710796430) (lf 6641602564839673528336) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559197) (lf 8855301941074556616748) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 140748495478820) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454317793767399558) (lf 3359103) (lf 15972810832) (lf 7379454317793767399558)) (node (lf 3825541129) (lf 8264916047727113371672) (lf 3825541129) (lf 3825541129)) (node (lf 40136939708425) (lf 8265042170506912530496) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 1098987171132375110) (lf 7315693613) (lf 7315693613))) (node (node (lf 1140973581) (lf 1008895937198424092) (lf 1062940778772955174) (lf 1140973581)) (node (lf 1071961176664260750) (lf 98966515908636) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089988771729391762) (lf 1044920335097200652) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 974951) (lf 129751499767816) (lf 974951) (lf 974951))) (node (node (lf 118207768879239) (lf 117658683621430) (lf 9076843028238220197958) (lf 118207768879239)) (node (lf 65424633258007) (lf 8855337962174994251806) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810525) (lf 891797948437413910) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 9002749775282748817420) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 11006509092) (lf 4764803079)) (node (lf 88255274414894044227608610) (lf 8855247882485865283600) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575583) (lf 11677384750) (lf 12953575583) (lf 12953575583)) (node (lf 7449927719) (lf 1098969578946330662) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887652990688889487364) (lf 878297594512916496) (lf 135255768875116) (lf 9887652990688889487364)) (node (lf 1044928033423917192) (lf 963853888912801816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745161) (lf 1130480481410842632) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175194347) (lf 17181139024) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 10603749406) (lf 8707755016679445807160) (lf 1204243)) (node (lf 7583834157) (lf 131951865233436) (lf 7583834157) (lf 7583834157)) (node (lf 119311441748119) (lf 747682759824424974) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986815033) (lf 8560036922513145774088) (lf 7986815033) (lf 7986815033))) (node (node (lf 31337759285257) (lf 13422362659) (lf 1108016358136594512) (lf 31337759285257)) (node (lf 4362543157) (lf 783718697763455016) (lf 4362543157) (lf 4362543157)) (node (lf 15101321375) (lf 11141341222) (lf 15101321375) (lf 15101321375)) (node (lf 3375389) (lf 17181032462) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 135251071254566) (lf 13356032135)) (node (lf 30239724216359) (lf 5829873772398985314328) (lf 30239724216359) (lf 30239724216359)) (node (lf 680003) (lf 864790088797044788) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 1130533261190987832) (lf 1908841) (lf 1908841))) (node (node (lf 10537246853) (lf 810737553325326360) (lf 7969822192339821985828) (lf 10537246853)) (node (lf 7315234859) (lf 6346391615862070296604) (lf 7315234859) (lf 7315234859)) (node (lf 1044953874296242312) (lf 137997836746760) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7584194641) (lf 1108016360619688046) (lf 7584194641) (lf 7584194641))) (node (node (lf 29139004465157) (lf 864785697394393132) (lf 891820483728162884) (lf 29139004465157)) (node (lf 1482805) (lf 774706000950558750) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 1107970730014720014) (lf 6510288983) (lf 6510288983)) (node (lf 1711431637323710524) (lf 7969885227341442498568) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 972861642219094152) (lf 6641512492847125954576) (lf 1153056760912593012) (lf 972861642219094152)) (node (lf 516147) (lf 7896071247040891846696) (lf 516147) (lf 516147)) (node (lf 843877) (lf 16846225512) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 90169885884436) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p38550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4db62b384b4a6d7003c00581c4a6d3002c0e3536784960ab4143932101214d9632c806705111f6644e87d8875b0b6427a80be87530eb420383a8a6c717842548570a4fb01fc93e53618bba17e20e6c42d086e308a0e4c1cd002e07229afd0e920da0e3480850899e323d041c68f2ea04f094402582729ffb0fa41f28acc8e731ce4803908903aa40b239cc739200607747fe473983c6075c81347358e72183439a522d803a03b4916535d8c9e09ea9adc6ad0dd54d660658104a6af04b401353558da614629a9c623004d4d46304860b8c161baa9a7c5b50a354d3610992bf048522464138890a6971e74444534982d206629a3c0cb02711d4e2f085bc8e9f1d3c30a8752a47b084c91e85bc8537094c33c829aa68b171c964528f88ba4a3a9a1c5ab0a3117f62ee85188487179412145fb8bfa16ac2fd53418b924b22412c8c9080620c4412533f918a2076455881c848b1184122422d842208b299ec45d0dd54cee2ef85f6a67309541778026a60f017c9835337a41e0fc40c9533587720a22999c45d08d94cc6091815a907f1ed43cec79d107e128a997c0190c494cb633284a388f6128a995c47b00d6129295dc1f125754ca6205841d06214c9e0288194a64b094c33a8624a27344e47c0806b1ebd44e602e805f22714c8e1449321a4461ed298fc16f0abe14fa96ac4c525a94c76279869aa637177428d5319859a19d40388296a62f01b49604f11829a053c78853158e5e2972989c08f0feb1fd4988c8b10f6d2036453880ca61f1a2c143930da4462222985c8af10114c0e0a68fb6a5ab4b54981808ea6134ba442a530788f6128c0479305907e4c0e45787b4a6033b6497fc7571db94bf626e84c319f54bee17683389b533a141c38da8a5f301b428d4bef8e5e2fba97bc48109e24bd6023849aa5e7430c3ab90c0a5e318943b9871f0b794b5623d824b0ffa20fc144874509494b1e322870725aa140c28386d125e24b1c3c852cb80a2126a963d2cb0be61ce439892c50826107496352f18e0e1e3a977c6690d394b1e21e92c724a11c7638e8730916b0f6c1f38ca08f5b22d43d688730bd54bb62158466915322e43b687af8f5e22a2975c4790919127e23d849ea5d322bc41f52e7a5ce41e414f9062a5cf0adc1559056a5cb16c42864005800a037a971c3b917e909861248260a5c301bc05c52df80da4b76039851aa5b710cc3bc52d98cd21a6a96ad2d50e0e1914368878f0be617d496c8215042e104c20e850d02021cc430a86210c461bac0138135067201fc28d52d98e0e1e3c2fa85f30c8a4b5e39892c58ee64b1296ac7070f1e171c96552d39c1e37e43ae8dfca5a311e431684cf09194b3e3e187f6a59b191439852cb8f1e4b262ee85f6a58f0e7418852c58e3616f2961c3870c5e00e413152c185da033c09c4fa79f4e053409f8fd09f4f3e9c0a38fb2a57f05a40ca52bd841a114c0d282348f071d043c1447790f221ec416419d8426090a0cbc197001e067223ac251008a19341ce82d304f1030623b840508e902fe060800b017d4aee03780be8f431edc3cfc0090f421e7a95cc5ed256f1e2495ad21310e14ace12982cf05314ac63178260a55f159425a52ad8cde0a62898c677254944ae895875d2261451e3b4875f228d4aae0b481caa55312041288053004d1f4645887d0912f22bc44b4d779af235dc2de483b90de20ea953c8b10fe94a9638c8750a5470dfc1fa52a182d2013c1d081988ff715943a847a98f521fea068c21701a14a7e339867b06754a4613380268f671fc42f687b310f91fa694887e8a53b1b4c19f529b8cf20a6294cc25305354a5e0b681c4a52b05a40e252058b924812949c137067d4a464608870a51f0bb419f528d8a2a42a2945d2790bd94a261f89250848b17941098137048949d61089274a50f094c33d829a8f87229c3e15273842249ca942c8390fa722743e94893914e224a941c7190e614a062e3850ca4ff22c441a527d8cf60a6293dc7e110e549e690d887290c721ec43152778f5e218293ac5cb24e710fc1165271907621bc3fc526f887a4922903c5cb240d1f8e40b88ab0fc549b641a88b1111549ae227845918cd49a639784330ef5499e35686d0917f22fc4608812a4cb0bb419d52638cd61a6a930c6090e991a9635287630eca4222352d08b0ece431a351c6a30c121a9292fd091219a1da486b525d8f6222ea92dc0d30d6a492292cc6710e9948de21a9236a4af484c45952559186494e90d9246a4a310f423652478862491a927c3f108d948361f6920ca49b03fc116524b84aa095c211524985da0c5a923c5c50e5e1dea915c449245549169188466a48720ac3f0c8b70fc14906132923f88820c4291ec16f0485205645b8814a47712142de5239820209bc18c52378b8a1af43be523585da110421152338416171410f5231a43620aa917c443031a08aa916c22d0452110c0cc522b86e60f12914c5c50ef5489e325849aa44b1fcc911c8af0ff920be3d9882ea44311743c8521f82d2009a90ec2130489486e45b88b4a43320a490bc8c10fd1485646387ef90f61fba909c8c1117d48460698316a41f0fac906c43b08d9482e2208312a41322fc4608828a40f08440819205888a08b23d8c7b10fc908ae108822aa407082c2e1842b043d480610685d3089a08d22f8c0b5040d17be2f885a30bdd) (ReplayFast.packedGroup 6 0x196498748838c524ffa246c47909192206035939290f71ab49634879a28e44aa352c6a524bd21be02c940690db01749ce486b80d64f12433c47b26fd219603593e290bb092495847838baa1e0a10fc20b043d08de106823690b3172c926425f8492097a12ec24904b9098e12482628443082c11042238416088a10dc20b04350876105821c891311e4244448b88f2122a248c4790921214e1e6922a8477083411d4235841a08d2119c20d04650a2e125828a8507092c14144a588f61292143c24b050d0a161258284894f11ec253483189a650e23f8c8310fe11f9e41887e6904321ec410416790f6059a413c87b10f11f7643d87dc86eb209c1ba42eb904e0baa3d3c8270f4d1f1641387c48f7b209c3de47cf90de1f3a422c86f10891f3643787cc9097229442546679156199a40bc8ab102d204645b88108f5722dc3d548239182208a40cc8c110311e9644e87a4900f229c4034851914e21623e0c8b10f811e6e457879a8ccf221c3334607910a181a427c8830c0d213644086068b5321b42d4482390ca16a2410c86b0b51204643385a88a6f217429b450190a61402407c84f0a01201e42685008f9f214428044039046100a3d5c82108050dd640883748f4b203c1ba42eb900e0baa0b3c7cf02cd00fe3d5803e80131e9400447a38f4600223cdc79b00111e9e3d38008a71319149c454458c361b429e1c0652785510e2e4933a875b07ec1d653a380d64e8a9bac48326e94d76128935ca633094c98c531f890a4c7a996c06b26594b0e15d92c2a4a311749285205842248120b9c21502e51c963b9872485ef095417b429784a60a5a14ac2530529089e108822684530844114422f842208ba13dc25104f509e6128827884eb094413a427784a209da149c25305251ace3ba86b2896b120c25a437d84ae0df229fc4850a7d09ce12882728483084c12042478426091a11fc213047d48a621c9228a7f319dc9fc52b380f64aca943c07f250d5106032806b1fc118060db80268637180436e4315862a102418d543f8c9615e2a1ec6e50e1d50ee0ba8200a87300ec2475437803a0412987c2ab261d50d60948158a86713ac241856526e950c62d5851a8fcb1f94201887b104550be166829980e2094c33a8298a85b0dfc0cc542b80e20b3494d4805904e20129ffc2c127fd4f4615793d0891b00dc24654298496195c23d82ab06460a1c4028827108e4f2425254278ce21d2a987c24b06461bdc987530da61a1a2aa12c04709e24de297ac65725e9508e32b934aa573174495c5421a71a1a2aa0fc2530cf20a52a0ec5e50a3148b62e5922ca537094c94d448f88f218b4247540988f65022a0dc679254950660b585bc8513092c14453d1849619649e8483f8cae20faa0bc13d011d505603d829aa827191494154118cae128aa07c6010d15503601681e10121502e0978026a8131524252538b84964e2a434c55110c316a443088ab10d1501e32c939ca80b18b432986f70d15500e0a4808ea76b1c6432593b491231ef4448868aa80322443de53ff8dfa1a2a9f9c1f527e54ff6990808aa6db01f49b653fb8a2616f29fcc48300fa15bc25a487f8dba181c44c88b110fd001e00381148f8f22bc3e3489b914e226a9fbc7fd06d54fc6332806b04960c8c9f8530b84964c2a9fac1f727e7010c05e53f18d4e0a1c450c6dd100a209c450539f8c824e7a24dc481009a126a9f7c0c302294fb62b4859c903f230440f8402a76319b49d8539d84960aa49ce53eb820606529c9c54927254fa61c58182a7cf17fc25153e58f7a209c42384a188f612829c9c47b055a19949c993e3876e4e8a9f0c1f7008602e29ccc06b27324e8a93ec25324f94f7e0f480bca55b094c956539780d64e5a9eec06b012a4e669cc8804a7b719ac95253d98902126a9c9d39309494f5e25193b3822a1f2c4214835906a22c403593b2a6170a1c1b687fda6161ff29eac66500d64bd29e9c66f05a24ee627993b88fab22bc3ea53d1876e0a229cbd397272602529cdd39b012102561258094a79f1a9c36053cd873e065a9e5c7210e994f262a0874e8487090c9a3536d8cda120c274936ca78f185c30c8026a78b11ec1e0937f27464e4e9c98844a76319049d852af890619ac27492aea787197425153c18bfe4c1a9dfc8b110fe181a9dec25305314eee33684e52773190435053b7800604529dac39f0e6d4ece420932ca66b092c02e80958cc64cd2049c093000202529d8c4e50d354ebe0f592aaa75b034c0ae539f89024e7a9d5c665260d4ea6094815aa74f1f843f553a58a2a056a988d31110694e7e028939ea747092c3328288a56719bc95953a1890219049cfc4ef09354c8e12581d9076e4c8c049539d86420a1a9cdc7bd2733209c423932ca72f11ec330854709494e5693f8840a5eb4bd4402539390de200a9c8c79d10654e3e33892590ac7186c375455f8ac6157c2de538da5d222229c5c323050d4e26368861b0e614e1e23c8637091d4bd64138847094515e624184e725e915de2bb85b30af14e162d084a90b354e0e08e8158a703192c97b52278902489a9b2c3c126c93ef6017802b1f794dfe330854f09494df6447937b81221eee43787baa6f307c49bbc06f01794dd633b807309694dce31f86a0a5870924961536584964d929b8c1cb0392003c09380b8a6df20043e5c8a70f95)) (q (ReplayFast.packedGroup 6 0x518487784f128a644262c6857f1411419e82f80b50cb20a740e4823126dd40fe03193c5222d40ee14e84b709d6139c81e903b1fd21d743b18ff122623fba81ed0f30eba1d8c87c913121ed40ee32c9035206f3eac88450358cb22ef63ae8763177a3eae31687010d1622249119462977b443c898910c95e3128c37a9420953722240d1d2e9265905062e3850a82273f2408980710282068c1688a9a8347044c038814103462a6e05f859f817a01040ac41a3a0be167c0a090370226068c038912b059a417482f814715364b1c82c81dd20c12a6e0a38af10a924b1c83049e7806e4b42485c719284d068e038912b034602f402380411f55068e81f8071225640ec32b80650946210c42882cd207a051c38092b082273f2482b81130282167c81b9025265a211c402866500ca068c9f3890a83472bc40d181b306420a2a089c11328d24172485c90b177a0694655490b8352069c5d3432ba4460a22089cfc90b3e40dc089945b02820cac97393748657044c81b829d28a1068e9f38a9a822740dc0a0859f20be01cca2b9035017e02f409d8029008e010402193e7204a0184195890b177a256c0d18113018a3eb2485c06120c6415c0d081a71f5a416c12589e7018a5172195c0611216415c7d6906728e6031419587c90229501e5548c05034e2dc29bacaa9180a06a45fa5035a0be167c81b807328ae12d4328829d206a4dd482b806120c6419c82d862d11094dd69ba9454a0830c841435035a07e40d4820806306561bd414388012446226c444940f0db91e8e3d18114a06f05042ce9036a723190497b536f828e4dba9bac073096a4c8e30492f6a28f19ac3505037a0be501c03988c1289905067e4947503f64dd48a381410082167ca409037015e025c9c8905920ae0a9ca28503783f64c8c82e903720b2415c153944aa06f07ec81b905ca9034174032905f20c6195c0a3870128ff128c421947d90a214baa3bc43f04554e46337829727221472a3ac59f228e4dd482e902520c21524666537f854e416281bc065206e4dfc81a503da07a40dc3b4903ea8b740d4031903b207e0aac9e2544b876e4e629bac07326ea2304a2d81fb28964162a38c37702e5516e03988c128ab4dd4a2a53918dca1a8a8a3d05f228e4e42a23c7090d354c8e16880710175451e8a393230a3617742cc5147a6460504020905f28ca451a991c1410082516a4abd32322020aac8764141a0be51c4a2381410b3e07ec9c8895728e95176a2e92d0a8eb50c4286495780e64dd4460912b28ea4164831947720ad044e08989570f454e469c8947ba0ba12e482d539180e6230482d84cf20c51e8e3e587a2a0734e542524fab9f5640fc81d90390cae019401b939125a1511ea38905f0282511c0ac8a72a8f3214441b5477876e0abc5fa80af14c551d681f90370ebe410aa23d2cb00e62304a239109099e4462a39c06304963ffc7d6902502c200cc3cfc0c50f3d51c6a35804728624f64a37c6470a2151b6831876920b151ae023945b80e6516aa34c0731181519e02394658c824f62a24ce251c4e16f29f3c5e5048143fe9f392ea8b3f167ca2448b780de072a2cfc8b70b3e010487f905e916f01bc45b88c10b3e011c007905f259607c40e5545d8f3620ca45bc8b7289301bc2cf800f039522de82f859f001e011c02088b721ff028c53981419f9205047d648b780de511ca2493f92256072c0f781f121fe22dc88c5459a4da5182a24d4492226133c883544789b2133488553ff9052119a2cfd3ff00de5164037944711824ffc82f829d05a20b648768fe321fa018c9e284c121fe07c428d85dd0b3d497e2bf858d15e13fae92f8feb1fce3f84380945d2659497e92f853310aa488c974946522264cb487a5465a8c643c4a209410a8c7018c1908659050d497e92f870121ea1994926936ea8c318b434554578ce612d2a23d44728ad516e25a860927b1515e9ff806f28ae516ca2c545f8cae1c04251945da61214caa2dd05f228e0a7482c82cd28a1516605e81ef20b1515e9fc9455a0c641843ae906aa89b418c26c9060a6df018c190828726de045aa24c4c30972442a9ffc06f20be4ffc05e937903d25124460851d280e19a4a26869f0e1241b2a26cfff079618fc1d49069071632529ffc06f053a4ffca2682d111825142a29d4411fd24f1487954519f92417482b944f80ca4f129b8d371265951369ff806f20be51240f880b902765134963cfc920c6417403286570e024b1aa26d3f92897418c3af906aa23f1c0437f911ea89341843b49062a7ff4ffca23c1f10b3950e62d9851aa853418c261905ca7ff0f2c037905f27fe2304a03d061098241729ffc2dd2256451a9f1c0e5004d4f16996866506424dc29cec78d01814e4e2ef921ca28f451c88884c322314dfe996866506420a9c9b8c847100a0a1a9b3c7090d454c8e16082a721e94c3e2ee851ea5ab19d414b52cba596444425c9108a59713342609106916f43cc15788b6a58f128c4218851256314cc2f3859ea4bf1c04889524d8462072288ec7d3001122de7f4911921e6447403188b7012948ae2f2921c916f19640318803108a22dc88884c30945451e26c84c1222544ae33d84b4918319b425a48b7a7f21d7c88e48b18cc64b52457c06b285122ae24092ca914f19e43a648a580ea4dc244ec05d26cd221e1569322910b) (q (ReplayFast.packedGroup 6 0x4949c9550787e20302431c863118d541645c87af0ee1540e07b822caa03013c13952738b9249ca7acc5c904593c968228f5900d601a47924f59a08a3d640338f28a08b016c02e805f208953fe02e84c90cca024498284a4a9fb18eca4654fb808a09daa34c4ed28d153e602c8143011553de0ef948b0fea024a90fc075243d53d60a78092a9e7199414354f1a91a052498954ef8bfe0a1aa76c7bb012553ae13d8103032d53a603b903ea9cf00bc0a49313299553960a48092a9c7196431794e18e021a2aa6fc04b02b940de03b9036a9bb00b426a92eaa9b7012c13b54d9870e0972a6bc83525d5535615a8639071a022c3fa8262a963013ca5850fd8c7643f2a69c5e3243953461658278a99f013c32683a104f1533627193d8a99718bca4654c99056119aa63c657099600bc31788908d631ac417b54c58c5e194c37b94512919505e0158059282d530e0b4839b03315306163927ca97f159c271912a9123224404754bd8c9e014c9ec45618ac2156c2de4af18ca62bc2a5dc051244d52e631c948ca96f13949ec52ad85964ab29c5c65f271552d642887b8a9670c0c06f54b185aa190ca57c39b04f152ae1c494aaa95b18fc34d54ab8c72098aa54c63b25d5529e32e802b02964c1aa52c641294713bc35054a1876e2fd2a4fc08f293b4c84143549b8cda526627486a0a92f19bc350549580f64ab2a49c67b052d524638084c30d151efe3cd87bf01bd523e036815103e202e2a46c03506060982a45c03b29130e1c131548789ea011416b9378a90b1504253548380ce0edc14454818c9a09e2926d24d111551fe2209248a8eb190c27694738cda1a82a36c0fb0a1d51760dc8172a8b701bc0f780bca8b301c495654558c8609daa29c45d241d5146953888b0d1551363208578a88f00f431d92eb070e20f43d48262a88301ac332938aa85b068c3f9542195361a2a9e8c2b709a64f42a07c0630642196498554098dda1a6a9edc669288d4f4631d93c584c24ece93892eaa72b193c13c537f83421e6a53aca75140a069c5125375887a11b42088316a6df193c13b52c7808a09ca958c5e10a3d4a9695383d104c549369538262a45701cc27680baa26317940ce5117808e13cc05d5115876e2fe2889c18d2223110c2e5822aa21f00f4317910d8d16441e44590ffa4fe4baa87ec03d285a098a7d5c6591f553f267e49286a1f319641588286a1e3179c3cb50ef8cca01ac1919370891700ec24550678cf604a414b505d8d9a1c3a82dd3430a19416632b84c328fd40fe19a8675253140de19a92d49f9304dc0e446afa8b2279a186c0692811044e0898fc8819b0c3435780cc9fd717ac40888729fd314bc42b885524fe4ba487f490b80ca4f0c19293b2822f05cc0134113822e01c4089905f1fd2242c16692ad00ca12dc8318feb20c207ec0a3903728bd242e7f4849d022e044c82c903f09ea41843b38761121540fe82c90630ebe1d94835941b20d140f62db851aa0774e549e15035864a1b727f6c49d0a393fa608b81131fda40d47f4903b285e147281dd0fd0ebe1d9488b941b22293fc635880cd819a0bda7f6cfed1fe2417281ad035222613d4888503589d613b488c4fe99fd2044a7f5cfeb20c540967f789e69fe3044c27690629fdb045c33f8feba8da1d74a15906a9fcf117c23948af8b1a15fc57d41179f92415c82f81471fce22bc08984b71fd613cc82d8065265a211c402866506420a2c42187cb022e0454001884124fe4e1c81283c120793fae08984b71fce513c1559062822f493408b4fe7a0ae044c81d81131fce3fc27f4c4eb20c13f9e82f8113096e15f47f484f725ce40d48314a0988be48aa457d05720be051c08980b1096e28240fd88af09da41747f39060977b19a431e87050d3922be50481ef022622bc7f58bbc915f28240fd906120be051c08980b1115e3fb47f4910b055628d2504c113115e12dc81f84f509da4dfc504503f92ae417c0a380b114693f9e82f8fe714f315fc53c503da0d64f6c834503b89da417281bc5e70b352ef603284b7265a211c402906103f62ef48314ff1a0c213ac82e4fefa8f214ba7f6c1130afa121c27b90630ec61d74835913120d13fae24e90630eba1d8c485c90b0a393fa608984e722261d743b19037222d3f9e99693090a593f963f092029fc71024116490ba0d6242c8344fe188ba11c25ded05927a24092457c113096e0a7445784f509da1a4416c8bbd21da43cc3b3876121ee3fac87c4bbd94123f8c7f487670ec23fbc9528ff09413018c50493c522212826a2790fd0ece1d8488a8feb207d22be8318113053a12dc4578a091fc2019c5de8fe710d61d3c7f84bbd896e13ac2738fe91fca1d743b1862d1fe23fbc442890b1fd9282682f8113115e02d4059829d096e01845de903b21e2051c38086570946210c9748851111214cca3090ef09e2514c2a4858d141140ee089829d096e417c32c903b28c61c044019223108a22249969461222213c4883503b896e1d743b1903f28c6200c422932d206f44547f5c90b0a392ef625b84eb09ce40f414e8659206e196414e8bbc915f044c14e84b720be40ec7f58fe11fce19643809441115e3fa42788fe526965182457c75d0ec63fc47f7890b115e3fb27f5d05f022640ec05a80b3053a12dca2d906721e2051c38080650cae128c7f592e91112) (ReplayFast.packedGroup 6 0x16477285151ad958c606b879aac2b0e7439a55ff8586532ca7394c50ff2016402d87bb29ca0744b178dcf0a2a354a686cd0d011e074402d95feabf70b0ca098483042a085c12886492552009c6988029009e346cafd8d0d2c260744affd62f1a3d57ee3db87bb24fe223c9c3940528c235246a286550cb21ab46a68d290e324c92a09c215042e34d4a09865700be4aa46988031298f57eca30541b80565852a09cd251a6a4f5e02f94c6a52b023c02f8dee9e1316dc28c4e3780d62212485c0c5027e242a6ecc51502ad374e03293d69aa30adca6546818aca506a02ad5e3083a0854205821700aa1a0466e8cf50c8e4aa41888ce9056e531468486ad1a2a1c1c3684d11842a084ca7281d103b657fa340c2c32bc6085410b87630eba1a049548d112826352471b94e7298a017402c8efb1cbe40fc6bd4d118586353471d94e7298a017c02c8eff1d8614546bf4d0d812653940a78d388d033a84a098ea480ab578c3b1875d0d020b0c02a46819a1a504c68840558eba1d8c3b480312c620154419927f24464ba444594050d0251843808d511ba63c2402f8dd90b0e0242784cf091d7d354602e828706aa023a340c7692c62015493f888b280a1d743b184870cfe195c3408d509e133b0c7248719114d3546af192952c6a35446e98515029e055c53e4d518afa1c1c27f8f0927f23542b18c7b724fe4f36018848ea52b3bfca098efa9bb3017c2524dd39a723b54a0b85151ad135466ec96311aa101561618031090e20c49c38de32c7a0524a72808f03a2015402e82111cbe4f346c64055ac7a0524047805f29ca076c0e88215042e094c94a82c71ba6366402a96389ba708441098dd2ac7b084468d8d49073e065c0e881eb0122016c68f52958422084c0a494e5011e07440ed805f2c7a374e94a8197073e374ab1ed27d1b3158ee10a8211009e0652b1cc483004d58de3569324ac6b3b0ca098ebeac6708541088194ac63076ca72562f842a084c2b381c6ac5b09bc1885353842a085c3109352ac5712dc9ec562780be0ae4b135629855a589e0f28090a78f085410b93c6ac4b16dcb11c6692c4319b428c561f8c7a5876382869aac37200c42284a6ac3319042779496ac2f1fd404556158586577ab09c05b03a6022ab08c0c5027e037a7f7cfef25d5583e26e85151d6958369759311011d582e953880aac135824029804719d1582667a80451c41581e0a781491a7158169b58dbaac073a742688ed4800b00140455601842a084c0e881d32bff07146d855fd80a23622afdd401011d57e62e995beabef0c9409f836aabeb19bc14b47fd8646197c02e836b0ffa0a1aaf9c4dd1d2135de6bb83250642396a6bbc5b70b6216ec6af83231aed57c672283211ac557be241851aabd7085410b95ea8f3b12dc3ce55eda642023aaf5c27704a2183c01355e9889a119aaf3d5e7053e0ad467655e79c320aa467455e5abca0adc1558e18abcb38b414f8e54abc716c428855e1a4fe4e1aaefc657260d577610a821712f225dc01355db8d861b2431255d984aa094c19c55d78b865482aeac49509fd574e0e081c3004d57462e8820b0b862042ae7c5a10aed56a61d095a8ab9b120428555cb8ba255a495a85ea8e6f185430487368483178c0de8240ab93178c0de819cab8f170cadb55c58b8656dc93d85eaab87170cadb927b0bd9570607f822eab7f08dcadec7e90bd556ee909921708b6562c11b86d3020e1482adcc5e10a4156de21a80d9044156d60838158ab6702640ad55b18ac2146aad7c18d075156b62d59572ab5702bc0ae55a98c9a09ea1a0c5e10966148219ec34108220cf2ac4c4432b11569e372833eab4b0f7c1eb8c80ab47164c9a055a18c8609eaacfc82f0b5156762e4922eab3703e411455998f1a17eaacbc5c124d1565629d8172ab27117492755918966146aac7c0770525563693e851cab17116c2ec8788ab13063411355878c9209daa9cc1752a71561622e920c8ac718542b155838e860dcc4128786ab031c7c29f529580f64a52238c43b08e122a6454922884771e2c90a823aaaff041c94e557d80f60a4a13ac64904e955ee2e49360aaf3231445c950b0b461df2abbc6d70f094b6e39792daaaeb03e493a55738dca04a428f46c58d961b14312557181460572aa5c5d52a9555be3a0956d889e1e1aab5c8630aa955a62e8950aaa8b111407b8227030a062c04b80af26725512ab3c5c70bed558e0799562aacb1b5c3c4556381ce009aab0c11d01a1557e3c885faaabb1434aadc64727b155662ec950aaaaf03ec0ae55558d0a1dba902c5c9240a08ac02480eb030a009aaa9c27d0785550e2199542aaa319d414a5549888a5522aa7d2130f115536372833a915b20bc456554b8e821e1aaa4c5c92a05551607b9544aa8f22cc9345545844e0c5c188818b0c9209e2aa1c393102e22e43bd554188721714a9fc6b50ef954f613283a4aa7710f4a88533fa67e0f0aa9cc727074d54de3a18caaaa6b16b496455338b264b22a98c077004d54be3978c94aa531724a94552d8d9a03ec18b552b873e1cd2a94c78d26c154262309508aa4f15fc2f7552588b61e1ca91d215046d54860be821eaa3f230ca8ed21b24d1546e2088312aa33495c3bd55178eda54563d788c4aa272084463551188ba11caa87c5c928ed54363a48786aa1711543a18786aa13)))) (q (q (ReplayFast.packedGroup 6 0x14ba612c5b70b6216eca248e1d00be309416792b3253636c44338e3a95730cac3da92e90606578c02a820914b618f415f8ab9294e58f4719870519bb4b945928c25a65a3862592c4810cd2085410b8253004e125434d4ab9860608542d882172c723892195c30305f2581c02a820914b60cac02f805d00b639247128dbf059657ac959804f1cde366415f81df01250cae181802b2c0e01541048a5b011e023415482bf065639247128e6f256652c46df81d31b310cae1ad82bf05520c0cb0380550412296caf18215042e14bc42a92e90946197497292a91c3238cc1958e1c94b734fc6818ecf1d6a581c10a85b1042e296cb1c8e2c94b7017c262802b056a290e9e094f0841301541048dfc942713449388fbc8413578c772820886570b3c5de431b86363a542688eca8637135426d8e90841316c4104850c84731764a924209abc618f410b821509060c6c1298027083a102c2db84192552139402883110a3e0cacb038a4319c633e4a6583a304124fe4101823914260c0c82f8e291a2238cc3dc8a258df251f2104c40b08320e8c89585b70b7615d40cf8209250d284e1088b25184a2ae40be8d9f03ca364211cc40b08320e8c6928d1b1a5a077c1c38ace8413084c0838209042204a45128a13148a296c531843106e6116c2ec8cdd047133e6167927c99e3451c2ba4ce3842e08542418253004e014427292a90cf6338c16794a299c7084c083867b0412102c108841907464a640948a251426291452d8a6308620dcc22d85d9046e33763f587ab05f60bf46924a43abc60c6c205841d042e085495483110656581c272912b0a82120c129802700a200a433d8a431a72349468d84db056a34f4957936d1a9a347c02d816103a6584ca6a87b51a921f549b981b5059e0eec6964a438b6e147c10b82150906094c0138051255200a420584191486417c6ce830319ba4acc1d18e73070e28fc094928699bb0ad46e196130f6e4a9ca6c93bb059e39ca521c4db250e139410b82150906094c0138051255218f433d812919ba38cc1819409148533762728217042a120c129802700a24aa431e867b0df2290c1818e3f0e161a6a521c63d14921c2c5218a2b056a528c7144a438816104c20c82cf074611bc5208a3f14860f34744432b842e08542418253004e0144954848719ba33f468496090df20c0c9dd8ce3081610641678cf107460e1c616870b1a290c6e10a82170656337467e8ced029a33e4a098d090646197c37c92e5255233a401a830306d6202c40492a7112e0c6c1305413ac9a4b92772c5b11bb2143267cc2150b62085c67c432b842a16c410b832b19f358e4af3432b8b62143467c832b1a520174b038215042e4aa4b26903f1a8a373e0479321271533e61958d291a72581c67c8215042e134426d8d311a7a4aa4b26939f26da40fc6a28d1b1a3e074c9fe432bac0e33e410a82170056591c97292a90656393470c84db060639449cf936d1b1a36d402d81d32c2653543db8e5f254e09741bf87348657581cb238cf925ca5934015805d28263b5426d8ee52c964abc9b6808b1dfe373c3da866307820caab26ccf91bb2578ab25cee5273e4db46d281d31b9d504e20e82170b6e104c10986d30676504c28f56499c9a134472253fd80ba4ff49c556478b62591c2865271a4e252a2b23d60719f219b4af1841d042a102c10b92a909ca0c446ec964700ba5922b23c217042a4aa431e96472c93393472d8e190df20c0c622870b1ccd591e015808f0f7221443da922327161a6c376852f1da9376638293b099f3015420e82150816085c69f8d031d9e39540a482a92c8e3bbc67c8e9725520c4471682df060637645154cf9ac8e3bbc02e82a9029200ac268808f0f6e1ed493f922325d617fc4368cf8ac8f017415481490056085410b86f906464e2c4008803101a1eec1b5808f0606134471692a91d2d59160a98a2cac870854108804f073607e40c94e7b857e39eab20cd291cb639244858d5eac6b00ac0188d30a6ff19bc9bf55ff8816104c23655fb8b6e1482526ca4d2be6290c1a48a70abe70d141a98a48949b28f452b835f149956a632e9306a9970ad415f8e1ca6ff0b3c34e52cfa59e037a912d225271540fe017802b1a493ef615a94fc99f314546b84ce1809e56a246cc3390dd5015681f8055042a085c67a92a911b233746748cfd060600d415b94cb09861fdc67c87c30a2a584467048d98816107410b821500aa33d49548311207e12dc10984df0586137426596071d9634e47de905f1d5a092418194cb0a2a515c3f987f902ae35a42b387bb11b2286c06280591b864dfca7c503f80aa085410b903f255233d667a84d72be533d667e84cf19e940fe02a8217042640fc66e8d0919d233f437b8303056e532c0a687f7101a57dc1b58ce1063a504e0ae8138a07f085410b84df0586135c26e84cb2c0e3a447658d391f7a3b5482f8ead09021bdc18194cb0fee1fe440687bb06d60c8c7268253297e009c6e180512c263672686cee5280a3a5202acce505860154af19607207e34f469c8701282657ec692802f1a1a51f43dc503f8b62085c10a9639207d506eb178dbaa07f3394b038055283640fc6ed95ff2c6958fe19a8e18a07f0b0c2db85b10b765124a7394c500ba016475d8e49207e3592b1ec2150b62085cb1cd2a90a1958d616194e7298a) (q (ReplayFast.packedGroup 6 0x15403c841d00fe0ce474480812c8920ee700829d107634249e08cf1147a015403f829d107634246788a3d00aa4f0403b8d090b6e1484356883b053a10642dd93c11a060b0c15a8eb51ae238b402f81430c9228f402a8d3f0036002c01580c5264a09e413b839d05f21c94a0f831d022a1f243e096109a070b0c73d483b8b6e588c41d4ced8bee1e3a41dc83b053a28f402a800b28aa18f4366869c947b012c51e483b90760a74af3866f19da259c68a4ced9076579c14e82b50cde38fc4b3c63d12cd001e00381b499d333b46748d029a1320ec6724cf19bb60af46fe4ced99da39541518e2c99db0ac415e8e1899d333b41528ce8947b19241878276907734246ef807119e20a7402a8a3d1075342667882a71bc533c614e95e503f65894678929b25a607ec2db81ef0b764a6c2ba94691a1133c6af281ef03f60a742db85bb1a224fdc31e84ed19e251a2688cd1127ed58e60a88054ac4b0a74036807100e64fdc2db9624abcb0a742db95e52c7a01b4038807300de36d41559638ac7b579410a8213038a36b251ec30f147958e66e49625977a1482af2d5e52c17002c02080549b63085410b8db0abcb583caf2560980da40f2af2d60b033e0a742db85bb017a02dc02a81512c4a579427684f50ae658ccb04829f0225589610a85b7042e094c3e6560f8b6e4b7ab05c29d0b6e192413b830f25be0152b04c5bb0b6e067c2b98e511c9236342a481d715e5581e988940cac0300aca0b80c52bfb04443da55f185aa526aaf7c2a9064207641db94f926420a0a41ac8352951578e10a821704a601fc01355258c7600f4989d31304c153f610885b1042e0414026850a94b70b140ec80928f370a8c0474605842a085c52d411184961f1c91182870506044430281ab0f35532e2ec8236a98f1314b0754a38c520ac4345549399ea531c748545f9daa4e2c72654518b8a10e43be5413a432119a6e2c07f292516162c281a71b895026261945ea7ef37f41558ddea7830aa41618e54a7671c1c70a53ab8b6e147a9adc32114594d562ec9559242a4af298ecd5125b3582c1b55271a802220a88ec4c5294d3fa619193f727153ef688e8182910313244404ee583b61524a7f4e8980aa348409f81491aae01b46724e25807a18ec9d994fc9b3f38946cf84bd09a63ac2712ce8d1d2e131c74a4d9f9b3e3ad26d8c60f0c22009a6cfc4bb1dc136666a8862f28a1360e26184cf1d191f36af7802680ab16c402a87cd04a6367a692c4830a3128f602295ea92cf1c2c34e483b9bb60acc6f147cd80aa578c20e840b0826085c109963d06221f34692883b06763c2409c8967053a579431e962509da1a824b3c13b12ce36c46904967947a577241dc7cd2bc601546f9963d0816107418889671b3220ea692c7cd12ce102c20e963d062237cc02a95e31a4a366455c4d2590762ae66ef83231c0920ee2db85b10b76145469a94491d6a0c0c6a887010ff220ec4f38e8d1d8e3494383898c8f9b1074b1e8df300aa578c209833915721f346bb8e251c7600d41818e6f1aa21fdc3fc87c31076360c4f395f09b07584402393c726b61c1c6c14e6f9ae20c8472a4e3b9c320c846ad4e258b6e1c1497293b10a351f366f98ab9029a104c20e833912ce102cb1e83112bc608442db8e3b12ee249418180d71c4a38646ad806325ca147c08a87cd1006376470c95e528c638b271dc0550b62367e692850c947b28f40528bcc9a4b085410b8481008e009a55cc96700aa08542d882171a6a120c55c8027008e143255ccdf30826107419c8d291a32051c190815911b9259e55c849d08161074b1e83111be60154af185b11a4a3c246cc850d2bca053410a8217008e009c6cf8e3b1bb60c0c4b380b311ad38ee4c18db18606376a6cfc4b72ab53666af180550c7a5894382931d25c9349624e85b71a5234949728d991a7e13cc4c485189b330a7c2618cdd9536538a55cc5b10902143252dc251008a009a521c41d0826085c10981390a2a0cea4b3c215042e25944b3802686571274784420987122f3a02ac32b19fa0824756805f1572581c69c805514b616dc28c851b1b3234c4726903719ba0a74521905e9b33082402a8a5b2bc612dc4c44d919c8a34c615493aa9573085410b903f255258d2195c2150b62085c1958ab92c7233a266ec2cb206d30960948156957308242db85190816107412c83112bc601541048a5b0c7a1ab438286d0931318f455c432babc601541048a5b0c7a0cac25b84c513123aec55cc70525b126262db93548657581caf180550412296c31e8215042e0cac69a805f13120a7415482b51a5234949548ab92c6a34c43768fe89313017c10a82171312349495496351a622c9604787b724fe4f04975498980be578c31e802f011e1edc3da87b924fe4ba442894a91a62338c6a28705164a4cb4694432b8b62143419589890902102c20e82590622581c10a8217184a009c0ae88d6984b102c20e8259062212546204989865600acb0380550412296caf1841d042a102c2db85b10b76085cb1e83112892017c66e829d057e579ca658c2504a64acc94d88471b6215ec71d87bd0a9e02344c49601004e57f49724cdd80be00acb03863d294e023c71987b50e0a4ba466e4d11853a16dc684cbbd0a312ae6337869c865701541048a5b06060cac3da92e9157258f46124ce38df2) (ReplayFast.packedGroup 6 0x20e088800b00aa012c024804d06da020cb248111001601540258049009a00a4700863d1076134418d8d9d20be4db441e863b1b8639ccb0987f52915020e2688e010c7a20ec7268d9d0106021c26884b71182150418d905f255e4db431d8edb1b86058441e8e7329160eec3f987d5036920f6167949a86db002c02a8049009a365472287a906da053c74847a983c21ea474a436d80160154025804d1c4201246ca8111096e00a441d831b1182150433692af26da3a946dd805b2c260584a6a87b51d421f549b981b5059e0eec735411181023804088836d0a0e33d46fe47a983a2074ca0d468184a2012c013436d9bfa0444700836d0d0200c450b468186da28ac08886810f52347c241883c8f530444515836d0d02120c3d4883dabc6013474847a994560db4340886f1076085410b87a92552417c76a8e4d0c5e20f23d4ce450f5201746b18143011e35dc678486f9076015c03f807910de393268fce4d00ba20ec28a886f9ad2050caf6886e9a1b050c0474cf18f6a1eec911888f21f233c241ec05d11091ea60408a431daa04ec32986f71c9a0174a49468186da28ac08886811a1a20ec70087a9107a222a686c51511df050c6b44681907628ac088836d1c021a043db883da4fe34a2340c62d220e023c34085150f53501476a468180b235a21b6ca2b022220ec68f88ef00160134024804b1a72053c3808d3f0a2a35343169107280a51847198da50caa53dc77f8e8105360c743408837107a20343de87a906da024c131846503a24a8a340d405270e20c477d86811a1935361098e211b2a18bc74e86530d16223c3dd80932c260744b024d3f8e0201340a7804b0092120c41d8e011a9a38846ca8d630c5e016404787b70f764a9c44782630d160e3432a86531d423a9469f8e9c9a9b053c41d92d1042620f43de808f0126016402d81d126d6354a69fc6ad0e3219149924d39829e044447780490016347c515883b1a72023c049805d00b607446c68db52c5e07847284d39822223bc025804d0022347c515883b0f76223c69c8d3f0f76223c3db927f090620ec7008e4519e21c043568673270e518472f86550c8a398c38c86249a7f20ec3dd888f29c534e67108e190c5a1c0432c868a91df347c5158483022220ec7008215042e578c283814f1a7234fc04787b70f6a49fc91192d11c423914128886f004e01e44774d3f842a085c02b805d004e094470c4d398222347c0a78a2b0906578c41d8d391c02141c41d87b70f7649fc44792d129c6391269cc08f1a4301746ef4d1f9456120c08880811c0200a4018802f005a578c2838e211b2a192451e830f04f60e6c1714a2b822238047848a2b1a3300c42838de8945720ec7008211042e347c6908a2b0276041469482f9061e20f468c905e945734845158eac9a53123c50b4d219076053c69087b72529348693f8d2125a237a2690c5071c01347e700883b0016013402580f51a3e49fc2478e8d142e38840a7870127ad347e68f8841282237ba68fc2170426017c02e80591c92359419a81389a331ea442e4a2b9076577a50bc5071d2123be2838d62822320ec02a8111145601dc4778d19142e34a47248e5b294e393250bc83b00aa28ac03b88ef0222346450b807500ae3a2432c8d212c6a00ac0168d351a3e35346a28d1b1c6e221c3158d2d276a3522690c05500ae3a2441d808f0f6a488c87c83231076196474493071d75285e02a80571d1234fc72a8eef0056373a477c055145601dc0888e891b9223bc75a8d3f1caa00ac69848ef822228ac6e4805500ae002c744883b11de200c3dd808f012600ac01681d12c66346a477c83b022228ac6e4805500ae3a244778657260e128c01588431a722144380852e91df20ec0888a2b1ae237244778e0100aa01d403b8e491b7e4d9476186711afe3b1a477c05500ea01dc02b831d024223bc75a8e491a4243e2477c05500ae3a2423d88ef1a7e39540158665293d23be02a80571d1202041088de31a4243e46948db529ce1c040158e19147623bc50b8a77011e0b8c27e87b50f72590c4068d8d06d60584b184d2180aa015c74488030f7634840474de39a72393401595ed21f13726a638ecf09963ab26a6cd3f1a3e34a46a684cb10d535c66b88d21805634826b8ce8900aa044451580771c021c1c7638dc91ae234c472a4dc98cae132c744883b260d3686332886c9aff1ab438386ea9a3334642658d71898a3b3a68cceb509ba3ab268acd5b278638ca515d03d02233a2402a80811076380420e841300fe01e419c811126520b7c0ab93ab145a4ecc5158349147533c672a8e5b280a3912088c08100aa01fc67882e300f201f402b800b1d1234540888d7109ba35a2088c4b7010220ec70081112ab633d2088cd3f1b9239547378ecf0056031426d81111dc21ed4b2196131b41345603c807d00fe015c41d8d151a7e37246b88e551cde580268ac83b00ae01fc03e80791a2216dc68a851e9a2335a46e18d391c9a344401580c5064257f268ac0191c021ab4324801b0ce6189403c807d00fe015c41d87011a2a357c6a98d190cb200ac04787b50f76488c44793650d1635fc31587191af5345603f883b1a221ed491194631bbd3446a0b8d209a134a2c3be4cf180aa01e403f8e89010220ec6788e6f1a1201e425681571465342626e8d039c9a0c846b44cf18826))) (q (ReplayFast.packedGroup 6 0x23bc67848359c02582c10b8211020a1b3c2838cf90c0a20d4b079353017602e447984832bc60b741f787331c1237f43b18df891e7380410b8211020a0be467c80830c0a20ec6cf88f31c5a3a5c477c63b142d20d6b058e01042e084408286cf1a29181670088ef090620d4b05807309d6578c6d893c700aa181448480830d363462484c83b106a23bc03984eb0906582caf18217042a009c30280551c02141c9e384b50ace24242db81510a3e26246fe490980aa582c33f8d1902a237a46f9821312e202bc26789591366242468dc1a51b5925c6209841d067225c44b484cf1a05346605c80bb03f60b7268ac0830d3523be02b8ce511de3804b05960900aa141c68c8d1500aa20ec70085b70a32146c09486e519f223ca68cc2130b6e085c28d9639027134566c18ead097a3a42477c8ef1bf934462db96391a2a146267cc211042e0c3c0824cf19d1a3914a278d6291e7084410b810505f208542db85b10b76084c678802719f218b450b944920be195ca488701111223cc4379347034658fc28c4cf98b6e084c7468e911c42195c380862f0d1623cc444888703464d1c72283350a3133c61098253207a4d1c18e8b250c5e285c671ce8d14563912592c5b70b6216eca248e19145701ac6784a17807a4f12477c05711de13d467248ef9c02262478448879d22051c6b1486fa0be051c6ad483580ae3392195c03d0c760982088c5b700da1482041c211042e1b3408240579c02044402b84b713123c240888e010b6e020c02a8079164a147a18dc0791485020e02b8e010a0e120c04195e30222107410a8413042e0cac03c85152c920c6cb01802706760c8c95789910e86383a195c057096e3804088866d0c7a58749d5405780ae0cac6f74057906a020c41d8e010906578c2838057110e290c09d8d211bd2120caf18217042a009c1288a170062023c3da92232716145443748878906020caf1888700ba01646af48878826120c04195e3083a0ce44778217042a015c013825126a620d47008507107628ac4438d631c8a3884190802f1332023c25487b52446509c82086631d49221e1288e010a0e120c04195e3107600c404787b70f6a49fc9118a1729524bac71d94ee80af20d40888e010a0e120c04195e31076015c03e807911de2c946bb8a2b147a0c3c16a88870062023c3db87b524fe488c9758ce30bfe33d41438e66910f36ec7228e9d1cd6197c4434ce380624bac2ff8637050e397a592c66d0c7a1c14256869a945723bc4378a2b1d22517c01895ec90df38cc4378e9c94571be450b938b28fa200250bce191c8a21be0178cf8906b0cac041883b00aa3a2441a805700363ab4af1807d00f2344241ad2e500aa006c74480831c020444040841d082621bc41a95e300f20ce40ab8a4f1bb235da41ac05500ae3a2419581111076380469a89890056023c3dc8851106921be972805500ae3a241958111107638042728d350056023c3dc8851106a19a45158ec6906b338c75d432b8106044410a8211065600ac01688352c6a40fc68d939f296234f4696819b07421d9c6a448359c023464195c32b10de127470081110c7a20ec2db86ad0e0a1b4428382f9061e03ec592851b1a2a347c0a78e4d106a285a68fc05f2a4a364268ac21704260cd403b813891df053c4774b2580be417c710814f16492ae600d932e90df1274700811100aa2ae435687050cd221ba55cc05f10763a2404787b525d2488c70081110c7a2ae468f866f260e17fc32e8d4529e23454165869d0e163c0a68fc49d2c8235dca794ab980be3a2404787b52446015403b8e052716377a437c5b710de1baa515c5b71afe21be09a851a86db28ac0ef937b0ff1020e0418f0902220db433780831c0216dc43783350a350db61b6808300160154025804d005220ec7228e191c92017c25f8d1f1c990db602e808300523804088883b06da3c24334886f063a2ae46788ec31d5a198c0a7949e99e319949b84ab99c0220ec041811106da3c2433480110c7a004c35686250016015402680290e322ae40a78df2957301740478d310f6e3a34af08ebe86db002c02a804d06da12fc2688eac86db3a342628e908107002c02a804d0222380420e84130cda020c13e836d255e4db4274961f06762ae46f984d11bd12ae613e8ab91c1e36b41e08c5c86db0174336804b0092013401480110016004c700863d10760c6c1b68cf11b12367468fc14f19f3023c3db927f295133c6026831b00ba00a441d8cf10f6e1ed493f922327164bac025883b1c0217fc31d82871c660c744374cf1811e50340a78eca90df1ab441ec7050dd51ea608086d086db0c6c02e883b1c0236547108e911d2a1ea40a7940d27fa53543da8e9d1d42488c35686250e323a94331886d0a2a358a041cddf01060444336800b00aa012c024804d107638041b6814f107a0b3c4b38ede86db3804088800b00aa012402580831bbe0db40268029107621bc67c8cf103c2024c3db927f254e347c73594a91c39347e0058055009a012c0148d1f0916388268fc83b1c0228aca6c94ab05f23a847548cf58e164e22678ce951c5239dc640c63b29ed28ae31d948a90df002c02a80491b0920f67488d9d20be511c739436d8cda002c31e840b0b6e1064957936d09d2587c41e851f07464a1c0948a73029e367482f8edb1b8639cc1c383bb1901) (q (ReplayFast.packedGroup 6 0xf0a9dac457046d4ece90d877ca75704d4a055393842a0ddc91a41318b8a10e49b8821e825704c40955387832257029bdcfcd2b1e41ba9b8d25d24514dbe73d8b4ca5a70f94969535d81fa009a9a9c73107490c6622086cb04e20c6214bc07b052d4cbe39883a6a65306240c88026a61b1cc41d452e587ce0f5c57052d387ae2fea957c64d0e614a8e1f283e7155d4a6eae9819ca52b042c5e5525f86a20da463e522d80924faa902caf903662a82895c41708120e92095c12b004d441e0c38026a1ff067491e81caa1fb2b8465a81a7175943e61d283a7009e09da3eec7dd1059419e61a83d5157d41061bb8026a07f110491a924b06f2189281ec7df242e08da81cc727075515560c480268a6b14d42aa4fbd86c60d745ed4fab86763b8419f45b18b6253f42884f09889a11245d64f0386a20d7460f4eff8096515277dc04b26b13b1e2258ec69ddf01dc94d4ee180ee4ef276fcc6d1dab0d346004ecba5824d1c9204ec78892318a761c0cb24813afe1bc84229d77042c11b47518c1a18243a84e739ce60eaa75ac8930fed3a962208ea49d630d8c1a88be68e3f1c7c3124ead80e20a4a17bc0cf05ed3aa61b4835d18a13a961898ea1872a108a74ec44106a20da474b8c7d04ca396a74bc36306d2305274ac44924893a4641784669d1b111408183169d1306cc2eb82349d031104132899b075539ee2e295b69cef48dc2e2925d2b6d39ce20b83189cdf1b7c37086249cd7110c1154e6784ca0b92731c44104e2396e17683129cab12a42bb4e518a4e535a726c04929d5392668895449c8b00e4a6a4e3f8972508a1e4c4bd079138ee15493fc9c670174af74e2d828e5022714c6592945388602e96289c3b1324b134e19856e539a704c03d27a12bc62618af09c0b0aaca074df98cae52426f1c2cb29291abe26786ae9bbf133c7d54dd9801a48b26e7c4592ac937261a895f2942700bc5094dc3805a584a6dfc4312a4136ee220953c9b6b00e4a6c4dad856e53126d2c2bd27ad01fe03f90669b3f00d4a544d9d8b12497a107c0632081059e10781668a6f11fc29b4375849e0dd23d2c24f0f490bae12682ea900f11f4403450188fa14023e7c47d0f9d203e23e880e9a7f176469f4d3988aa34e24b8c43912e136562e385109b2300f4a544d7f8ce235fa6c6c06b29e5362601d93869b0b1114a814d8380a253326bbc64329a135c603e94be9adb0aaca31486780d2219a6b4c45f27253596379865d064a1a9c36e485984222162123c5e5048d09ee324827a9ac7014c9b74d5f80fe44aa6adc05326b9354e22d92172426354a6abc45f2b91354e2ec8d3f046a1cec0cf85749a9b170c218858d0bd649ecaeb4d498bb222cc90b9213046e3516192958a9a7f116c3c34d3d887217143f0921b043e54e49144d398baa543269ac5d9242e484c696c23507761e1a123c461026e091a694c6770ad612d2690c5d10bd5347ea37850c9a2b11149024d1181ee5622681c5cf0b8617aa1ded2130f121e142d383bd103d33e62088cf1880a0c4a671c0c500663ef2592c5d7034e08d253ac5d30bda4ae443886d3242e4a3c083823694a7177c521c78d0bf128de2f28a2d824e487250bc5eb13674ad43c3499b882e101c132831293130cec19f80cb2a6125c62e2822092b31b3418b49098a2221be437851e91e70144aad48df8b9608b246ad4bd0a1d221e3d9823690df4d1c03c851884f7012c187827a9077140c2de48358c8a58da1e4c0310c5a0f2404883ffa1fe1eda1e4c657006218b42c3903925d50f1e1e483ff078d1f3602e90f88d034a9c87e46058c8252da2ddc06f02d207a40e54585842a085c34041138aca1d3a041d30d050d015e02b808319c902661f882da8107020c04c806d2c71026670086050132044c039903c8227582c10a85b70b62085c02a85070bee044424195e3004e147c6f98de90826107419c84cf099a3b846b68e510e0a0c844cd8523133904466f48df9097637ba04cc0832c16181441d82150b6e085c04c81110f9a355c20982532bb226641908dde8223582c10a85b7042e02cc3e6841304a657644b48ddf0642355a04cc41d0b6e104c2dd821300e6026c038806f0132025c19c857317c2501c4b84083ac1620ec70082150422085c08884b7022601540828cf90a0e0be40418253004e120c4798d1105a2161446a4083ac16085c108811300aa041417c8e010a0e33e408884b71076084c041934714860c7459288ef19c5020e08980552c16380467c8111096e141c10b8211020a0be441d841d042a104c19c8585010638ec46e88df004d020e41d8111096e3804b05811300aa33e428382170422041417c85850106085448488ef090613b474b8e91004e1c044784585910e23bc4374113822212dcb058605107638042db85bb00e601c4050809f00da01bc2b985851d1233e4283890902251616209841d0672084c51689fb143228dc0d38970822320ec302883500aa3a242098071083a01b419c8585022201cc2db85bb00de15cc1098e6f12b225c4519809d14e925c66da83211aa5256668184c309b23ac22c2c0730b6e16ec03785730426293c5168a53143a02742c289fc822320d402a8e01131201cc0884835ac16181470085b70b7633e42838835278e01cc038806d00de15cc08989091b3e19a4afd4909842e084408282f91076) (ReplayFast.packedGroup 6 0x485690a8aa0aa1b110414d831f08e6538e1f582ed1fa23eaa9c9c189272616bc7355409848a0a6a91acce71e7a48d415b83951e5d0ef622094d707794d763a08cb4a42b116ca6587eb0fde231c65f9559169940fe81f9324a0731104239829b24ca3f46372878e9e47116c90a4cbf887250221ded62d016d0c7e928829b9d3a32fc18f8f2305362edc7e88ede85373a7465f831f1e46329c3a1879321d60ef414d4f2387da0fac756829300f6543479149d996ee2abc9aa8bfa863f32fc74e94e3063e2edc4ec8fd187de2bac9aa8ca693b33a74a718ede863f3a74a718c6d069a538cb00831f077b3a7465394f70bc61d0c3a790ea863f3a74a718c012c02538c74e8ca7042631b44ec89db08821d0c18f8e1721d62d543a7819126ba178c211819d05de574a18fc43908a2099422090811fa20c7c19183bd0fbe22cc81c5601a9c61e4a9aec41706ee4d727e5c8bd0efd0c2e18584229e473f2c5f38c6315922e5404281a51e4556e62f294f7833a01d490e41918882064407e8226a9c731d465f83eb069a3032a6cc8b3242634e2a6bc041016d502e44a823ea11f33cc1608d04a0df3714aa8958f1f9656e27eac355069a30527e8c5c50872105c4cd940b24813f3e34786249f9b4b049a383169f970d345fd94631f8f2ddc78ac74304713b5625495de997f3a747e582651daa11042368c6d197e0b94337929900ee01ec11f8bb702163b0e78a814f1fa132fe220846d194e3f2c1328ed518da27644ed813b00e232fc5758ec3176e3b2c08581a51f8e535c0e24ec3a2623f34132844129ae22dc2f18ec324393f36132844100860104a6c4ec3aba64ce47614cbf9daa01c4a7b8fcb05a24a1c220846d194e31b409d80a9016a32fcb008bb71d96042c7e78fdd1faa3f341dd84c71f8e07c47e94fcb888211b476f4ed5888211b4653844108da31b476a826505ba0b6c09d8fcb15d60f6c837835506420c8c6658fcd211e1c1434c806d29363f6602080b89f9711042368c6d1daa099416e82db13b604ec054809d2c022edc765810b1f963f341aa8323076e332c7ec8fc70e0a535ca71560193b2276ca494ed5888211b476a55fd8e620eaaaefc5e10a3156e6adc95deabdb01b4af680b6abf705d41d155f38cd61d32af7c06d017657b60068138abcb540c5ca55a7ab4e318aaf1d36b00de02daaf0c53f0b79577e6318c79172a57062eb845b1a7206cca1355a7997253cc5d6557faafe0abc1568f3caaff41e41628f30aaef1164aa5550384fe540aab2d1331ec60ae487d54938bca0674a49921ca9e7115ca79554587b62baaa9fc041062154f61768137067154e603a92c0a42b0bb419c9265020e1b4c90a94caaa63041cad3552588be11b214cc33f05320ce2a90c07127795436149958f00f608faa81c3d920dd40fe3b9903ea6bb4904075935ca9fb0b9416e94f780e20a6a74ec4651d3953ce36b94f19d76485690a958aa9df1fbc4639558a5a70bb49494e638d96398a74ed4c905da4b4c74e810324814a4e2309292a9d703f418854e7834a0f12a71d339062553669208417074553261a88c74a5a7031c1fc92d29d8f554476352bd8bb24af2a07d551250e563cadc52a38206497e2e585109f7b50e42b94ec7a50e563c28e4e9d86d23b1c92f8e971d3a2d9417692410d6a10b4a074ec79d8e0bb422080c7085a113c366831304ca3ef495194c8a817034c35a940a9d8f0d440638eb11d8e2b2463183d5085a099459a844108ce20ac3f0921b20721b344cd5039a46648a40ba9038a9af0ddc0b483a2a9ab10b43bd54d18f26385aa63c5a70f0d53165c48ebb183d4a4e3729292a97f225490e546f8da651baa54d3a71d75529e3cb9094a9471d0cabb432986521e12a4dc2650629524e0db8894a9231b3418a42f585ea1acaa45c4a909f151f69dd850e818f444c063546f820e147a063c0c7079610b4227846710560fbca378fbd885a0d8c7de9409163951be1f78eb0a8c72f9c0858b76a8bf01b403a81fe81ab517c5c440c7818e0354754545f979639dc58640d5a2260352a24ce9111914f469e88c34895f06fc2578576a84f485411a40d5889e031c216835d186a03545c494270fbe1f8469a94c8a84f0d74a138b2a81ab0354a0bc5e50dca505aa13c971029a30d41eb9086a82f04dc28f440184ae4102063c401018e0354176842d282d031e06a83630802031aa0fd58b2afe532a063c6ed05da110406382651a5b1b3418940c7889e0c742168b1d17f6031ca04846711861fac69c8c11048e2ddc2ec8d2c848f06f4123541ba43654faa0bc3691d2e3a745b292410d6a503e2e280d328171df492ed25d12e1502690d87e10b8a25c43be80d30d6a51fa9fec5ab0a21035606a925ea7d716fc91753d78eea0bc421153d1aab22e2275dc5d91d75035606a8f028c031b4c3874401831a11049e042eb8376180206ad1131d8e1bb41a880d518c5031e2e2844105f220ac20087e1243625c4914877d018e18c417553c780da02ea969c79325a642529e2cc1f1cee2cd294ad29518f94f060818226a7672c340858b3481ab2cd42e2842d07ae119c41580d527654dbe60f8e7b16694d5e9b78c34912b04cc9ab46a98b8a1df206ac82b24361f8422082f9166a48a44b884010e5a0354175c6a905d622543604401905620a41058d3d06e2207a194c4010652))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c1f896612cce2d72b30c0c7165630d46158abf086259a40be83730e5e5982b19d63317b55a16188967f8c9259fab41c04b2d03190c13c567f808a09e2b3ed247174154c6176925b11861faca0f54cb88b61f7c90b9531299559ee3f388bd24d159e692392572a951bc6378877cacef1ad4287536f8e5e4dbab3ac5c515925206a409246ace71f8490d9233071648a2b38c6e50e2159a62e29668ac67031c5f8872f2c6559beb338c3cacdb20acb35c44908cd496e21c85c50fc2486c92d541f88b6507a4accb4d018e321c397924726e222ec61a87b105da256240ac3731186231440a876d903a1ebc1c983c503ae1db2b34cdbf1cf62afa744c4531d11599e3979370a4b725c492d877caccb1714a8f9558a72b014c9ca47e585d210dc3f28e7a9eab031c5a18c59174230ac22c8f54a6af4d5c63156638c7e1ccab30c7e30725520645d87b11b7d3f2e2e284391f9625c27eac04b29010ef67ea83bd17cd597e025804907454d763a1935cacb3532441456518d320b92b20c5d908b608d269ac45b1a693c0e22d94ca818f3c0c12280c6a5cb4b94b305545ac8601141d14ccb999630f2a13c4b71b21419e0c694db2b11276657a858f199d0646a0488b2818f27640c8965f13b2031c0c896412ca20d749aa8bb6818f031c66149d9a0ce06441f683eb13b1332e73b8ccaa5cb4b94aa252e1a6d64b82833d4272cb2419c5d68bb715420f54b2d5661a5ca329a833d6590322597ca1396590322419c1ae8cc2acbf30d41ae8ca6a0cf114c61e9067157e10b4b2ec46724324af2b2dc79321295966781965788764ccaa13d1130322509c9068f0303221174a13c0c7187a329c5db8b55284e39eab2ac6e50a3d3d8e1578f62aca712a47dec5e11f793aa67548c3d06c2332ab28caeb06ba2afab27c1a9034a2f1ab26c6d3020e0cf2ac6d58d067927664ec83592c81592e32286d0ac9351243c4564784aa094c19d56458a760712a91d58b08b61764a9156438746584c13b5641957e2e249aa8c34997332e4b1e8bca851f0a3c19e46e78dce1ba431246138c261b42b1ed2132c7a58fe369958aac7b114c10692172426532c1df8107103e0b9c19f5463a8c601ec19c43bf88aa176469f83bf046958e611c8b0c9d7f1dcc75f54eb8092012c1d44c5198a22f6c1b08c1498a30d641b38c50a8c7518c19f54c59e7a3cc41528f2e9e07064478194c48d63033c3584f03a9d60fac78153878b96110c9c356358d321c4a9e8d3d1183d58ce9b88b1cac631d0c849486390c61542b17c53b0b79419e8338c3ca97f179491d94be8aab110c10885cb222621646ec8554ac5b0e9cb0992d68aab155473554dbac26536c1d15629820e1b4c95853d188b24f42b13c34713b5584e1d1864d074d3c0e781961318d95436a868c1e86030c043d55625874a192487c562385ba0b940389298ac3b2b84a518aa0ac270d441a38c3cac23231c3f78b24a993484c69f54c5a9925312b07c075038902161f4808503cd0ca6228921310320ca440f560b8cde4a62a92c04d26b15316a628cc2a78b4f1463e54c5887631d4a9294c4ac131d0c5a65605a68e002c9ac560387ce3ccab00d2312451579622f921caaff179428f553d8cee1d325b2c7b1118d1e863d0809081ab543422c80d51eaa53cc5b2550d971253cc62854ef86aa0d1c6285371a6e239eaa62c19108b20d1c9e8d4c50fde231c9e854a988be48327e5c7e71f954dbe59a937126dd3d56a548e7a9e8f3d547a382bb1ebd1f96228820b0fc94deeabf908b26f60ac47995357a6ae2eb43ef8459242e3aea81fd57f207e3ccaa75d4eb068e0d345ed54eb97ce0d6460f5243a486119a74bce9718020d9c66554e383764f9aa51c10b1e29518e37493bd0671509e3ef9409a426556276fc7430ed93ac67588edea7271144a51430b88820e541855249888209bca755235888209bca9f4e9d8cea1baa1dec34d06ce31f218fc0d30d9a49220c8c191063e3a7422e8461176e329caac83bd1185485607580d0a0df0afc81fc2c3055244b27abc2a71ead2e5621c9232863f3a74661819108be0c7c1f683eb13b20d344edcc63172a4d54564431f853606444ed928708be1044220813b207e099418980c10e161c1c172831f0a3940fe0c889db08be41ba4edc1910822110414d89db04ca0c4c16e870b0181276e4ed8c63069a2fea4accb4d12b225c281cc6cd0e21276e0c8845f13b51b163628fc78d6618924acc0d312b1276e4ed946307b2051c84349db9f8e3c54af2431f80da3b2a14dc78f0181064614d940913b61b940c88e9d2812276c3698bb7194e0c7c6658291034a2bac1f783671801276e0c88e9d176e329c22a829b05da0cfc08394ef29950c7e0c88e9d0536329c18f86e505363a740c88ca728122edc2ec845b05da0cfc08394ef046d0c7e0c88e9d28122edc2ec845b063e276c14d82ed08821e5470a9039067e1b4c33a86e70522562c81f81a5118618341388aeb197e0c4c5aa88352b5d40e65db8107046e1fac1deccbf240e2d5218fce9d03220a6c18f953d05350c7e7918bb68523116c2ec94272b150646220847305220c7c81c825305360bb42208191077a185c33a939313120c441cd8226877b0c7ca71829a8523502418f83eb07da40e414d82ed0276543433a82910cde4a3c1de810713b248540428ce52469) (ReplayFast.packedGroup 6 0x6f42ca857296cf0d745b356b38b825352b58ce8914c15abe2c48a44ad5b0d1c63556ab88860844820d24b2082108ab54c20703fa159c2cc56a7904e17b2b52ca792d4712a4a75c58914e51c76b2f94eb0e3a191431f870ead431854b4fc6090e615a76128969b84ae4d4ab4cc6cd254557f62c68a9c91bf03e446f53538c4618449a94b8184a2188c30895fc96df2dbc5c7834317012deeb4c8b7b06a2286ab4cc34506ba2872b4bc5d3089a221ab4acb6f17020d6451156938b1a2b9a60ccc190b162ac2b48c4572bf15a3e5b783d917495a362c48cbaad1741dc79d909b20c242e415484d111dd501e6ce9406ac9f09dcafe5407a05a426c86392e7215612f4a034b69ac9e2da41a28b66ac9f0d2c1ab8b7aac4f174c22695be8e330e9c38c92eeac27162c043852509c14cbe2bf858918094bbeb09932e9f87049c1204ea9815e056a5d6c3f7018109d66b18275204e143a305d2ef0cd2182a354c4390fc2486c4b886a901a63f0a40dcea906e62eb440d561d8bca117c5165611a4ae1df2a80c373175948168139501044d43f690290fcab4f193439955538e5e32621b6c03106d954c604887f504c10086a9880210c49551e55c960ea40b593c902551581fa062c113550d83de0672a78c045016d2ae600e801702711c7e91d871f0b79008655c80210271539e28a84f6a9c70b7416d80b50d35531e0b694c684d70fbc13580a905b5531e390837c867b04d419e53c185263ab403d81fc97972f2caa342298b96062c114529baa2a1dba74bc1bf00da0812628c5e325350ef622293c081ab0ef406a8e96877b314406a953b07794f4603d9296a263117c89852f1854a3e2a75dc4591d754b6e0be8b5c98a3035462852958d7a539a06ac29d01aa0da466c4853833e214a114c0ff04510ca690994c706512f2e21992132aa6169ca8549db8a7216f23f6c89529c6009a3f2c67725e103565e580d5018e324439787858e6a43a2386d2bd0fda20743c240d581aa10fca88870c8edb507c459470d81aa3f9c06387e501820f2c1f889db2c3a4a5438686b50eda3aec3f5921b25b52eb6174842f0f551db65d684330e5e0dccabc8743102e1db2386cfe701820fc44ed961d07961f94b1393d10e1a0b5408183148f0b1d0c754470d818e4a5438686d329e21e12a73c72f0ef11e165d684330e5e1d0c40a87849d1b1b34746529597424d546434ea986e60f3ca73477f88661dfa63ec45b2c22552a5e5c0d51d52330c63e953b179603041f8835513b52f2ead392951e2a2f2a63ec0d5087e544463e950cacdf499c356966e9d53481c7548fe7887e3f9aa5fc5e50422492c2e58859247a52faaa1c4312a8559f60b785bc9f9f1a547e75531803e006409c4fc38d6a0c52653c7230a760df25dbc3cd2cd5242622e843d2a61035606a8909018e2edc22d88a9194e2d0c6488c870872119c7aad2092ab1329e06388a9176e116c653842708ce20a4415921724261f8469f87431f85329e5aa9665194d22a67aa88a919213d561ef83d1194d2ede5868ba1176e3d54218844f08ce48c4b3e4fc3975a3f0cb44c13f1e05597622d965c87230dcc1c856878b56147ab24c44f2c9159d629e8724ace71ac43c44fc392e22d32789cfc3029a053c7895639ab921d3ab04c5c52cd13f0e7e181491f294cfe7a2814f218924261228908863f1dcc1bd842281ab242406a80c708ba58e418f8b43161a116c7918b4d2c1209f41b983d1267e34fa18fc43d063e5442a0fd2172426507a18fc43d08ba031c3c7831f2a624974b3e563992120354a0b93b38f1e54ea1c7c3cf071d2a4621394ee92132a4463a8909018e3262484c459027659cc58693b32c7210cc3978ebb0e821fac3f78b612436231c93487792b1616fc35a86d30bc22422b39c45917863aec92987eaaaa70dccaa94a919522031cb398b3518b231b4b19c42b2c6559ce1a88cc28d6310e4358566987ba490c6df4e9184ce02a417246b1918623243588e9097e3094412982dc9523031c5488bf117f60dcc58e843104162f9c92383d12cd12b86133810106292a460638c9901aa10f49278ae1166a2a44219845907c61cbc5a6960906e620543c385a30b4e59a4934566f8c121baa570c0d5087a493cb43967529022b82927c45f249d2b86218820b15c20dcc9239669aaa622ca919c8b30fbe10c491983852451598622f963d887a11caaa9c743065152062e29480a9df113c62154cb90524f16909954a99971d0c665536f8992199444e53578d321c527aac3df176d332e22a83d106e608342ec8d3f0472560c462810705ce2074aa983389973041c11c47e39186552a10dc7e3043531f61b094ef18f92cae2a4823492b319b431248a987ae321a3f2c45908aa318a06acb5d18920d7445480c701aa1f94b308c908fcb39ec3f388bd018e1f9422e967d1656102422e87df087258f44ac4b2b818e39ec3f388bd299659f23f2cf5526ae0dcc3f2936e81ab035466593c508ba39ec3ef84391cee32e2454c8a92cd22cac1ae8b54acd3031cb308c9106ba30aab30c4392cde58ce2279543a4a620ac621c3df08cd1ac621c967286630cc435848a9ac66310cb3488a89887031c64c8245068e4dba454c0c7185630d41b98b2b0b8a1cbc1e896611aae31343a288a92a8615f42c181750be2310ab43c3e307a22b82b34c0c71932)) (q (ReplayFast.packedGroup 6 0x4d0a8b8c3ed245e0634b549342a2873d3451a90b90a4a0cb27b5cf6b057e0b047cb4f6b9ed60b0c8b850f98e6243e2067c0cf04ee179c8a187930876483c207845f08ba003455c924d0e3a0654b6192ef05c6185403b9298a49b003493a85cb268e0bdc03b82e2a287033c2f391430f2610ec236840f08be11740068ab92db1450e06785e704ee168422193870b960bdc116870f147a141c3c9846d08be117443795472b1e178428994068e3b1c749ac4fab9dde1a8487c86150e613bbe31f864307490bd62e885ec819f179c17a80ce9833178403b8eef281e15c42bb81372c8916de15482c32285033e2db85e10a32033c2db96df08d210ec23282770dda12c493e85e70b42432c55496a51e1a4d64024804b25ce4dcc1d584171f5627861a683591831033e2db85e10a325b7c23480cf019649f42db80790bc2349423285e704ee168437690cb13c24ca488850cba1723cec8659077029e017419182a92193197c98545b784ee36742db86c38bce168485c8f3b2156053c2628a728b6f36742f385a100f223046af84b50c2a182439890b91e76432c83b90cd218e017426e862b11090bde38594650a1509de2f382770d320bdc13285b68d672b9c2c08cc08d2749e43bd432da18e3cec864907720c218a4714802f24990bde13b86990e1e179c17b934309f613f42be96df08760fac28385191daa17342cd922f0b824834786840f142a17ac69e887285ef09dc34c870f0d6a015c24184ab2dbe10ec1f596c505c61b0caed868d1d7e0cb417b468d88ba4a1a2dbc2e505eb0fac3c9427785ea4174b6f82f5088209dc9a181070e161a3434985c11dc250742db840f082211a422e86b306263f3401080750a323b5428585b30e9e13bc3928205074243b439cc2050e723cecb6b907705522a4a2dbc5e71dc211049a184b708da483428885191daa16d42db859b21da3a9418495bcac871d0c5a550418afe2f0210ec5eb10e221cc90b87e11e060874582d5cb1609285e2bd873b142d2c4e220813308be4ce48204a178ba2285c11c845908aa2e3217ac2770bce5ae417a84fb09fa358c2be85c10f2610ecb218ed50b360fb4906840f08ba5894ac78b12ac871c3c17ac2f52d724d6413b93430e1614420e7d64303fa0ddc0e756b984ee4d0c2f396b909fa48bc9e356b985ea09dc9a184b70bce1a34a2a922f1daa166c8768ee12b7957564b2835d12dd3d1e9738a3485eb09dc17a849509f50bd62f382770022002c00984b70e161a343498f4705ea18941bc879308761174aea84ef009a0144029805507560e8c75f871b25060fb4196936321da56f2aeac5e704ee3d1c3c9845d09f248349e3ced50b353d1ea0e800c96271c9c7a38b129637572c5174b138ba217ac43888732426486c9148b132aee2c6a281c5d1142d09de13b85132dbe0fb4281870b241a117c22e886f1e1a49f4735d03f1469140e21d83ed2d3a12a403c84830e1e13a41f6820721e65b3218dc5c3142909de73584a90956144c24185e72dbe10ec9c2927d063657549e3870b09fe191c28195e120ba09dcb65819502d6008cb5c87732bb54f1e93e831b087601e4241870f27764f1c236840f08be117455c8fcd2db30654b2153c7a1da10ec234850b0a1e16bc0659359278e4102af0c3772bc157562f393852db21c2caea56d9895249f487685e7270a1c3c9dd96d90a1d5b86b3a8624adbf179c3c956dba7765b6c018909aadb71bb438593bb2192426c7f7c6331fdd578620d83792bc139ae03c85e7088639ac0c682270f26483422f845d268d39ae2f39385088639ac38784ff0a06141c1164e6ba70e110c25480790bce1c2c9dd90ed0f265b7c735937524a211b4065845f027139ae93e821100f211a4b6d926504864ebc73585af1d4a4f1e18493c6adbf4eec93e96dda1da51549e356db88d2033a1cbc5cb0a15033e221821100f2120c113822d072e16bc211924b019e4ca2b6cc04b278d5b5e22d95f8adab10b4af45415a82a15c2b62c2512d8908ce2e987b304655b4eb6988dd068a235ab69c35d06a225dab68c0f5004d53ee32494faa8bb0ddca2e56cf8286051c79c4a1b94360d5cb4a400d801a002c09c4a8b8b1a2a2aa3ed47d0e1d5b361038205030e073ab65c3ab258a593ab64d0b920ee431c7e98ddf213527862c489e0ad8f16245ac51078166056a87ac049220d2e062088405081e1c3c359868f0d2a230429d85390c4a00445c090f52d395b1612982daad1f46a48e184cb1f115a2e1bb83aaab7b432c83b906121560a7c8774b6fad1e0f941eb8b6c96d32da45b753c7ad1643241829060a517174c94550ed8b1a43b208bc1f503de045a88cc073008a02ea3f4c7e9046944062e995bd046943d61f78194a1db15fc5794ea1808a4f1a1ccc3991d413d3e6178a612b8a2d12552caa507ae2a9a7a4cd6329e213fa7a3cf4f21da3d2415282bd1e8d43b67a782c5055e3d1a7a4cf49056243b27a7cf4f21ea0a8415c8f46a1eb44b41518f6c9e9f440487a82ad1e9d43ce0c7818711293d3688c8f4d054a0af47ae4f4d9e9a0ac48795119a2323e5c1519142955316342c48aa89f67192c3984f0d9e1a3ecc0a48f389e1b05340a78f0cad871c2c34a93d90a1d5b062bf8cc0ad7f1c3c287869927755af625a86150a7d5aee0c3818f27555ae618d93faad6f0ddc0c38172ad6b) (q (ReplayFast.packedGroup 6 0x3d5a10ed69d0c2a185c87a92ee804316dc3728295043a0084369857d0b821ce42e885eb10e2484c5104f178ba617ac43892132b15399e08596909c0b1df445d88271a412c962268b24963734f44b88417242116de2db82950042179c9c2851c8b6f179c7ae85b6942f113497645b78bce1e4c2db8a1705c6008421d846d0d1a147250bc5e70f2616dc14a857d0042595c28e8dc5207e170439c8b1a93c3042c9da45b7852a00842f3871909d24ac42cc432dad8a1a8214ac021065a2784b6f9657142e1c243708e67052a1ce470285b6942f27847a489e1065a5b7c78b8e6708ca00843768a169e2f0cb422089e12dbe11b4208840f08ca087401086ed0e161c6477783130cda099435084a9095a5b3450b4e05a9d65a9427e4b138b6a147a4f0c0210dda278458987191e2e1b94b6f846507d60fb4aa8873927ae38124f0c0211e9a3c5c37289e107de371439c96a50b6d278678b86e51e9a008439c96df07d649f44f085b79fa641dc2db935a9c0b3cec7e990c720ee050c7024f1780421bb42f3879308ca0fac78b4f4d8bce3d347aec3ed0f253d3638480210dda179c3c9846507d6285a78bc3ed142d2c4e27e87198e121472361c5e10ae50cb619686c3043a008478b8f4d0dca3d7458987191ed7178428d4719840e063410296cd00f63b0c81f82e3265e1c62589d28705c61ce4b528b129ebb13f425484ad2d993d3619686c31e93081410e80210a3a01f495896cc9e2f0084384851d0cda0cb4361820500fa1ce460c84b70d325a9479d96db217116ce2d985209e1f01f425a4ec3802a002c08247e98fd217b238ccf6b0e3228d262ec67b0c4929e62e987df0fc2485c4398237028e17b2196c021065a29e439c93d694f30cb453c87090042170485c87391e76431c26e908e865b29e437287090e0e1b0c376837f09fa4a1c171832c94f329e401092b121d91c6638c8f1702923ea260cd2b109692c4e8638f3b217240fc26e8a3294f3008428e86c30dda5b7c232843b08da1a348654a4f882e0de47e34a178a3a49f4865873913c34f5c25491088e735b3c76146c38e721c2437289e12dbe0fb41f584fd149e1b0a4f0c7390dca1c2438380210dda0dfcb6f846507da0facaa8832d13c242e48638fd320ee051c70249e1ad4a2784554432d895212b47a490ed065926ce15e82a322791ce6010851d00421bb4b6f846507da0facac6927d14f212a4362d0ed21950bc631282f10d891c6e62e8f7520b63e5a2dbc5b71f2e0aac7ae4719827e050c7874413936617b2198c5d12ad909c62078405074908762f280210bce487422f8792819f16f46f9814f19c900861988441019e145c36f86e10a2a1b943848707020e1bb4b6f92a30b82285c733903708da4dd420784110826117c069831315723f34138807500421c640fe820502ea15f42e8821c8e33399c220922d074e1c64b16871b0a0a15ec27d859d1b3a1ce250bc4410a2e145408385e707da11a41f594e91626551c50b85a10d86306455493d704e24fdc786802106123afa50bc5c108823bec2f384fd0e3a15f42cd8539142d2c4e1f583ed08823bec1bf85e70266067458985a126523d349738aa922854ca6012932903952c4e096821309fa13ec38e859b090212543b981c116253d1e14f82b51eb52886ac5878908a328742288a209df70944a0343318662033c28b86e50e121c1cb6f843b08da53a4207841308be0b8c81f8efb2c0a3c3451a4efb872e172c6b183a50c964b5a38ec4fb0902124c31243319df6033c19886df0dc2145437287090e0e1bb4b6f843b07da11a41f594e90b623afc010871d2c0a3c342878d631e8d1c762f383971ac6124c2d0871c9df704cc0968213019e0cc428a87090e0e1bb42f396df08760fb423483eb1d7e53a4b5c934d0b423bec38ecc190e394d3627d8481092a124c9a684012c9d5ae62e583972b9a358c76592e712e52e9e22792b896db572c5b64a1b8b82286cb4895cb174d5abe2da8518ad2b17846925645ab962dfa60ccd9d15523064973547d89ba36b29ebc5890b1a28127a6c2711e99423eae58a629e9b1104096821304a209bc1ca839d2ba622549eb874f2dc129e68658a4f955227842c496af0686293a196cf4d065909de84782bf058639f2067c0cf088209dcb6f947d14f204d4b4a547da0ba1b342f2812d0266117c0ce8d250a32483cb22810128f95a5682e86cd001a3f3417b807926854ca624286210c2e1d342b84a79819e5b7c13b85e714f2494422e926507da0fac93e85a1183236743614ecba65208aa53cc0cf25825b7c22082770bce3f3476593470e16563c7868055062229e451a903f07da11a418585a10b6e3402b22c8c10cda574c30886a0ab7b1ecc78150c986464322a2ec42b0441317662e919b097e46daa03c25506254dce3f0882b22e3113c233505b897a3dfa62ec4cb09ae46025b3d5cb1941286eae58c5c94335a5450c8363143528665b38a18865b42e479d90c709ba0cb277dd4bd072e3bec287471d86fe42e479d90c71bf641dc26e839905620cb2067c2770bce033c38e83ef0f2610ec92795932226483cb02800d2d861c3c171955b0d1a416a7d5c6b500ad39ae29d945c965f0d1c597471d819e09dc2f3879308760fb48b8920d0e3a103c22e8f0d1f56563c7354a79ad4a577c53c530b8cf6576a926c51128fa) (ReplayFast.packedGroup 6 0x536a43cc2c905a621e49e393b500d654c63af8ec4a9b737c40358de0a78f39c40358e4290f30b2416993c710f254c23bbc7270d6a1dda43cc8a510f22294aa894db1d0d554645283b90ed23baaa98d3c705920b4ca0392231bc235b46c083b91ac14f1e16482d3280e488ca9893c71ada36043af8d60aa630b2414e9407244654c41428de0aa630b24a988e6506461454780553185a62294a6dc75f0eba39e2452c4eb0ace07c4452540791120b4c16482d7053a4d346ff54038eea1dcc12884810c9e18929ebc63109114d6e19085151ae54d363ba84210b6a16bc128934d09064f5c32787e526b54f5e9eb8e431cda19649efd4610e0239d29ebc4830eea1dcc21085b50b5e09449eb87e50c4a19cc9ef875f1d4d4f7ea02875f1e014f5e324864d27ae19643b28e60a7af220c3b28ef8a69b4d349eb93f727be0c74a018e4b1c8e18b46fc8e4ea80728ac74794610e023aba9efd3f727be39c4736862d1bf239d29fbc6570cb2392a9efc77511064f7c33886eb0dda518474d8d7f1d554f7e3af8ea71d8a18b46fc8edca7af1dd43b982510902193c312867126b54f1e72193b58ebe39929add35b26ff1da43ae8e86a6b74d6c73c8e8727024df63ab8e84a6b71d949ad937b8ebe3baa9add3810ebe3c129a6d34d1ce23af4a0287650ed23a3c76093811d654d369a68e830eca3bf49ad8e9f27021da4773535b8c5a37e476b534d8cae1bdca02868b0c564d348778e46a69b43bc7218e610ed24e04729532f8c5a18ac751532b80e20b3405d4083855601ac0415329860a0982985c06305560c8404152ed80e2011416480baa5af10fc11344a780d2153c25340838cb2020a95bd4c5057a0ac482b4f57889e17047ab52a38dae4ae294cc4370d7a01fa926c5d30b82221a921c43d24b548b61eb966aa423177c22f819ca3970c1415a95309fab0e747ea51b980620b1432b937d28c14686037804327bd462e37c8fe88543559415682a11ea53fc67f891b5231613348dc4ff19fe2468425c91ca9fe312742608ff0a28703e4287510980da02e287cc02b0552500a3cdc02f0f35432e02e82a9011d11c622e8470a0b719949954ff1a33212ec8da4c5188be31427e9c1a508a64402739c44104ca39ca7e3c8730fc2486c4b8945101a659da14dc3ed05353d5e2168d210a0621cc43e921b105e53543ad84669e93562c95a85ee9cd7116caa54c43884e310a412c2e9104a373a716c5cf0afe17aa70ec431043d155e3a085569833306428e4ddf88b2140a010c0212dbd0f2602f83c89bb301947164d9d805e38726a9c2ab1bbd35261088dd88c7f18fc9bf4d098862575a62dc37b2ce92e0620e80570d6a102c18b4b6d805e417a53ac45b14e92626b23898896d31784ad84b058bb256ea545c4552b0522c603588b080ff1704684402180fe55d40104a21a70a2a2a455ccbb0b162b9a289c45518b50e562158e6a80ff179c03f8792863f085418f407f8042057407d807e85ef21cc69041cfa5ce4fdc184839919ce0b0c6ff407f872a0bdc384807f07d600840ad81292b1e0474091815d01a6587423281cf0dda03d42898ed521d9144e2be8d9d0bc23d2469286110c82009c29d88aa872b00840ad815d020e034cb0e8a210b8221ccb6b87e12c8a3f4c58242f780fe0fac010815b0252563c091810702ba11a4b0e843b039e0bdc38785151fe20e549738512872b0e546b1804b2bd6108c554c5af0a152a2e27d85a085ef28f497385c116da141c17b4a4f824e056a03fc02100fe03ec7e342f78afa13fc554407f80fe1c2417b82e329d23d5a346c44b1a910bde03f86e50e12073c010868d02b6049c28a8517206e40fc2e082f716d1286e2e892b70bd51c6e2b38f0e8d1b01fc3728709039e0084b0e815b020e145481b937b0a2717045b682f78afa13f4554407fadbe008421d8f5700fe1ad4385805705ee144c0ae846d081e1a3417196250c8a142496b46c58906094c98542f780fe1c2c0108f570252041cb0e905b039e13f40ae85070a3217846ce871b143501fe0108f5720b6073c38782f70d8a5afc34c84e5095203d403f96dc8d8b0084aba870f05ee19b47ab851309060474091961d0876119482d81cf0dda12d436280d301ea11b4200868d1dde1a845c093d91157170486595fd0ba6354c3ef887112e217b454584db099a3cd2362c70f249a143cb6286951156293ca5e83a285ef00843878f57024604a4232905b039e1bb49a185110a16146402685e105ee1a64afa86c4a11f10dc3bd505b839e179c82d4b6d8ba22db422d95bea0b74f1c2d04fd3886a08825b4c5d10bd621c4add8b689f8f05740104f5d96ca480a0e7c1cf0e123d5c7ae83ef1f5353a41714f5d8bce3d740e780210e0e179c7d4879301f64dd27d4cf570042047409185e70f2610ec906815d081e597ca6d81872d3a009c310860f21f13d9669c8ba49eaf056c0104f4dab9630ba0e7c5e7039e1e4a7a4c5e12c421a82735d243044108760c38e6a839f008421d83ed2c3a05740ad80cb0246073c10396cd2d3a5a5487a41cf887600840ae83ed08da103cb2f815b02461044065961d2b0a179ca96969d043a4a640e785e10b2a349428c90f52d51073e2cc8f490e16141c17184fb039e120c87a4f498e1e13bc27493430a1528862e885b78b8217aa14ac29522520aa47b24295857e)))) (q (q (ReplayFast.packedGroup 6 0xa749c58757279a369a6e8d32f053a01749c586590d161c0476c87571b4e00c43e6835521961edc247d27f091d369e3b98ea724b23a7a6bcc773116932ae02e889d0cb209b414e938b19563b5c380814f1af20e741cd8efd1b4e18ac0168dab8d1650048654d7980ba4e2c6b68d790c9e120432c82890eea10842da85af04a23b2478087e51d7a3c2c87c80931a8e09ec77b8e2911124ba482d81a91ba201d46d54f0b8f6a4ba49e4905a9d9301749c587730eae3b226d5c05d04f6032c77b92a91c5205a44478da70f7600b40474cab913a35b4a01829d0cb20174144826d0ee619c4785883f21f236ac9558cab0eae4cd49b2827b2b4e352a9b2c7732b4e3be299ac39d1df24bbe2838d4aa5572274136805d28463c2a6d5c05d21f2360476e8d4f0e02053c0478093005a07446d5839b04f6437c714888925d2416c2a081a91bae01d49554f0ba80619c433987731d8a1d5c45a8ec09d93569c77e4cab8dfa38a245ac39d2b4d227613682d51bfd1d563798fe888df0be4a01805d0ce63bc42378d41061e3bb476886f3029e3fa2237d4030ce63bc417c805d02923fa437c8ed084db4d946ff8de504da083c20685b5082a16e4128864312b22274347866b0d221d5465585711cf211bc4da88b50ee6103420d81ed25dd32ae73c8ec919561d047854ec98e863c2a45ac8b515b60f5c57249b5ab4a32841e88c8a8eab09443218959297a39e43aa8ec8913b0944321895926f637943ba87732806189444e8e8f006226d42688eae936b0a743b9874d1c960174762933510061eec047814f1d5d22769bf8031097e4df444e829d27ba4e5c34c874313694e5e73c8e68913b0a747328665113a1a6425390ef1e01227634d89b507b6227478583230e123c029bfc77326fe1d34753537f9c8e199414e93351006211402f8741094a1314749537ba6ca379410782511a0a190c4ac8cfb26fe500c9bd8cf6a6ff33bc332806b053a107c20a866b0cd2344c19d8d0b012a0ee419188031b722114a42537b92b24dec689937d8ee61d329bdccfb19de0a741dc939919f612e467f49598eea1dcc2418958a6cb083c33f82e2a6b705a40f681caa69b00ac0168d1c9d671d9476c4eab8c9e1dcc3984e8b8eca343a377d4030c9e12043ba84210b6a16bc12887e50ce61d7c78086ef21bd3a1627194bc9cfb1d5cb508e849b8339e47454d178056052c04744a78eea1bac18e8a2a877712dca5e4283a5d25042136c20f053a16d42dc82e304da0a0c328868f0cd219b42bd83bb1cf23c2a1ddcf251a2e0eec20f84150676392c75e83b91b810eee20f84150676129c6db8e5d0776153c6dc86d7196d129e04a83b9100621142538dd11b830c8c6dcc74118c1345e20f84150676390c6dc8e711d060f042a78dc08eab3aac25f8d168507094410782e30c8609b43ba87732806189417185b50b72120c2bd8755050639f47598d131d8a12fc7534eb393820ee41e08db89cfb33bc72584bf1c8d1d56241829d096e1a643aa8e791cd216d42dc84830af63c2c1dc89c18e82270273cc40d082a372e23687908eab390c6dc8e7110d63a1a141c5b50b72120c2bd89b513d21d247438e65076e375a136c7732be5083e3b982d3041e09b414187552a7a372c2da85b90ae61d3a6e5c4b7286652f46e584bd1cda1dcc3b2874d2d3e3a8a6e5c7731ce21d943a6969f1d81371e6e38e870eca3c126e3c75f26f937061918c609ac3193c2bc4d558ebe39d243cc75f1cd91d5613682d31bca1d7c7084283841e12dc03787550506159c452945716250a0e169820f096e1d549fc826d05061d5410784b705a64fe49bf826c8eab083c13684b7297a0a1614284c3099e3a3a142ceaf097a3a4a141d37b1cf109b616b8dfe841f0b5c1368283041e3ada141c26d05ae501c16481a31cad083e13682d7053a501c91182d31cfa0b2472b82831b961dcc1428d7300c6083c04a865129b63bd2142c2d705920b4c1368483053a501c9118e7d1cae1dd420f84210b6a10542d782510a2a0cec778865f06460a143aa83b90fca3bd23aacef10c923bb4379870f18ed0a0e0338865076e4e2c75b828326b63bc2136d40725d2488c16982c9053a4d34445927f04da21e432c8d6d1d661d540339483271635847418e79061a145473847558ee616d42dc8db91aaa371c6eb93651b8215cc0358755271619c46e853658eea10842da85af04a2120c33b87e5280619243268dbd1b9a4f5c6ea4dc79b8e0ee49cb93c69d6735b432c8eb31b7235549b28dd707724e8c9e3c2851b820c8c28a8dd0a6cb50cc9968dc09d671964a4193651d0e50cc9968e7090f30b246f0426d853a0b24169934d111649fc43c86510cb209b49fb487985a6501c911877310f24f1c6b695652aa24ba414e92232716560c3b98eb30eaa19c49968ebc9d6715042b484a50ed23acaac1c7731d0619c43aa85410ade12947385565853a501c911938b05a655946b08e830a2a068c7385565853a501c911938b25d202546c08f010a2a4cb476253c790f20b24a0392e9278e128c72553c785920b4c721829d269a222c93f93c7276909b61648483008a1dd43b9825128061894723864d04da39846c48d8f03d24d229e3c4830eea10842da85af04a219dc3f294030c9219347238e5927ae398243cc77310f24f1caa8c67729b715bc3aa53c78592) (q (ReplayFast.packedGroup 6 0x4bf43af83231d8a19c475e433f8cfe053c6ea94030ca2083c6b182f90c9e12047438775084216d42d782510fca19cc380833f17d2219c741934b1c85219e9da805d0ebe3fa478046ef841e37546b182f928063ae473f8e590ce61bbc02e8fe91ded19f624e87751baa12043b9864f237219f241fc5e70f1d19f67438dd5280619f441f814f039e194410788670cd219c47768e57147a0aa45f4930690cf053c02f8dd52806194474388671cba128c512884290cf053c0e78dd52806083c74382a921de3bdc7788a3d0cd62f7c780802b116120fe24e92a11a0919f6743883f0cfa33bc68582ab21dd19f633f849d1baa500c33e81cf041e3a1c02f82c310ce3c2c0a7808f00562f7c51e8f0497bf43bc6a34867839e083c72c8e5d147a4474695483f9baa500c3388bdf058620fc73288670ebe390a41fcdd5280619c40e78d4f00be3a1c0a7883f2195353e33f8dd50c9e083c0168be9147a437c6d1875f1d5639fa41fce87107d2fa66ea864f041e00ac9a68eab067d2f7e6ea94030ce2083c9ca8d130ebe33cc1ce8bde839f3754a0186510c9e3a1c10785b504a21ad40e78d4f208a341437d862917d233ec28c867519de0aaca104be99a0a107c20a8c5d0ce633bc3878d0b06760aac5f45045841e37546b186b5083e103418b9119208a3754a01820f272a014c24085b5083616e4128851b0dd201b40a880cb027202dc95490f305d605ca88cc20f1baa358c35a841f081a0c5cb579045841e37546b184e701f644626a7cdd5280628ee32692a0867f35046a7875f1a5d073e0e780811baa500c19f846f254213f473e475580ba053c1548754867f39f433f81cf01023754a0184ab09f9073e0a781cf0df6375410782c3208a358c35a841f081a0c5c07d8a3a839f083c6ea904528060cfc33886751cfa138c27781cf1d0e3adc72b8ef50dfe0aa46098749273141166ea833f0c9e12043b982511cdd0cfe6ea8e7d09c65aba0e7cdd5297a083c6ea8d630b5e1ad428880ef01f6500c02984810b6a16e412884e3039e5abc338857b2ba601d43748138839f375432787730e62165427184ef041e358c2d786b50a22040c0409403272a014c743840d0b6a105420d85b9067e4114338857b257e0e9c0e78df11bc2513c6ac50458cfa15a48228dff1c0e37843148884867f3754a01864f0902083c3ba841f0ee616d420a85b9264a19e419f957d0af536ae1588659029e1c046d5534b86464bf297cc5b525f14cd60fd80bca65f1d5c3b18d130ff6340297fc3230f994bf6154814900ba527a97ac2ab1bc14bbe76c92af8eae1d8c76e87fb1d994aae0329410a54319a4b57526d8e125aba82dd2d124da416a8dcd3252d5d416e32b86fb28c13c168778ef69dfb151c7324ee980be00b40ef80909d931dcc4534eab809e52ba74cc32317c13a2e74584c5097e3a4a745ccff097233da743c4b71cfb52f46eac20f0b5e143451e850a9b834bf467f84cb1d5d14862da85209b7b3adc74c84b91da136de2d7850c97d30c8c5f4446f8c9a09443278c5d1cae083c6b182a908dd365ea5e8e9e97bf1d5c687426d9a1633bc20f841506760aac136464d84a2190c4ac426d86462f7a107c20f04da0b1c165825118ba19346ff8e0b0eca37926c7c6791ce254c475b420f841e37c262ec7750ee6120c62e43c9829e14ba107c3c9041e09b41658d05058e33cc3b98d8f0eca1cc46874d8f84da0b2c10783c91a0a0b1c679864d1d150f261e4826d059637fa441d3e501210f2613683c9280619e444187650ebe3aac782488384da0f24a018679058e39f474343c98996195c13682c7053a0f2473693df0062123c44543c99b1e09b4163829d11060f246998ee91b2e07646ea875f1e0a35e62b48d789b2f132c02f91b90dda39e47834d338ee64aba441cd8f1d46220c0e881df03b2365c9508dbc9107363c75184cb0cae017c14e84a3108e21143de888f01225394441802d1a663a6c6cb83a104f5363e13682c71b1e1d947364d8f853a09b416384cb0cae017c9a58d8e9af31dcc6bc4d8f8cae51843b286ed1b8135e633c874a8ff71dcc3fd4cab8b6a1204128864f0b5e1dd421087e51cca35e445ac7571cc109b61368de090cf393c6bc8e610c56132c02f940300a62bc46fc814f1cba2224447867125d21eec7328867011e024c6db802d03a2530c6c7489d84f60572136ccab1112488c107826d116a227414e8d791a1e1d5c3b18d131a021dcc089925919f651046854cab841e09b445a889d0cb20a743ba84210b6a16bc1288cab19ee12043278ec91af2343c31587570d16344c3f292fd19fd3b263808cfe9957083c45a889d1956343c3b18d010ee61d5c6898ec9097a33ec3fdc6770ff53b2614e8773280a49646854cab9af209b245ac89d116a32ac265805d25e9374642294108ebb193c2408775084216d42d782511c5218ac7608ee90fca1d747824cab916a488c44488030f76227432c826d053a09446bc8dd10902193c714805d0c5218ac6558ef909ba43e49774e299c521374a704e298eea10842da85af1d5e3b643f292fe9ba309b46bc88b5244622243ff927f113a0a749978dd109ba135c7494dd18cb21a2c9e687011d2522d602e889d053a22d426e84cb1b4f35b49c58ed71d5e14546b54cab8c563b6245ac26d0ee622d4705889d195601746e8888b24fe) (ReplayFast.packedGroup 6 0x1bb425387090e1612149f8919c8b9b0c0c7e540958902193425384b70c2e183c34d864d097202548e28481094e120c3858ff0812b193408884bb0902129c16884b9227601ac16c89cf05ae173414e86170c4227043f99223012a1d348e449cfa2ae12e48b149c1860a0caa3f4c5ab04551cc63988da3218d1cc632684bd0902426a326c483215512ee24190ab096e185c30786a10975173624184812596417a25dc481094f129c8c684bd2385129e26184b9233512168e384b9233d04466558483090204447ba8f7f09723e22088c4830902044426284d1230104462418481231a12fc8d440258ba6114c3f4401ba896424a009c5c713ca12ec2e6864d0222185c30780250036004c31084812592344c2cb8591083610346ea87310e961e447088939045606641d283eb277a4ebc4e08de1078236ba088c1111266172424284831be2344c96444858222187430b8483090212142ee85bd1baa3774b57851b0dd60cd46f0829f094d193670b84bb090a24e42e48d668b9b27942e685c9127117369b0864d13ca12ec3c689cf1b2e17324e7c9e5097619346898483090213dc3848d2492bb171cae645cd9a26044424184851266273c2e49443089e16f44ae85cd0bb6562c4f48d4f118e1d043f790cf165642d26cbc6d31a4b1774692464d8222120c24085b51baa37ac70b8df11bba37d428c803d0e121c1c6ff864d20b6380a6b3c5dd0b7912ee10889388223120c2408d671bd212ec0888def0972365a6f4c4831be212f425c820f1bfd12ee25d8d67090a22842f985f50b79228624188a1041e19f225dcd67090642dc71484bb1b2e43426b3cd67090612046f590a7212e37a42608d1321352796240865d2132279432e820f1be612f485d4df38cba120c854420f890642a48628d67097e12dc30b860f0d421a6c9ed829d0e1642fc79c90bd05b20b5c1688633210e417c83a803d00d64894107465d93ca12dc30b860f1c96197435048a1899a12e4855465d93ca392c7148483090238dc37687090e16197426884b9215e3cdc858863305b20b5c842947b007a0c146f9820e8cbb0a7472584830902425c850909f098a19743538f3505a241c4035832311424e2a725c4830902392c84b84c32139392e25c84cf215938de6d189e49c53120c24090a7097242da6d1c4b70c2e183c34d4cab9956120c2408da29be73ad49e74da39b463dc42608f729b47133425d8f7c995713546554d9b849a093c3d54d979be637d468990c49b1f05d45ca4d67890242626a7c6170c421d2a689c5f50be648ea4f7c43b08e527964f289ef0b8a120468989f31f8e15f469049ef9a2627bc4f94d138b8e344a4f7c4810ba23f1c4f74d4781661a724f7cd470b8a17ac2bf89ee9a8f1884242936324b23b52699c72702ea04c2689c4812b9a143435a80d319a74974a284cab8906120426d84c922fd301e31a91ca97bf1374316803125d64c445ef4be980e24fca045c13d01152f7e02c814509ba023a458c05b116128ee02f802f26252896317868a916300bc0ec82b90121123602e90f926221232446c43f2a21219e21b86bd0b821df2246c633091919f633e90c72172130c85547e583de07ec058927d285615dc3f28ccd0a8f151c814854b2169151e2a4854720611f962bb90ab219e40b42a78ccc8ebb18d410746ef81f6358a33ec67d2176131c854467d89b21304856464d856e37fa237c62f056e37e219fc33f182a1a0c603433f8d0a1a24669420f860a0acc13041cf867e073c7668dd52806083c9ca864d1cea0e7476c87630eb211ba326c7610ed211be76e866b1da10cfe23781cf067e3b42237cdd5077313bca5e433f867e073c73a8d331d650cfe0e78dd52806083c9ca839d067e19e49808dd528060cfc33783b8867f073c6ea9403067e28ec768433f867e073c1078dd51dba4e541ce87571db10ee60e78ed0867f083c6ea9395073a3754a0186710cd619dc0e78e871d5e3b647278ed11dae18ac71b426d88724914a2841cf84da375432784810eea1dcc2bc91b91baa193c13685792d5e3754327826d25ee15e419f81cf2806083c6b185b50b7219c42b883b91dc6394c77586cd0e020aac3a08c12877316d46ea864f04da15e497b85b9280619c42b8833f041e12043b982511cde1c046078cd705563bf4725433f84da375473e84f31bfd09b60e78dd50c9e083c33e826d1d560cfc1dc846f1baa500c3288e87041e3ae475b8d9b147a19a4337802d1a6e3af49a58e4a87730cfc1078dd50c9e09b47559395073a19f40e794030ca2358c17c84811d0e1dd43b9825107723ae47608d9b147a18ac0168d37029e0b0c3808dab1c52392c4469325101a3af41b595f7063a563c6b343b984a237543278c5d04da32ac6ea94030ce61c041079395067e094432782c3029e16d424085af0eea10843f2826d073a19f40e786511ac60be42438e8700ba353c04787bb111e1d742718fe91b2d0cfe1078dd5272a09b41ce867d19f6343c326932f1a0909b633e8dd52806193c240820f0eea10842da85af04a20cfc67d8cf30c9a31743f286731a0a33bc68983b904d90cfe33e8dd528060cfc337867b1b1d0cfe0a7867d041e37546b182f928060cfc2378eb71ce2392c33482bf00ba462c75e433f829e19f40e78dd528061944743820f0cfe09dc3778a3d067e34dc7388e4b0056))) (q (ReplayFast.packedGroup 6 0x19ec16693bc822f004c020841b0b72054406581170171236646c966e932701cc97c49839c0e266432984cf0e02187241ac0131c2e09245548deb099e1c043ba87730b6a260c4cb89931a161c1c41a8e9d1a1e0cd4997851a9327073c4c98cea932f2aa46f589971333073c6ee4997829e385c1248983099e1c043ba899714ee266474e833502b5266612985b50a32147c62e8107024e19145df8e0b0eae08e24cbc701099e1c1c70389938ca618724c1c1cf05be3784267862d0e02073c20f841505563024383833b17c20c8c71a8d0b007a36aa4b3c4dd005e36aa46cc0410eea16d420a86eb0ce6146c07d806d100b02e4a8693468eab0b3419c46279dba3b2472742498026385c3ba87730b5e0924129866f059e18944b386268dab0c1c69342499c2e1dd420f84151d16092433685150e122362124c66d0b5e09249dd89670a15181e20f84150676073c206831319ee181c36a87551d9a1344680475589aa133467f46d598821b541828f471d32396236ac1cf1c360c8c6384607839e107c20683131c6a265c6858ee71dae3cc426d8bd4849309240e7841f081a16d420a85af05b233b419d83130c0e342c7738ed71dee3cc426d86ff13063d246224607839e1b543038e2b1ca634043aa8ee28dab073c82f8e4f1da60c1419186f30da9181e0e786f90c0e33bc6758d0706460c1436acc2112ee3d22303c29d039e136c0a786071cb238c4191865f00ba52743cd46078b5e181c4ac86278c82142a303c1cf1306266418283231c35092620f84150ff63a7c19d936d1b66378430382491c21181e9b68dae84930924703866300ce0a741e08289100a0c8c4c9899112b21cf431386950c0e1b546324db3839e38d482f8e1b1c7a36cc19186f9078226446328f498d2a256274fc66d2776259c5544cf7839e3a4c7238e9b19ee388c74f8755860a1d52745ce171d163cca7a3c29f056a33ba745d26d05b20a746f887750b6a14649ed86690c821bac745831d14563782799d26d0d453cc60e78e35060a3bda676c70b19d93c2e1918c209e0b04fc7594efd8e6a54bc7054eeb82d648f4202822a9d83113421585c314f20882479c51111e6143275ec013062e0c4c06592909d6b105c20483a29d670adc181931c9d0f004c07496d097d7004c07893e295472fac55383df15452fae1f183e717d51616009858500a9374e6e98003260d39c6007936893771d6c8ec494d929a3cf41549078929b0b0c1558f30802726ec4a6801293771d0c4dd494d929a08e24b0c57f0a05004e00989609c531744ab74483885648b2009c013090650726d1cfe510e5351e21383dd08cd27e6b138325143512ee29184bb1b9d27ce215917086db0ae41b649e58b5e16d42fc4997856a342a4c0c5d11b9d25e6294896388b24a8a4aec45d24c9255e8fd8323229d25360838013090614724a4c0f7062124e62c695ca924f12ecab4492382ea087a3b8c3e30ee124764ab82b3056e0a7c89648ed8afe5712412c4591049236e2c685ea8f071744ae2460f839e0c1482f44a7883e3a1a240cf4720bd0e5e15a829f056e3d7a04ac44f07ce0e52009c095002627ca141d51b2c79025625380950dda120c240860f1ce2172c1cb850d0e0e46648da91d51a8e195c316861d20be0a0c51e465d860a23ba141c29d28c24434444800105051876316803d056e4432253c481094e0e5c3074617820e548a307c9e51271129e253865d012a1b3435a86d30c1e368c30b88c70fde230c90d80950b821df421b894911b63aec37289788c2f174404a86d32b161e2422c86e51299183e491891d0b8210dc27bd6112b15129e04a86b50d9a197425387071fce183c2e084f70ef9183e04a86b50d9a197425387071fce22cc90980950da617443c4844f08b21b944cb44f7885a10dc4c044a7812a1b4c49185d10b8210dc372877d124e22cc22c954e866f034c0ac409593f2185c30e86eb094e183c24180950bba257428d8337066a1b4427b8f231c5102563c186170c3a1bac25380950afa1b4c4f9852912c63d2447649638bde21c4909958b1c5123b627b836112911e0e30b861d0dd6025436988ed094e120c24081292862146c28685e10bba03e44f9857d0f06116c2e08a1a8f0724744b18783256a340a743c1cf062539fe058815a9a8f120c2409199236a12f48ea4943886a0c1c11048cf839e107c206831289ef12042e581030a19129e24185e5026e146a04ac0950c3a183c24092070da20e5a04ac095094e004c30b860f0906120427c84f71a8e27cc3c790c513ca250c29488ce9cfb10fc2364b25964a4864af4494393ca250a738c4810e0a0e5a725c47708cd38de2cd90d09c53279448e4df3aa3a21ca6f7d127053e45426f4c74321bd375616b86a09b774dcc10f4da38902172c07c850c9b2f495cac54d4fa46257a2692c3eb0181344e2e580f9045d273e22789ce9957172cacd4b2b897e3cf24f4cf33210612fc84249cf884e532ca7749c18e82495469f499ba1ee0aa47a8493387da0302450c5e32d691cc605882068c9b266c6dd462188b2286a25dd2b50bd1129e4f28932841f117ca69411188ba4bea04ac095094e1304450820f0221129e24088a10906425a242c6352651044624184810222460c26c917e8223131c260918e812b0444241848109760a7432684a705a2025489a87311fe2) (q (ReplayFast.packedGroup 6 0x266495389eb081a16bc6d68d2f25863474021822d257d27ae020948e932f3c043af8e829327195470386f711b2264c6f848d9839e289446c499391124ba49e18d58930719fc9bc80410491236670f875f1c79202e70b80830412202c30748b580e202bc149485d9c2e020c104860f101221746e0885d04ef082433f8083039e0b9413b8c0290bb385c041860f041239e43768809039e103420a841b00e2202c236879310ba4f841d18efc90bb179c18e81cf027637c46ee8df51d66376469181511ab1202e4048df1098637d2404c80b1abe106c2b2867f116a094c62e885d0c8e073c20683a510123bf245ac25318ba1914405885d8e1e39e2405d2870dca39e2404c7fd0ebe39b42678e748ffb3a9c2678edc8cab19543298f008fcb051c08a468fa452495c69f4607839e1a3c3038e1e8d1f073c15d82af1c35183e10480831bf61da46f2460785760a94721432d83ca4dba104cdff0106385c0e78775083e1dcc20685af0fca1a3cb31832d1cf21c2c18987fd0c0e0824307838b273e142a307c1cf083e10341898bed179e183c26884c510120c1471193bb1c4d202674d93bb1d711ff600996c51f9d082630381cf19e633ac3fe82091a1d181e0e7860719e60acc6754607839e0ad415f8e1e865b385c041840d082a0cb430386951b95181e19686410c7a1a8c38496af24fa181a196c013039e1dd43b9832c8d1f004c0e787750ee6103420d8eef065b0cb44ac86250cde1a3c16d86a28d1f1a3c799432d8c320cb23f2cdff28ce385c0418415081a11b43c8870b15511e6e1ea965c8717073c3cd8e1f1c720e2c6c5479b9b520e241c68d928eaf18f436246d58cde0b44a9046c58e161b42325cd9f2622345a253c24518a90dbe02e879a850b1dcc7d94117850a36f2041c11706de011caad8082872f17141ca4249839e37747038dff1b5a348a041c11706de011c32588090492020c166932b0fca02f2124c0470b6a1054a868a2d0171020e3258249022e2664253841f082a0e5c18e833b06721b4c08385151016183c1828eed1d723964317870101050e5e124811706de266433e88090c96011c2538775072e1b1458987570da619cc31786eb0dda1b541828d752616396236ac62f1706562c46387ef1e064c2c6f043978c96202408b836f008e129c2da85190a361b4c08383970daa202ea918b829013264c1b7467d856e0a7c72b464b86de16d496f8249022e0dbc3258809059a19f402381cf1a3216d428d85af02a2144233ec64b0cf9202602380bd03f619f2402c94512960d0c4a3464b808e1dcc2da85b90c96516c05e81fb10122014589945724b215d2404c5b50b7250ac2ba8d5e8c972664253841f082a0a74166864b1da23bb472b83050dfe1d5c28a870f1de20cec78547579da23bb437f8635060a395c6b9832100c6051c1b5880b10124a9c3e393b704c1192e166864b1c9e136472987fb270222d4732464b93320b3414e8047094e1dd420f8415100a0ce458986730dd61bb442e864b064235ac26c8d6f0ff64e046c087571af9192e00987750ee625dc312864b11b235ac6be84d91ade1fec3ab8d8091b335b4400880d06d6051c977485d860a380a402c41f082a145419d86c58f9a0e5e2da841502a220121b7c117094e092470b81cf06de1b1446c885d20be447c7178ceb1c4e053c1cb485d839e260c6e082b717aa0b7c4cb888b11124a9c974885d000200bca088cfa932f0adc4cb8ed31d5e1bf432b8a24932f0adc380846f144a1cfc7648ec493073b447768d051d6e053c31a82b512cf131451d48d9894e1dd432386d10e0e5aba362c4a7039e1dd436286470a0e1b44376870711b2417c7178ceb1c4e349c71a82c3223923661818d411a76337c69b8835829e3692362c1cf0c1e1ff40a786c51c623bb475c87011b491b163fe814f039e0c1437f8e2f1c4e0e5e02f905886df045c1248e17039e0e5c1b787fd0d8a38bc1828eec8ffb073c67583051a0d1b1670b8249022e0e5c1b78e030c1e13741618701039e18a418286c505be386c604930b0e1e14546ae46c5839e094c62e864b1c721d5c7648e3c8c1f183c769436f893a073c1b787fd20be33fc15b802f0d8a21723fec36f072e129c673870109ba053c6228a45274a1c3a1b7c397039e38bc7688eed1a0a1bfc31a814f056a00bc13087f7101a21441b784652dbe14c23e6c5af0a211b560e787cd0daa38c23e6c3050606350a362c7f324461b14727825318ba192c46c46c580ba369a1cbc4a7039e1dd43b986470a0e1b4437687070d8a0b7c1cb87cd20be33fc69d8ed71c9e05241918eb28f9b107c20a833b0ffa0aac3e647fd839e33bc70d8e5d28fa34aa3e6c1cf0cb21f343fe8ceb1c6a349c26e832300564bf23fec62f0606259c66f47cd97aa2f3426e83231a150e5e0e78e2f1da234146a08ef11cae0e5c0a783030ff9129e0e7841f081a0c4428384a68c4f1c1cb374117849237fc5548e17039e20d482f8e93056e045c76b86530dee18741428773255e4b3476c41179d26073c82f87750e0e045c67f84d713060be4b37964b063a3b646c8883324461f34313498389ae073c477905e91b33b64313c7570c4d045e6db841511b2045c30895d924ce145417c828511dd20d65548e170b5e1c046f584cf106a260c38389eb0a1a045e4c9841f082a236408b934f0672) (ReplayFast.packedGroup 6 0x37c66aa84729ab30c146ac4d558b9a095412b8d5508463554236825104a6579c10886110022008c3118ddb060a25949078099266e35743998deb9ab240326aac43f1aaa11ac21d82530c4609446f5891d2cc609441298d6b133537ae23596c5087e10ec212891f12d6234c2e2815d248e370606988bb0f6208824cdcdc1133534de09283388b9b015c9258d370b9934ee12982511a753506267910c9a77448415590f68b9b10ec2e6829d0c321844129825504a24b9c34e8d3b12f63504832870506860cec4c74d4192f6094412992e700220954011829f06060d0c83d8faf131e1c143124d3b8c22188c399872f0eff094c128907d053e41a22e6c43f0876184431182510efe34ec48f896b12ca1ccc39785cc9a7710fc21d86110022008c3118d3b08d64cdc6a087331be134ee30f8253002209543118251003e2fc40608d3b2cc61d5c0828151211a419483d90dd06723f5c1c48321131d350621f843b0022008c23582d9266e37ac470897b0166268c669861f0c2209440698d410da205643898515060650a482f45cd8b9a41a26f5c6110c461ccc128935e8eff10fc21d84650c22094c00880230c4609443bf82db05be026423593370e6637c466993ad11c237ac4654df184a24d7c4954deb8c3e18441298251211205f4800900900ba1b4438286ed2192402a3bfc43f08761094469891f12d617146f587e7117a1cbc3bf4deb8b8a4eb41104d3780ae492c69b843f1aab004400f813b020a3c3204cc25304a2026269bcdf11a6d34ee30f8dea9a6f10fc21d8d3b0022007c09d81051a6e35526f8c43f0022007c09d81051be22fc42358fbb029a43126f8c43f0022007c09d81050876187c16c8deb81821d5c31182511f6a42348328d412cc625ec1c490dc9bcb004400c801f0422041402a4de184aa095c21e8efb1f56108a6eec72f135d372e39789ac9b8f1cbc4704dc1856a0a7c7b04dbd8b8e4d826ddc43d0d9a3bea6dbc17d126936ce95b94c520f20a8c8314d81a0da42541c38d809b5f0f346c94dad86ba0da44c64da98d7a24826d3c0af2d89364e354966c932f1f8490d89969b171754ab686a9118536061c481309afb067cb204d79886259a23c5c3230f1535d67d683891f6135ce35e89ae9adf0b6439c4d6b8e5e269a6aec72f12f535664bd88fb02fa24826aac96b0c22188c399872f1f6d351e397896a9a871af448c4d41860e0c0c8324d3b86b2094c12a8363069a0d9c4bf8977131a1174aa64d3792ca036448f4d2f8152099c16d4d2ba48621ca693cf231235348ea0f88709a3b0b7448e89649a2f504c11a4d158bbe260a687c42b1186231c3f087ef2d120882686c1a70b024402685c12727cd34162308125047d34067de851d19ff067c369829099f7164c9a24cf78b424342679c5e10952146a678c5810bd533be21f85c91eb233ac1154ceda41227ca675d211177e35a2673c5d313c1338e25486c299bf113c6a34c6590e2484c73547dd885636ea0f3c1e70fba119a62ec1291d51314690b9200988b113c604c4272c112c961f3842d16492fb6057820697ab1344325409f8156027c0134bcf85524e2a5e6c03109a20174b064bbf819601240094b83a43a10141164b1385da33c49324aa980b2343253bcd6d264253e2522c6ad0ce60e2a045c0590056022a51dd0c31fba05147a14a2d972a338c4b849898bb226224f5c7df1166265a4c9c5c5072a264c1364999892a03fc286499792e251444c9c0d30d6a36524c4c45b242e484c7818789020e1b4c98749838b8e17e246cc4c529e9004e009921e916b004c628489580263b2a178c01305e11006009840090f3004c879485d80265aea405c0132d55202600990f48fdb004c3f642eb80260baa373c0130dcd155600985548ffb004c73747fb8026502a3e6c01329251a4e00993aa8cab004c44a412b802604aa312c0131311183e00996368c0f004c68a45b58026574a2d7c0132bb5148600995628843004c72443fd80264ce21c5c0130c49009e0098026851313446c842778cb2017415c802f04ee0a241c583db01210e2e31792a50f6d09de02e862f057200bc3ff8803254e1eec13183e3012103563c780d4841305149834117ac0e5372041c66500d6394471f8a2480d3020c104860f00d2045c3fd8277050a1ff41c584cf1aa90e2e142887884ef045c3fd8dc6822f370433f811727021dcc6e393230e99090e2e085d10a0617ac1fe869280d301a4104867f0106073c16e82430106082403486070b6a10546f08de5243a09dc5b888c708b617643f794a1046909de041820900d2181c12185b5082a37846f2921d25c634fc5b842438106082403486070cfe073c12182e1020e183c2da84151bc2379497182391c222dc4b1c93ed033909262e08e048487020c10480690c0e183c33f81cf0ee610342d7841b00da0b749fa83a317da0e2c9c087330c8a142a034c80b04ee202c42e8e170106082430788090cfe108420a807100d207c445a87cd0492090c290406980e2202c42e8e170106082430788090caa0a4c14e87cd039e37c46ee8e071bea36bc317806915e11f3620a85b500e2217470b80830412183c40484210a361f340a882428f9b385c3ba885d1d3a1c1c3e6465590121dd42da85af0caa3a74383851b13d6144232acd791012260c14e89930caa265c37b88d91116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2486386894686531d0c19449178ba6339c29487b2921f11746f0490386d20d544ca48ff8042031a47ed5d506c60d644bf48fb8b224b2211dc13b047523e61f383df11fd23d60f983f8903707bc0fd8574874b0e944d04307887a0a74129895d08ba3bec6f08bbd060d1cce21c83d308cd0e964d389351ad60f7c215844f0e65065640d88f5032a0e9247bc3e707ae240a0cac6110022008c3118251032a4c321d2c81b074a24d247ac935089e0f2c4c9481b99f6206a470c6a90fd5232e4b5896504af110412b48ad86d2232a1e7c99710550e966b583cf026108ee11d96d284af095c12883a51a660e8a40dc6230c321d2c49a844f1326113c12883d7137e1d04aa58d8b118625f43f0906b060625c2409c5c726752016414921724261c323c5c6e516251dfe2e0842d07be353c9344771a4f238b23b7c5910bf51d5e1818e088e675804233470d9e065934ac546d191f625f49aa89468d8b174c2e18467072a20a40699217046e041c0ab469d8ba619f62c685b68c3f094c12a84611a6d1876213842912f517362e88788879f243c6db89a68477094c12a954c838b119c456876e81b303646d688d706be23c206cc8e513ba0d844bf40998c46036430c874d079e026422e845f088e094c00c80230b9a0fac1f681c5100a176430e896911f21d0c0d2904706420c8c11d461d84a609443a1861d11fa0694821829f208d1876129834304fe23ec0d290468b9b094406c84052d3602621e7c09901b2101412b825112fa0f3c4b683eb26a50f3e22e83431321026606c845d01320f3c4be8991068625b21e7c6110c461ccc06c86190e9a02646b5845d08be09441e78977131e25a412d874322490f3e30886230e660f3c4a2896512d608342ec84370b990f3e129827f0e86453a04cc0d908ba187c4c8899f12fa0f3c6b586190c22094c31182510e6619f42348bf12d8a0264a71869b0166187204ccbf10cfa09443c689c50b4e1c2c459869d242e0f8c75d89030132238a34ed103060a45e233ec43704a609448a88e030646365c3bc461f9ad6036422e86190c22188c3a687330c3e263c1e8874322f611a48ff461f8c22188c30f87331ad6036431186190e9a094c3a191ff12ae11a43848bf08c3f35ac06c845d0c3e186430886230dd61d34399861f0c221b4433e8977133a1af46f4467d84a61d0c4ab45a78b82423a1e7cd6b01b2117422f8447128e253c4a8894b06e60ba421b834711a2026447b83cf0cfa1d0c2d3467d886e204c1c9817d2aea246a2d3d2131032207c1e185a70f15187606c84470c3a25f41a388e28c3b19f41a3861d12f519f610688e111ae232c3a1881a8c3b1c3447d4099815e02622e6c2e915150366308862301b210342e687330cfa1a74239878f0dda35ac03484b70c3e094c1288e391cc20c0c1828d4b1df21d5c2838ef31d46196430e469d81b21034239867d0b9a184406c861f0f1a1b4434e86110c461ccc6b58ef88d3b1844311873304a21af46ee83051c7119f62e686110c460364399861f1aba3c1c33e878d0da2263477c86ff1db119f62e6897b131617042e892691166484ca85897c8b9b483c2e6897301b2188c30c874d0c221a7412982510cfa39a414f8e408cfb187c308825304aa094438486c5067619f471a8e1b1c7a0c8c3a189908cfb094c14f8e651cb21d0c182897c8b9b19f42e680d88cfb0fac5f845cd92e60c1e129825125ea19f471740d98c22188c2e6899b01b20c1c47a843b087e11ac48b87330ee235ac49082d90efe3812490c6b50e2a350c8118d7302fa36a44a049179336036447a843f087611ac18385cd07e235ac30886230e661ad430c801104a2007c6aa810501621a8438a86bd12ea26bc12d8d3a91eb0c1c2e6825504ae108c12883051bb50c1e06c82550032008c12b830707da10ec47d897d0846084c4a381c51a350c1e06c899b0c22094c00882550032188c12b8307084601546f2873302a20ce4aee8d5d1cbe0c846bd43078c22188c21f846b0e6635743b8830712ca0fc46f547718022008c0fa8192860f094c1288dee81b3266c2e686b50c321844008801f08da10fc06c8771060e1a6c6ac869c860f10ec4bd843f060e24823b8c25304a23472183d39d1316491c45992132ad225f206cc46d0876094c12a862304a2036448e80c12cc60c1c384833b0ee20d0c4c7477184b609441f0872f22050c1e1288253123a0a7430c86110d3903664cd85cd0c22188c1288425087610fc06080d9123e25ac2e287331a8e491c6e08d5481b31af43118bf12cc6036430c86110022094400f8ddd0d363554059810481b3188c5f896630cfe094c008825504a2007c34c939d0e120cec06c892b127e24c439785890b8235548478105117202bc3d7877111e903662e280d9135a268c2c485d1060e17ac93d897081b30044128801f122e369c0828d551b8e03646ba49178022008c0c98df11b96245c1f1817d202537c61288df50ba2082c47e82e91516240a6acc0b309e604142874d55860e0c147df499b8b9a35546f880c1087e10ec6ac8dff1335381601180110326094448f896b11f237d60be8df493371844129862304a21ccc4cd89651c070c148934dff84a609446ae8d47060a3d4c15490fa9ab3184400880230c46094404c93370e6635646ae830520d9356612891271ab2408a6fac3051ffd) (ReplayFast.packedGroup 6 0xdbc7ee832115521edc3da92a72446121414390df0bfe141ca468fb886df00d485a851521860dbc8714833806a42d427286410cda017414f88331fba145486190e3029e136c9c590cf1006360c38d87bb201e370c81848339066433c26d90c29067050c01a90b509ca1904336802f053e360c38d900f2062370c0e987b71c764a9c87193b1090a1c1486f438989a2430a01ac03507123d0c26290c2871300d41c48795a14a12e48614389806a12dca338388806b1e5401a8f428f2b430c01783ad829e34c21c4d0d90c5e0e241d68f43005e36ac86143ad871200d601a90c28713436426190c2806b0a7c01a8cdd21b1097e54d8df8806b0a7ca278fdd00da00d47dc81a302a21fcc4198d91214a13cc283911721be0b6431a8485060a424c01c825f201e0e24a5d90e6806b0a7c87790e31c4a4294279942d006a19a424294b921be439c38294ac83d31c043ca401b853e22b400d806f017602e416c81e91146424a00dd0b5053e006c16c83ad219e23462bb85471809006e818829f003522b614f8073245602e416c9093115a40c41db8a6311a2438c28a90c3028e3f72468d0c3119b0a7c87790b506de3d0c03986f90cbe04ec0a68fb90082225c852910f21b213b491580b905b2424c456903129061ffc465d27f1b2122b60f488a3a88e403a44bc07304b209f4a2684e721b202ec05c862f110a0b740f7806720610dbe0a7836f112b4c8430848918dee194c129814f09ba56a4448868b216a016c44790310f762efc049900f03a207847e48567219d205632986f5053a133ca30888b24fe18b46a08d91000200c48358f430592221483f452b8eca424a24fc6f50ca6133c31684890d4e20cc41b92e9112e214424f86dd0a5611642e089608c971da4849436d8c960db47dc8bbf201d202e27784f5214a3d0c319803100be053cb06480587c61cbca82826c8f2b0adc6cc478b889e1744b394733862a1c0e9ca850e8da30f7c01146b18eb20cc230fc42b105220ac90b87e12402075c10f45578baa155a30ec5cb1331124601d84908c2f017487c461180ba2f3a28bc2cd17d1106626192aa874b073c7184399839e38f219dc3d110290ca6a7b90fe8617110c44a42f18ffa0bc2183c4192bc109b6217929484af073c18542558572320211dc1cf073106562f0965483273194a93410385da3a32011ce4b0bd5006607d9490802300640088023087a0954128831102060954128843d0622034c77d86b519a624944a788cd1b760d544a040238032095412880231df60c549058445074a034c49a80998b8a59ec4b84023802200644e886cd004602644ce890311b902661a8835311e1008e128825501b2253c49a8441074a008c1a986d1138d008e128825501b224d436889908023006400880230132064c129825504a206545898efb062a101422280d3067224bc4b887df026e145c28a8b0512a5065647286cd0d6a094c12a825113ba0d9c4b7819506221014222833b125e1b4c3549451114622ec3d88971029a1c0c33f82df016a24fa0cac0d30206334c4974099863a026400c419384a2095406c861f125e254c12982510d52230c3f5870c8047004400c825504a2008c0c98907032a1f9c45e94510d6a482ca4089a0832b171412a825112e236fc069923f1341064e18e809984a60954128895d121e10f408888cf00d20c4425b85070a2a0c1c1298251013228ac70d88ef1c8d026671388ef1d1d008e00c825304aa0944011845d087a04441888253026e040c69340238022006412a8251065224ba008c01904aa094404c861100220f2c12b88f88023185c0088405088e3bec35a826c8023185c10c823b08ca094c12a825106761b942e280110d6a514445d87b112e2034c1888441074a36fc45689188023095410c8465032a00440118251062a482c0698193074a25c43f388bd24521c9c3ca935e8c2f09541288611865224d211dc25504a2036449a88f70856094422786168133006412982510132184430f823b089e18741e58da7128a232c47086b10e19187621582510c2f119c354882a8477094412a80d90c3e094c48f891b1b4e0fbc1e5892b084e08ea308c09904a2185c30e8935085618441e58d9311c60da44e346118c32184412982510e660da4a7188d28e671864308825304a2538c4ba46d1885636ba30ec25304a21b343c5461784aa0944194c44502060c4204cc25506ca0d8c19488f1085a026494988d08653095412880d9065210ac49a432984a2095406c861f0132246c22786a910561ccc4a840d9888a252204cc36504a6094406c823b080a0f2c1e982a705663bec48e89c70e1643ea00cc09912fe00644b288fd0696235c4bb809912fe259430f842d128e094c1f2823b900a57a206cc25304aa0cec19c86d30c2d00664ab8969003225f200fcd451e05006606c809907ea006404c897f2da625dc30c82530c461b443a6874320fe0c840938fdc803302644bf86190022095400c8623003e1b443a6874308c23844875880b032a1e4a06cc09912fe0fbc4be861d12f648b4414921301b202644bf922d1052484c90b83730892255c11d832912ed08ee129861f1241036604c897f11ae5b4c06c823b08c255644a349698c32188c3a6963112f9255e04c897f07ae25f24a7c25504a203ec188494b806a4b3c130493f8d06272a498d4570a35)) (q (ReplayFast.packedGroup 6 0x132c1d690c280a7001486c80db00a6438a06dc0db21be001486c803920d600d47ee900f206e0b1c84988d70586132c32b92711dd1036e01c906b006a3f7400290d901b6438c81b82c721260c0e3b28293a1d621ec87340db800a4364029c2c3201e00b401c906b218613740a795a9216a49f416390930ed23a148674039806a3f7400290d9201e00e4029829321be036c44592a71aa2141c7dc40dba1b20c0c7a190d9056e078428a80da85273d0c008907f21b20adc01c86fd090a4a9c44581e1144a194ca7490e283c313748614053a1b218bc02987f7254e224c44581e121be1bf41828293060742d4159c46f21850a4e86f8515279e438a0f0c2b70c5e191c8618df90af242d2029c2b7114500d600290d900a641ac31782b7006a07847a184e7216a430c20c938d1bf1078601a84b700a641ac00290d900b2050c70c82931065036e87186530dee289201ac05320d6004483f800521b20adc807803901b60c7419290e303c2437c37e8485254e222c01a8f4302860a4a01ac00521b24c648498035216a50fc00d40358cae289426380348527001486c805320d60adc8078039090a1fe43dd86fd002241fc5548dc31b4a137c81890b51ae2433a0f0c05320d6001486c82b70c5e141c4568fb881b7036c7a1814303c2437c2838fb91e0a097638090c283c30adc37e8485060a4b6206dc01120fe0adc02381e11f72141c06d90df216a1bf424283050fee50fc40690e706d604ec995852a83c30adc31788ac81b70adc28390df090a1fcc97480da80a7001486c900f00a60004019802d1f723d0c0f08107059201c493e8a3d277a42d486f867521c63594149889f096e3742029c107000a43640298f4304ba0b24038927d277a42d433a806521c60a4c25b94111216210c7dc889b147a359486f429385924bb4377815884bb014c7a1800521b2078683f8d6d100621146b090b501b7106486140538c9e014c00290d9201e050c161806303be074c849903101b641fc6b688030f7658ac86540db858e530403d8293277a42d418e86510996374a031c2c314ee41fca5e8063216a49f427182c70117192c8674063a97a12dc16194f90f6a4ba402c9410800b403c0028fdd03c242d4031907f00220e1c8354063a89a3d0c0a1802d00b218141c3804d20d63ee415a8303018a022c08a831d1b8a0b3c84980631b6a1fd4a7c408b818a00b43e487cb0f824a9c3dc80db04ba05f404541e1a18600147ee80650c82403c0a383b90cd2197c0f082b320fe00446ea906a856719041b741e1a01e00147ee8065028e197c1dc86691e86056c01684c51a6241fc0f0863521260afc0318ee9041228143db85ff03fa4a9c1594635859e52920f0c00502b63d0c7ee8147201e433c0f08635140a41ac6f181fe8cbf127425b84f309de3d0c867802d1a62078483f808d0f6e1ed495392e9094612842ff8547056701ec95992ad212641ac1599488877300147f6436f85a2525a104c4c504110016807800500ea01b403c807720623d0c85a907f002241ac01682a91dca0ee2002c00520d60dbc1dcc3b9219d133699a909286df0014835838706de42d21c3c4e529790dbe002906b06de3d0c956907f0552403c0f0802d00ba13249cd436f89e652f2002d0c3201e004483f80390c820dbc86784ef27a63d0c15a814f2c320b3c8498063070e4f640268fb9060609743fb87f90f861eec002436fa01e004483f836f099a18d47a182d1008e02ea31ac57d01020ad40a784db03c228cc50282cf040d13362be900f06de00e425b84f309ca3d0c85a82b5029e078402f88d92b52301c3db90e321be4a9c81b83350e0a0b3c2f8909313fa282c1a48db486df04ec9e98f4302ba0ad402685070c0a437c85a8635060a259a031c1e503be433c9cf900e806b433c9c0801b8eca439a008c035216a0dbc7a18011214a513486c90c30e02006c7ee851521c60c8c031813b02a23acc7dc4063802242941b78f43006a42d400d8fdd0a2a438c861944d21b2011c273807304b209f468c889709b2433a00dc36f1e8600d485a8011214a513486c90c30e020a7c1908d6d1e0a051c4008fb9101a141c1b5830521bd004686180111fba00d485a88a500223f741b78f43006a42d414f865f0df2018c7128fb90082054488790d909da006a031c6f900c600447ee8035216a0dbc7a1829f1c1e384425b84cf099a4364867866d28d21c6c2ad903127f6019c7f483050606437c2848fb880c718ec01e836f1e8600d485a829f1c1e3844861814d1f72018c242832b21be0d8428488dd21c6197c4668d41099a4364867856128d123760088fdd006a235e28a90b480c700447ee8035216a1fcc9118063114b14548714063a18600447ee836f1e8600d485a829f119a4e2c2668067219e229481840118022051c861401186de3d0c46b8fb90082018c1908035216a01cc14f90c31aa6436433684ed11ba238419587f30fee1f1c40687e506d6030c37686ff21be004431e94ad148a316c01348e1806a42d41b78f4309da19b4182961f21bd237601a90b506de3d0c27680730cda041c60c48d78c760a7c456c303027e03144a5436f86de429431d829f2186053c5e6436f80ba00d485a829f06de4364456938b1ada438c469c5151fb922b601787ff254e228e6a8848510673ee428390de86df00bc02e829f1066) (q (ReplayFast.packedGroup 6 0x2ef435090df1016430a027d0cf26da42d400d93d520fd00e600d907f00ba00148528031055a013c01c88030f7621147108091219e0764818936d00f5013e0028389214900e600d907f000a4294018808b1fba00e471990308073006c83f805d055a001485280310116020401c90b51476023c3da87c721863f74015906b26da01f4867804f201e045c2ff886c809f094400d907f009e05a401380c306421f92045c039216a006c83f85150c22438a01cc02b20d6094400d907f055a017400290a5006221946c69031063a022c42387bd00720244047900f03a204ec0278169011a1954aa3408d82863f72045c01b01b501ee99690b48057022c00dc005214a00ac1688f4307120014852802b05a23d0c01882cf21260b2c835829d00f61edc953875d065652ac86f82f90036439a03dc07b201e0014852802b05a23d0c01882cf21260b2c835829d04a62aa44588fdd20622efc7128fb880f70014852802b05a23d0c1679093059641ac861808d09a2095201cc4bf1dd100aea2c8f43000a4294015900f21861344046807b21260954835803900ee4ab201cd0c328b2023403d90931e860afc015900f000a4294268825520d600e40ad89fb1bc607f2046d0c3029e3d0a03dd4591e864acc818805b000a429426880390056403c01d808d0f6e49fc6c490e700f63ee47ea828920d501ee00290a51b3e58548354039a8b23d0c015900f03be074c84992b3206100ae337802b2a423d0a015d0c3000a4294040803109a200ac818805b007241aca5892ad299e424c03b90e703b228ec31b83ff011900e615a90c3005640c402d866f0072001485284d10062051404787b724fe0a22015d0c30cde094c00290a502d24acc03d829721264ab418e82bf20d600ac85a936d219e079406e8fdd177e284c7dc40dd800a4294268803100b205145ea80911f721ed402487c727de009a015c07b255a41ac9599093057e05a400290a521861344018808104a6127402f8bd506da3ee47ee8a3b009200ac04784f90f6e07b434040399dc23f72015d0c3028a041c00290a509a202040ad8a32803733d4875400580363d0c01c90d9000a4f4c83f40058056001401c90d9273e433c00d8f4309e603748d085470aee40c4008906b2962424c153911481bb00e486c801b1e86014e16b80628073014c835801b1e8600e486184f1219e12dc01590b50cae001406e888925d20c3420c90311fba004483f8253177e07a47dc40dd80a641ac861802b08de42d2029c03900363d0c002805321ce33841d094cf240e02d40cb40538072006c7a184f106d500ae00d8f43289a139c01c90d88037006c86c805320d600ac1c390b48057001400d90d900a641aca58909300a205248188de320fe0ab402e824b273e433c0f2825102ea383423d84c903c23f745df80131f72030c01594e50f420cb4a7f87b70f6a150c3e0922327460ed41d781672186052c06e80df086a0ba420141e180a641ac00d90d9000a05248188de320fe4e7c86784c92962424c15681e51b42050ca7688028293001400d90d9273e433c029906b2962424c0f28081033e08140a490b50aee151c440907f05960afc5564149800a006c86c939f00a641aca5890cf21261394a5d81158ece439a029c00500364364320805100a652dc85a4053856a001400d90d9273e433c264805f093a00bc02990310a8e076c4414053802241fc1298005003643649cf90cf0992017c017808100a205a4959807b2126009c6ce80c30f6e1ed43dc87c1254e1f1c42890c300a63f7451d8209022a14bc2ff834904c1014e1298bbf1f723c44a59401b803641fc02990b5007212dc04080050926430c0f0906b02920aec03b807b21263f7451d903108324c1452d41e180a642d43808834803700e400d87b910a212dc86187010791006e00d8063802241aa00dc01b056200e425b80050c9e0e6c30b8fb91c9a430c0e894f4803700e425b90930cfe020400281e11f72006c0158039096e014c85a805f1c3241ac0a4807700f63f7481881d900c5078601c84b7000a09dc02981e084ef19fc0409093003741fc171827720d6533c00d41e1a16a424c0f0814900f60c120f0d0b5212607848718657058a19fc040906b05ca00bc81b8fdd0412430a0a4c2c300a642d432b8253007212dc002864f0576424c1638fb90056052498342c7a16a0b1c182d03103b20b0c32b8039096e141c86190df24e22362163c00500a205a401382c7219e07b41b742c7810200e433f857d09f9078616181e085770b1c75541e180be430c578911d0c5220ca029c03909c6433c00287690ec6424ca9590e680730014a5d90e70eca00e48498053000a52ec873862b00a20aec0f0801120fe0b347a1802f2ab6437c24286fd060a1fdc953889311161b04301868a86df352495f41e18576022c16681e11e850aee15d8f4303c2014c601436b8ec6433a15dc0050a2e022e008907e80a7001414e80532126022c83582bd054a3d0c28b907e8117193c7554053857600e6a5e906a806b0a7416084cc800b00e4835864f006a4bdc00290d9006a433c01c906b011611d402940dba65a41fa045c08b21b1014e3b190e6806b00e483580351fba00148078f43005a014c06d90b507763d0c83f805d21b20b0c861814f011e1ed491192ff1149036e7a1805320fe001486c900f005a) (ReplayFast.packedGroup 6 0x3a54a6a433d80f22302199c2c31fc60342196c5c12a3e55a2195c37f0e5e1cd48484321889e10b47ab85c108ce1d843b3951906610c3e2f285cb04120c3c20a840d033a004c115430f84223bac2de430d8d9a49ba185c0fb27f90c1629495c286073254577817d16b10bc60a894d682870adc131404f8286013a175c143177d027e0a1809e85a3050c52242cb828633aa164c14319dd0b1e0a18ebc8587050c5f542bf82863a1a009c14300250aee0a188b48567050c4ac42a182860bc214bc1430e390a4e0a1871e8513050c43c427782862172130c1431011097e0a187ec84bb050c175425782861b9a12ac1430aa9094e0a187fc84a3050c3fd424b82861f32112c1430d2508260a186548257050c09541ed828616d20f4c1430b5d07960a1852083c3050c30341a382860e2a013c143004d059e2e380f92aba36520a4c6b50c01050e30c86230e9a00043a189b6822f1d1400041158886237a06fc0f90b9617940938b8281bb03e492f40db854244cc88282a31edd030e1f08ffc811b174403d408b8da6553a03dc5292531018e3a1800080b3485c67340538e82000201cd5191cd500d612d906880570a3419e401b8e82552c2c3929a80231d64000400580c203143d140018036436400290a50002133c861400180f600047a18005214a00c4008888f0f762aa47ee888b24fe00ac83f80350036436431690c309f6279c28a8fb91122438a01bc7e90339004600d90d904ba00dc86f8011219e01ec00d90d9000a4294a0290e300023d0c018862d0d16195c85a90c3029e00e404787b70f7249fc42889e71f7214cc2f38a210606424c0fc900f1b12439c02988cb20d500e602c88d2806f01ec00d90d9000a4294a0290e300023d0c31686fd0d16195c85a90c317be234a008c01b000a000401a857d09fd0006861800121be00dc83f801120d60114128801b21b2196403d8005214a1c0435780391aa63ee485a8fdd02a2032c13d830f00e64d64284830a8003006c86c803720fe196403d8005214a18b437e868b2616222c4448fdd24fe068c85a90c325a2000444288a4806f01ec00290a500e200dc328806321be197483582c92779018e00d90d9006a00dc32b90b509d6433c32990e3003643643b18292806f006c86c825d006e01ec00290a500364364316910c806f006c86c8005214a00dc01d803d1f72403c83582c9299e28f487390df00c614aa03dc08b00f63d0a045c01b0586436203dc01b21b201ec04590df018641fc038808d21c60a7400d90d91c1e28f4324804529f63ee413c93bd058219ec84990b504ae242c75683331fb9030e00d82ab21b1023600d90d905860aac1608f4320fe50bc849408b8036436416182ab056e0b047a1907f20d6424c031c47521ce00d400d90d9285e438c03190b509d60daa031d0c300364364002849f2149014e1ce827a806b00d47a18005214a006c86c8031091e222c3db8005214a00d47a180310036436431682c3280a2aa48718fdd0a2a022c85a4035800a429400d90d90c5a018c85a803500a6222c045cdf92185014e00290a500a600ac83f807101164fd4807927f1b12439c03896a12779022e015907f00c642d400d90d9000a4294164906b1196222c159405380364364015907f219e014c166864a80a7433c02980350036436403188d128b6192a01ac01b21b200d403dc2b720d500d614e8063005641fc038801b21b2011416080352126433ca2d85470aee3332031c02b20fe01c400d90d900c601ec15b8035008a41aa03dc02b20fe49f4031802b20fe357c00d90d91c1e384416482cd20d6424c03d8fb921861c0404590e30a2a3f742b08147011a215c297408d800a429401e801b21b218b495392c304c6403c1bf81f7044a065a045c01b21b2001440a90a480f7001471290a480c7433c031802b20fe0b34849801b0ed24362031c02b24fa41fa029c01b21b200148528041008a3ee43ab906a809f010c8d0802702d615d2015c01b21b20aac01590b5218600e600d90d9000a4294316825e805700e40158fdc80730014852801b21b2354c861402b8036436432c8005214a18b428a90e3110a1bdc000910c8037006c83f80630056013c01c8f43000a4294321804528ea42d402990cf09ea022c807807b03f611d405e86a121ce01b43348d891fba40ec871407b80723d0c02990cf290e40c427a802b009e006c03d907e811700e47a18053219e521c81884f50056013c00d907f296201ee84983b7054e2fd2029c07b201e52c4029407b80723d0c0279475216a00ac00d907f000a4294996884124fe122a029d093009e533c08a402b8056013e01c8f430036014c83f402b896e00ac8358643009e51cc85a404f800a1e5201cc01b20fe001485280392126013c25f84d5216a433c008906b0c8657c2027c01b20fe0aa401c9093000a429400d907f009e023480780c320d60b5403d805d022e18cc04540c380ba18ec1518116811b00e4849801b20fe52c4031408b977a437a03dc01b20fe0aa4871804f0072424c00d907f00ba00ac83594b1201e2254a06404f803641fc031804f206200e4849801b20fe017400290a5006252c416a900f03a60aa404887b70f6a49fc9118d890c22439c8718fd5177a3ee424690de809f00e484990cf003641fc9b690b5009e00ac835864305aa0aa430890e30cd2)))) (q (q (ReplayFast.packedGroup 6 0x16a62e08df30d39161e3a18baa8ab317041c4455790e21a722aac555183a0d645f24555868e0d345ec4553970e0d1c5c9455198660d1c63045478b8e294a2a1c0ed04b914ae1f3802282931704124814914351486415832086df0dbc28bc6f3174d11de23b832088ff1f8423f44ff905221c445984670b6e1d9cb59447f823210e42e28b950442058401987be877f116c106921724260efc40f447d885a542c904922c87c359041f08f0288f717143ef88b3128651421ffc78d11190e8e53383798e9e018a1bbc44504ca396c1769249248206341f783a90746103c1bb83790c8a3c8c307862487c3046439780612902491c09888bb02c205fc3d881b512e21e7c3eb4157815e055a1c5c7592451046623d838b07fe174408c85c308fe11f4ae8820b1fd61fac46183e11aae257c266d58b091f58a4781447b88f604641ff847f08fa57444619569120911ee1ff85d10232170c23f847d041616347f5438b88f6123c1ff85d10232170c23f847d2ba2082c7f587eb11862554ac5838b1e061b4c4eb81072561123e1ff85d10232170c23f847d2ba2082c7f5882b1186133223dc47b07fe174408c85c308fe11f4ae8820b1fd620ac461848f099b10ac22783310ec2119a247c3ff0ba204642e1847f08fa574443985ed0416230c4d888e708aa123c29289d7061e273223dc3ff0ba2046423f847d2ba2230c2f28127146e111c3c486d30a3d11e62f281270a3d10663ac877a823304641ff44038b9608442f08cf30c3a16f408e81230a76009a199c5e3042233cc2de861d0a76082211fc45f0bc608fc10740ff81da03fc013411982320ccc1f0c57f13d90e2e23f847d041a544c22d83e0870f063410e9589058606fc04b81fe86670ccc2e885c1070e11fc23e838b13a61e4c1908e132b3d0e2e23f847d1aae257c1068811118655644dc433382321634488430f8f121b4c76a411f825a0c3a08cc119126e0ffc4f6838b122217042e8838708fe11f408f895f1aae0cca1c5c5c10ba211fc23e838b1fd655d42e085eb10ee212c23c847b1bce37dc6f684e311d6584c4f1438b9eae274a1c4cdf30bd50cce7f587931c2508fe175819c831314ec0e0818928e1047e2e984188233046449685d508fe11ec1c4411988060e1c2e5838b01f232ac1148185023227c4266895e823308b42028119047e06ec199825c8233047c08c802687170e2c2014419841a10621c5c8eb0716257c9038229130a0d744e9845f0495133610685cf083311f423f85c11fd51056230812b047d100e48884030352105420c89b0893b17043b89268882b069c0cf913112bd100e1ff847b08fe173c2a9927710ea16da1ffc38713e10f1e0399456877309fc1e3438988aa1d241c44387899a27b41dc838713c6257c22d83fe87730ee420a849c87730ee44e983870a2e100c2ea820b08fe11f42e284ff1022160c46185208807145c1059211033e171420145219cd6256a201c47f08fa175443084028a2f13344f644ff88fe11ec23e85d50e8221a2266c4cd11d6145c105847f08fa171429084ff12bd1486b0e849c8a2f24dc266849d2aea23aa266c49d070e171c4f184cd0a4e27dca948a53126e257c270c98913d513369a2838713c613344fb857d0b262444270884924361f8428b8937240e0d844c2451793ee278c3418911010e04ec2e28dbf172a25c4adb922928a226a40ba80d3130a1c9c35a8e73017e1a8c79e44cd8b8e12742ed8a42893b0ee44e9448d896602e21dcc48d093a0ee422783ff127a4d14266891307ce264a1dcc517089e4d142c9895f1312244421683b88a2f0e1c03485db0b8e145c23c847b04264d142de8b690ac227dc29c853b041217f484b849904a5145e37684650f2236f2246c521091a0f9c1ef8517120114862669340891b244424e858f085a172423c844f091a27b490385db130a17dc1ae88eb11be32ac221873513521cbc0ba81e7214643049cf84dd21ad145e889891082cf08a40b34509809a489a1f0c3e10a9634fa27fc5d9104627aa1ffc58307fd138623c847b010e1382272c74f000113362be8593083227b224fc04700e602e224ec38713c5125e0c2825e891f11fc23e85d52a2634e2246c5870831122e254931a8833113c1ff41178e9e045a1ffc47f08f60ffa1c4c8632a950e1e1c3847f08f60e242be8591089e27b41ffc7412a96175443143898832122c1ff8387071212344af89ed070e11942fd8791091e06f4488448f89521b0caef8fbd0a7214ec38494e704a6125c104448d889e082c23f847d0baa20443f143ff870e10641e783fe88330e2420c448b8712171420cc9372886257a1c3c9d30832122c2ef9211033e1714105847b0b8e559c47d857d13da155c2ea838710bd122e1c4895e88df1e34b1e44198712257c20ac2c9126d100e23f847b0e8215621ffc3e713e50f86106847f08fa16a43f8823487930e741ddc107046e1fbc463963f1da90ee61f393fe876b485c3f78829118e57a43b0956c87130e249a243af8e7632e21d6c0b102a90e862e388fa873b12a468043898afa16442cb838912260e2e2eb847f08f61d041c58550871316444f6857d0bae0e241c5d277118a39aa1c4c47f08f6069c2a94309861208ea156d1751f460ab48a6401fa42e484c00f438788fa11fc408436f887201fa1b6c3d707b60f44566436b885a) (q (ReplayFast.packedGroup 6 0x1faca0d943c882b176423e43cd86ee040c1b543778746180490385d686d7022c04a83a30c221d7430b8cc1085a0da41b18cdb1792304c2e0844d0ba60ddc64f8cb3079a0dac23386350045022e1d18757282e022a095c6310c89022e30085d719820d443668c790ba2113c21687930e22022c27f403788c20bb422286c1006e1054095921504b900de0db8185006d1d761ae836119911d5e1d182450c21185e30b8c3a8c231d5c3088c6a8eaf0d441aa8cc8805707843728135005656323a2c43104411c7e30694448e3b39dc33d80008e371d3c32c80008e2f10f4927402b805607821bcc37919491bbeace87850dcf1cbc64b46c1888a5452359c47d1755191632293ce8d5f03fc93a425f81d616b412f825d02e5181e5b08909178d11de2e086ed08ba0c7412285d10bda21c443987e1243611dc21d83ed0c0e39ec69e8b87082e507a303cb0b165224ec30c44778b82181c73d84768b6b0bb421e86cd061a0c4c08086e5035f50f46bb895c804b02540e883a3048a00942e98bc9170e39dc58540258b8216d42f686af10e6570c3f0921b24d2261c6198453004a06ac0d7852124991ac62e0860724b621cc2f685ef0ba64102303c5c116164a2c30346af96c601ec59446a9983a599c62b405998e61aa45ad911300b11aa65e0838b88b21704085838b19cd01662e086a924d20cb4459805917551aa65cf94a319091a4e3f08b1a8d17042c340d643047119ee3a18c328a87179411485cb023e4f9c2a18b828ceb486c354924704ca2e7a32fc9e1274e571a32ec2c51ec50e2e11c87eb2bf2486c1c546598e8636e232bc5d30f66339a32ac18d040104160828546812b0254329c37915bd193e1b483631825192e249850a812b021404a8bc1085a19263cd8cae8c5b05cc0134095848a02141d180950c5a0d7460e411992624c3a04ac085026e025408c464591260b2a04ac6cd0b8e144406996990c5a2ccc2e280948c5b0d441d14119810a0e8c08c861186d231ea2cdc79126c104661d183510109001608c80048a43046451640098232002220dc1190f4d0b2e08c884c82db0464427408595e602140b68cc084db50dc0e3416d826e09b40b689eb13122f020b6d2111ad2117c2ef85c70836034c165897119a61f9c35a88bd0a1648a4026872704124d640b6923d087a073c6c383ab0a41106e2ef85c70b8a365494086b528a222ec3d88dbf172a05d4194841b081a073c14283ab192d151e6ca955b250114860be8c9684db04dc13685470f1a17742fd85210dca595438985fd09d20cf2290cb0b0bb2116c2ee85c707462ccc75d87ef118e1e24369851f0bfa21bc00692811a3e53321eac361165109b61368b0b05934d545a5426d87462d8c12283551665021609b82c907aa54a409b83a30c22166c29092072a1e05d49a289890afa1f6c4599355010a30cc1368c9728a6302a308d20717920d845c3459b8746481c2cd861118f6188e1a38c4e8c2353cc639459b97922e4c1a48b868a434d5465943d585922ed49aa8ca4859304dc1648cc082931d0c652413799aa14841ea8149026e505c1d1835d06a25a6460e4137874617fc0a4813706ba0e8a09bc14907460f542cd8461026e184430bc369189d18462e082ed253a2e9a2cdc3a306d20e8c1a88c7a8293052466045578da65922290c14907460f542908ae906a20914563452182920e8c1ea85570b360914660835106c62f946228c5704ca1aa4290459b96a60d441228b328aaf166c12285570bad166e5a9835d1651052666a8149048a0f522abc5d10c1d05261ea83a30292170487695cb15bd05260a4878f0b1a38da0a4c149087e117c876859b1bf652fa23bd269185105262e88611029211dc2e085570fc221cc87685ea88ef1704303858d0f5905262e0847718e643b43668459087217442e085eb1436052443986d30fc21aa44b8826501a6143c9dd941c8c232d6c2e88611188d155e6848c9688ef1634ae58b4a84ab56e412a43d58aae0f5457c8bc7198e10b43cd8cb487ab155c1d185d107aa188c1b4861708ee2bea30bc6230aae0e8c30b86450dca0d743168abc8c8b0e8c2ab83d50c46174423b462d8f2640e223bc3a308ee18b434e44778b8211dc2f646359052484c358462d90e2485c0a38f028c47155c6604619823210dc22d85c10bda4ae443888732426486c69f908f0efa1c5c32d86310d7221fa1eacbb5153e18641ea836316e90f5622785c107aa481c58543d5885a35e45cf826517560f546c9461986ba2e1a30bc3a30c46186490385c10c2e31ac599862b9d8218a609f814d2d2d185e22d85c102160d4430b4623976a0d445c94619874618042eb46178d6657e2300c35d2d59175e60e83511875155e2ab8bc715f24d5465a45af818e599c64e45578c02174c1d185570b5e175c57d85c10a5201ec53a8abc8baf155c30085af276617042e983a30bae01ec66b45af8b5e2bca308d0ed2b8916be22e85af05da348c34e460f8b1a5712303d2691681181692d88728aaf2bcc1d185570c032a7c2e086008c072a7c58585c50c031634ae58baa8bff14a466b45578bfe485c2ab45ff9d764af463045d78ba2313c29485ed10e2485c95e8c328b6b2e1c03d8bc88b5f1bb45e085af26aa046421b85c108b626f42c695f91436140c124865b0e7a1ae435f93bf113240d22d7d3551865) (ReplayFast.packedGroup 6 0x40e438a86d306da5174069813f029a0c54789949b0a1e3fdc2798ea086db1f7c90985cc866b0bdc2e1882b0fc251744168827029a0bd2181c2450cb10bde90380110bc20c0c36682f705da1b947318ed50a32417481c920b09621a8416b80208607179c181879706da0c7425b8ed519e612a419a90b70c624202181c36906050db6b638f5686070d4459b42f786a22cc209ec5c316a1004600892070d9a0db417b8ed50dca33cc08385e70b821cd43c990e90c4604f4b1386350c0104f639a85e70f2643a43118cf3001a2ae40cd84a9216e15042be856f28be154c2d6813d19c50bde1b692070bce17043c990c506060bda1b6c0110d9a17842f382130c2212a476a86df0dc21e4c1b681bd0b2a22842bb85ad0b72192c14946118b82184417bc67529d60bda308c0110e6a4b4c2f387930c22188c3228cba8c2318447ab46458a4a4782308c58906a231c22f7c5e10afa289c3408cff095d15be2be84a92bfa174c22683bb1a010db61fa836d21290c0e29283028943065c345901086072d642eb8bba859f040457087328467485c90981eb9e0651bcac5412f838604ba0a5c197200e42e42928302827b07443b38763212a436c0f781eb07e60b3c7a29011053a420401694fe80231aa4008813d02961844513414b837a1654250413da40e004418d94eb027a19ec51385d30bd504f600894eb240e0c6c354824714e619d441588730bde148c52f8a5714e2112c62140118d520044878873521d2188c2ca836919a214948624091812204f425e8b2a827b42b426b8f368123425c84e84cb1e69004635485e1240e150487880110e6a04f42b9853b21a242dc874862302960244322414ba1e21cd490390e90c4604f486880110bc215cc29d86a90466066c0a581ff013a1a8c32742338b5a0404358850c827b43c409e414b81de089432c413d89524314292852919a104be10480ee802343c42e086a9037206fc0de90d10e6a43a43118011027a0f34077812f0cb104f686881011f761b1c0cf8589136a42540f78f45027a052c1198bba802315bc00846c7892a02ac27c46b3842a58ba358c04700a207fa250cce30a7212a42bb92592bbd024625b81d1053a02d47a2805f0942211c3de8091281a00a40cd90108d53179c1fa836d294d154e9a3851081df154c07780268d172854503817d14b91a0632e94ea8cf717044398675a43629b498a94d48667172c19946298ba6221a1b6c36d0c51197625485188cb30da41a88c768c9f1d8c86d464586c60da4607463586a22e42318c36314550db61b683e707be2b2a314c36d15b20f8c63f46238e5e323230bc3db17e51846536877f14b9181e2e885eb10fa20bcae5832114c118062e885eb10e2485c7818a268bff179c3c990d10b6b163450345b38d9e1b1c0d145538aa6009a2d7c65d055915562d095cf0ae649642d9451388b2144a2a9c3fd01a115462138bb6879b06fc1e640ebad1a12a4257408b81d6022a257c5770e7608e40838fbc88ef179c3c990c488df1044a7b83fc88cf165425743d5865a2ea21e6c1b9004d0de652e832d14c90dde28a870e8673117473e428da1da33520dad5250a15020e01e863b010503f600b84b4812b43b471b408b81fa009a004c1b50fb20022015d6590905009604a83a3004a00ac045828d273a0fc42a9428d87460254012802b01160a3422e855107e239f41ea874f00021c7402c428d8aaa16d40f0c3f12739022e3a780010cf60d740a4402b804a02541d1802b087a1d3c045845d2b2611bc000805906ce0daa045c025012a00ac3a783a301161e34a83837681171d3c000865906aa01663a18cb6805700941d1802b00b20d8c04581e1051a13845ba428d89c219d441584831755078658585d907990166015805916a6022c1468bb48117091402c402b80b20094045802b0129022e02c8025012a0e8c122808b06d22f249038b630b8a343caac8cb6811709140458bb503c22d4c146c28d11865564652428da436496c9238441191d078617686c103c21bbc00b828d2442089419c408b8c9e2ffc1b38cc880b30e8c3a7837900020d4432c4025812a0e8c045846700b211740128c4d06b230441f88e7d0b5e2d82012c3a3012a022c2338059004a17fc12285d108ee18040a386072b8a175c82046078d022c2a300cb290bae2e1a2ffc43f2b26154e3a780010cf60d64605402581160e8c04a846700b211742a883f11cfa17fc01245518aa22f641b08c128aa30d9c1ac8c4e80b30164626834718f1016602c86010aa2175c2a9460196520d1c59945518aaa117c90785510d522cca2a8c55508be483c1a38c29065a154202cc555087e493c02c45b58b6a31ec1b08c1c8b6b0d5431143d587aa2d8a233c08b012a0e8c903846716c216d463c82450c0d16d621e834d1822493c5e38ebb018e1fac9298c9c88cf481c04580950746119cac282450b6a561421e86b10a5205345b18099193d119e903808b012a0e8c2338bc10bae1a2c59945d78ba6170422d8a7912e2053409f95bc88cf1c5c3a78377800219641a6836b8e862fe2045c08b06d60e8c6608cd50b821744227837714f218a44b883cd88fa2d2a1bbc5d10d650dae04583a306d60ddc1e6846706ba2e1c62685d308fa30ca233c31d0dda331c4ea8c3b176a17442e0843706b2186422d8bff0a4a051c65e82370d32))) (q (ReplayFast.packedGroup 6 0x2ee008813f087a02ec1f58265241e104413883132d421c2cb1141af9436562c22840bb8e6a02ea09fc5c1035e004409f883f281e02b48408d57146a0aec254859507fa436c51382af056212bc17b909485771a8ca7590db0d0a0aea1fec1af07f904fe0d7940f027d0e2e85d82ab20e904fe0d780ad0bce16d451a838b0b42118c27a813e88c702b40d78a350bce16d41c585a1129a0ff63058ed4871741dc30382a9053e1a8c79d9061095253c40368f6a827f4b9ca78806d00de04fa186d5410d250b6e36b8620835f20fc0089507035d0b1e02d81d31c8906be008883f035e02b469284a08577572c53541af802220fc7f380ad035d0a869439414852f2874525935513f906be2e085b50ba203ae2f595cb144e21c400f8a4a8177481c056868b032e4c5480640ad802202b4a9d81af015a004421e82972cc202ec03695ed01d63f34499967e817733cc0d780ba852f02b499f42838dfa476a0d7c011035e02b4a8341af852e0044056829d035e12dc76a84a929d25984aa382830d9a4d5a141c56324b20004840903310d642da0d7c011015a10f40d786cd0e2a030416a8282852f00440569507002202b414b86cd0e2a35bc060429799e606be05685e7091a33da0b9c6ad0cd220f2075d2c1052d02b6008843d015a0bb40759585107e0c343668101062606bc05686e5107d05361f882e282233f4494740eb802202b42f39251048a11740a688cf05da05cc752843d084603ac23184a9022105ce0a6926f02020bb422e82151fa21892075c4231d4a03aa0a6c6cd0f1d04462f08111026a4a5c2bd872124b205344ae40eb8b4203aa088c5e1251e044437493d1279615ea0a6d297114e15ea075c5e101d6118c39094c70e9a12c42b940efa9e24b9a067c41702e60ff2056c0cf015a0044150883f029a01b407782f129e252420a6c011107e02b4150958f019e179c47f84a90d9a3b5438484fb09fa05342ca83f6854333cc067413f89520b6a077c5e1087a355c32e87071f99033e2f08011015a04fc067843d0bce1e3c47f80ef1e1a099c9a3800d00ee0aec292969905410aee4a6870b0e125a04437831485432f845b8838b162d03be2f38011015a04fc067878f11fe10f47868f3904ce03bc9a382a900ee41d2133c45f1aae0fdc23641b98c1a49820a5c6f7217d04fe05680bb8e7217847d3804125ba02ea077c5d10b8217b4439921b2b2e2f7432b8b6a819f57bc6ab80be815b033c008843d015a11b422f84110bc212a441f869919e62ae430082c70e0e1462067c011087a02b4236845f0822103c2f080cf107e03bc0368fcd268e1b2c383870b2482146425882a10a721cd439285650d4903be008843d015a11b422f80cf0bc23c349a3807700f2052c28c40cf802210f4056846d082220fc067826524161c1c95840cf802210f4056846d08221ce40dc883f019e103c09f809d01de4ac439a95950e1207dc352413f802210f4056846d08221ce40dc883f019e179c28e85a100e6178409f85390aa906e6133953e819f004421e80ad08da117c41f81b9001a2ae403a86cd019d06e600880ad107e10f42ff82bb037e06e407745ff88da117c97087388a3b02e41338041062a1c2c2ff94fd250e573a209ceb524810b6e2f0851d28724e3c2bd42bb9d2234bc943871882970b8c16d864327b5033e1fe82c6815b00441f885e70296168441f869908d210f420980ad0c22033c05082d305750a5e9a38310819f168425485e10d323c345108507119e1c3c36f86e1052e141429c80ce815b16840568f0d009a2882209c01107e2179c0a58cf30b410aee9a393170621052e008883f240e11a4008843d07d60fc40a58699057612a427e80a10d9a3f34679414b8b82052c209858d0a4a2b3c1968ada8c2317840ce81c104110aee21e85e3041e06740e08611041e3c3406582bb009a522a315c5770a724962308c0ad05a611bc0f680cb0621104e85c86110b1a2b142e884590825184639a90b90eb24302246c58d0919181e86382ab20ed16be3b985b3119d0ab615685af1ede0ac4899460180ee01b417145ff84ce0b722bac571239a1bdc8eb45718de61bf48e7456f83da15da289c26522564902246cac506aa2bda23bcf5b05563e2a075c4630bc24d8c07580690845118e2dc8ca708450c6676a8068829b10f423682e308224e54189413f99c6123436140eb994e15c42ba84b3252d004609f8a6d0ade5b7c00886e520710046b6f813f240e17040a690c50a4a174400885eb10e2484c0758ed50da6562c50d8459171d03ae6338b4f07162ec2008c0112dbe15bc70a813f088215f4b469693176603ac67981bf2a724d1c23183191d7e0db20a6c5c10ade1b3409f801108ee14942ff8ed5029a1b4cb498513143517feb468b668adf04fc53696df027e43142948cc48aa71acc112414d843a1104ae48241082248e4104413f829a15f4903813f0636181a279ccf3020e589a1b6c5e105420cd612984b10a310bde0f78f44829b0cd439d96df21a20bdc903813f002253ac254814d0bde0f2c0de82410512080219ad6df21a20bdc09f94eb095215dc0de85ee85ef04fc2ff414d942a33b4198413f8bce053409f86cd0f2659c209fc13f05ee170c315830386d22f120a6c13f05ee170c315842b066a0d449168b8c827f0c0c17b80110bce1e4c2e1844f0d9a) (q (ReplayFast.packedGroup 6 0x626a54911316a1035e3b180d70312587412a81151511095608a85368313035c3b1825515ce095429b85e70f2602540c484592d2617049c38a1b0da60824abf45378b8224e45a242558a6e2a3422f82548a6f117c12a8537142a16342f184590bce190c2e08a1b0da63b5428c85a1250e0c8c89d45378a6e009233ec7410b82377a321c4590ba214942e08a1b0bd61b4c4388ed52426542c5a3453788b21da42e0868a86eb174433e8871242626045af423f8b9651dc11f822c81af035c3b183752c3a2b9a1bac0d708b2170c23c86d3052d04ae2e895c50ba2170c2f588732436286c105843904921dec6cd812a81af035c0b1c0250afe170c32140d78022035c2b985c32b9630c206bc2e9086a15042e1820b0ba211641ee8a1b1bbe572c2f586d90e7a21c4439881f0fc2088410f80d702c61e941ba880f0a6e3faa1eec5d10b6a13341ee95c68f671494ae1462d81f656ac316401981f61b3446a80188f4f484c23d47a38d6a09223d0c58d151909961328018875b02bc01041bb8e8201620dbcfc3024e179468581b70376146c15f851f075a515a0f1c5c30ba2286cb2485cd03c63d720b1c20b02c6207a3b3c7671c591e7e2e7857f0b6d1e562e181dc8ecf1d9c43847818afe00923bbc0250ee338b43b4d3c510e11d9e9098e288ec717040ee47038afe3d5a327cd3914c918b607d86cd0e0600620fac0a303ea18b212ec71f0a7d0556ab0825d02a9100e2e58d84857b172c32742b18b96100a151c2a31ea2448415890f685470a8c15282bd1ec10a8e8a582a31f3d131e7c5968f098e3df203ec07d038d029e053809b004d1d86aa9917c8ebb05a49934391884e1d0c1c888bf2ad91d5e2f083cd0af50dde34c837709f51d36058815c8e7707f405795448e6759644f947258d660afa390c357068a2f9a19dc33b0f0d17be2f788c28dc7057437182be8c9f100c68942fd85fa207a201c0f9080623ca0f2c7412a2e55da0a9c74f26ba0002079c1e5024e03cc0518152824b0bb40924421815e193a07bc0f7088a089c0c286c108421c760a982ef04bb048c01341e5946e342c20881b7037609740f295608c9f342c09381b7037617c60f281528027004c102446187de17c2092cd0508c204940db81bb0c9e07940ab4719812e009a38bc187031e009a209c26507de104a177c2ef2ac1093e126824f103d1c461e88bca80731cbc21980388def29fc0d98a868de31d043a18ade8ddf1b5c27b42678dde099c57646ef86a60d2455b427184ca0fac9078cf90eee09c2371c1232b651b3e19e851e8d431d0455e466b8cd61d44350451384ca49042898d331d691b2e00f87de801355dc00446c79eaa2a42358d4492ad90026b208f031a7e0584087874300111aa6093815880571d0c01546a58df24352349d0db0e024312061c0c31545169656c83d9154d14860b08520835316042e884550e9206a42d285028cb317443ef87e10fce484c43988bd2b161bc42f641a99a7206a432c43898b1a0e22345c5cf19e106be0d78a4c812b179c04a4681882e10241d3467b8f4a05b233ac2652bf5197621382f68cb31d24ab5465580a60092327c12528c63412029c74f00a518be091862e8c8b116c68646438e82377a20cc4571a190776216844f0ba23d5c19084ff1056484c90d84190661075621585c30ba611340ee85eb0046075488043e1a48e22cc90b83e08c6f10a42138a3e85ef174422782f68c6b02cc0ae4631aa162a62317c09b02b505fe0bf8179000918961f58fe0851f1b8c147461f8dca58d2308c2ed01b112be227830c83bb10ac30884af2bd21f7c0ee8c508c23480c21584af03c657a2303c3f916de4252300d5cb175117fe09486e52b190ee61ec83b88bdf1164a80458b918e0c3a1eec3dd0fbd15ce2c68aba8ae30c3c266456589521472121c2431719158e89e82a722c9155657b858b19a114ae9a893da8a3b178458244cd8b1a162457741d583aa368a24bc18b092d12be2e1861e841f00ec9f441af841e04ec0d7419d8ac60672250c6ff0ae1127e1f68654828718bc0a141178a82045a248c01100491236273946a85e3139c24f406d80da0bc2237c6370921118e30396c888a3113468b43fd8dae0a5a1eed213061d0c362e0830c864b17042168022861b10b417bc58d0a550b462e1842b00450aee1ee842700450a8646187eb09990a5e2c68a1a84df07040e182c284cf0d1456042438ba2249a107c20f18de0d8460b420f86aa0d1c61f41eba43a104406841af86d237241ae8c20833b4d44168411188720882056c4330399004600880ad2a76004405685e7107e10f417686cd06261b94088895d0e1e04d495640ef816a1a640a640eba50e0a8436140bba4360c32056c0ad002202ec6ab85d10b8203bc07540bb815a00442da80bb2c7a111c2f385c1027f286c86886d3057502ee00880bb015a355c2e885c10bc203bc2f58871242e484c0f58a2681df5a8c2f740bb815a04fc2e085e70b6a02ec12180ef0ba217ac4389213052e06bc6ef80210da61cec05f95e305763952077c2430176004409f80ad087a084c2f1845f041e0674a7b846d2b1e070451a80ef0e16233c752846f04de0084a6b831481df03bc4a64243815a16d42e085d1262a17ac12188712426099c0d78781144e57e41928a50857717849c2851884cf004405d843d04cd) (ReplayFast.packedGroup 6 0x21cc3f0921b12e2514406986b527fa08ca0b2c71b0026035c15786030b822a3c594893b0b1a0592157c10f00260b2214dc71b01ae043c00985e7057a0a6c15785c1092203ec22b828d2b6a57e215ec0d70e36043c00982af057a311c66b83ed08760eb42e18917074610d42e185d3041a1b5c4c088250522230c1b8819f0fc2248c39d43ad85922d6a15ec0d70e36043c00982bd055d0b26aba8024851b179c14642bd857a170c16488af15f63f4c65b42c98b86179c14682da857b0094aba82c9151d0abe5e49041004a55d43bb8b0a81d7486c1504013821e1cfc38d82bd002603ac9068411081e0fb4499821d08ae10ec20285c101e2041cafc857d1d2e0afc1d680212ac21c5caa240f182b60564077c097057d03ae009873f0e360af408791130b8200441f685e101e21b2c2be82a10fc2486c5ca897128a248a40ba80d30d6a1c9c288850f075216b46b194bd01d603ba078c5c108ae174c50a89e11cce1fbc2c596c68027043c39f82bd0e3613fc10e84570c961bd41f680e50b82004c5af821d0c960eb42f3878f0d46425486290db281e03c484084d9055e300a37ac21d075a004c2f3878f0d46431486d86f50df64394b3790e0872b162466842c38b123102078c21d0ba657e42f5810710e221cc3ac92170fc20afc6c7839481cb08740c6958901ca03c416183cd012e07f232fc6db046913fe15e873f0e36444c27f85c3063653cc5af44ff8022174c27f8a7d0cbe2d7a27fc011122e13fa32fc65f18951cfe15e871b08ae0eec2e0873d8bc21b2e2e986ca8777174c1dd84cc8e33196410f47138bc2146443784b10db307a428846cb8dc617aa0b2c43702c913fe1a48a46857b043c38d80d709fe0af2325c0fb02ba0bbc290c0a30e3113fe27f83ed043a10ec290893308da104401080a3012e009c15f95608a430fb42f3878f2a0e4254009940f0d464314290908121b6148c1578b708ae70bac1024521975e540c5bc44ff8022289c1a38b84857b043c06b82bd2aea57f4279c7bf0c010af606b8a9d01ae00442e082bd12722dfa174cfab0b610af606b871b068e289a124c4390ba657e488085eb24f61b6a0b6cd110921043e3b1810f1981059617484570ba608342f591012b96140c50d824910e21cfc39e86d90d7e207c0b681650f4906be7d48712827f172c06e80f92ab9043e09f81af0e36035c3e082bd09e6074421684570ba608342e0857309fe08dc9008107021e33ccb6382a10d96366c29045738b821ee2279c5e70f26170427984cd0ae63b5424886cd01f6526ca3686e10e2a4ee40ae44f38bce13cc67b42bda2260af4b4c864b0ae70d142b944ff885a115c2e9921709fd1f0638d813f08ae17842e985c10dc617acb4683bb877633ca371c23310e1101620884052a5a124209fc1af0e36035c09f426581f61d3400c413f827e00945da834b068a2dd41328b86875b02bc371413f976604fc10e83ad0b2b0d145c243ad892200642ca83ac88973d5c5d9413f8b822ecc22585e72bfa1e4c09f42bd857a03743b983190d92094a325c5e10b96110c10885e729a208b42de886f0f2614e437090d104a607a432585a08f7f170c58442bd88860af23ddc6bd086e1bba3b4d6a129590c5607d8314835f1da40d78cd68f73115c4fc41af8e3606bc08a876906a62d4cb6085c305b633223b4c1af0ec633143b487878afa5a4cb46821d075b12a40588cf309f2048c08e83ac8ed31da438d47778b860b6a3b4c5c105b51d662f09590835f009400881ae8e4703ec3a6471b817631521fecc651c590f7637c86ff09ed0eb624a80268257483420783ed018210ec1d69066802702c41f6872319e616540c7811d002502ee1fe812b01ae2e441ee83ed08761c6c6888b3101761da238dc3ed0876483438d840f0eb22cc469e87699186556462f475987da10ec0c692d70e76039407883cc87bb0f7406b83fd1722306c2e98a5122262cc4ae393712b8a1f7c3ac94c88e47165439846db80c21486290821e872b0fb421d8235046e067c08381fd0e76025c051841701a210020d5c5d3242e34d49008237072a1f740d586da891f170c59841938a52064a14bc69d10e2485c2e0845b091e0a5a36dc033000919f637982488c431ad406e43fd81ae0ff2307cf172c5257e21fecac5172216342e08fd318bd0f76008871a861b174c226830c86fb0d7c55840d781ae1d8c1be83dd18a6355c38d43dda95231a2046cb37011a2c7a1bec3dd2c3a0df21eec0d706fa315438d843b047e2b14008858d166229442e895c518350df606b812b8ec631a206bc12b2c3a035a1bac4910022014a0c4c72306f904ae09580d71aae190a06bc0d70ec63232095c12b026f0954248412b8256035c33e8189026e0c6c52f845907f904de0c485d106ea170c4bc860f185904ae06b867d14ba179c0958ab3150a09542e88459026e0f74ae2412b8b1a116437685c10c421b6c36c85030e7a04ac59f467d8ec6035c646843f047e190e12a8024877317043b842558afe19f20c4c9ff15ae2acc73b8a84823f179421f8859023e57920b1c3d92aa9035e3b180d702c658740938fc31a163aa40cf814908b217443c388c5103a328c1dc8bfc82931d040a4416381ae1d8c0c482551aae058a2f1c0110eed0956536818908b2095424885378b861dc212ac189194630e4ab48b652b8d))))) (q (q (q (ReplayFast.packedGroup 6 0x8dc12786da80431d8c0a280950042016c02c95ad245d016e2e080ed089a0254010805b28a60fbc04e818d0bce1e043c9910121a2067c2cc80b503f903b602d9453013a00942e996c10bd621c490b82c4813b170402d809507de0084076857d013903b602c80ed2c4e041c0ca40ed80b6025401093eb0e7a514c2f3879300b2187cb46409d843a063422193870b9608bc07680ff079a027202cc205040206fc13b96c10afe1d3c000835f00b106fe102857d012a00840c68443043a0e1c02d83ef0b9608bc07f81bf013b027410142018afa0254010818d04020b0c1c3846100b5081610285d30b8217ac43888732426486c433950b1965081613b82050b82113450d8419085a19f2102c5c11e9908062bf8c4683570d7c5e241818b86175c22681ab049a0efa010c0210b82077404a9585187100862e081dd012a561401082451765008601085c1012a0604ac28b510ba617ac439921b086e1df44389217041a1134192920105fe207c1d88b48830300842e084350ba617ac43987e1243602ae4a1877c804300842e08245012a56140ee8bb2804300842e080952b0a07745a84021886a170413b802103ba1e1cb6040218ba6008453683b51afa15f4010809529d6016c1f780b5040900860c08201015604ec02d85e7040e5b1c15c80210f26187a010c0952d8e02d40108260857304ec02d82070402179c3c782610571081e09d8781040e0802164c5652d190ae62e9807b06ba2d5a100c245170a2c24ae382e70fbd060610081808533174c2f58873041a10e46cd82488303091458482450f062e1206dd641000a3c0a055c5d7164d016e0c080db00b60254ac280952d825a3410e80ab09521784112851a840f571c3f082a08303036c0c0827714d9060613b81810ba617042f58873243621c49099217012a016c10380db0bce1e4c15c908f0e4e0b2410e829903f6434214cc18d08865514ad78681081e0114112829885930094162ce8919450ae6aac8c2e840f0604100c2010b82174c2f5940910e108062e98c312b8a2d220c0c0db028b025412295851765036e06d91130129036e06d8a4706ae28d206dc0db0bae0d8c1ae8b1081b711940a2405b812a444c0c0820700b6025406d83ed07960ae45fe820114d90ae62e9857d085a1134b6a8451105220ac0cf92170fc207fc11b8175020e480cb2996c6840f025488981810ba6025406d83ed079617042f5887d105e5b54ae58f4e8303025406d83ed028b091450c405b86fe025406d83ed004a091418e85e70f261d3c7a280010afe0f2c0e890d111ea07e4819901102c2016c2a7802d216e49f484083c10cc60a2c3ff87d10302170c2e78a190bd621c490b8e891946113419240db8bce0b240a280950572081c0c782051e8a425406d82c5061909deac28094834349f49de866f09f9051604a82b9040e06342e885e705923d140d08471012a0cbc0a282771fbd0b26b2b8792834317042e882f510e2484c0d082c92b862c621b8d27d088e4ef2197ca2f08fa28c2164d56917a10ae62be82452cae02542f387931e8a42545b782b903fa067c164430da92a436a164c5c108b6440215cc5d3012a05d40c7818d0b8217ac439887d0fc220bc16482c50572436ca2a906c85932ff4164920306ba2852107c46f250a083a164cbd317a2120c588420186b20d8c61c41a1aad228ba04ac1a1012a11041bf816d05da54b410085e70f3202541bf816d0342043c17680fb24820fe42e0909503ba1692100c09506fe05b40d0844105da54b41b841a186ea0252087c09508820dfc0b682ed021e54b41ba410f812a0dfc0b685e70f1e54ec087830d0b825a4c7e98ca2821f179c1bf816d040202543c7953b034212442e784af021d06861bf816d04020254a9d82ed01f6490430340c9841a17ac438921710e6116c50d85031e0659046cd86a70cb61d1c2a682cb1fd603244034095812a0804afe82c921d9025604a85c12b962b7204ac58d065e116c2e08a1b0342179c3c985e70da633dc76a8094865f0684100844a834316340d042c988b60eea0d0c32f03420dfc0b685c105910cbe2e082010c010b9e9099569175106862c6837f02da0cbc1bf85d30b8217ac439921b10e23f4c22e84f3087251449148c310d7e1ae43949213242e083422d941f2c82562c69f82e70342196c6cd867b103d13ce2e08fd316910cbe2c6820109e50bce3728ed48593174c22e85eb10e2485c909941f18fa3c0c38682c9020e0cbc958411b8b8210e438c40e9855e194a068c2f3023603a406844478cf215da20cd5cb186d101614c815a875b04a4679437186fe05b422e843b107e11ca15ec5e10aa5078e22781e2856f13148db42af8a82014a05bc071016d0ab615b90ba81b70ab4a2a80da851b1a4434b81a284c310ec312420186fe09140b6c01304aa1c6a0b2c7ef118e55da095c5c10831043e0d48ba48027004c087843b01ae04ac248816507da05b42e085d10e9e11b4000840f088e161cb218d3d0fd621cc11a82370bd6067c083857d040a0564100809701ce09820b2c01301ae043c14d812b17821244aba80fb051a1b3454793fd0dc61a72095c29b0026043c21d80d702ca0fb4012920d0ba21d3c20784470002161c09596431a7a1fac11a8237033e041c39d818701e1059606b8013055e180c0b2828d8ba6170414685eb10e2) (q (ReplayFast.packedGroup 6 0xcb4459801f18bd00d6217843f08ba564c9028ccb17ee1cbc01a40b5887e172c93a822b030a03fc2e089a508b602d43b88525004a325467983af08cd063603d8c9a82ff01dc0108378827b01dc0768021013204f401cc5c10ba605fc2e08b3f007249a40758b5a827b008407680770132297418d9269093a03ac0124099944e1efc5ce8b092cf6571a03bc0072aea001c09e857d01da00840c680b11cfe057408380d303420fc403b9027037e06ac04c8b18837f2cfc5ce8c830ba6114c81e8970831b008409e80ed2d8e06342bf85890e5e2eec4ef92291166484caac83e08357096c79782a920ad068605885730e6106362c48c9483030d6c5b9415582b60bac0ae407780ee068209ec0072aea04fc09e842f0ba6170439787ad0ef504f609f85c103a2008409e8b3e827f03b40108b9d01da0f5209ec9a508b60922088c5eb24a621ca084c45b2bf2152c11c40b58ba601ec32b8618800f1d8c61c8111004203b400387630ba202d40848bb30b8217ac16486231166169a088c02101da001c3b180b502121e7c012410994da1bb42e8887110e6485c909813d041a278478196411a7e562c08381090da6196c09f85c110221534088413f8d561b743e7889e827b21cc90d9597173104469588024816b1d8c2f387970042188c3c240ad86d230b2055c5c107b9027e24e8b9c800f001c011c8df081232ac0c2822901f255840aa809f027d001e05a80ab000e008c0838021015a0442011c0ab004504462e1820b0042116c78187eb242e1f8490d8111191a30e491983010ef902d65a880ab830202ac09e85d3000e041c2268237242e20a42eb80b50042310c51f4181827a02ac2e98007020e113411b921708f504f60768b85016a03b41ae8a26816b001c05a85d3020e113411b9217105204a409e8c43035504f6226834518861c6a05ac0b501da2e1205ac0b501da08ba06dcba313021c6a05ac129000d02ae0038107004202ac05a85d3089a08dc90b882901b610a41ae95e907be283a05ac0ed15fe02ac1ae8a0c8157001c05585d3020e113411b92171052008409480b501b7310c59040b5868a2a4438d40ab800e03b457f8129068a2c02003c0ab187203b405585d1016a170c00380db027a05feadb95c50fc20a843c0413d800e02ac53640db8ba2288cae295c30a4a2ec46798780816b03b40558b071646001c50880b5165e065401295c1168902d607680ab160e174c5918007142201ec5ab40ab81b602ac2eb80ed000e04f45bd8a191f4e1ce4372828f1d8602d460c413d81da0d742eb8369171502ae05580db000e04f4523802102fe0814532417f868a1c6c0ca83a32b82296209ec0ab01b6001c010813d147e29241a98181148104f6010813d040a0d7c535413d86be297a055c0070155036e06d8007004206340bf8b2106a22c7c0ca813c831b036c0bf8369165905fe1ae80da827b273c01240db81da001c50685d3004218dc50781bf004a0f7c2ab92b0815703b4513406188b6093c06d4007800e01842bf8cc1015633cc65d40ab896e5a32030c0070046174c09e80210bd621cc3f0921b191a2d4461c84310155008e0768bb2800f0634030817f000e06ac21585c3089a174c1ef80230d8a02c416141ab8042309a003c17f0356080c2e186ed089a174c09d81d1068a273c6218589000e20a2102c3450301001e41680072d4d06062158551030220a2101c42b0b8611342e9820d05a217ac43888730fc2087c110838105f906ae0bf80210056320a003c42b242e0604003417f889a081c13b9213089a174c4e781ab0f11001e22685d32402001c11b4061831a080c102824d00c2312c21585c302fe1f7c110836501a6055c5eb417f889a174c90b921324020cc43c4854b0da64ac46234061831a081415c813b06be01841a28c7680c327d421585c3089a174c18e8061105220ac90b87e1240208dc10f817f044101862a88cb2800f018429788550f8e1f5400342b98042309c010835f1935093621585c3089a174c16891010bd60f2c0cf88730fc250ec10f4205964e0d7c5af41ab8da64ac45ad418d81da06ac0c68b85040a08be1a28b90840b59542f09040831b03b4117818c835703b40d58b84840715f40768203027a17442f5887110e6484c3f0824d1766562c22d86d3040a10c43a280d32d0e1e8c2884205827a4ac4102424d80423232101c57d040608bc2e0824c84ef20a4621424d889a174c21386d0845f03b43df84270ba2113c36842038afa03b40c685d3040e170c101420780422cfa0c6c02116061efc5be8d21031a2e5a102c77116a5080e2f588730fc20cdca2e419b83360854a0c4201a82e035a0dfca0f139e2842076c543037e03b46ab8245040217441018c3918d2571cae184590fbe1494909830f1975080e1ae83511835080612280ed1aae06dc5288a47068a29b2076c1bf036e03b40128201022e30c2100c5d111d903b612280d7037e082c0db8a51074603b452341bf836e28545938245068e2cc20c6c44f0856082c438887310fa484c3f0882f066208844f983b305f9051669c92090aa103b653285ef0c9d034606880f10242027615f9571004d00861bf802101ae004c2e7809d0b82150482080ed0bd502762e0809c81db21c49099577017502761bf8021002602ec02dc4570ee1016645988bb242e1ec411a9217041a) (ReplayFast.packedGroup 6 0x16e009800301ae016c03b84790da62b9c3c58a8c80ef004c503805b88b2001402d80068027000c08f8013000600541a88ae68073000c24e80d68027004c08f80028027000c2e080df002a077450140038026000c0b6803f1739004e0018013000a2a72001c0130006170422d80391a1a1c6c2198c7305421f8490d8dbf0efa18845984039800a2b12001c01302da00e400185c10c8a01dc14b8c9680ef17043228d0902fa1f8409882a10dcd000e002816d00062b4404f800500ed000e002816d15a200140018077921a04fa01cc01300ee05b42d48b3f0b821914aba8039085a323203bc16d0132027c046800502da2a14aba80771599023600284330119026604c8005150a062caba8acc813300142198003011b2a3401cc5c12aea037435a877d24361a341508cc08007001409d800315ed004e00980391721022e0958006802700e4009816d04aa124404c8b8480b7036c248403f8b8217441c44013807200fc12a80252bfa17042e5801308b2084450d86d302fd00fe09b80068073032402d808b017600fc01c8c1a807f116c01f84908117016c2e085d308ae339c73387ef118e022c08685c11cce1504876408b8b82115c046405b94a2016c003808a80b7170402d84908193032438d81790b522b12064c0130192116c2e582110ba6339c3f788c70f121b4c0b2802502ff178418c89db0e2505960b28ce6821b15c401241098b820ff2064c01302f22944b4c808b81160e8c22d85c10b6a183a045c00700421274045403f891e1dc2009c013007e2f12046c5e3000d00fe01f80130b8225e45c8403f944e004e01f80bb0026115c0468ce70fde231caa5408d94fa00fc05d801302fe008417c8013017602542e98dcf0dae230c46382910fde067c0d88f03021a23a42e082db00fe11fc2be8a6d093e285201fc10918ee042401f81930922009429485d30b8217b443987e1040602342e9845b0b820da4634843f0b9614a42f6887125721b4c31481070bc215941a080690d660322101c0070e3634241828ab08327064c01f41098b82042401f41ad842e04e2084ce6719ce1fbc46394f308ae174c0848555035a0c3c66b41ad8b022bda084c0070afe124201fca51007e297206dc31b0ee100fe24e8491000e170401f80db141500fe2e984571b9e231c3f7823705b615f408383a3073a53aa001c5c10c8a10cc22b85d3041a373c36b87bb12c60b6c46188c5118e484c14884f70a46152c2a485452436366c0d881ad02121aec35b86fb10421dec0868501100e1cac23f87bd0f8a106c41b82cb00061224333832705021eac0498385070600fa0f5d6b11445022e04589fe831700141a98ad682ff339c294921710e2549a00ac015000d05e69038006828b05ac0cc412b893a1242092c00700422acc4ff8ad7027a2a5a01ac5c100690446248800681b716a4514408b8256287a00ac111030a125c06d801501150446360824b081e1114113825f0455036e2f2818b030a125c10481ea819303fc11640c58a1609ec28640b59d863f62055c1290329027e055849d016a027caba810f0e06036a04fc0ab093a02d42c085cf0b8217ac439921b021e031421c922928a2027c39680c881b731f45cc40c598fa2c0a05ac49d040102ae24e8005012a2b4203bc005012a1c6cb4c8345156500ce3c58a828013486c3f0843928a2088c35a80d326e900160038723000e179c0888009276600140038009024a02ac2e18033040e00acb4695ca8067170c1024009801204442f380330f1e541c35186928067001408880ab0b8632b41ca95ca8013001493580ab0b8600243b880130f2a272409f8c8a8013001405585c3040a001408885e70f2e001c0bf837f136a425421083f2800b001c00281110bce4ecc2e88007000a049408880ab0b8607442c480090a4617a4439921b028a00cc2e18203000d00262c485d1000e049405585c303a217ac439921b028a0024019c45b053100260ee8bb8800b002408880ab0b86074409d85e70b12587400280770f1e02d406083ed174500162e885c308b64404afc95cb0bd61dc4438887300261f84002871b05b63222004c1110156170c00381d10b1200240bf871b01b6116414c4005a426485c2e1820b08621d1470e824f018a00cc0bc800481b717442f5887d105e21c4909821f152238a414d80da843f2ee416d8b8e840f0774650420583ba2ec2088c019000d00262c485c30ba20442002c0090009080e0ee8cbf1731051692380ab800e099405540f7a58a316a055c0070156179c21e878f2a0e030423980fb07da10440ae9685062d02ae05580f7000d02ae10180ab040a05143bf8b0e828b08140558fc3196605145b1420580fe081400380f306a62c02102c007024a0d940948afd01f6055a055cb5f040a01fe21685c10ba602ac28b807e840b001c0bf8b0f160608141a980ba840b001c17680fb24820d9457e4203800e481c5a841bf899a27620d5c43f047d0686091875883131c6c62c410f83a2043a0b6c37f02d9004e1bf801282e305c40c440bb86fe02ea073c0e705dd038e2ec861881c3170c1b7404fa7ea013a001c0e3000603820bfc12501ad04feb3283e0827b174c03d40b5865a2eba03bc5d10a4612ec12140359be617b2003c0070042007e613832d1861001e010800700ee04f40bf813f016a1cd401a85c124d2))) (q (ReplayFast.packedGroup 6 0x234056844f2a862d6a056c3df084e113c3a0954b1186231490d87af0e5e1de437e876a811b000c22781d1015a02540638b4101762e7ca84808c818f1bb43c88b3f0856113caa588c30416366c46387ef24361f842ea874103a2514404f86b51a2a2df41858982815b32744d58c2b16861d042ea954b1186231c3f087ef013e03cc5d0409f8872171422780ac812b025404f8b41185202ec0798b9e817700ac642409f813e2cfc0e8842b089e552c461820b1b36231c3f787e10baa1d042e28b9d015b197c11c409f81e6309a04ac095089e027caa18b28813f026459340958c5a025204cc44f2cf102564e78cd6811b0d4c62b408b815e555a042c003189101fe3978b9c80f71d0c532407780061cd43b04061a182053c7a0405b855e54cc012405980061cd4aa9879321d100fe00180d48073000c0a94037889e1ac201ad4d90ef5008600180c6803f000c53d40158006330a009c00319310046001935c800f04a42f081a10e4a0562002c12927520eb40d0859e8007000c1228005012a004c01080032b0a1104003801124b6230c41583211ec900460038005012a000cac280150b82004c3b38b06800f001401b8094800b000c0038005015600e40038005013e325a002c007002258740308439000a0044003803908f21b4c0f18c8c800b17440308007000a00e40018ad7055e2b3456980e10a460eb4567401180722e7400f801100c200e400189091936018421c85c30416001c09d803900060c7408d865902f605dc4b8805b1166219c613401f8ba2004403085c3000e001401c800315ae2a5c22d8439121201644338ab28023018401c85d10872007c0088ba31732038437c81e2803f00e40038005159a2b5c03f8a96802301842e18007000a00e400181d508b6191464783ad1156183a003c003007e505c1bc807b0ba2007c3d9801108ca001c03b8085007e00e4001803505e62e6a01ac37900f6007cae387e10022119400380770542021200fc035003d01de03d85d101160de42e18035007e00e432285812b8a01da045c00700722b4203dc035007e000c3768039002a0c744948b2100f6038c045407b8072005403d8b41141e00fc00185250dca3b5459e407b8072005403d408ba82e2c0a01ac011000e00e4045803515a1022e00a8039092201ee0038a8503522ce2008c0110b86077401c8c8c80ef08045be4011807200543b18b3a800f001c0088053002500d62488581006900fe01c80030ba217040308a5d193601dc0c68529007e309a03bca5d191a0da464d40618072005459f403980ee00e201fcd2b0bd900e601f803900c216342bf84910116281a03bc03f000a000c2f390ed075a06fa030c0150f41016e90b8060807f17442ac40358006124421e86051a05005602d8015007e55d401a810f0b82481c0e682f680b700fcaba8035002a043c646403f80b6005401a810f173a00fc00a800318fa01da01fc035002a043c01f9207011a0d74056403f811a00fc00a810f006a02342e88ba300f6481c5be403f8b8200d400a810f0c8a12440128099193617442e085290bda00fc4384099992604f4611408d802a043c01a8a5c80ef0094019c211006500fe2f085cb0aca147403484b30d661aba01ac03f002b05e404a801515a100ce3728032802b1d8c2e88179002a04ec2e0849d004a00d40d595971176209c2f595fd002a04ec24e802501d6565a01ac179002a04ec24e8025006a000c046852505e62b9201ac0150276000c903807702f22bdc2e880150a5200d2046c5d1006901de122812480b7091400140378b820ff40094015802a55d400285c103ba2b9a00aca070006001c009803700720054ac28109143d00560018007006e004c2e7857f0b8217ac00a8870807312740094015a42e484c00a40338bc24ac409a8098802b38a40f54013800e001424840038006035c01985d11a9a00540098b308067004c00180390066587424880ed158900ce0098003006604ec24880768067005400980030066016a00ac003002a047c00980d70b8219746344015800600540098ac480ef03b4558835d158500ce06b800508f22b0c369803280b7004c08889fc8027004c2c680770026000c08f85c100b604ec22c85d101ae17ac43987e11a120ee42488347164d01de00980770ba2000c06b85c111b621cc046887c80ef004c2e8807700b604ec0e884590006035c05d85c10bd61a2c01280c90da61734464882f19be5a4a064c5e50426507425980988177004c02d813b03a2000c05d857d0b02009406483331daa33cc30e84a90eea1bac338812d0add032645583530aa902ee2e885b700ef174422c887124261e2436980030bca016c09d821300ee147c0998643013314642e583190d6612c42de80ff0a721b6203bc8712426000c06b801310fa20bc66f89811989016e00984590ba2000c06b805b023e587418d80390746285468487df0fc2484c43987890bd61b4c76a94ea80b7004c22c800301ae01dc02d84790da6173446188c9011b1f844178d0919be2d4202dc01308b2174400180d70b1a016a03bc01303a211642e8800301ae037c2da805b94da170415d401380b601dc00984590006035c09d8a8d0a6e1244045c72f26e22aea02dc00300b6001c03b813b0922355c029407780b6000cb0e807680b7016c1a88ae700b6000c06b813b0115) (q (ReplayFast.packedGroup 6 0x25400f8229004204fc0ee40959e2a007c0858107004200fc0c892470312065404a413f938204fa102c72f193507fe2168437027907b63a181e282f707b41a3816507a205ea0f6c1eb07a206220d1c04f0071056621e82ed24a2056407d831105a6555a0acc2ed02b1067e16c86a283170b2416582b705a23dfa0bfc3f117d9029605294de82fb437c379827882ef030422e847302ee10241f8815882ef117413b845d08e6102406081290eaa4ea20acc45d02521012002c129000a4d1498d93a905324c3a022c273204e01140ae41379ce202f2001c1970e6a000c806412f8b8e359a095c2910315042664d817d16bd039e2fe804f809e047c054822f01ce01de1fa8076809f0564027824503520d5406f404fa82e013c0d440cf8d920cd40f4404f82fe05640548347069a013c1119481164d013e0bf843302ee117c07380a9046210f436682cf025e09440cb80170a76013c067825903460c5c08481370256034c0cf41c1847e48a20bfc0e7002505de0ac80e7048a05dc0548159048a07040bf835104150706a40810e834710f418f81a304d20db2097c1c1025d05de0c4835102ed06f61a3823682b3007c0ac81bd003e587400a80e70152004c0d88c09021d06f600f961d089e00520acc1271a1609bc0ac40e781e6039c0de80f30386037ca0b81a8837b03ccb0e8015068a0212079c021003d02a66ab80a90b26016407980a90b260082079cfc30152164c00f40a9a68a355c02c80a9037a090414481fe8153090410e8fc3048e08240548d5701e501de3c9807681e708b4102821f069603ca0e1d61d048a0b6c14040e781ce049c51b8d0b082207040e181ed246a17c216dc0fb0d510b4616584c31f2d0b3682f89b325e23d6a165c2c9056e13642608f80856f137426d82b68593131cb4784df099246aa162c3e70c2d0b0e47d93d8857713bc35142afa05e0abc79f42b9896612b42ce42af83a64022154c74106d50a6e2b096bc853301cc2759456852f1d3c00891fc851f05fc1a9820a81ff03fc1b2835b02790a06140813d06a60832140c34906be038213cc6ff23bd09de4f78bac81ab164406a421b8bb61e344c1412d80021d0401241098212047c096419f82fa086c0cf419d8bba4c6c0ce851e836b171c0da8d9484cb3b0ca2b931a84bf1abc03c85fc849f182430941ad842606b2090c2150242093c1124121842a048415f805484ab1e34a8842498b0a107420580570d6a0922127c0570d6a1074205800b0b0a092618985b0846f0d3409840438086010496b4221a11a3cfc0ef900883eb04ec32a41a3887a34b20cfc37302fa0e3a092c125046e0f5c0108220824b08dc010820481ff0494098835f01fd064e32086470e29063e3a7879300224152071c79901c5061e25085750df21c048f640e38d46092486d409f80d21aca027c53b2b2a033c2038312806b039c07d80350e460064aab8097014602bc29080e30c1a18541bd869f030e027c1e69595009e4a0c124823f0f1e47d204fc0e72aae1484071853d0ee603ec5c08723003200d40c385bd012e0dec0c7861b0c2a008c25a9343013e10f499e846c830f183405185ab0325038e39180e32aae028c39180fb0c12061c0c9d3d90a19061eaab80a3015e00d43048279012e03ec01180e70b5a061c04f843d0622105c208846d031f07bc0fa418789621d5c33895de81c716cc07d824f0a1d00d607d815d01ce03ec0ac81230252061c2098441004606dc05880a30a42099412a8401043a1ad4aad850d0b5a16fcb5b945b074e1c9c071810f006a06aa071c1a3033e038c0c984390ddd00d621c8034830f039c0c781870a421c7212dc5c5021d095607d850f0e9a093ea5e8314849b13447f740b7859a02da001c00325b5092e00187208493000c19f4243800643f211fc0032aa508de00188a8845f000c972422d80063ac2115c0031bb108a600189c2844f000c550422380062afa110c00314d1087e0018a54841b000c60f420b80062b22103c0030a5908160018a6e8407000c2994201800633520f5c00318c5078e0018b4c83bb000c64341d58006333a0e6c003178506c60018af48357000c65841a9800631d20d1c003178d067e0018b608327000c66d418d80062c320c5c003174105fe0018aea82f7000c615417980062b520bbc003192105b6001891482cb000c61a415380062e2209ec003187904de0018aae8263000c5ed412d80062dda095c00317f504960018c008237000c5aa411180062d0a087c00316b904360018c0c8213000c58e40ff80063052079c003147103b6001853081d7000c59a40e3800631e2070c00318d9037e0018cd881b71d943af868e81af06e493140d58bb20f22064c44f072d031e3b98775034502ee3668ae0815b01cc25a409f811a005204ac003193a2e84ae08c86811b000c0468095013e32745b083df248e22cc45e8819105e285c1a28bc718f2341465a801110a5027e04a809f011a54241a28c72813f023404a809f2c660f7c2148b0b0bb21cbc1068b4b15160bec1c8409f973e2d044c4847a8133000c7849542812b02540468003013e02645ae409f8006113c5a187a72a95025604a808d013e0264a8483451661027e04a808d2a120d1462a4095811a273c2148b3f0416074422787410baa552c46188c70fc2486c6cd87ef2452027c03f408d812a) (ReplayFast.packedGroup 6 0xd441b18be2815304ec05480250a8207d20c0c2c32612080a0bfc08f0f3a1ed20bbd2230515058e7cf91d104d246f20acd66f0a2104f67388ec304d9045e6b18141147a4a02081c1bf047e1cd42d090cc80c71cd47a0400981922ecc0818b85039a04f421e8ba90e86002412a939d03c22e441f58a9d173a01fc21980630e2100260648bb302062e1409e843d17522f1408b8a9d07e2481cac9928916122e4420785c527261c444618b9d0cea002208bcbc501922ecc0e6813d17521d0c1ed81591612045c000948117822e741d083eb0472035c84541598206481c5c241038116289c1a380c9176604f45c8808b144e07340818bc50f1a0ffc1308b0900fe4dc2081c08b06c2289a064c08b144e0c0c0458a2706ba0d440648b851722040c58440c98116289c1ae80c9170904f60458a2716e604f41b18bb2827b04f45c28b7301160d64513413d827a2f145b9808b06ce289a09ec1cd087a2dcc0458a2704aa0d345c8408b821a2f140458b85030204f45ce8ba906e611540868bc501162e1435e8163176610bc03f957907a21d0c40b881d0f5e0f141c98edf03ae05d42be817f1539022e0e69549161204340458bb302b22e442e2813d173a1c445d4413d821a2f140e6813d02c62ecca298ba917224e4c461921b06922e14aa482710b8a2c220b1c465021a1e4408681cd011655ec584413d831a2c240e68177176604f45c28b73021a2f1491b8349116622e45c892130f5e561454e8ba90e8634e40b18bc10252122c149418d82ee55d45d9417782ee04545844177821a022a09ec10d039a5524584813d172205640458bb2827b2dcc086834f178904360e6810d170a552458480c9176605643c68b91175204f46928b7304fe1d0c76391530e9e06e43b791470482453209ec10d170a0734aa48b0901922ecc5d48159172217143888b9c821b0734086939d0319043609e81e5021a2ecc0bb8d2517220d0c5b941e583ca073209ec1cd027a07963c6818c827b04f40c6c10d176504f61e581cd02ee2e442fd857d173a073439781e504362f02086c1cd031a2e4408685948193113c0649543173903265d4813d117a48a4a2887270d6a07bc06480d3293651fc5b9834b172107be1e583d30c9a2dca09ec82f0fce27cc4b883cb07a6034c2898b72821b171c07d86cd0a21022e5e2844f06be2e141a98b9105da0da41b28a2716e603ec9208b9d1812022c54e410b863a0a1c4018845058503be120823916f1038e6348a6d069a2ff2058c1fb268a021201bc5d50e8200da042c1fb021a021400f80b101c603ac1f692c701de1cd411f82410216479c36a813c821709dc10040ef810a007c085852101de4e0a09ed11b053e4512077c085003e03bc085c085003e02c429d813d0216178440d413d810a007c0f781fb012e0dc407183ed021a03ac96392e6826344dc14f910a81c7021400f8035010a007c07080b10bfe038a070c10d026204f41a180e0810b04341ac80eb0109025609d8094811f12dc0474207896e081a101c4b704050b2e25b8488859312dc97542c5896e1292049c4b701250b0e25b84a28057135401542b78d0e00aa152c4d700550a66269802a8113022401542938b1e00aa148c52700550a26268802a84fb133c015427989b600aa13bc583005509be265802a84d313140154265898600aa12fc4bf0055096625e802a84a312e4015424d89be00aa125c4dd0055091e26c802a84831a2401542398d0600aa11bc7090a55020e2618082841b199410640cf8bc2033a118c4cf204900c6018824c811b11940464083854a020a063c0c705250836035961b051504c6125820d069604c2117d4bd012108b6176843d08ba108a114c1170049021e043802a836708b4376822924e603e408f85c904224d142be822f11f600940e4874f1a72231493b8a9d0e9217640d98dd70a6a04ba117d345240e49cca8780490b920844034812f02d616743578b6904be04d4b3793510586142a116d52915ed08a6114920724e603e455a8361140108a6a948ae2843f099c1be41d58b8e0b0a09bc561096901be03781368297052c0ea42198dfe1be48bb41ed93d200aa0a5c7010295078e85e870121a5075635290ba836f025c99841958c8e4bda001c195004208640e8823f00050656010801283271d041d1418d8bba55ca0c5c18b07d20f941ec8ad883170b14552418989fa062c015411183264f62048c4fb012200aa031c5a308aa0cea015c0630055042e0dc914680c7018c0f1811080c707542ef956703aa4844085859d0ad2018c654411195de042e085893302161cd4a9790e88217042c3c681d4821706243c7402b9976042c1ae802b14e5042e620810b240e2d62085cca903aa0f3c2414107836a1444132930e805700ac08381d50b8e01a42ed9567036e2eea015c231005607b2083c02b199a10b40c68aee80570444015819518063aa4083810b047100ae0ea95a300562d62088c1111f862eea0f6caef03c732a49aa8bba805700ac65441b78426342c0db855f0b39065666687410baa0f9421680368323069c0d28bf8831b17543a083e7006d06262e395330221046e38091f082231394085c7412a6d03ae9038035012b068c00f8021012a06340f1811103da116c363837307a234fc11c811b118a042c40e80eb07861174665827d085e3c8c5934095839a)))) (q (q (ReplayFast.packedGroup 6 0x24ea2b930e810b000c2e388fb25021444010955a810713c403bc4eb00c7000c2e3850d02a24c6a030c0030b8e123498d815102f5016602c805b02ba4e44001928100b3000c2e392c900b2056c09480030b8e027c2ce84ef09d2142c0b985fc80b74d140014059800601642ee9567130613d40da405980060544987404f8dda03ec0de40438086013c7c9827d1f41013e152828923a5010e8d28f7b0496465a01fc26504de3e4a01ccd95000500d61f58790804f05142de4023a6c2000a00fc6a303ca1a6a00ac15d01f63bfa009c89d05bd00460db80f1023a0272001c0110006007c00a8039004e004c21d920d07da103c072810f1a7a0a82009c02700721784011810f0466004a00ac015004f068c0044015802a06c2011c011000655d400f4015a6aa06aa009c8b30381004600880a90f2600440d18003003e004c07d8015021e50d431a815d0032037c34990c5051e0b6416b86f901063604289812a802b000c00f80fb01ba5a641de80df002a0ac420f81cf01b100560d18003003e090c0e4904d0df21c04829905102e6184416b8c24802700540ff80110346008c013801301be0d7c111879b02a5009e01181ff0022009c11183450415009e0d1879b0191008e0b28023068a07aa011c01306be037a009c0110006007c055803e8023004400980df0006007c01a8c5d0501004e0088003003e00d407f40118006007c01a805900221e4c001801f015e068c05580230342004c10e83ef057e055c08e81af004e582c135401180061e4c00f803503a200443a780430dda478c02c829d015e3e9402782790b3247aa02cc003003e17fc070404f840652d404940438006007c3c9803501fe037c008874f23c6010c38081c723ed010e008874f01be1be437f829724ce437a01fc1a3048607240c74033a8ca008602382348007021401080330006043a010c0850066016401c802100c2016c08f813b0e6a08fc0318103218242440c68043016e12a40a383f720fa42cc7ed829d0142032a019c033044e013c02c403380ee00140b6802102f204fc087803f00665a641058347044501de09d80f3024a01da030c3e307b6077202dc05b00421cd411f808100c1016e09d85c903ea016c0d941f58b92021c47d81f4813f171c2ee81a111f6027c15f426d842a009a133d39f03f908d6026815c81d31d3c0c98000809f013c00240998b22165c0744013821e004c04c8014836b4d9c0f293da827306d411a410b9b4a45ca065c0cb0cca01ac085813884c31414392425f805e0ad404740ff81fe037a12cc25f04b246ec12891cc84b309f412c91ac84bf468c8c28265232107960f281c72189079634a81e50f1d06960d28f8e84b700bcb0b8484846b08d48c841a5834a464a12ac6f3217d08d68d6825f1f1908be1f7808c843f02bc104cf3504d2425a0f7c2891e7d071e320869503de071c06f401b88b6006a0f7c6410c7a07bc287914301a6079408786ff19a507be34b8291003e079632081c78c7a05020e1c6ff036b06d412882691eed06d68c282891f05066e0e78d5b2b424fec048408b81f205740459575022a32ac0da86ed0b923614aaf857d03ee066a0dac08b19ae54a4660416782a23fd2045c167085a06d463982450c92022a0dac5c91b0a0d1462341ad816659420b3caf301f21d340b3419b9876323c574835b100a2ffc31a8238820b04140cd8f3504fa3cf20cdc24b033506a678f82651e35069612f8289235d066e84e828903dd05660ac91b11f22097c8ca418580f2047438b8027030a066a01ed05f16da00f47b9415982b2461c1348f7882b30a240f2414f8e9e00046d982a8827b09bc79c410583de3ce204acf3d012a3cea03ec07d020a427412890ac820b09f413290968107070c00481a5035501f6854909904b242ea002c0050361007600e800f020900166de85c70f1a01f4964859d0106441c00281a8810701f42e392c902f603ec3c68af702522aec1a48ac480fb00942ea878d00fa48440d987410106116c69f88c3118e1fbc11a89970ded020e2ea9211036629fc4f592130c6101f657b807d010601f401f801e8107070c0e4407d80fa09140e4407d810636f40d98af7037e01f46b481b50e3e189c127874b0bfa3c3c0d68ac506921b5c3508f0080fb171c09e8d9502b206742fe8ab900f9020e0a785c7259206fc041859d035b171c96481a900ea06b4097816f043e08240e34083837e053c2e392c900d206a45038069039e107c21e88cf0b5e0c4425585070bfa1d3ca7481730de2399476e8ec507323bd40418ea6829f1174176822f029e16ba117c5dd0b8e072422f8328843f171c24a853f2502142c306861b0f5107362e3815b02ba01d415f85dd042a59f20dfd61d0391046e37f811a837b099c10f8ac2835317742e3851b033a138c285417b8a1a347c97b815c829f1ba494f85fc81d7053c37f80308153062c1fc965a812b0a6479a40858276016407980a908ba025421f8e7d047e1cd4ac9808500c102a602c80a901d60fc40de81a8815304ec0798735047e03ac0549091039a05ec22e93331cfa1094204825b0eda1dea0a6c3f1037e053210dcf7b04a23e1a100d1972366097c7c941efa1760a9484c41e59f0a09447c841e18ea2498a0ebc2e3037f0b946af822e80c708fc0314059827603cc02c418da6064302071c13b01c6) (q (ReplayFast.packedGroup 6 0x25400f866d00660692013c6ed0036009c022804f00b2067c06b801f22ce437c39b89ba80b3380412c818700e6515c02e91da809f01140138e010036013c12c818700e6515c02c805d819201a42b0404f804e1bb400d819f01ae025400f90df0e6e1be410c875b23f101160428060805f02142ce40278dfe006c39a80650dda067c06b809502fa1bfc37991690eb6477200dc0e501e6009c01780b309ea011439a801b0dfa1bfc8e8401b97de013c02c868507d21bb43c8961d00fe006c3734045805e13c427a84eb0166009c07980e50132011438a80df0e6a0fec061805d0136188c5f78c97164a0d2c253810c813704ec8ac916b22e64584118822b02ce3f0202ec0c307f61cd4397813b22b245ac319820328f20b2a022c09919360f8c072802f0166081439a84f107ee04ec8ac916b0382440ca368044805f03940ae810b00ba00bc072809b004e02946558c0f00ee0ad439a80eb040a4e5483440a5804e1bfc017815b0136009c12a813900cb1bf485d405d81ca026c03b802700ba060403240318e6a0814790402f82ba00c4013809b005e02940c0c6ff1e710296072807700cb32ac0848f18805f039404d8077004e00bc052815100ca13bc16a95a102ae100c37f80ea80cb039401780a502a2056c04d8cab03020194048418181ca01dc01384e30a2a061c075c1090e6a077410280eb202905460ad8197033205acb1d80b70806066a02ec03102b900be0d3829d02ba00bc018c0e5021500be072809b00ee009c02e818101ca01dc655813b0e6a07748348031005e405402f84e32035017602e8cab021101760ad813b0dfe1bf40a8905f2182095485d802f0c7e145402e805f20e5069e14e815b0136009c09d82050dfe417c12a802f0a2a017c854418182b604ec37f905f04aa00bc28a805f202d042e07c81968137039409d86ed0136056c0c084e309de1c5438780df021601941fa81ac805f00bc24287f504bd042e39a9395206e0fec061906f17de458408591028303026c376802701ca04ec0c081a700620fdc09280c32105069e0d383f70249069e1fd80c3210d06061bb815a82af40140a8c1df210d026e072809b01be04949ab83f68137026c04c87351e82580c311409b81ca0fd2032d5571ab5009e0728151032e02dc0118151004e01940d38790804f03940cb806502ba01240ad813b02ae037c013870f0d320fec04d402782061bb40728197016e380428a8709004e341c75c8eed1b4a0e920a8c09902a2019407980e52c3a07ba0a8c06501ca0fd4110409b81864232032c0e509ea13c40a884eb013602cc0f191bb1ff201940c086ed043506068e6813b0302194433293bd2291078e39a820b17de0b040f182050e2a037c1fd916722be08ac7f941e38dda078a0a8c0b302a21cd410e90d317de0b041558223040a061c3809037227d088e3878715206e037c1fd912e843b04ec8ec91ef234e3f1438082308437078c39a820ba3b247048f7822b1ff5078e0f18204834f1cd4072807701e6587486e807f034e07be0e482ae834f057470080c9020601240cb93490006069c6e68026827304a430540ab83de02ac10d813883df02ac0f78f831f1a09947cd41ef83de092c13491ba83df473413791ac815702ac10581ef1f19082e0558289217902ae700820b043a088c01c8141009a089ca3280aa844f0504050856101f9088e7768e9b0c820aca055c0ab239908761058f771f36086e320849b0071082e1058f7704363e641238f8c8437086c2ad8d071c0204ba10dcd071c0203f2105c24b2179080607f80fd807204bc02693d90c1a182407e853e835306a478e403f807e3e1c12591b283ff08040fac21b051209a48c441eb84de099478e41c38cda007a04ac669003d00ae04a802b054a093484d41a583860694379813883cb3cac793827d1e5904de03c813683bb0814084901e80570254863802b213907563859262839b51a419e815a81630fc405841c78c561b0a095c10f025609b43a941c1840651e4a1341ab8c8206aa095c0a1042e16f2045c0a10255000e0458002813302640014117822e000a00ec01d000506f60e6800283670e8400141b18366000a083c107000505060a08002835f568c001412f825e000a06ac0d5000506ae0ea8002834754d4001419d833a000a0d0c8130005063e2cd8002831b138400141798a8e000a0b9d599000505b62fe800282cb23ec0014157aaf6000a0a9cdbd0005051e4c18002828b2794001413faa1e000a095d533000504969ce8002823b4c6c001411ba676000a08cd2810005043e2ed8002820717cc00140ff8b26000a079c591000503c62ee800281cb165c00140e18bbe000a06fc78d000503762fd800281b317e400140cb8bee000a064c5f5000502de2e480028143171c001409faace000a03bc04f15ed016608d828323a9013e02c814b000617742e380770a16365402781512ace027c98d84f1078d013e00180771b2a056c09480a1009d02ae13c91e480ef000c2e380771a3e14340ae80030bba011c2bc931b0246559c0ea84f1012501de001850700ee02ac0318073013e024a055c0590a0e02aa03bc0590a0e016c03b80aba74a0242054d4272622097a050c08500090276049807300c50216001809f0109024e001934500c24a0403181510125001e00180690bba171c09480070231) (ReplayFast.packedGroup 6 0x32a024c29d02da002c02a8141177a012202ac29d02a605b402d80550e120aea02ac05b023a0a740058055004e253202ac0a100da06542884049823a0284286806d0121011610a8055057e0922013c29d24fa009a021c4e7008e00fe00580bc804f012408e401d831203cc0134019828228f408c40179a52005cac0400b800e00443c88152800f0074060801d00b6039404580110016006400381f100b9001e008808b00b6039400e800b0032001c01f808d25ed00fe008808b00b6039400e800b0032099c0274019a97a4ec46af848d05c2053a005c05b0206002c00380e50116004401981f12262006405681190ce621ba00cc05b01ca0062019c0a503860412010c7410b0d00761f88007012e3b1c02d801101ca0fc435180b10016022c000819303760aa4044829108ed002e003805b01ca022c008802100d2002c1f683f101621a8c0ae815b2aae03d413a958f0e9e0b3415480451db600fcaad82008017016c07280070116030400580af029a08dc04d400b8016016c010801d01ca022c00886a3008644c4019874f00ae06ec15482b70ac5015e351916d209645048e982a7076e03bc06d8b148067001c9e0400b800e016c072808b002207dc0ad80330d46563c0054049a06e05b2005c0c1020657fc034903f055201143a7800b007d00ce02d81f702ba01240ad80e5011600440a68033067a035c3b4806703da1d6c0ff401d811655d432a400780b6001c09f81f90671001e02d80e500d2001c050845d011600440a9920d013a11ac00e810702820bb4a5e8312803b1ad402b812f02e208b400e825c813b028492895ff003a041c12e812e800f016c07280d1002e001a04bc08b0e9d024e3978b3e80e3011c05c8071017e52f416e406f83a2072202cc05901e6006c02680a101f24afc0e480e1060e056c11e8329081a073c14283aa80b316742b380590121019e0ac946500dd0046008805a80c312a40c484f900a206aa02ec0a3009f04740b6800f217604f49464019814601f2008c01101fe1d3a008c01101fe04b2008c011012e039407f80928023057407a80e5003202840ad806901fe013c28a833d01e200443878185042a141c2de816f03fa017406283ef022d013e04e815d01ea0394050815b00d203fc37680ab297a00cc08893d90a0e01840338103036e00446d885bd02d6013c0fe40ab81ca029604880a382a606d40b6409d81ca0064050815b02ba03fc28496a1036e054c094850b096a189c0b6403b835e1952007c03b04d2092c856400b814203f441d955b001e002c14d409b81e21b3c0b6406380c63f6408c400380060092046d35102d9021622f81c8804f009c042915b04964572042c26f04d2459203cc1a900f24064134901c80ff055c79c4079835207ac125901680df058c859826f1e8100fe01f91d31f4209a48df4043808650940ae8061809a4f64306931f02b601a403a8db1025d0166087815b00d201d4130404380c202442b38d5f27f2010c02c8a4f039207cc81f82a880c301640f8937700821aa40f8806f0ace01f202cd2bb0122159c01293f90e82010a022c2a90e9e010a01dcf3d04ca3cda013cf691ece09947b6402181ca03fc01d8059004200cc0e68027024a01140f880af0daa19ac000814905520f94824915522520d2c1e0854f0419011607280ff00c20082013c0e501fe00840e680330076087c351402180b203fc0728021012e07dc05780a3008a52f4913955b25ee32ac1d48609011a009c9de891d181e04945fe4045804203fc072809c8043016401d80e501fe075c03f80e501fe00ec02c808503ae056c010955b00f201143048ee1207e303a042c1d702b6074409d874f00fe52f4010955b0e1e02ac28a94e9207e0aa401f91232272096c7d0407f8e9e02440218d5f052a0aa203cc02127b101860e680330076082202cc1fb02ba056c07280fb01ea01641f883ed04e6018428394650a124f6401386091dc2019c10282a3181d019e06f811080c301641f881fb02ba03d407d83ed04e603fc3a7803b01ca0184032c0df02a5018635180910086357c15481bb056e04c202cc1fb02ba03d407d80e500b252f40a0958707de09ea02cc1fb02ba03ec0fc8cab0142056c072806901fe016435a850700ae01840328091049e04da032c15d0a0e073435181e1045e05240fa406180b203940fd815d0a0e03fc02e81cd0e0a05b202ec1fb01ca03fc0488d5f05be053a02cc1fb02ba03d40fc815b03e603fc072814128ca14249ec8045009f01641f9875105be53a46af870f0376013a02cc0e503f6057407a93d90c1251940ad80ff07de3b840a7404f827600fc827902123e63e8416391228077121c0a080e504fa0a24243806901fe04ec35a80570142013c0ae815b007607346af807928ae12d49fd8f5f057e3e743288677064605bc37c804303ca03b41e0806702ee215201dc04f02ba03941448251090e074402c815900ba3c6c01d846f10721f4c03081f31e5205840c1837f071a09ec7a540619e36056c0ae81d103fa3d9c03a820f02be0afa02ec0e5009e121c02c8159051209440fc8f67090e024431e815303aa1d6c0fa4059809e121c048815d01f633d40a9404f81ca121c07f809c808b1bfc0554027804e01140c3815b0a2a024400d8045030e009c376815b00424f649a88123000d011600d80270dda))) (q (ReplayFast.packedGroup 6 0x960098024808b004c17840439e1a003201fc011196500f60088b5680770da4006402f86aa0032016c0110f2100360068465003702840224017a262084c016400d802629b402a802f000e006c00b816d023a071c02480f3003e003200bc011002600bc53e80070952070c0348239007a005c6fe803e802f004c0088a7d0472156c00b8057052647a200dd36b003612a4259856d00d2011a00dc01326d605b408e95472c1e010c29d801b00d2496401d40578026281a02ac013042644c4074802d836601a4050855f00b5003600980f10366016c02a800d221205e443785150059015607880110026028428d819d16d2156c15c85110b620404023401f81e2004c02a80a10d66002c1128121025e158429c816d04ae347c24c8101016a007a02ac0f101421acc10886af026a2da2025cecf0ac100ce0088032808f028409540458022063a021c0a1057900fe0508752802f15ac00b403b81e64d8a00cc019181d006e10a801a807300643514037800e06c201ac0130075005600980731fb100460088065002a328a008c013002206cc32a4011802a004456e80f1013e119401b804301e2004c01f8087004e0064034801101421b3405d80390a161acc9d093270a1200d474083f500e1010e021801500222b74078809f006e011401cc0f10142036401f8087023205e401c80470e1600d2022c013007e021c0348011016a028467287530ab6017201bc03f002a004401b920706ba2ad201bc01307ce10b401b80f1007e02dc065857d002a00440798087089e10b41f3846503ce05d488883f50656320a01fc013002a299201bc03700490056078801501be051a00ac01304521d0c00a403581e601a46728561009d0056078809f006a00040dc83d7089215f40798113007e19fc00a403f809e4bdc03e403580222b9c3a180f100021d3c9aa8009006a03cc04f4035842601a401a81a3025d00d6109855d025d00b6079805c803f03cc0b680910cd2050404880cf003d0066009803505d200b407886e50a32028402d80190632158200cc02d282e00640088aab0026009463e8008807b004c03d4035805a1b94078905d0d9a05049dd8518805f004c074402d82a6006406f801301c628d2014c45b01a9005621681c4802700bc078862f0142011404f814702f6006415f803d02b604a400a84e309d21454255850b019a006c0f480130296303a009c791250e0b7c171801308d208ea00dc7730a7a04ba00ac0f1005e027c01e815b025218bc050817b057e03ec0a3804502da00fc24980150dc21b7c12980c701ed0056017862f01e2027c050817b057e05b40a380fb007a056c094803f0a0e015c2778029005a04ec00a820710b61ef400c801b25aa358c7928c0f005e04ec38086ff223e097c7cd401b81e200bc04f80a102f6051c07d862f057e00f40ad812902da00fc283801b09de00d47d4403f8142142c27d8707271235fc3568bbd18b60a3201ec083005d00a6b0e800b048a0384017813b149e342c0938a3719e6146c0a980b309da139c75685bb007e012c2758791210e400c376820310ae49fc231908b1062420a00ac05b002a3ce4014802f0166015401e8057005e03cc005908720560fe40c89131001100f601e8055805e015c05980f30e9e00041f482a8807b00bc84384f5055a42ec1c5905f285611d497940298052421c005802f005200f407980b3037e062a025c18b1412072201ec05702aa01fa014c0152152012c005802f01e6015401f84f5005200f40ae80632d0500f601784f5256600f47ad4055805e0b5427a92b31eb600bc27a803d89de00f482f806b0cca3dcc02a88410585015631d927f0591012e017800b009600bc079800b007e28dc0e4404b8166024402c815c805300bc10b8215014e33f200ad0a900160204014805500ce057400a804b012201662838058809702040ad807502ba002c959805f05aa012ca2a96830b0a0c2423483f880bf020483a866500be00bc09d8b6d090205fa00ac0152055019e00a902b005e002c050811b02ca072202ac01500a9018e1848efe80ab02048158145037900b601780f300dd00a6005802d00ee0154031802922dd018e016808100c50156016808100aa018e02b818880ab002c0168077024a00bc34c818a805b0054815808102b605741758156802b005401681d9210d00b602b80dd001601dc040818900531c240b64015810200a415a905f29be005401482b520be020402b81d300c5005601482b520be0a740408015031100a602a802916da00b40408063801640141cd815080af02640174055a152017c040802f0276023c3da92e900ae015404c800b005e01dc1e5818902e6068434c8a9307f62a9c08a8733150101560ed90b9010201540ae40578a9e1984162405583a642a4802802f00be04ec04787b7254e015400d850704f64264054905e80ab00bc1bf839f0736417c0a182630c7618e48e884ef232900be02d800b005d012608785b90ee649642bd4043804e016a002c007000901060238062807f02141fc40278016167200cc29d01e2012400c93bb0142009c27180ca804f002c03480490032009c07880a101960a7401f859d297a33a42b0403f80e6010a00cc04901e2028414e850d003201cc020803f09d6032a00cc055004e0a7400c8db280ab0a740508141009203c4336863d2932) (q (ReplayFast.packedGroup 4 0x4018802100f10006008801b001e44c402d85670ad2002c09f8009008e008400080190ebe004c1f5801c8043006c007845f241e00e200cc04900123cf2008c01b001e44c402d85670092002411c800d01ce3e2c0da8f94801f003c02d8009002203cc02480690066339402681ab0a0e089c027400f8012010a005c00b0092002400c806900663ce4672939f00a2556c113800e8033002c024829300123cea005c0090032004400d913103a205a450480750396002c004801981e60182005c01b226205a45048075023e00240e8875d0032002c0488567005500660e881ca802708e412080188023139400180208013000c00481d10026028400d845f2b7244c408f821303a2016c01181b309d613c49ad88b702de04bc08c816d028210340e780d30d6a21ecb458e0b19a6024a005c01100ae039a001c00b006a00a463e80b702ca000a014c00b006e006a005c00b008200a401ac03b0069002e01a800b005200ee00a80448017063401a8005001600ec5444035831a016402a803f006a001c20a803c80b34d5401f40458472003485d404198fa009200ac0110145004e00980450029004e08e81330082004a00ac0150231004600881c28063004401840578022025202ac01115ed004e0099108801b0a440064049810e0032023c0110211) (ReplayFast.packedGroup 2 0xa1004600b40008005002e0004001800500b603cc003805500d2002400f802f15290026000800700aa001402d80f304720034050811d002a01a4025400180b6000407980530049000602d80270092006c007913100b6002c00485670022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38550 : (runProg 6 (evenMask 217) (s38550,get4 s38550 0) p38550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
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
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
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
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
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
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h42 h60 h62 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s38550 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,(R (R Z7189 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z614 u80 80),(R Z4739 u91 91),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1477 29),Z5368,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2491 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z141,Z3769,(R (R (R Z7422 u16 16) u64 64) u80 80),Z141⟩,⟨Z943,Z4905,Z943,Z943⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5588 u91 91),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u60 Z2633 60),Z6518,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u102 Z292 102),Z4071,Z7516,(R u102 Z292 102)⟩,⟨Z1105,Z5059,Z1105,Z1105⟩,⟨(R (R Z1894 u38 38) u39 39),Z6004,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u24 Z2859 24),Z6696,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z480,Z4328,Z7734,Z480⟩,⟨Z1310,Z5211,Z1310,Z1310⟩,⟨Z2249,Z6164,Z2249,Z2249⟩,⟨(R u63 Z3229 63),Z6850,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,Z7281,(R u65 Z30 65)⟩,⟨(R Z695 u16 16),(R Z4772 u91 91),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1498 93),Z5427,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2518 113),Z6362,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z177,Z3825,(R (R Z7449 u16 16) u80 80),Z177⟩,⟨Z991,Z4932,Z991,Z991⟩,⟨(R Z1787 u39 39),(R Z5653 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2678 u124 124),Z6558,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z332,Z4130,Z7554,Z332⟩,⟨(R u24 Z1154 24),Z5089,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z6042 u16 16) u80 80),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u113 Z2934 113),Z6761,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z513,Z4426,(R Z7753 u64 64),Z513⟩,⟨Z1353,Z5242,Z1353,Z1353⟩,⟨(R (R Z2294 u106 106) u124 124),Z6210,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3320,Z6872,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,Z7316,(R u65 Z62 65)⟩,⟨(R Z772 u80 80),(R Z4801 u91 91),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5466 u42 42) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2551 113),(R Z6400 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z193,Z3881,(R (R (R Z7465 u16 16) u80 80) u104 104),Z193⟩,⟨(R u24 Z1007 24),Z4962,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1823,(R (R Z5732 u42 42) u106 106),Z1823,Z1823⟩,⟨(R Z2757 u38 38),Z6592,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z357,Z4174,(R Z7610 u104 104),Z357⟩,⟨(R Z1199 u88 88),Z5121,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z6790 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z551,(R Z4492 u91 91),Z7788,Z551⟩,⟨Z1380,(R (R Z5292 u42 42) u106 106),Z1380,Z1380⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6260,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3373,Z6989,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3719,(R (R Z7404 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z906,(R Z4838 u91 91),Z906,Z906⟩,⟨(R u93 Z1593 93),(R Z5526 u91 91),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2589 49),Z6440,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3998,(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z271 u38 38)⟩,⟨Z1039,(R Z4997 u91 91),Z1039,Z1039⟩,⟨Z1840,Z5958,Z1840,Z1840⟩,⟨(R u103 Z2819 103),Z6630,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4228 u42 42) u106 106),Z7702,(R u1 Z408 1)⟩,⟨(R u24 Z1217 24),Z5178,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2220,Z6128,Z2220,Z2220⟩,⟨(R u60 Z3062 60),Z6815,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z580,(R (R Z4562 u42 42) u106 106),(R (R Z7816 u64 64) u104 104),Z580⟩,⟨(R u60 Z1428 60),Z5330,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6300 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3452,Z7082,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R (R Z7197 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z618,Z4745,Z618,Z618⟩,⟨(R u93 Z1486 93),Z5378,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z160,Z3793,(R (R Z7437 u16 16) u80 80),Z160⟩,⟨Z960,Z4910,Z960,Z960⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5594 u91 91),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u60 Z2648 60),(R Z6530 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z302,Z4082,Z7524,Z302⟩,⟨Z1127,(R (R Z5066 u42 42) u106 106),Z1127,Z1127⟩,⟨(R u102 Z1970 102),Z6014,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2871,(R Z6710 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z491,Z4348,Z7739,Z491⟩,⟨Z1322,Z5217,Z1322,Z1322⟩,⟨(R u60 Z2259 60),Z6178,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6856 u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R (R Z7298 u16 16) u80 80),Z35⟩,⟨(R Z719 u80 80),Z4780,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1502 29),Z5437,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),Z6374,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z181,Z3860,(R (R (R Z7453 u16 16) u80 80) u104 104),Z181⟩,⟨(R u24 Z995 24),Z4942,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u103 Z1796 103),(R (R (R Z5665 u42 42) u91 91) u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2688 49),(R Z6566 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u103 Z336 103),Z4137,Z7578,(R u103 Z336 103)⟩,⟨Z1161,Z5096,Z1161,Z1161⟩,⟨Z2050,Z6050,Z2050,Z2050⟩,⟨(R u62 (R u60 Z2947 60) 62),Z6770,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z522,(R (R Z4443 u42 42) u106 106),(R Z7769 u104 104),Z522⟩,⟨Z1357,(R (R (R Z5251 u42 42) u91 91) u106 106),Z1357,Z1357⟩,⟨(R (R u45 Z2312 45) u61 61),Z6224,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3328,Z6894,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3653,Z7343,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4809,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),(R (R Z5489 u42 42) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2555 113),Z6414,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3886,(R (R Z7469 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z1018,Z4974,Z1018,Z1018⟩,⟨Z1827,Z5739,Z1827,Z1827⟩,⟨(R u102 Z2772 102),(R Z6600 u64 64),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u24 Z365 24),Z4196,Z7618,(R u24 Z365 24)⟩,⟨(R u24 Z1205 24),(R (R (R Z5131 u42 42) u91 91) u106 106),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2198,Z6090,Z2198,Z2198⟩,⟨(R u63 Z3018 63),Z6795,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z561 u91 91),Z4513,(R Z7801 u104 104),(R Z561 u91 91)⟩,⟨Z1385,Z5299,Z1385,Z1385⟩,⟨(R u109 Z2359 109),Z6270,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3384,(R (R Z7068 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,(R (R Z7408 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z922,(R Z4844 u91 91),Z922,Z922⟩,⟨Z1639,(R (R Z5535 u42 42) u106 106),Z1639,Z1639⟩,⟨(R u113 Z2602 113),(R Z6448 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4021 u42 42) u106 106),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u102 Z277 102)⟩,⟨(R u29 Z1044 29),Z5006,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1852,Z5974,Z1852,Z1852⟩,⟨(R u103 Z2832 103),Z6644,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4258,(R Z7708 u104 104),(R u65 Z434 65)⟩,⟨(R u24 Z1221 24),Z5194,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2225,(R Z6138 u104 104),Z2225,Z2225⟩,⟨(R u60 Z3072 60),(R Z6831 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z593,Z4568,Z7821,Z593⟩,⟨(R u60 Z1433 60),Z5336,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2456 u64 64),(R (R Z6310 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3460,Z7088,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3561,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4757,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),Z5403,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z165,Z3800,(R (R Z7441 u16 16) u80 80),Z165⟩,⟨Z981,Z4916,Z981,Z981⟩,⟨(R (R Z1737 u38 38) u42 42),Z5603,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2664,(R Z6538 u104 104),Z2664,Z2664⟩⟩,⟨⟨Z321,(R (R Z4095 u42 42) u106 106),Z7532,Z321⟩,⟨(R Z1142 u88 88),Z5073,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),Z6022,(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6729,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z502,(R Z4374 u91 91),(R Z7743 u104 104),Z502⟩,⟨Z1329,(R (R Z5228 u42 42) u106 106),Z1329,Z1329⟩,⟨Z2273,Z6190,Z2273,Z2273⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z6860 u104 104),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R (R Z7305 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z724,Z4788,Z724,Z724⟩,⟨(R u29 Z1506 29),(R (R (R Z5447 u42 42) u91 91) u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2527 49),Z6384,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z185,Z3868,(R (R Z7457 u16 16) u80 80),Z185⟩,⟨Z999,Z4952,Z999,Z999⟩,⟨(R u103 Z1808 103),(R (R (R Z5688 u42 42) u91 91) u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2720 113),Z6574,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z343,Z4150,Z7586,Z343⟩,⟨Z1190,(R (R Z5108 u42 42) u106 106),Z1190,Z1190⟩,⟨(R (R Z2054 u38 38) u39 39),Z6062,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z6780 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z530,(R Z4471 u91 91),(R Z7773 u104 104),Z530⟩,⟨Z1363,Z5258,Z1363,Z1363⟩,⟨(R u109 Z2317 109),Z6238,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3337,(R (R Z6935 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,(R Z7387 u64 64),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4819 u42 42) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z5499,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,Z6422,Z2575,Z2575⟩⟩,⟨⟨(R Z244 u101 101),Z3982,(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z244 u101 101)⟩,⟨Z1025,(R (R Z4984 u42 42) u106 106),Z1025,Z1025⟩,⟨Z1831,(R (R Z5770 u42 42) u106 106),Z1831,Z1831⟩,⟨(R Z2782 u126 126),(R Z6608 u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z380,(R Z4206 u91 91),(R Z7631 u64 64),Z380⟩,⟨(R u24 Z1209 24),(R (R Z5141 u42 42) u106 106),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2210,(R Z6098 u64 64),Z2210,Z2210⟩,⟨(R (R Z3049 u91 91) u124 124),Z6803,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z565,(R (R Z4526 u42 42) u106 106),(R Z7805 u104 104),Z565⟩,⟨(R u60 Z1417 60),(R Z5315 u91 91),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6280,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3413,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R (R Z7413 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z927,Z4855,Z927,Z927⟩,⟨(R Z1655 u80 80),(R (R Z5544 u42 42) u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2612 113),Z6500,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z284,Z4034,Z7492,Z284⟩,⟨(R u93 Z1077 93),Z5015,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1859,Z5986,Z1859,Z1859⟩,⟨Z2843,Z6660,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z452 65),Z4274,Z7712,(R u65 Z452 65)⟩,⟨Z1254,Z5198,Z1254,Z1254⟩,⟨Z2236,Z6146,Z2236,Z2236⟩,⟨(R (R u60 Z3078 60) u64 64),Z6839,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z600,(R (R Z4655 u42 42) u106 106),(R Z7836 u64 64),Z600⟩,⟨Z1456,Z5347,Z1456,Z1456⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6316 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3467,Z7093,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,Z7259,(R u65 Z26 65)⟩,⟨Z671,Z4768,Z671,Z671⟩,⟨(R u93 Z1494 93),Z5421,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2514 113),Z6350,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z173,Z3820,(R (R (R Z7445 u16 16) u80 80) u104 104),Z173⟩,⟨(R Z986 u91 91),(R Z4925 u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u102 Z1757 102),(R (R Z5633 u42 42) u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2673,Z6548,Z2673,Z2673⟩⟩,⟨⟨Z328,Z4106,Z7546,Z328⟩,⟨Z1146,(R (R Z5081 u42 42) u106 106),Z1146,Z1146⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z6030,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨(R u113 Z2921 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z509 u106 106),Z4382,(R (R Z7747 u64 64) u104 104),(R Z509 u106 106)⟩,⟨Z1344,Z5236,Z1344,Z1344⟩,⟨(R (R Z2289 u106 106) u124 124),Z6198,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z3316 u124 124) u126 126),Z6864,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,Z7310,(R u1 Z43 1)⟩,⟨(R Z749 u16 16),Z4794,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5457 u42 42) u106 106),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2531 49),Z6392,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z189,Z3876,(R (R (R Z7461 u16 16) u80 80) u104 104),Z189⟩,⟨Z1003,Z4956,Z1003,Z1003⟩,⟨Z1819,(R Z5698 u91 91),Z1819,Z1819⟩,⟨(R u62 Z2743 62),Z6584,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z347,(R (R Z4164 u42 42) u106 106),Z7599,Z347⟩,⟨(R Z1195 u88 88),(R Z5115 u91 91),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6070 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z6785 u16 16) u80 80) u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z542,(R (R (R Z4487 u42 42) u91 91) u106 106),(R Z7781 u64 64),Z542⟩,⟨Z1369,Z5264,Z1369,Z1369⟩,⟨(R u109 Z2323 109),Z6252,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3353,(R (R Z6944 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R (R Z7400 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z883,(R Z4826 u91 91),Z883,Z883⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5516,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2579 49),Z6432,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z261,Z3991,(R (R Z7477 u16 16) u80 80),Z261⟩,⟨Z1035,(R Z4991 u91 91),Z1035,Z1035⟩,⟨Z1835,(R (R Z5843 u42 42) u106 106),Z1835,Z1835⟩,⟨(R u63 Z2802 63),(R Z6620 u104 104),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4214,Z7694,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1213 24),(R (R Z5150 u42 42) u106 106),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2215,(R (R Z6112 u16 16) u80 80),Z2215,Z2215⟩,⟨(R u60 Z3055 60),Z6809,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z573,Z4534,(R Z7809 u104 104),Z573⟩,⟨(R u60 Z1422 60),Z5321,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6290 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3427,(R (R Z7078 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R (R Z7417 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z933,(R (R Z4883 u42 42) u106 106),Z933,Z933⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5572,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2616 113),Z6508,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4058,Z7499,(R u102 Z288 102)⟩,⟨Z1095,Z5042,Z1095,Z1095⟩,⟨(R Z1866 u104 104),Z5994,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u24 Z2850 24),Z6680,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z465,Z4316,Z7724,Z465⟩,⟨(R u93 Z1287 93),Z5204,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2240,Z6156,Z2240,Z2240⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6845,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z607,(R (R Z4660 u42 42) u106 106),Z7843,Z607⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5357 u91 91),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6322 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3495,Z7158,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R (R Z7191 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z615,Z4740,Z615,Z615⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5375 u42 42) u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2495 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z148,Z3771,(R (R Z7434 u16 16) u80 80),Z148⟩,⟨Z957,Z4907,Z957,Z957⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5591 u42 42) u91 91) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 Z2645 60),Z6520,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4074 u91 91),Z7519,(R u102 Z293 102)⟩,⟨(R u24 Z1107 24),Z5060,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u102 Z1967 102),Z6006,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2861 u64 64),(R Z6698 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z483 u42 42),Z4330,Z7735,(R Z483 u42 42)⟩,⟨Z1316,Z5212,Z1316,Z1316⟩,⟨(R u60 Z2250 60),(R Z6166 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6851,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R Z7291 u64 64),(R u65 Z31 65)⟩,⟨Z696,Z4773,Z696,Z696⟩,⟨(R u93 Z1499 93),Z5432,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2519 113),Z6364,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z178,Z3827,(R (R Z7450 u16 16) u80 80),Z178⟩,⟨Z992,Z4939,Z992,Z992⟩,⟨(R Z1788 u39 39),(R (R (R Z5656 u42 42) u91 91) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2679 u124 124),Z6560,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u103 Z333 103),Z4132,Z7555,(R u103 Z333 103)⟩,⟨(R u24 Z1155 24),Z5091,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2047,(R (R Z6044 u16 16) u80 80),Z2047,Z2047⟩,⟨(R u113 Z2939 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z516,Z4430,Z7754,Z516⟩,⟨Z1354,Z5243,Z1354,Z1354⟩,⟨(R u45 Z2297 45),Z6216,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3321,(R Z6873 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,Z7318,(R u65 Z63 65)⟩,⟨(R Z773 u80 80),Z4802,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1532 93),Z5468,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2552 113),Z6408,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z194,Z3882,(R (R (R Z7466 u16 16) u80 80) u104 104),Z194⟩,⟨(R u24 Z1008 24),Z4968,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1824,(R (R Z5733 u42 42) u106 106),Z1824,Z1824⟩,⟨(R u102 Z2763 102),Z6594,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u24 Z359 24),Z4176,Z7612,(R u24 Z359 24)⟩,⟨(R u24 Z1202 24),Z5122,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2191,Z6084,Z2191,Z2191⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z6791 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z556,(R Z4493 u91 91),(R Z7797 u104 104),Z556⟩,⟨Z1382,(R (R Z5293 u42 42) u106 106),Z1382,Z1382⟩,⟨(R u45 Z2333 45),(R Z6262 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3375,(R (R Z7015 u64 64) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,(R (R Z7405 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z907,(R Z4839 u91 91),Z907,Z907⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5527 u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u49 Z2590 49),Z6442,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4002 u91 91),(R (R Z7484 u16 16) u80 80),(R Z273 u38 38)⟩,⟨(R Z1040 u88 88),(R Z4998 u91 91),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1846,Z5962,Z1846,Z1846⟩,⟨Z2820,Z6636,Z2820,Z2820⟩⟩,⟨⟨(R u1 Z414 1),Z4232,(R Z7705 u104 104),(R u1 Z414 1)⟩,⟨(R u24 Z1218 24),Z5179,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2222,Z6130,Z2222,Z2222⟩,⟨(R u60 Z3066 60),(R Z6817 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z581,(R (R Z4563 u42 42) u106 106),(R (R Z7817 u64 64) u104 104),Z581⟩,⟨(R u60 Z1429 60),(R (R Z5333 u42 42) u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2421 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3454,Z7084,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R (R Z7198 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4747,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),(R (R Z5397 u42 42) u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z162,Z3794,(R (R Z7438 u16 16) u80 80),Z162⟩,⟨Z962,Z4911,Z962,Z962⟩,⟨(R (R Z1734 u38 38) u42 42),Z5598,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2651,(R Z6532 u64 64),Z2651,Z2651⟩⟩,⟨⟨Z308,Z4083,Z7525,Z308⟩,⟨Z1128,Z5067,Z1128,Z1128⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),Z6016,(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨Z2877,(R Z6712 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z496,Z4350,(R Z7740 u64 64),Z496⟩,⟨Z1323,Z5218,Z1323,Z1323⟩,⟨Z2260,Z6180,Z2260,Z2260⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6857 u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R (R (R Z7299 u16 16) u80 80) u104 104),(R u1 Z36 1)⟩,⟨(R Z720 u80 80),Z4784,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1503 29),Z5438,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2524 49),Z6376,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z182,Z3861,(R (R Z7454 u16 16) u80 80),Z182⟩,⟨(R u24 Z996 24),(R (R Z4945 u42 42) u106 106),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u103 Z1797 103),(R Z5666 u91 91),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2693 49),(R Z6568 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z340,Z4138,Z7581,Z340⟩,⟨Z1167,Z5097,Z1167,Z1167⟩,⟨(R (R Z2051 u38 38) u39 39),Z6052,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u62 Z2953 62),(R Z6771 u104 104),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z524,Z4449,(R Z7770 u104 104),Z524⟩,⟨Z1358,(R Z5252 u91 91),Z1358,Z1358⟩,⟨(R u109 Z2313 109),Z6228,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3329,Z6918,Z3329,Z3329⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R Z7375 u104 104),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4814 u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),(R (R Z5490 u42 42) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2556 113),Z6416,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3974,(R (R Z7470 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1019,(R Z4979 u91 91),Z1019,Z1019⟩,⟨Z1828,Z5743,Z1828,Z1828⟩,⟨Z2773,(R Z6602 u104 104),Z2773,Z2773⟩⟩,⟨⟨Z366,Z4198,Z7620,Z366⟩,⟨(R u24 Z1206 24),(R Z5132 u91 91),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2199,Z6092,Z2199,Z2199⟩,⟨(R (R Z3046 u124 124) u127 127),Z6797,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z562 u91 91),Z4514,(R (R Z7802 u64 64) u104 104),(R Z562 u91 91)⟩,⟨Z1413,Z5303,Z1413,Z1413⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6272,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3385,(R (R Z7069 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R (R Z7409 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z923,(R Z4845 u91 91),Z923,Z923⟩,⟨Z1645,Z5536,Z1645,Z1645⟩,⟨(R u113 Z2603 113),Z6494,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z281,(R (R Z4023 u42 42) u106 106),(R (R (R Z7488 u16 16) u64 64) u80 80),Z281⟩,⟨Z1065,Z5007,Z1065,Z1065⟩,⟨Z1853,Z5976,Z1853,Z1853⟩,⟨(R Z2835 u127 127),Z6648,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4262,(R Z7709 u104 104),(R u65 Z441 65)⟩,⟨(R u24 Z1224 24),Z5195,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2229,(R Z6140 u104 104),Z2229,Z2229⟩,⟨(R (R u60 Z3074 60) u64 64),Z6832,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z594,Z4574,(R Z7832 u64 64),Z594⟩,⟨Z1450,Z5341,Z1450,Z1450⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6312 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3462,Z7089,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,Z7245,(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4758,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),Z5404,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z166,Z3813,(R (R Z7442 u16 16) u80 80),Z166⟩,⟨(R Z983 u91 91),Z4921,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u102 Z1750 102),Z5604,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2666,(R Z6540 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R Z322 u39 39),Z4099,Z7533,(R Z322 u39 39)⟩,⟨(R Z1143 u88 88),Z5074,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2021 103),Z6024,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6730 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z506,(R Z4375 u91 91),(R Z7744 u104 104),Z506⟩,⟨Z1330,Z5229,Z1330,Z1330⟩,⟨Z2275,Z6192,Z2275,Z2275⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z6861 u104 104),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨(R Z746 u16 16),Z4789,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5448 u91 91),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2528 49),Z6386,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z186,Z3873,(R (R Z7458 u16 16) u80 80),Z186⟩,⟨(R u24 Z1000 24),Z4953,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u103 Z1809 103),(R (R (R Z5689 u42 42) u91 91) u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2731 u101 101),Z6576,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R u103 Z344 103),Z4152,(R Z7587 u64 64),(R u103 Z344 103)⟩,⟨Z1191,Z5109,Z1191,Z1191⟩,⟨(R Z2055 u39 39),Z6064,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z6782 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z531,(R Z4474 u91 91),(R Z7774 u104 104),Z531⟩,⟨Z1364,(R (R Z5261 u42 42) u106 106),Z1364,Z1364⟩,⟨(R u109 Z2318 109),Z6240,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3339,(R (R (R Z6938 u16 16) u80 80) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R Z7394 u64 64),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4820,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),Z5510,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2576 49),Z6424,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,Z3986,(R (R Z7474 u16 16) u80 80),Z247⟩,⟨Z1029,Z4985,Z1029,Z1029⟩,⟨Z1832,Z5779,Z1832,Z1832⟩,⟨Z2787,(R Z6612 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4210,(R Z7632 u64 64),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1210 24),Z5142,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2211,Z6106,Z2211,Z2211⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z6805 u64 64),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z567,(R (R Z4527 u42 42) u106 106),(R Z7806 u104 104),Z567⟩,⟨Z1418,Z5316,Z1418,Z1418⟩,⟨(R u45 Z2386 45),Z6282,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3417,(R (R Z7075 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R (R Z7414 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z930,(R (R Z4861 u42 42) u106 106),Z930,Z930⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5566 u42 42) u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),(R Z6502 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z285,Z4036,Z7494,Z285⟩,⟨(R u93 Z1082 93),(R (R Z5036 u42 42) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,Z5988,Z1860,Z1860⟩,⟨(R u24 Z2844 24),Z6664,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z455,(R (R Z4286 u42 42) u106 106),Z7720,Z455⟩,⟨(R u29 Z1255 29),(R (R Z5201 u42 42) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2237,Z6148,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6840 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z601,(R (R Z4656 u42 42) u106 106),Z7840,Z601⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5352 u91 91),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨Z2467,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2467,Z2467⟩,⟨Z3488,Z7123,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,Z7262,(R u65 Z27 65)⟩,⟨(R Z692 u16 16),Z4769,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5424 u42 42) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),Z6352,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z174,Z3821,(R (R Z7446 u16 16) u80 80),Z174⟩,⟨(R Z988 u91 91),Z4927,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R Z1762 u106 106),(R (R Z5634 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2675 u124 124),Z6552,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z329,Z4122,Z7549,Z329⟩,⟨(R Z1147 u88 88),Z5082,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z6034,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨(R u113 Z2927 113),Z6755,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z510 u106 106),Z4402,Z7748,(R Z510 u106 106)⟩,⟨Z1347,Z5237,Z1347,Z1347⟩,⟨(R (R Z2291 u106 106) u124 124),Z6200,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3317,Z6869,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,Z7311,(R u1 Z44 1)⟩,⟨Z750,Z4795,Z750,Z750⟩,⟨(R u93 Z1527 93),Z5458,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),Z6394,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z190,Z3878,(R (R (R Z7462 u16 16) u80 80) u104 104),Z190⟩,⟨Z1004,(R (R Z4959 u42 42) u106 106),Z1004,Z1004⟩,⟨Z1820,(R (R Z5710 u42 42) u106 106),Z1820,Z1820⟩,⟨(R u62 Z2745 62),Z6586,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z353,Z4165,(R Z7605 u104 104),Z353⟩,⟨(R Z1196 u88 88),Z5116,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6072 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R (R Z6786 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z543,(R (R (R Z4488 u42 42) u91 91) u106 106),Z7782,Z543⟩,⟨Z1370,(R (R Z5270 u42 42) u106 106),Z1370,Z1370⟩,⟨(R u109 Z2324 109),Z6254,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3357,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3696,(R (R Z7401 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z894,Z4828,Z894,Z894⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5521 u91 91),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2586 49),Z6434,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z268,Z3992,(R (R (R Z7478 u16 16) u64 64) u80 80),Z268⟩,⟨(R Z1036 u88 88),(R Z4992 u91 91),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1836,Z5853,Z1836,Z1836⟩,⟨(R u63 Z2805 63),(R Z6622 u104 104),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4215,(R Z7697 u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1214 24),(R (R Z5172 u42 42) u106 106),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2217,Z6114,Z2217,Z2217⟩,⟨(R u60 Z3056 60),(R Z6810 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z574,Z4536,(R (R Z7811 u64 64) u104 104),Z574⟩,⟨(R u60 Z1423 60),Z5322,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2409 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3432,(R (R Z7079 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R (R Z7418 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z934,(R (R Z4884 u42 42) u106 106),Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5573,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2617 113),Z6510,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4062,(R Z7500 u64 64),(R u102 Z289 102)⟩,⟨(R u24 Z1096 24),Z5043,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1867 u104 104),Z5996,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2852,Z6690,Z2852,Z2852⟩⟩,⟨⟨Z470,Z4318,Z7730,Z470⟩,⟨(R u93 Z1299 93),Z5208,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2241,Z6158,Z2241,Z2241⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6846,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z611,Z4735,Z7849,Z611⟩,⟨(R Z1465 u124 124),(R Z5358 u91 91),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6324 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3496,Z7164,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R (R (R Z7194 u16 16) u80 80) u104 104),(R u1 Z8 1)⟩,⟨(R Z616 u80 80),Z4741,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1484 93),Z5376,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2497 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z158,Z3774,(R (R Z7435 u16 16) u80 80),Z158⟩,⟨Z958,Z4908,Z958,Z958⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5592 u91 91),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u60 Z2646 60),Z6524,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z294,(R Z4075 u91 91),(R Z7521 u64 64),Z294⟩,⟨(R u24 Z1108 24),(R Z5061 u91 91),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u102 Z1968 102),Z6008,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2867,Z6704,Z2867,Z2867⟩⟩,⟨⟨Z486,(R (R Z4343 u42 42) u106 106),Z7736,Z486⟩,⟨Z1317,(R (R Z5215 u42 42) u106 106),Z1317,Z1317⟩,⟨Z2251,(R (R Z6174 u16 16) u80 80),Z2251,Z2251⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6853,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R (R Z7293 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z715,Z4774,Z715,Z715⟩,⟨Z1500,Z5433,Z1500,Z1500⟩,⟨(R u113 Z2521 113),Z6366,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z179,Z3830,(R (R Z7451 u16 16) u80 80),Z179⟩,⟨Z993,(R Z4940 u91 91),Z993,Z993⟩,⟨Z1789,(R Z5657 u91 91),Z1789,Z1789⟩,⟨(R Z2680 u124 124),Z6562,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z334,Z4134,Z7564,Z334⟩,⟨(R u24 Z1158 24),Z5092,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2048,Z6046,Z2048,Z2048⟩,⟨Z2942,Z6766,Z2942,Z2942⟩⟩,⟨⟨Z518,(R (R Z4441 u42 42) u106 106),Z7757,Z518⟩,⟨Z1355,(R Z5247 u91 91),Z1355,Z1355⟩,⟨(R u45 Z2298 45),Z6218,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3323,(R Z6883 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,Z7323,(R u65 Z64 65)⟩,⟨(R Z774 u80 80),Z4803,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1534 93),Z5469,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),Z6410,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u1 Z195 1)⟩,⟨Z1009,(R (R Z4972 u42 42) u106 106),Z1009,Z1009⟩,⟨Z1825,(R (R Z5734 u42 42) u106 106),Z1825,Z1825⟩,⟨Z2764,Z6596,Z2764,Z2764⟩⟩,⟨⟨Z360,Z4190,Z7615,Z360⟩,⟨(R u24 Z1203 24),(R Z5127 u91 91),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2193,Z6086,Z2193,Z2193⟩,⟨(R u60 Z3009 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4494 u91 91),(R Z7798 u104 104),(R Z559 u91 91)⟩,⟨Z1383,(R (R Z5294 u42 42) u106 106),Z1383,Z1383⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6266,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3380,Z7028,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,(R (R Z7406 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z920,(R (R (R Z4842 u42 42) u91 91) u106 106),Z920,Z920⟩,⟨Z1606,(R Z5528 u91 91),Z1606,Z1606⟩,⟨(R u49 Z2591 49),Z6444,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z275,Z4006,(R (R (R Z7485 u16 16) u64 64) u80 80),Z275⟩,⟨(R Z1041 u88 88),Z5002,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1847,(R (R Z5970 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u103 Z2823 103),Z6638,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u1 Z420 1),Z4254,(R Z7706 u104 104),(R u1 Z420 1)⟩,⟨(R u24 Z1219 24),Z5183,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2223,Z6134,Z2223,Z2223⟩,⟨(R u60 Z3067 60),Z6829,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z585,(R (R Z4564 u42 42) u106 106),Z7818,Z585⟩,⟨(R u60 Z1431 60),Z5334,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6308 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3456,Z7085,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R (R Z7199 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4751,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1488 93),(R (R Z5398 u42 42) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2508 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z163,Z3795,(R (R Z7439 u16 16) u80 80),Z163⟩,⟨Z968,(R (R Z4914 u42 42) u106 106),Z968,Z968⟩,⟨(R Z1735 u38 38),(R (R Z5601 u42 42) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2660,Z6534,Z2660,Z2660⟩⟩,⟨⟨Z314,(R (R Z4093 u42 42) u106 106),Z7528,Z314⟩,⟨Z1131,Z5068,Z1131,Z1131⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),Z6018,(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨(R Z2888 u88 88),(R (R Z6716 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z497,Z4354,(R Z7741 u104 104),Z497⟩,⟨Z1327,(R Z5223 u91 91),Z1327,Z1327⟩,⟨(R u60 Z2261 60),Z6182,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3310,(R Z6858 u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R (R Z7300 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z721 u80 80),Z4785,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5439,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2525 49),Z6378,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z183,Z3864,(R (R Z7455 u16 16) u80 80),Z183⟩,⟨Z997,Z4946,Z997,Z997⟩,⟨(R u103 Z1798 103),(R Z5668 u91 91),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2708 113),(R Z6570 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4143 u91 91),Z7582,(R u103 Z341 103)⟩,⟨Z1186,Z5098,Z1186,Z1186⟩,⟨(R (R Z2052 u38 38) u39 39),Z6058,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u62 (R u60 Z2957 60) 62),Z6773,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z525,Z4450,(R Z7771 u104 104),Z525⟩,⟨Z1359,(R Z5253 u91 91),Z1359,Z1359⟩,⟨(R u109 Z2314 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3331,(R (R Z6932 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R (R Z7376 u64 64) u104 104),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4815,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),Z5494,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2557 113),(R Z6418 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3978,(R (R Z7471 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1023,Z4980,Z1023,Z1023⟩,⟨Z1829,(R (R Z5768 u42 42) u106 106),Z1829,Z1829⟩,⟨(R u102 Z2776 102),(R Z6604 u104 104),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u24 Z369 24),Z4200,(R Z7622 u64 64),(R u24 Z369 24)⟩,⟨(R u24 Z1207 24),(R Z5133 u91 91),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2205,Z6094,Z2205,Z2205⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),Z6799,(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z563 u91 91),Z4515,(R Z7803 u104 104),(R Z563 u91 91)⟩,⟨Z1414,Z5313,Z1414,Z1414⟩,⟨Z2382,Z6276,Z2382,Z2382⟩,⟨Z3388,(R (R Z7071 u16 16) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z115 65)⟩,⟨Z924,(R (R Z4852 u42 42) u106 106),Z924,Z924⟩,⟨(R (R Z1653 u80 80) u88 88),Z5537,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),Z6496,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4024 u42 42) u106 106),Z7490,(R u102 Z282 102)⟩,⟨(R u93 Z1070 93),Z5008,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,Z5978,Z1854,Z1854⟩,⟨Z2840,Z6656,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z446 65),(R Z4266 u91 91),(R Z7710 u104 104),(R u65 Z446 65)⟩,⟨(R u24 Z1226 24),(R Z5196 u91 91),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2230,Z6142,Z2230,Z2230⟩,⟨(R (R u60 Z3075 60) u64 64),Z6833,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z595,(R (R Z4651 u42 42) u106 106),Z7833,Z595⟩,⟨Z1451,Z5342,Z1451,Z1451⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6313 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3463,Z7091,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,Z7254,(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4761 u42 42) u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),Z5408,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z167,Z3817,(R (R (R Z7443 u16 16) u64 64) u80 80),Z167⟩,⟨(R Z984 u91 91),Z4923,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u102 Z1751 102),(R (R Z5610 u42 42) u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2667,Z6542,Z2667,Z2667⟩⟩,⟨⟨(R Z323 u39 39),Z4101,Z7536,(R Z323 u39 39)⟩,⟨(R Z1144 u88 88),(R Z5076 u91 91),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2022 103),(R Z6026 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6733 u16 16) u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z507 u106 106),Z4378,(R Z7745 u104 104),(R Z507 u106 106)⟩,⟨Z1335,Z5230,Z1335,Z1335⟩,⟨Z2277,Z6194,Z2277,Z2277⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z6862 u64 64) u104 104),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,Z7307,(R u1 Z41 1)⟩,⟨(R Z747 u16 16),(R (R Z4792 u42 42) u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5449 u91 91),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2529 49),Z6388,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z187,Z3874,(R (R Z7459 u16 16) u80 80),Z187⟩,⟨(R u24 Z1001 24),(R Z4954 u91 91),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1815,(R Z5693 u91 91),Z1815,Z1815⟩,⟨Z2734,Z6578,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4162 u42 42) u106 106),Z7590,(R u103 Z345 103)⟩,⟨Z1193,Z5110,Z1193,Z1193⟩,⟨Z2083,Z6066,Z2083,Z2083⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z6783 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z536,(R Z4476 u91 91),(R (R Z7775 u64 64) u104 104),Z536⟩,⟨Z1365,Z5262,Z1365,Z1365⟩,⟨(R u109 Z2320 109),Z6242,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3351,(R (R Z6941 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z87,Z3689,(R Z7397 u64 64),Z87⟩,⟨(R u113 (R u65 Z875 65) 113),Z4821,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5514 u42 42) u106 106),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2577 49),Z6426,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z249,Z3988,(R (R Z7475 u16 16) u80 80),Z249⟩,⟨Z1030,Z4986,Z1030,Z1030⟩,⟨Z1833,(R (R Z5838 u42 42) u106 106),Z1833,Z1833⟩,⟨(R u63 Z2789 63),(R Z6614 u104 104),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4211,Z7688,(R (R Z401 u80 80) u104 104)⟩,⟨(R u24 Z1211 24),Z5143,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2212,Z6108,Z2212,Z2212⟩,⟨(R (R Z3051 u91 91) u127 127),Z6807,(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z568,Z4529,(R (R Z7807 u64 64) u104 104),Z568⟩,⟨Z1419,Z5317,Z1419,Z1419⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6284,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3422,(R (R Z7076 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u65 Z125 65)⟩,⟨Z931,Z4862,Z931,Z931⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5567 u42 42) u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),(R Z6504 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u102 Z286 102),Z4050,Z7495,(R u102 Z286 102)⟩,⟨(R u93 Z1083 93),(R (R Z5037 u42 42) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,Z5990,Z1864,Z1864⟩,⟨Z2846,Z6668,Z2846,Z2846⟩⟩,⟨⟨Z459,Z4298,(R Z7722 u64 64),Z459⟩,⟨Z1278,Z5202,Z1278,Z1278⟩,⟨Z2238,Z6152,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6841,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z605,(R (R Z4657 u42 42) u106 106),(R Z7841 u64 64),Z605⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5353 u91 91),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨Z2473,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2473,Z2473⟩,⟨Z3489,Z7125,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7266 u104 104),(R u65 Z28 65)⟩,⟨(R Z693 u16 16),Z4770,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1496 93),Z5425,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2516 113),Z6358,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z175,Z3823,(R (R Z7447 u16 16) u80 80),Z175⟩,⟨Z989,(R (R Z4930 u42 42) u106 106),Z989,Z989⟩,⟨Z1765,Z5638,Z1765,Z1765⟩,⟨(R Z2676 u124 124),Z6554,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u103 Z330 103),Z4124,Z7550,(R u103 Z330 103)⟩,⟨Z1148,Z5083,Z1148,Z1148⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z6036,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R u113 Z2928 113),(R Z6756 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z511 u106 106),Z4406,Z7749,(R Z511 u106 106)⟩,⟨Z1348,(R (R Z5240 u42 42) u106 106),Z1348,Z1348⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6202 u104 104),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3318,Z6870,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,Z7313,(R u1 Z45 1)⟩,⟨Z767,Z4799,Z767,Z767⟩,⟨(R u93 Z1528 93),Z5459,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),Z6396,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z191,Z3879,(R (R (R Z7463 u16 16) u80 80) u104 104),Z191⟩,⟨Z1005,Z4960,Z1005,Z1005⟩,⟨Z1821,Z5711,Z1821,Z1821⟩,⟨(R u62 Z2749 62),Z6588,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z354,Z4167,(R Z7606 u104 104),Z354⟩,⟨(R Z1197 u88 88),Z5117,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2128 109),Z6074,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z6787 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z545,(R Z4489 u91 91),Z7784,Z545⟩,⟨Z1375,Z5271,Z1375,Z1375⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6256,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3359,(R Z6951 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3706,(R (R Z7402 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z904,(R (R Z4831 u42 42) u106 106),Z904,Z904⟩,⟨(R u93 Z1581 93),(R Z5522 u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2587 49),Z6436,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3994,(R (R Z7480 u16 16) u80 80),(R Z269 u38 38)⟩,⟨(R Z1037 u88 88),(R (R (R Z4995 u42 42) u91 91) u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1837,Z5954,Z1837,Z1837⟩,⟨(R Z2810 u39 39),(R Z6624 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4216,Z7699,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1215 24),(R (R Z5173 u42 42) u106 106),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2218,Z6116,Z2218,Z2218⟩,⟨(R u60 Z3060 60),Z6811,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z575,Z4538,(R Z7812 u104 104),Z575⟩,⟨Z1425,Z5327,Z1425,Z1425⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6296 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3437,(R (R Z7080 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R (R Z7420 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z936,(R (R Z4885 u42 42) u106 106),Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5577,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2626,Z6512,Z2626,Z2626⟩⟩,⟨⟨Z290,Z4066,Z7513,Z290⟩,⟨(R u24 Z1098 24),Z5057,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1869 u104 104),(R Z5998 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u24 Z2853 24),Z6692,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z471,(R Z4322 u91 91),(R Z7731 u64 64),Z471⟩,⟨(R Z1304 u91 91),Z5209,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2242,Z6160,Z2242,Z2242⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z6848 u104 104),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4737,(R Z7851 u64 64),(R Z612 u80 80)⟩,⟨(R u29 Z1468 29),(R (R Z5366 u42 42) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6326 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3498,(R (R Z7173 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3525,(R (R Z7195 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R Z617 u80 80),(R (R Z4744 u42 42) u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1485 93),Z5377,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2505 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z159,Z3787,(R (R (R Z7436 u16 16) u80 80) u104 104),Z159⟩,⟨Z959,(R Z4909 u91 91),Z959,Z959⟩,⟨Z1712,(R Z5593 u91 91),Z1712,Z1712⟩,⟨Z2647,Z6528,Z2647,Z2647⟩⟩,⟨⟨Z300,Z4078,Z7522,Z300⟩,⟨(R u24 Z1111 24),Z5062,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u102 Z1969 102),Z6012,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2868,(R Z6708 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z488,Z4345,Z7738,Z488⟩,⟨Z1321,Z5216,Z1321,Z1321⟩,⟨(R u60 Z2252 60),(R (R Z6176 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6854,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R (R Z7296 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z718 u80 80),(R (R Z4777 u42 42) u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5436 u42 42) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2522,Z6368,Z2522,Z2522⟩⟩,⟨⟨Z180,Z3854,(R (R (R Z7452 u16 16) u64 64) u80 80),Z180⟩,⟨(R u24 Z994 24),Z4941,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1791 u39 39),(R Z5658 u91 91),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2682 49),Z6564,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4136,(R Z7565 u64 64),(R u103 Z335 103)⟩,⟨Z1160,(R (R Z5095 u42 42) u106 106),Z1160,Z1160⟩,⟨Z2049,Z6048,Z2049,Z2049⟩,⟨Z2946,Z6769,Z2946,Z2946⟩⟩,⟨⟨Z519,(R (R Z4442 u42 42) u106 106),Z7760,Z519⟩,⟨Z1356,(R Z5248 u91 91),Z1356,Z1356⟩,⟨(R u45 Z2305 45),Z6220,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3327,(R (R Z6886 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,Z7330,(R u65 Z65 65)⟩,⟨Z776,(R (R Z4806 u42 42) u106 106),Z776,Z776⟩,⟨Z1553,(R (R Z5488 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u113 Z2554 113),Z6412,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3885,(R (R Z7468 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1017,Z4973,Z1017,Z1017⟩,⟨Z1826,Z5738,Z1826,Z1826⟩,⟨(R u102 Z2770 102),(R Z6598 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u24 Z363 24),Z4194,Z7616,(R u24 Z363 24)⟩,⟨(R u24 Z1204 24),(R Z5128 u91 91),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2197,Z6088,Z2197,Z2197⟩,⟨(R u63 Z3011 63),Z6793,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z560,(R Z4498 u91 91),(R Z7799 u104 104),Z560⟩,⟨Z1384,Z5298,Z1384,Z1384⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6268,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3382,(R (R Z7053 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R (R Z7407 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z921,(R Z4843 u91 91),Z921,Z921⟩,⟨(R (R Z1629 u16 16) u64 64),Z5532,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2600,(R Z6446 u64 64),Z2600,Z2600⟩⟩,⟨⟨Z276,Z4007,(R (R Z7486 u16 16) u80 80),Z276⟩,⟨Z1042,(R (R Z5005 u42 42) u106 106),Z1042,Z1042⟩,⟨Z1848,(R (R Z5972 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u103 Z2829 103),Z6640,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z429,Z4256,(R Z7707 u104 104),Z429⟩,⟨(R u24 Z1220 24),Z5193,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2224,Z6136,Z2224,Z2224⟩,⟨(R u60 Z3068 60),Z6830,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4567,Z7820,(R Z591 u16 16)⟩,⟨(R u60 Z1432 60),Z5335,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2435,(R (R Z6309 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3458,Z7086,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R (R Z7200 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4755,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1489 93),(R (R Z5399 u42 42) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z164,Z3799,(R (R Z7440 u16 16) u80 80),Z164⟩,⟨Z969,Z4915,Z969,Z969⟩,⟨(R Z1736 u42 42),Z5602,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2661,Z6536,Z2661,Z2661⟩⟩,⟨⟨Z317,(R (R Z4094 u42 42) u106 106),Z7529,Z317⟩,⟨Z1140,Z5069,Z1140,Z1140⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z6020,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6724,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z499,Z4370,(R Z7742 u104 104),Z499⟩,⟨Z1328,Z5224,Z1328,Z1328⟩,⟨(R u60 Z2262 60),Z6184,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z6859 u104 104),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R (R Z7302 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z722,(R Z4787 u91 91),Z722,Z722⟩,⟨(R u29 Z1505 29),(R Z5443 u91 91),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),Z6380,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z184,Z3866,(R (R Z7456 u16 16) u80 80),Z184⟩,⟨Z998,Z4947,Z998,Z998⟩,⟨Z1800,(R (R (R Z5687 u42 42) u91 91) u106 106),Z1800,Z1800⟩,⟨(R u113 Z2714 113),(R Z6572 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4146,Z7583,(R u103 Z342 103)⟩,⟨Z1187,Z5104,Z1187,Z1187⟩,⟨(R (R Z2053 u38 38) u39 39),Z6060,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z6779 u16 16) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z529,Z4454,(R Z7772 u104 104),Z529⟩,⟨Z1362,(R Z5254 u91 91),Z1362,Z1362⟩,⟨(R u109 Z2316 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3333,(R (R Z6933 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3666,Z7386,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4816,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5495,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2558 113),(R Z6420 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3980,(R (R Z7472 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1024,Z4981,Z1024,Z1024⟩,⟨Z1830,(R (R Z5769 u42 42) u106 106),Z1830,Z1830⟩,⟨(R u102 Z2779 102),(R Z6606 u104 104),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u24 Z372 24),Z4202,Z7630,(R u24 Z372 24)⟩,⟨(R u24 Z1208 24),Z5138,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2209,Z6096,Z2209,Z2209⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),Z6800,(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z564 u91 91),Z4516,(R Z7804 u104 104),(R Z564 u91 91)⟩,⟨Z1416,Z5314,Z1416,Z1416⟩,⟨(R u45 Z2383 45),Z6278,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3408,(R (R Z7073 u16 16) u80 80),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R (R Z7412 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z926,Z4854,Z926,Z926⟩,⟨(R Z1654 u88 88),Z5538,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2605 113),Z6498,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u102 Z283 102),Z4033,Z7491,(R u102 Z283 102)⟩,⟨(R u93 Z1076 93),(R (R Z5014 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1858,Z5980,Z1858,Z1858⟩,⟨Z2841,Z6658,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z447 65),Z4270,(R (R Z7711 u64 64) u104 104),(R u65 Z447 65)⟩,⟨(R u24 Z1227 24),Z5197,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2235,Z6144,Z2235,Z2235⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6838 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4652 u42 42) u106 106),Z7834,Z599⟩,⟨Z1453,(R (R Z5345 u42 42) u106 106),Z1453,Z1453⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6314 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3465,Z7092,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R Z7257 u104 104),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4764,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),Z5420,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z172,Z3818,(R (R Z7444 u16 16) u80 80),Z172⟩,⟨Z985,Z4924,Z985,Z985⟩,⟨Z1754,(R (R Z5632 u42 42) u106 106),Z1754,Z1754⟩,⟨Z2670,Z6546,Z2670,Z2670⟩⟩,⟨⟨(R Z325 u39 39),Z4102,Z7537,(R Z325 u39 39)⟩,⟨(R Z1145 u88 88),Z5078,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2023 103),(R Z6028 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u49 Z2895 49),Z6741,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z508 u106 106),Z4380,(R Z7746 u104 104),(R Z508 u106 106)⟩,⟨Z1336,(R Z5235 u91 91),Z1336,Z1336⟩,⟨Z2286,Z6196,Z2286,Z2286⟩,⟨(R (R Z3315 u124 124) u127 127),Z6863,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,Z7309,(R u1 Z42 1)⟩,⟨(R Z748 u16 16),Z4793,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5450 u91 91),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2530 49),Z6390,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z188,Z3875,(R (R (R Z7460 u16 16) u64 64) u80 80),Z188⟩,⟨(R u24 Z1002 24),Z4955,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1818,(R Z5694 u91 91),Z1818,Z1818⟩,⟨(R u62 Z2736 62),Z6580,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4163 u42 42) u106 106),Z7591,(R u103 Z346 103)⟩,⟨Z1194,Z5111,Z1194,Z1194⟩,⟨(R Z2107 u42 42),Z6068,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z6784 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z539,(R (R (R Z4486 u42 42) u91 91) u106 106),Z7776,Z539⟩,⟨Z1368,Z5263,Z1368,Z1368⟩,⟨(R u109 Z2321 109),Z6244,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3352,(R (R Z6943 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3690,(R (R Z7398 u16 16) u80 80),Z88⟩,⟨(R u113 (R u65 Z876 65) 113),Z4822,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),Z5515,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2578 49),Z6428,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z255,Z3990,(R (R Z7476 u16 16) u80 80),Z255⟩,⟨Z1031,Z4987,Z1031,Z1031⟩,⟨Z1834,(R (R Z5839 u42 42) u106 106),Z1834,Z1834⟩,⟨(R u63 Z2796 63),(R Z6616 u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4213,Z7690,(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1212 24),Z5144,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2214,(R (R Z6110 u16 16) u80 80),Z2214,Z2214⟩,⟨(R u60 Z3054 60),Z6808,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z569,Z4531,(R Z7808 u104 104),Z569⟩,⟨(R u60 Z1420 60),(R (R Z5320 u42 42) u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2395 45),Z6288,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3424,(R (R Z7077 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R (R Z7416 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z932,Z4864,Z932,Z932⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5568 u42 42) u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),Z6506,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z287,Z4054,Z7498,Z287⟩,⟨Z1091,(R (R Z5038 u42 42) u106 106),Z1091,Z1091⟩,⟨(R Z1865 u104 104),Z5992,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u24 Z2847 24),Z6676,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z460,Z4314,Z7723,Z460⟩,⟨(R u93 Z1286 93),Z5203,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2239,Z6154,Z2239,Z2239⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6843,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z606,(R (R Z4659 u42 42) u106 106),(R Z7842 u64 64),Z606⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R (R Z5356 u42 42) u91 91) u106 106),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6321 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3491,(R (R Z7151 u64 64) u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,(R Z7269 u104 104),(R u65 Z29 65)⟩,⟨(R Z694 u16 16),Z4771,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1497 93),Z5426,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2517 113),Z6360,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z176,Z3824,(R (R Z7448 u16 16) u80 80),Z176⟩,⟨(R u24 Z990 24),Z4931,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1786 u39 39),Z5639,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2677,Z6556,Z2677,Z2677⟩⟩,⟨⟨Z331,Z4126,Z7552,Z331⟩,⟨(R u24 Z1149 24),Z5088,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z6038,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R u113 Z2933 113),Z6758,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,(R Z4422 u91 91),Z7750,Z512⟩,⟨Z1349,Z5241,Z1349,Z1349⟩,⟨(R Z2293 u124 124),Z6206,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3319,Z6871,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z61,Z3642,Z7314,Z61⟩,⟨(R Z771 u80 80),Z4800,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1529 93),Z5460,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2550 113),(R Z6398 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z192,Z3880,(R (R (R Z7464 u16 16) u80 80) u104 104),Z192⟩,⟨(R u24 Z1006 24),Z4961,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1822,Z5712,Z1822,Z1822⟩,⟨(R u62 Z2752 62),Z6590,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u24 Z356 24),Z4170,(R Z7607 u104 104),(R u24 Z356 24)⟩,⟨(R Z1198 u88 88),(R (R Z5120 u42 42) u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2133 u106 106),Z6078,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z6788 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z547,(R Z4490 u91 91),Z7785,Z547⟩,⟨Z1376,Z5273,Z1376,Z1376⟩,⟨Z2329,Z6258,Z2329,Z2329⟩,⟨Z3372,Z6956,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u1 Z92 1)⟩,⟨Z905,Z4834,Z905,Z905⟩,⟨(R u93 Z1582 93),(R (R (R Z5525 u42 42) u91 91) u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2588 49),Z6438,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3996,(R (R Z7481 u16 16) u80 80),(R Z270 u38 38)⟩,⟨(R Z1038 u88 88),(R Z4996 u91 91),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1838,Z5956,Z1838,Z1838⟩,⟨(R u103 Z2816 103),(R (R Z6626 u64 64) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z406,(R (R Z4227 u42 42) u106 106),Z7700,Z406⟩,⟨(R u24 Z1216 24),(R (R Z5174 u42 42) u106 106),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2219,Z6118,Z2219,Z2219⟩,⟨(R u60 Z3061 60),Z6812,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z579,(R (R Z4561 u42 42) u106 106),(R Z7813 u104 104),Z579⟩,⟨(R u60 Z1426 60),(R Z5328 u91 91),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2412 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3451,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R (R Z7421 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z941,Z4904,Z941,Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5587 u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2628,Z6516,Z2628,Z2628⟩⟩,⟨⟨(R u102 Z291 102),Z4070,Z7515,(R u102 Z291 102)⟩,⟨(R u24 Z1099 24),Z5058,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1870 u104 104),(R Z6000 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u24 Z2856 24),Z6694,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z476,Z4326,(R Z7733 u104 104),Z476⟩,⟨Z1307,(R Z5210 u91 91),Z1307,Z1307⟩,⟨(R u60 Z2248 60),Z6162,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6849,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z613 u80 80),Z4738,(R Z7852 u64 64),(R Z613 u80 80)⟩,⟨(R u29 Z1473 29),Z5367,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2490 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3500,(R (R Z7188 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38550 ok38550)
