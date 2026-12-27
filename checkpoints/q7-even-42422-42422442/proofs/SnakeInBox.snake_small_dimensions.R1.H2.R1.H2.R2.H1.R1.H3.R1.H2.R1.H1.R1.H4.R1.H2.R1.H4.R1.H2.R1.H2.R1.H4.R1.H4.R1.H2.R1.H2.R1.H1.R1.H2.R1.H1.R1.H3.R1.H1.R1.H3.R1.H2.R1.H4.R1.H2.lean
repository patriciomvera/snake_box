import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s25625 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 774708756708950046) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 15033172046) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 1071947981182058534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1957999) (lf 1153051257985663012) (lf 1957999) (lf 1957999))) (node (node (lf 92369178460292) (lf 9297843639466133225488) (lf 92369178460292) (lf 92369178460292)) (node (lf 3154485289) (lf 954855485617012776) (lf 3154485289) (lf 3154485289)) (node (lf 8929188018558074372242) (lf 1062926485121400844) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1711436585663037532) (lf 8781695123058330501190) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 46732801155093) (lf 138548666662936) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104703966975552176150) (lf 9298167918430513791028) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056415) (lf 1098959680723746836) (lf 2056415) (lf 2056415)) (lf 3309863)) (node (node (lf 253979) (lf 105564391079976) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 85222083526676) (lf 1564851) (lf 1564851)) (node (lf 15906709733) (lf 140748628738080) (lf 15906709733) (lf 15906709733)) (lf 3441021))) (node (node (node (lf 1597587) (lf 783720904101576748) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 9297915704756752678942) (lf 15637749927) (lf 15637749927)) (node (lf 1035945575395639430) (lf 1107986671322202139) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443662547) (lf 9003056034351061729318) (lf 16443662547) (lf 16443662547))) (node (node (lf 112711552835723) (lf 6420178585559972954128) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362412049) (lf 8264925065921484406828) (lf 4362412049) (lf 4362412049)) (node (lf 7986667591) (lf 9076689873965052117004) (lf 7986667591) (lf 7986667591)) (node (lf 141304224555201) (lf 9076897090125446414440) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 954862087250813060) (lf 774702703623634968) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076626847213796245654) (lf 954868679756595264) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804045) (lf 9076680871163843870740) (lf 14832804045) (lf 14832804045)) (lf 3522881)) (node (node (lf 35736342749209) (lf 117659287601196) (lf 35736342749209) (lf 35736342749209)) (node (lf 8389107765) (lf 1130512368188047382) (lf 8389107765) (lf 8389107765)) (node (lf 7986798663) (lf 1044943972181000224) (lf 7986798663) (lf 7986798663)) (lf 774698305241579536))) (node (node (node (lf 11074183301) (lf 819750800632234030) (lf 11074183301) (lf 11074183301)) (node (lf 3020251149) (lf 963857187447881758) (lf 3020251149) (lf 3020251149)) (node (lf 12249052438445024641036) (lf 1071965573368102982) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1135041812513980596) (lf 8560181064089500958776) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 81605370723237347941498886) (lf 7084333429808762830864) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64325255864341) (lf 7896017207143898185774) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 1107963581577822222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3383707)) (node (node (lf 118207768879239) (lf 864774696171208728) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543157) (lf 1130494775330652172) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 9076536757075279380502) (lf 1843297) (lf 1843297)) (lf 3457357)) (node (node (lf 1400995) (lf 12080234548) (lf 1400995) (lf 1400995)) (node (lf 4228243487) (lf 127553751547936) (lf 4228243487) (lf 4228243487)) (node (lf 860201) (lf 140753461166112) (lf 860201) (lf 860201)) (lf 810737553325326360))) (node (node (node (lf 13355835527) (lf 107215269199936) (lf 13355835527) (lf 13355835527)) (node (lf 3154436111) (lf 783718698971414568) (lf 3154436111) (lf 3154436111)) (node (lf 12322920488879339946054) (lf 1130537662727225452) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1112522164304265398) (lf 8781541999571487998020) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 2214731791) (lf 963849490866438160) (lf 2214731791) (lf 2214731791)) (node (lf 6936804533563976614036) (lf 1135002771931070510) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 598041) (lf 9076689875064563744782) (lf 598041) (lf 598041)) (lf 3473695)) (node (node (lf 18143619768341) (lf 94568603549726) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288604825) (lf 747682759824424974) (lf 106115288604825) (lf 106115288604825)) (node (lf 1892515) (lf 9076861016248450646038) (lf 1892515) (lf 1892515)) (lf 3539297)) (node (node (lf 8412526037914533249156) (lf 116561118134336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231151800) (lf 1130512369127571492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8389501005) (lf 9076626836764408348708) (lf 8389501005) (lf 8389501005)) (lf 12214362166)))) (node (node (node (node (lf 1138821) (lf 864780749256523806) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 138552693194836) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747289221) (lf 1130538757541249062) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449731119) (lf 7305739406784581795878) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 95667175669776) (lf 11476787339) (lf 11476787339)) (node (lf 4362461225) (lf 8265060171711282511912) (lf 4362461225) (lf 4362461225)) (node (lf 7852433429) (lf 7231862344203410636812) (lf 7852433429) (lf 7852433429)) (node (lf 141304224719085) (lf 8781713137456840015942) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99516071190675) (lf 7526983234382605828120) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669491) (lf 8265006136212335362102) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728667) (lf 8560027921910960783380) (lf 1728667) (lf 1728667)) (lf 3244337)) (node (node (lf 1269899) (lf 116559507521576) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 1130511268542185492) (lf 1466539) (lf 1466539)) (node (lf 16443613413) (lf 1062950674377408544) (lf 16443613413) (lf 16443613413)) (lf 3359103))) (node (node (node (lf 2483134469) (lf 864785697394393132) (lf 2483134469) (lf 2483134469)) (node (lf 15637881001) (lf 9297933719155262193694) (lf 15637881001) (lf 15637881001)) (node (lf 7047028807) (lf 1130512371275055172) (lf 7047028807) (lf 7047028807)) (node (lf 16309182643) (lf 9076861025044543668262) (lf 16309182643) (lf 16309182643))) (node (node (lf 774698310208405636) (lf 711647911196475408) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11215908652483279650832) (lf 819749695013699628) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 52232641372183) (lf 1153055654421626892) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304157438144) (lf 1153052362329145452) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 47832447000599) (lf 6641611576436974796824) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558581) (lf 8265105220901695832128) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338127) (lf 9076843000750429503508) (lf 6510338127) (lf 6510338127)) (lf 3227973)) (node (node (lf 53330676293663) (lf 100067235512366) (lf 53330676293663) (lf 53330676293663)) (node (lf 16980123837) (lf 1071941933532561430) (lf 16980123837) (lf 16980123837)) (node (lf 16577798375) (lf 1107994367903711264) (lf 16577798375) (lf 16577798375)) (lf 810737552788455440))) (node (node (node (lf 1543626759) (lf 954870335063883822) (lf 1543626759) (lf 1543626759)) (node (lf 7315234829) (lf 6420241649148895789096) (lf 7315234829) (lf 7315234829)) (node (lf 13758980293) (lf 1130538759688732742) (lf 13758980293) (lf 13758980293)) (node (lf 1135041811574325428) (lf 9003056044246666379320) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 96216999387271) (lf 7822230214356251344912) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025198314593337364) (lf 7896026214343152943150) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794711) (lf 1153011674090078222) (lf 794711) (lf 794711)) (lf 3260685)) (node (node (lf 118209782145171) (lf 8265006119719660945432) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543145) (lf 891797947766325260) (lf 4362543145) (lf 4362543145)) (node (lf 140752589668572) (lf 1153012774138593302) (lf 140752589668572) (lf 140752589668572)) (lf 3440975)) (node (node (lf 88253503491431971867082756) (lf 138550545711156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575599) (lf 130852286480416) (lf 12953575599) (lf 12953575599)) (node (lf 128108541542568) (lf 6789149506826970382372) (lf 128108541542568) (lf 128108541542568)) (lf 1008913529116033048))) (node (node (node (lf 10268844167) (lf 1008923977362178134) (lf 10268844167) (lf 10268844167)) (node (lf 61026049777679) (lf 7822230227550390878248) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879339913230) (lf 140754334613612) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 974953) (lf 8707908145663846449220) (lf 974953) (lf 974953))) (node (node (lf 1187983) (lf 92369177608216) (lf 1187983) (lf 1187983)) (node (lf 9002857884217955877012) (lf 1008901980485697582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761883) (lf 9076842997451894620174) (lf 761883) (lf 761883)) (lf 3211553)) (node (node (lf 2214797335) (lf 105563719991326) (lf 2214797335) (lf 2214797335)) (node (lf 864792845495894168) (lf 882790748645785614) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1990851) (lf 891802890870751264) (lf 1990851) (lf 1990851)) (lf 3375473)) (node (node (lf 88858040197222780681601030) (lf 13690830920) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140750441906360) (lf 1130533259848810532) (lf 140750441906360) (lf 140750441906360)) (node (lf 139104127639757) (lf 8781532974780047196196) (lf 139104127639757) (lf 139104127639757)) (lf 589891)))) (node (node (node (node (lf 1138823) (lf 774711505823563816) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 6346436652957855711262) (lf 3825541157) (lf 3825541157)) (node (lf 1026937276495052932) (lf 891813891691561016) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040935598) (lf 9076626837863919976486) (lf 16040935598) (lf 16040935598))) (node (node (lf 1155085) (lf 9664266256) (lf 1155085) (lf 1155085)) (node (lf 532527) (lf 7896161319033439420456) (lf 532527) (lf 532527)) (node (lf 134704470204565) (lf 7305739392490930634764) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445872513900345000124) (lf 9076870049835984470086) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 117108257235077) (lf 6346436649659320827928) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669463) (lf 1135007169977581622) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321741) (lf 8781397857995132813332) (lf 6510321741) (lf 6510321741)) (lf 3424567)) (node (node (lf 86441664369572614550798350) (lf 95669054717996) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2056363) (lf 1130531059751780372) (lf 2056363) (lf 2056363)) (node (lf 16443547813) (lf 140749836845088) (lf 16443547813) (lf 16443547813)) (lf 3473791))) (node (node (node (lf 4630814725) (lf 94568939372588) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 783713201815928862) (lf 11745468587) (lf 11745468587)) (node (lf 5302231115) (lf 1071964473856475204) (lf 5302231115) (lf 5302231115)) (node (lf 7852433461) (lf 1153055656166457382) (lf 7852433461) (lf 7852433461))) (node (node (lf 918828891648401540) (lf 6715371526736136437776) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12148170899) (lf 8265006130714777223212) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 1153003977508569102) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227907) (lf 1153055660998295662) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279848181766) (lf 7895990173451506008088) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35737953558569) (lf 1135024762163740744) (lf 35737953558569) (lf 35737953558569)) (node (lf 778327) (lf 1153052356423565332) (lf 778327) (lf 778327)) (lf 3162439)) (node (node (lf 53330676293649) (lf 11677581358) (lf 53330676293649) (lf 53330676293649)) (node (lf 1564735) (lf 90170355646496) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 1099005860212703264) (lf 16040911047) (lf 16040911047)) (lf 963849490866135056))) (node (node (node (lf 4764917767) (lf 98966985883700) (lf 4764917767) (lf 4764917767)) (node (lf 130304812884133) (lf 774711499716657192) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906480325) (lf 1071984265065775208) (lf 15906480325) (lf 15906480325)) (node (lf 7986667575) (lf 9076861034940148318264) (lf 7986667575) (lf 7986667575))) (node (node (lf 6420178585566483398790) (lf 819734302253563920) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322573461) (lf 864786791201767470) (lf 134702322573461) (lf 134702322573461)) (node (lf 712729) (lf 8560117990604973473806) (lf 712729) (lf 712729)) (lf 3260687)) (node (node (lf 118209782145159) (lf 9298077831044803428376) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107974313) (lf 1062934733606715404) (lf 101717107974313) (lf 101717107974313)) (node (lf 1892581) (lf 7305793441184017317910) (lf 1892581) (lf 1892581)) (lf 3391835)) (node (node (lf 99517413531813) (lf 12214452278) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 138005219033120) (lf 12819226783) (lf 12819226783)) (node (lf 15638233256) (lf 8781397866791225835556) (lf 15638233256) (lf 15638233256)) (lf 11275624488))) (node (node (node (lf 11342585989) (lf 6346364587667236257808) (lf 11342585989) (lf 11342585989)) (node (lf 131404458746023) (lf 7896026211044618059816) (lf 131404458746023) (lf 131404458746023)) (node (lf 15034056848) (lf 1130538762373087342) (lf 15034056848) (lf 15034056848)) (node (lf 7852597305) (lf 1153049061109858372) (lf 7852597305) (lf 7852597305))) (node (node (lf 10134659219) (lf 100065759117336) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 7084369478396991160372) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765570287955020955674) (lf 9003083042754686468110) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3227941)) (node (node (lf 3825410069) (lf 116558836432926) (lf 3825410069) (lf 3825410069)) (node (lf 516147) (lf 1044920335231418382) (lf 516147) (lf 516147)) (node (lf 7315726437) (lf 1107975676205760544) (lf 7315726437) (lf 7315726437)) (lf 3408249)) (node (node (lf 100617059377319) (lf 15033172040) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 828753601303609382) (lf 614467) (lf 614467)) (node (lf 139104127590573) (lf 9002902910864219226148) (lf 139104127590573) (lf 139104127590573)) (lf 639043)))) (node (node (node (node (lf 1204363) (lf 810740302842593320) (lf 1204363) (lf 1204363)) (node (lf 101716168335525) (lf 756691604051656734) (lf 101716168335525) (lf 101716168335525)) (node (lf 98531217821732469624815622) (lf 1130533261190987832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909417) (lf 8781532975879558823974) (lf 909417) (lf 909417))) (node (node (lf 9887797121270329483274) (lf 123154966773776) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 368681) (lf 7084333445201925619756) (lf 368681) (lf 368681)) (node (lf 1098995421161226388) (lf 8781532961585907662860) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 210014640652350) (lf 8781713156148537688168) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 954846693886673028) (lf 756688305516773400) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135801968320663) (lf 963875879145504832) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369933) (lf 8707691946493453205524) (lf 8389369933) (lf 8389369933)) (lf 3522875)) (node (node (lf 999903581552459926) (lf 11543314476) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575925) (lf 828747553654112278) (lf 4362575925) (lf 4362575925)) (node (lf 7047274567) (lf 1071964470836232224) (lf 7047274567) (lf 7047274567)) (lf 734170311808974864))) (node (node (node (lf 1613957) (lf 1008900885470511148) (lf 1613957) (lf 1613957)) (node (lf 15772016811) (lf 7527136360068471586846) (lf 15772016811) (lf 15772016811)) (node (lf 1053954476615417994) (lf 1044943975603830854) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104664461493) (lf 8781532985775163473976) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 43433863553039) (lf 7084324422609508073488) (lf 43433863553039) (lf 43433863553039)) (node (lf 8929043885775664726162) (lf 1135001672419491884) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 999917328870719638) (lf 891790796242812942) (lf 999917328870719638) (lf 999917328870719638)) (lf 3449251)) (node (node (lf 87421443301511) (lf 8264952076524132401176) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825655849) (lf 698139315498287116) (lf 3825655849) (lf 3825655849)) (node (lf 778271) (lf 1107967979624333334) (lf 778271) (lf 778271)) (lf 3293511)) (node (node (lf 303139) (lf 100067638165556) (lf 303139) (lf 303139)) (node (lf 532543) (lf 107762541953056) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 1099008059235991584) (lf 15503777959) (lf 15503777959)) (lf 774708756306296856))) (node (node (node (lf 1368199) (lf 100066497511478) (lf 1368199) (lf 1368199)) (node (lf 1062944631225090188) (lf 8264916056523206393896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 1130538761970434152) (lf 130306960629957) (lf 130306960629957)) (node (lf 135805928259766) (lf 1153055657374416952) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 783713206178758790) (lf 7896071233846752313360) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025317) (lf 95662746697774) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704851481) (lf 7305793436785970806798) (lf 5704851481) (lf 5704851481)) (lf 3277079)) (node (node (lf 7896026202252887867526) (lf 8265096191712208519192) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107875993) (lf 140754333827084) (lf 101717107875993) (lf 101717107875993)) (node (lf 1876131) (lf 1153030366324899862) (lf 1876131) (lf 1876131)) (lf 3375457)) (node (node (lf 125906229502117) (lf 138550679928886) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568160) (lf 1130494776941264932) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906726059) (lf 7305739405685070168100) (lf 15906726059) (lf 15906726059)) (lf 11678277678))) (node (node (node (lf 83572548485252) (lf 684626313029550096) (lf 83572548485252) (lf 83572548485252)) (node (lf 1071952929991475342) (lf 864783492666884136) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309199059) (lf 8559928838321111941132) (lf 16309199059) (lf 16309199059)) (node (lf 2072827) (lf 1153051260133146692) (lf 2072827) (lf 2072827))) (node (node (lf 14161207443) (lf 10201186328) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258007) (lf 1008905279020531764) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056413) (lf 675621310113693716) (lf 2056413) (lf 2056413)) (lf 3162407)) (node (node (lf 12416393367) (lf 94569274638376) (lf 12416393367) (lf 12416393367)) (node (lf 1548467) (lf 1130534357884059662) (lf 1548467) (lf 1548467)) (node (lf 7315693605) (lf 1044926379994693664) (lf 7315693605) (lf 7315693605)) (lf 3219847)) (node (node (lf 127005875364007) (lf 117661435084876) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 1130512369261789222) (lf 1728707) (lf 1728707)) (node (lf 1135037413930598572) (lf 9076843009546522525732) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 15033720928))))) (node (node (node (node (node (lf 155659) (lf 878296495940796446) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 16912449614) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 1130534359494672422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909391) (lf 1153052357497307172) (lf 909391) (lf 909391))) (node (node (lf 1006739467) (lf 86871082516496) (lf 1006739467) (lf 1006739467)) (node (lf 4362461229) (lf 963862685005971496) (lf 4362461229) (lf 4362461229)) (node (lf 1744981) (lf 1107962482066194444) (lf 1744981) (lf 1744981)) (node (lf 1711436585663037500) (lf 9003056051943247773766) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10182981044251920580612) (lf 6346391613663047041048) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407757334) (lf 7527136373262611120182) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826971) (lf 1107966880112705556) (lf 1826971) (lf 1826971)) (lf 3326247)) (node (node (lf 221195) (lf 11274879016) (lf 221195) (lf 221195)) (node (lf 1564843) (lf 738675560972320788) (lf 1564843) (lf 1564843)) (node (lf 16443580645) (lf 882806686598234144) (lf 16443580645) (lf 16443580645)) (lf 3473789))) (node (node (node (lf 7158066364012550996100) (lf 878297596391964716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 6420241643651337650206) (lf 12416524453) (lf 12416524453)) (node (lf 1035945575395639430) (lf 1130538758749208632) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443662515) (lf 9076843010646034153510) (lf 16443662515) (lf 16443662515))) (node (node (lf 95117487743109) (lf 6715326490739862650896) (lf 95117487743109) (lf 95117487743109)) (node (lf 532521) (lf 810742495758942252) (lf 532521) (lf 532521)) (node (lf 5839052823) (lf 9003074034455920082956) (lf 5839052823) (lf 5839052823)) (node (lf 17249042656) (lf 1153055660595642472) (lf 17249042656) (lf 17249042656))) (node (node (lf 1237015) (lf 7895981166252251250712) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1008911876090347584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353237) (lf 1153029266679037972) (lf 16980353237) (lf 16980353237)) (lf 3547567)) (node (node (lf 53328528793625) (lf 123156845821996) (lf 53328528793625) (lf 53328528793625)) (node (lf 8389107757) (lf 1044920335768289302) (lf 8389107757) (lf 8389107757)) (node (lf 7986798631) (lf 1062958370958917664) (lf 7986798631) (lf 7986798631)) (lf 878296495001272336))) (node (node (node (lf 13221666949) (lf 864786796906020910) (lf 13221666949) (lf 13221666949)) (node (lf 3020201997) (lf 1008893184392675358) (lf 3020201997) (lf 3020201997)) (node (lf 12249124496039062568972) (lf 1130534361642156102) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1135041812513849524) (lf 8707755016679445807160) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 87420906365067) (lf 783705504831881232) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987297813) (lf 819750794525327406) (lf 64324987297813) (lf 64324987297813)) (node (lf 712789) (lf 140747018076174) (lf 712789) (lf 712789)) (lf 3178765)) (node (node (lf 118209782161559) (lf 7527136356769936703512) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638497305) (lf 828747552983023628) (lf 31339638497305) (lf 31339638497305)) (node (lf 1585320401457348640) (lf 1153011674626949142) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3490125)) (node (node (lf 1466531) (lf 116560312827956) (lf 1466531) (lf 1466531)) (node (lf 516143) (lf 138004279394336) (lf 516143) (lf 516143)) (node (lf 7047028777) (lf 1108019656671526944) (lf 7047028777) (lf 7047028777)) (lf 819744752580083736))) (node (node (node (lf 11208417415) (lf 954870336271843392) (lf 11208417415) (lf 11208417415)) (node (lf 7449468967) (lf 783718699374067752) (lf 7449468967) (lf 7449468967)) (node (lf 12322848423038629232654) (lf 1108015258624950299) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7986913385) (lf 9002902928456405270596) (lf 7986913385) (lf 7986913385))) (node (node (lf 2214731789) (lf 1134986279256653840) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759972) (lf 7822338317239982850094) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691792315561036808216) (lf 8707908115977032499214) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3490079)) (node (node (lf 31337759301653) (lf 95668115193886) (lf 31337759301653) (lf 31337759301653)) (node (lf 864792845495992488) (lf 1130494775464869902) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1990891) (lf 1153056754604359702) (lf 1990891) (lf 1990891)) (lf 3195235)) (node (node (lf 8412526040113556504708) (lf 117660629778496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 1044925283906158628) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8389500973) (lf 1153022670682914852) (lf 8389500973) (lf 8389500973)) (lf 12886237248)))) (node (node (node (node (lf 1204357) (lf 878307491057238046) (lf 1204357) (lf 1204357)) (node (lf 3825541159) (lf 123159664394326) (lf 3825541159) (lf 3825541159)) (node (lf 1026937276964839618) (lf 140754334040102) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040935654) (lf 8560118003799113007142) (lf 16040935654) (lf 16040935654))) (node (node (lf 13624270987) (lf 98965710602256) (lf 13624270987) (lf 13624270987)) (node (lf 3154452497) (lf 9298077839840896450600) (lf 3154452497) (lf 3154452497)) (node (lf 64327135043605) (lf 7305649320498383061004) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304224719037) (lf 9003074066341757288518) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 117108257235091) (lf 711652309242986520) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505339063) (lf 100060793208886) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056395) (lf 8707601874500905631764) (lf 2056395) (lf 2056395)) (lf 3391797)) (node (node (lf 1302559) (lf 117659019165736) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 891797948303196180) (lf 1466523) (lf 1466523)) (node (lf 15906676933) (lf 1071957873766367264) (lf 15906676933) (lf 15906676933)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 878307491996762156) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962468516) (lf 6715398556030482104350) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7047028805) (lf 1044942876092203076) (lf 7047028805) (lf 7047028805)) (node (lf 2007157) (lf 1153051258119880742) (lf 2007157) (lf 2007157))) (node (node (lf 918813498284261508) (lf 7895918111459421437968) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3691421747) (lf 8264961094718503436332) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 666610812324053006) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248813248) (lf 9076897092324469669996) (lf 17248813248) (lf 17248813248))) (node (node (lf 47832447049751) (lf 7084333434206809341976) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813353) (lf 963886874261880904) (lf 31339772813353) (lf 31339772813353)) (node (lf 794719) (lf 1153049057888632852) (lf 794719) (lf 794719)) (lf 3260741)) (node (node (lf 35736342700049) (lf 105564793733166) (lf 35736342700049) (lf 35736342700049)) (node (lf 12685058221) (lf 1130537656955863062) (lf 12685058221) (lf 12685058221)) (node (lf 15638257863) (lf 140750776483872) (lf 15638257863) (lf 15638257863)) (lf 819744752043212816))) (node (node (node (lf 2617368583) (lf 1008901984982138926) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 6641602578033813061672) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480331) (lf 140754334302278) (lf 15906480331) (lf 15906480331)) (node (lf 2023543) (lf 9076843020541638803512) (lf 2023543) (lf 2023543))) (node (node (lf 96217938927759) (lf 9297969740255699828752) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973740197) (lf 8264961095818015064110) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510272537) (lf 1153012773601722382) (lf 6510272537) (lf 6510272537)) (lf 3293453)) (node (node (lf 100615985488007) (lf 954846689523990552) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543129) (lf 1130512367516958732) (lf 4362543129) (lf 4362543129)) (node (lf 843877) (lf 7305739397988488773654) (lf 843877) (lf 843877)) (lf 3457359)) (node (node (lf 88255274378863047984037892) (lf 105565330604086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 138004682096672) (lf 12953575583) (lf 12953575583)) (node (lf 128108541542568) (lf 7231871364596804927524) (lf 128108541542568) (lf 128108541542568)) (lf 10940039198))) (node (node (node (lf 11342585991) (lf 83572547584016) (lf 11342585991) (lf 11342585991)) (node (lf 91277957943849737030778894) (lf 8264952085320225423400) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101173905) (lf 1130537662861443182) (lf 15101173905) (lf 15101173905)) (node (lf 7986815033) (lf 8781695121958818873412) (lf 7986815033) (lf 7986815033))) (node (node (lf 1187981) (lf 94568200896536) (lf 1187981) (lf 1187981)) (node (lf 9002857885867424645268) (lf 7896161322331974303790) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778315) (lf 1153049057485979662) (lf 778315) (lf 778315)) (lf 3277089)) (node (node (lf 3825410071) (lf 10603790366) (lf 3825410071) (lf 3825410071)) (node (lf 864792845361676440) (lf 1130511268139532302) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1990819) (lf 1044925280483049504) (lf 1990819) (lf 1990819)) (lf 3457393)) (node (node (lf 88859811120685952419553314) (lf 639048) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1597507) (lf 1071946881670430756) (lf 1597507) (lf 1597507)) (node (lf 139104127639725) (lf 9076680879959936892964) (lf 139104127639725) (lf 139104127639725)) (lf 1597512)))) (node (node (node (node (lf 1204359) (lf 878296496611885096) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 6420223629252828135454) (lf 7046766629) (lf 7046766629)) (node (lf 1630279) (lf 1130512370469748792) (lf 1630279) (lf 1630279)) (node (lf 16040902830) (lf 1153022670817132582) (lf 16040902830) (lf 16040902830))) (node (node (lf 42334217707533) (lf 9664315408) (lf 42334217707533) (lf 42334217707533)) (node (lf 385041) (lf 8265096200508301541416) (lf 385041) (lf 385041)) (node (lf 1098999269653364932) (lf 8707691942095406694412) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445872513899808129212) (lf 1153052359779008582) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 117110136316053) (lf 6641584554839210524696) (lf 117110136316053) (lf 117110136316053)) (node (lf 100617327796375) (lf 963870381587415094) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389402717) (lf 7231952420594004721684) (lf 8389402717) (lf 8389402717)) (lf 3522871)) (node (node (lf 86441664369572064459407374) (lf 98967589650476) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056347) (lf 1062934734143586324) (lf 2056347) (lf 2056347)) (node (lf 15369543845) (lf 891820483057057824) (lf 15369543845) (lf 15369543845)) (lf 3506559))) (node (node (node (lf 1155205) (lf 107213927071788) (lf 1155205) (lf 1155205)) (node (lf 11611234443) (lf 8264925058224903012382) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 1130534361507938372) (lf 15772262603) (lf 15772262603)) (node (lf 139104664576213) (lf 7305793459875714990136) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1171471) (lf 7084306408210998558736) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 94563235069996) (lf 16308936883) (lf 16308936883)) (node (lf 135804116164759) (lf 747675606019473422) (lf 135804116164759) (lf 135804116164759)) (node (lf 3260675) (lf 1153056760509939822) (lf 3260675) (lf 3260675))) (node (node (lf 87421443301523) (lf 9297942723055982067736) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558553) (lf 9298122900026426048596) (lf 35737953558553) (lf 35737953558553)) (node (lf 6376054815) (lf 828744798566613014) (lf 6376054815) (lf 6376054815)) (lf 3211591)) (node (node (lf 10625612834976808763408) (lf 117659421818926) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 4362592311) (lf 91269867290656) (lf 4362592311) (lf 4362592311)) (node (lf 16040911015) (lf 1108013059601661984) (lf 16040911015) (lf 16040911015)) (lf 10200834072))) (node (node (node (lf 4765048839) (lf 963869287243235380) (lf 4765048839) (lf 4765048839)) (node (lf 130303739076749) (lf 7527046293573482151976) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758931085) (lf 1130534363923857512) (lf 13758931085) (lf 13758931085)) (node (lf 135805995245751) (lf 1153051259327840312) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 711647915559436422) (lf 864770298124697616) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103916265447589) (lf 7822284274044454305838) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510256201) (lf 9002839848374808018958) (lf 6510256201) (lf 6510256201)) (lf 3178773)) (node (node (lf 6715326495144419672198) (lf 963853888912998424) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974297) (lf 1071941932861472780) (lf 101717107974297) (lf 101717107974297)) (node (lf 1925349) (lf 8560172038198548529174) (lf 1925349) (lf 1925349)) (lf 3473755)) (node (node (lf 95119098552453) (lf 116560447045686) (lf 95119098552453) (lf 95119098552453)) (node (lf 864796144030826654) (lf 17181138976) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13355938164705535279146) (lf 9002758795676143108132) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 13087604776))) (node (node (node (lf 11342651525) (lf 6420151563962208682000) (lf 11342651525) (lf 11342651525)) (node (lf 131403384938639) (lf 8264961092519480180776) (lf 131403384938639) (lf 131403384938639)) (node (lf 1835152) (lf 140754334629998) (lf 1835152) (lf 1835152)) (node (lf 958521) (lf 8781713136357328388164) (lf 958521) (lf 958521))) (node (node (lf 12013707411) (lf 105563317338136) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 8264961099116549947444) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827037) (lf 9076870019049658892302) (lf 1827037) (lf 1827037)) (lf 3260709)) (node (node (lf 3825475609) (lf 117658348077086) (lf 3825475609) (lf 3825475609)) (node (lf 417835) (lf 1130531059349127182) (lf 417835) (lf 417835)) (node (lf 7852597349) (lf 140748494503968) (lf 7852597349) (lf 7852597349)) (lf 3424633)) (node (node (lf 96218610196615) (lf 16912449608) (lf 96218610196615) (lf 96218610196615)) (node (lf 1614019) (lf 882796796832153638) (lf 1614019) (lf 1614019)) (node (lf 130307497500845) (lf 8707908128071660404772) (lf 130307497500845) (lf 130307497500845)) (lf 14228414548)))) (node (node (node (node (lf 1335435) (lf 819747502097350696) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 7822176178857304195102) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768159698950) (lf 1071957876786708536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 893033) (lf 8560181054193896308774) (lf 893033) (lf 893033))) (node (node (lf 9887797121270329483268) (lf 138548129792016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4362444817) (lf 783720897994670124) (lf 4362444817) (lf 4362444817)) (node (lf 9003002017000365523092) (lf 9076680866765797359628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 210014640521278) (lf 9076861061328427384936) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 954862087250813074) (lf 8264898033328603856920) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7010591510958326464662) (lf 918839882334961728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305045) (lf 1153022669609173012) (lf 15101305045) (lf 15101305045)) (lf 3350935)) (node (node (lf 999903581552459918) (lf 112161729380396) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575917) (lf 882790749182656534) (lf 4362575917) (lf 4362575917)) (node (lf 7047274535) (lf 1098986069003108384) (lf 7047274535) (lf 7047274535)) (lf 10939924496))) (node (node (node (lf 10000375941) (lf 1008913530458210348) (lf 10000375941) (lf 10000375941)) (node (lf 15771984011) (lf 7822284265248361283614) (lf 15771984011) (lf 15771984011)) (node (lf 1679437) (lf 1130531063107223622) (lf 1679437) (lf 1679437)) (node (lf 139104664330421) (lf 9002893914660080746552) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 43433863536647) (lf 774698305577123856) (lf 43433863536647) (lf 43433863536647)) (node (lf 1482805) (lf 9298113870836938735660) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 1044913185855111182) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3482023)) (node (node (lf 100615985504407) (lf 7084369463003828371480) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655833) (lf 85221546655756) (lf 3825655833) (lf 3825655833)) (node (lf 15101321431) (lf 140747554947094) (lf 15101321431) (lf 15101321431)) (lf 3342663)) (node (node (lf 319523) (lf 105565196386356) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 138001863180320) (lf 4228309039) (lf 4228309039)) (node (lf 1908841) (lf 1108015258624950304) (lf 1908841) (lf 1908841)) (lf 878296495538143256))) (node (node (node (lf 1630343) (lf 963870386754863158) (lf 1630343) (lf 1630343)) (node (lf 1062952877763674252) (lf 9297933724652820332584) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886822541) (lf 140754334580840) (lf 130305886822541) (lf 130305886822541)) (node (lf 135805928128694) (lf 1153056756886061112) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1187857) (lf 8265006115321614434320) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 954858784151896110) (lf 134702591025301) (lf 134702591025301)) (node (lf 696345) (lf 8560172033800502018062) (lf 696345) (lf 696345)) (lf 3359007)) (node (node (lf 7896026205551489900678) (lf 9298113859841822457880) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288703145) (lf 698140415144149006) (lf 106115288703145) (lf 106115288703145)) (node (lf 1925351) (lf 8781695096670051434518) (lf 1925351) (lf 1925351)) (lf 3408225)) (node (node (lf 6641602578041397330052) (lf 12885491776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744825) (lf 882795697320525860) (lf 141300197744825) (lf 141300197744825)) (node (lf 15772246187) (lf 8560118002699601379364) (lf 15772246187) (lf 15772246187)) (lf 13087653934))) (node (node (node (lf 92368641507460) (lf 684626313432203280) (lf 92368641507460) (lf 92368641507460)) (node (lf 1071961176664260750) (lf 7822284270745919422504) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916691) (lf 8781289767206029213708) (lf 14295916691) (lf 14295916691)) (node (lf 2056435) (lf 1153052359644790852) (lf 2056435) (lf 2056435))) (node (node (lf 7748434236364146507923) (lf 116558433779736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 1135006070465953844) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810587) (lf 828743699054985236) (lf 1810587) (lf 1810587)) (lf 3211559)) (node (node (lf 12416393365) (lf 95668786282536) (lf 12416393365) (lf 12416393365)) (node (lf 1548459) (lf 1107970730014720014) (lf 1548459) (lf 1548459)) (node (lf 7852564549) (lf 1062940778772611104) (lf 7852564549) (lf 7852564549)) (lf 3375485)) (node (node (lf 6715398561535624495238) (lf 123158993305676) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613893) (lf 1044926383417786406) (lf 1613893) (lf 1613893)) (node (lf 1067481769849749676) (lf 1153049058962374692) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 15033983072))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 783715955963707422) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 117661971955796) (lf 2751782949) (lf 2751782949)) (node (lf 97926681115943859833552900) (lf 1130537658029604902) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 909359) (lf 1153055656032239652) (lf 909359) (lf 909359))) (node (node (lf 9597722763) (lf 92368640737296) (lf 9597722763) (lf 9597722763)) (node (lf 3154485265) (lf 1008898681950765096) (lf 3154485265) (lf 3154485265)) (node (lf 7852433477) (lf 140746883858444) (lf 7852433477) (lf 7852433477)) (node (lf 1711436585662906428) (lf 9076843028238220197958) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 83418980840614172431630340) (lf 6420178589958019465240) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957927) (lf 7822284278442500816950) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728715) (lf 140747420729364) (lf 1728715) (lf 1728715)) (lf 3457327)) (node (node (lf 1302683) (lf 112161460944936) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 747682760227078164) (lf 1564827) (lf 1564827)) (node (lf 15638241477) (lf 891813885987192864) (lf 15638241477) (lf 15638241477)) (lf 3506557))) (node (node (node (lf 1089541) (lf 810742501865848876) (lf 1089541) (lf 1089541)) (node (lf 128105521160357) (lf 7084324430306089467934) (lf 128105521160357) (lf 128105521160357)) (node (lf 4899528773) (lf 140754334187576) (lf 4899528773) (lf 4899528773)) (node (lf 16577880275) (lf 1153049059096592422) (lf 16577880275) (lf 16577880275))) (node (node (lf 112711552868493) (lf 7084261372214724771856) (lf 112711552868493) (lf 112711552868493)) (node (lf 335889) (lf 7822230229749414133804) (lf 335889) (lf 335889)) (node (lf 7986667543) (lf 9076861010750892507148) (lf 7986667543) (lf 7986667543)) (node (lf 17249042624) (lf 1153056760107286632) (lf 17249042624) (lf 17249042624))) (node (node (lf 30238650343447) (lf 8264916047727113371672) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 7896161332227578953792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353229) (lf 8560181044298291658772) (lf 16980353229) (lf 16980353229)) (lf 3178821)) (node (node (lf 35736342749201) (lf 138550008840236) (lf 35736342749201) (lf 35736342749201)) (node (lf 12953559221) (lf 1130531059885998102) (lf 12953559221) (lf 12953559221)) (node (lf 6912794663) (lf 1071965570347876384) (lf 6912794663) (lf 6912794663)) (lf 783715955024183312))) (node (node (node (lf 13221798021) (lf 107214061240366) (lf 13221798021) (lf 13221798021)) (node (lf 7315234853) (lf 7896161313535881281566) (lf 7315234853) (lf 7315234853)) (node (lf 12249124504285601153036) (lf 1130537660177088582) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1103514964915290292) (lf 9002902921859335503928) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 96216999387275) (lf 783705505234534416) (lf 96216999387275) (lf 96216999387275)) (node (lf 93089501971846011145191444) (lf 819750794927980590) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167513) (lf 7305649321597894688782) (lf 5839167513) (lf 5839167513)) (lf 3195149)) (node (node (lf 100615985488019) (lf 864774696573861912) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825639465) (lf 882790748511567884) (lf 3825639465) (lf 3825639465)) (node (lf 17248821471) (lf 8560036930209727168534) (lf 17248821471) (lf 17248821471)) (lf 3359055)) (node (node (lf 1351717) (lf 117659824472116) (lf 1351717) (lf 1351717)) (node (lf 516127) (lf 129752774836256) (lf 516127) (lf 516127)) (node (lf 7047028777) (lf 140753863868448) (lf 7047028777) (lf 7047028777)) (lf 878307490654584856))) (node (node (node (lf 13355901063) (lf 1008913531800387648) (lf 13355901063) (lf 13355901063)) (node (lf 7449468943) (lf 8264925063722461151272) (lf 7449468943) (lf 7449468943)) (node (lf 12322920480632667160590) (lf 1108015261108060268) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974965) (lf 9076689904751377694788) (lf 974965) (lf 974965))) (node (node (lf 9731956877) (lf 9298113855443775946768) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759956) (lf 954858784151945262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778333) (lf 8781695092272004923406) (lf 778333) (lf 778333)) (lf 3522847)) (node (node (lf 1677910037) (lf 98966650126366) (lf 1677910037) (lf 1677910037)) (node (lf 864792845495992472) (lf 828747553117241358) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1925315) (lf 747687700647411744) (lf 1925315) (lf 1925315)) (lf 3391851)) (node (node (lf 1368103) (lf 123158187999296) (lf 1368103) (lf 1368103)) (node (lf 140750441922748) (lf 1130531060825522212) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315497005) (lf 7305793448880598712356) (lf 7315497005) (lf 7315497005)) (lf 13087801408)))) (node (node (node (node (lf 1335429) (lf 1008895937332641822) (lf 1335429) (lf 1335429)) (node (lf 7046766631) (lf 138552827412566) (lf 7046766631) (lf 7046766631)) (node (lf 954875284410613892) (lf 882806692436803640) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407344877742) (lf 8707691956389057855526) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13624500363) (lf 100065222246416) (lf 13624500363) (lf 13624500363)) (node (lf 385065) (lf 1008898681950814248) (lf 385065) (lf 385065)) (node (lf 134704470319301) (lf 1153011673955860492) (lf 134704470319301) (lf 134704470319301)) (node (lf 141304224653533) (lf 9076861042636729712710) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 117110136283283) (lf 7895918115857467949080) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 963870381587365942) (lf 101717107859607) (lf 101717107859607)) (node (lf 1663131) (lf 7231871355800711905300) (lf 1663131) (lf 1663131)) (lf 3359031)) (node (node (lf 18144022421519) (lf 123156577386536) (lf 18144022421519) (lf 18144022421519)) (node (lf 2056371) (lf 1130512368053829652) (lf 2056371) (lf 2056371)) (node (lf 15906676901) (lf 1098979471933243424) (lf 15906676901) (lf 15906676901)) (lf 3408255))) (node (node (node (lf 2483200005) (lf 107213927022636) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 7084333437505344225310) (lf 1400875) (lf 1400875)) (node (lf 1477237857281687620) (lf 1130531062973005892) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 8389566549) (lf 9076870032243798425638) (lf 8389566549) (lf 8389566549))) (node (node (lf 7527046280383705464964) (lf 6346436645261274316816) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7717969971) (lf 864785691690139692) (lf 7717969971) (lf 7717969971)) (node (lf 103367511432038389123694614) (lf 7305586271203111387150) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304157438144) (lf 1153055660864077932) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 84023517438318590189256710) (lf 783709902878392344) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772813337) (lf 1008922871206674504) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338079) (lf 9003074038853966594068) (lf 6510338079) (lf 6510338079)) (lf 3293509)) (node (node (lf 53328528744465) (lf 11677532206) (lf 53328528744465) (lf 53328528744465)) (node (lf 16980091061) (lf 1107970730551590934) (lf 16980091061) (lf 16980091061)) (node (lf 15638257831) (lf 1062977062656868384) (lf 15638257831) (lf 15638257831)) (lf 864780748316999696))) (node (node (node (lf 4764852231) (lf 1135002774548742190) (lf 4764852231) (lf 4764852231)) (node (lf 130303739125925) (lf 6715389554328785485864) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980237) (lf 1062977065811017832) (lf 13758980237) (lf 13758980237)) (node (lf 974935) (lf 1153049060304551992) (lf 974935) (lf 974935))) (node (node (lf 96217938911371) (lf 7084369458605781860368) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740181) (lf 864786790799114286) (lf 101716973740181) (lf 101716973740181)) (node (lf 712777) (lf 7231952417295469838350) (lf 712777) (lf 712777)) (lf 3162383)) (node (node (lf 118208171532423) (lf 963853888912949272) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825541145) (lf 1044920335097200652) (lf 3825541145) (lf 3825541145)) (node (lf 827459) (lf 8781478923887937257494) (lf 827459) (lf 827459)) (lf 3424599)) (node (node (lf 88255274414891845003001860) (lf 12214403126) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292335) (lf 135247849324571) (lf 12819292335) (lf 12819292335)) (node (lf 128108541542568) (lf 7305658340891777351716) (lf 128108541542568) (lf 128108541542568)) (lf 10603749406))) (node (node (node (lf 11342651527) (lf 5829855753602429288464) (lf 11342651527) (lf 11342651527)) (node (lf 96218744414351) (lf 9297969753449839362088) (lf 96218744414351) (lf 96218744414351)) (node (lf 1835212) (lf 1108016358136594459) (lf 1835212) (lf 1835212)) (node (lf 974905) (lf 9003056050843736145988) (lf 974905) (lf 974905))) (node (node (lf 1204243) (lf 95667712540696) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 8265096203806836424750) (lf 1499191) (lf 1499191)) (node (lf 778267) (lf 9076861011850404134926) (lf 778267) (lf 778267)) (lf 3178789)) (node (node (lf 31338296188949) (lf 112160789856286) (lf 31338296188949) (lf 31338296188949)) (node (lf 516157) (lf 891797947900542990) (lf 516157) (lf 516157)) (node (lf 8929278100447367282850) (lf 1062939679260966944) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3482023)) (node (node (lf 88859811084653856798556166) (lf 14227767368) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 1130534359360454692) (lf 565315) (lf 565315)) (node (lf 130307900154029) (lf 8560181053094384680996) (lf 130307900154029) (lf 130307900154029)) (lf 13691543628)))) (node (node (node (node (lf 1335431) (lf 783718705078321192) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 6715371534432717832222) (lf 57728185999397) (lf 57728185999397)) (node (lf 47834058006599) (lf 1044936279022436408) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407344877742) (lf 7305793449980110340134) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9887652990688889487364) (lf 116557896908816) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362444841) (lf 9298113868637915480104) (lf 4362444841) (lf 4362444841)) (node (lf 990909030104334484) (lf 7305793435686459179020) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9335178535360133824700) (lf 9076897071433748742214) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 117110136283269) (lf 6715371531134182948888) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418983) (lf 8265105215404137693238) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241820749) (lf 7305739396888977145876) (lf 6241820749) (lf 6241820749)) (lf 3359035)) (node (node (lf 855771350710796430) (lf 100067101294636) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9224227824150015983770) (lf 1130537656821645332) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892455) (lf 1044942872669356064) (lf 1892455) (lf 1892455)) (lf 3539327))) (node (node (node (lf 1220741) (lf 954857689941966892) (lf 1220741) (lf 1220741)) (node (lf 15772000427) (lf 7896026205547059920926) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 1130537660042870852) (lf 13758980235) (lf 13758980235)) (node (lf 139104664576181) (lf 8560172056890246201400) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 25840603766799) (lf 6420241635954756255760) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282388627) (lf 1135001672419442732) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 828740400520101902) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293443) (lf 1153056760912593012) (lf 3293443) (lf 3293443))) (node (node (lf 100615582834835) (lf 6715425574329711493144) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543159) (lf 9298167936022699835476) (lf 4362543159) (lf 4362543159)) (node (lf 778319) (lf 891795194289324054) (lf 778319) (lf 778319)) (lf 3227975)) (node (node (lf 10625756950164884619280) (lf 123156980039726) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 4362592303) (lf 137999849668640) (lf 4362592303) (lf 4362592303)) (node (lf 16577781959) (lf 140753058463776) (lf 16577781959) (lf 16577781959)) (lf 10939990040))) (node (node (node (lf 1171591) (lf 1008905283517022260) (lf 1171591) (lf 1171591)) (node (lf 846771849111306380) (lf 774711500119310376) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14832738445) (lf 1099005862830047336) (lf 14832738445) (lf 14832738445)) (node (lf 135805189939383) (lf 1153052358839484472) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 783705509597364358) (lf 864770298527350800) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447573) (lf 7896071250339426730030) (lf 103916265447573) (lf 103916265447573)) (node (lf 794709) (lf 9076626824669780443150) (lf 794709) (lf 794709)) (lf 3277077)) (node (node (lf 7895918115861830975622) (lf 1134990677303214104) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719529) (lf 1130534357749841932) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990885) (lf 1153029266813255702) (lf 1990885) (lf 1990885)) (lf 3490139)) (node (node (lf 125905692598437) (lf 117659958689846) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581121) (lf 17181925408) (lf 1581121) (lf 1581121)) (node (lf 16040960235) (lf 1153012775078117412) (lf 16040960235) (lf 16040960235)) (lf 11544059948))) (node (node (node (lf 11342651537) (lf 6715299469142098378768) (lf 11342651537) (lf 11342651537)) (node (lf 855780147877691534) (lf 864783492264230952) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839167571) (lf 140754334695542) (lf 5839167571) (lf 5839167571)) (node (lf 860217) (lf 9003074065242245660740) (lf 860217) (lf 860217))) (node (node (lf 14161191059) (lf 10201137176) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508503) (lf 8265006135112823734324) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810643) (lf 1153052356020912142) (lf 1810643) (lf 1810643)) (lf 3309861)) (node (node (lf 10268893333) (lf 123155906297886) (lf 10268893333) (lf 10268893333)) (node (lf 11584834534455200006170) (lf 1062934733740933134) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 7047258181) (lf 882796790993436704) (lf 7047258181) (lf 7047258181)) (lf 3449251)) (node (node (lf 127005338443943) (lf 13690847308) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630403) (lf 1130511269750145062) (lf 1630403) (lf 1630403)) (node (lf 139104127393965) (lf 8781695104366632828964) (lf 139104127393965) (lf 139104127393965)) (lf 14362632278)))) (node (node (node (node (lf 1597579) (lf 878307491728326696) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 7895963155152276619294) (lf 12416524455) (lf 12416524455)) (node (lf 117661100425350) (lf 1130534360702631992) (lf 117661100425350) (lf 117661100425350)) (node (lf 202317522370664) (lf 8707908129171172032550) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 95117487743115) (lf 6198817656675055681552) (lf 95117487743115) (lf 95117487743115)) (node (lf 532525) (lf 783720898397323308) (lf 532525) (lf 532525)) (node (lf 1098999269653250196) (lf 8560181039900245147660) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 210014103650366) (lf 9076870068527682142312) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 7822230218758660702340) (lf 6420241640352802766872) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925158) (lf 7822338327135587500096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305037) (lf 7305793440084505690132) (lf 15101305037) (lf 15101305037)) (lf 3375425)) (node (node (lf 8191210140077751713934) (lf 11543363628) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389140541) (lf 1130511268676403222) (lf 8389140541) (lf 8389140541)) (node (lf 7449927751) (lf 1107993268392067104) (lf 7449927751) (lf 7449927751)) (lf 13087408144))) (node (node (node (lf 11074117765) (lf 1135001675037114412) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 7896071241543333707806) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1062958374113345606) (lf 42336231399437) (lf 42336231399437)) (node (lf 134705544077493) (lf 9076680890955053170744) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 43433863667727) (lf 7822194185559232315408) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638464533) (lf 8265105209906579554348) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108003719927611542) (lf 1062927584633028622) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3514795)) (node (node (lf 118208171548823) (lf 7527091320773662916632) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542185) (lf 738675560435449868) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101321375) (lf 7305649325995941199894) (lf 15101321375) (lf 15101321375)) (lf 3424585)) (node (node (lf 1351843) (lf 12080185396) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 108862053597216) (lf 4228309023) (lf 4228309023)) (node (lf 860263) (lf 1099009158747635744) (lf 860263) (lf 860263)) (lf 783715955561054232))) (node (node (node (lf 10134610055) (lf 1008906383028650038) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763625100) (lf 6715398561528040243240) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854107422429315212) (lf 1071986464089030764) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1112522164304265398) (lf 8560181070686570725444) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 18143082831885) (lf 79170072281104) (lf 18143082831885) (lf 18143082831885)) (node (lf 134702859460757) (lf 963865983540854830) (lf 134702859460757) (lf 134702859460757)) (node (lf 794697) (lf 8781532962685419290638) (lf 794697) (lf 794697)) (lf 3408159)) (node (node (lf 7896026205551422750854) (lf 9298122867041077215256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703129) (lf 85221680873486) (lf 106115288703129) (lf 106115288703129)) (node (lf 1990887) (lf 9076843001849941131286) (lf 1990887) (lf 1990887)) (lf 3490145)) (node (node (lf 8412526040113757855906) (lf 112163071557696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197728441) (lf 1130511269615927332) (lf 141300197728441) (lf 141300197728441)) (node (lf 9224444023324234301610) (lf 8707691955289546227748) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 12080930868))) (node (node (node (lf 92369178378372) (lf 7822104113566684741648) (lf 92369178378372) (lf 92369178378372)) (node (lf 1071961176664227982) (lf 7896071247040891846696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 1153003977374351372) (lf 16309215443) (lf 16309215443)) (node (lf 2056427) (lf 1153056757691367492) (lf 2056427) (lf 2056427))) (node (node (lf 1220629) (lf 117657945423896) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 8265096207105371308084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827027) (lf 882786895388737556) (lf 1827027) (lf 1827027)) (lf 3227943)) (node (node (lf 101165338640532) (lf 98967321215016) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548443) (lf 1130538755930636302) (lf 1548443) (lf 1548443)) (node (lf 7852564517) (lf 1071947978161569824) (lf 7852564517) (lf 7852564517)) (lf 3391869)) (node (node (lf 8486285992611741450374) (lf 138552156323916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734412161093) (lf 1130531060959739942) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135037413930401964) (lf 9003074047650059616292) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 16912769148))))) (node (node (node (node (node (lf 1106053) (lf 878297595452440606) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 123159530176596) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377247941) (lf 1107976778201088038) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449731119) (lf 7231952430489609371686) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 94567664025616) (lf 13624254603) (lf 13624254603)) (node (lf 385069) (lf 1134999473396187176) (lf 385069) (lf 385069)) (node (lf 5704818709) (lf 6789140486433576091660) (lf 5704818709) (lf 5704818709)) (node (lf 1711436585126035516) (lf 1153049061244076102) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10182981059645284720644) (lf 7084261376612771282968) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101717107957911) (lf 7896071254737473241142) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056403) (lf 7231862348601457147924) (lf 2056403) (lf 2056403)) (lf 3211569)) (node (node (lf 1269907) (lf 11274928168) (lf 1269907) (lf 1269907)) (node (lf 2056383) (lf 882790749048438804) (lf 2056383) (lf 2056383)) (node (lf 15638241445) (lf 1044936275599491104) (lf 15638241445) (lf 15638241445)) (lf 3539325))) (node (node (node (lf 1409392645) (lf 819749701120606252) (lf 1409392645) (lf 1409392645)) (node (lf 15637749925) (lf 774706002561171486) (lf 15637749925) (lf 15637749925)) (node (lf 57729259987013) (lf 891820488761327684) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577880243) (lf 8781713119864653971494) (lf 16577880243) (lf 16577880243))) (node (node (lf 112711552835717) (lf 711647910793822224) (lf 112711552835717) (lf 112711552835717)) (node (lf 532497) (lf 8264952087519248678956) (lf 532497) (lf 532497)) (node (lf 47834326425623) (lf 1153052355886694412) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304157438144) (lf 9076870070726705397868) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 47830836387863) (lf 9297933715856727310360) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515577) (lf 8265096213702441074752) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 1153030366190682132) (lf 1826911) (lf 1826911)) (lf 3195205)) (node (node (lf 53328528793617) (lf 98967723868206) (lf 53328528793617) (lf 53328528793617)) (node (lf 12953559213) (lf 1062934734277804054) (lf 12953559213) (lf 12953559213)) (node (lf 16040927463) (lf 1098987168514752544) (lf 16040927463) (lf 16040927463)) (lf 878297594512916496))) (node (node (node (lf 1105927) (lf 107214061289518) (lf 1105927) (lf 1105927)) (node (lf 4094009357) (lf 9298167906335885885470) (lf 4094009357) (lf 4094009357)) (node (lf 12249124504285601103884) (lf 1107994370387132486) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9298262528114529304756) (lf 1153030368606601272) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 87420906365063) (lf 810727102596153360) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025198314593337380) (lf 7822239238048180518958) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510272585) (lf 9076536752677232869390) (lf 6510272585) (lf 6510272585)) (lf 3244301)) (node (node (lf 118208171532435) (lf 7896071238244798824472) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639449) (lf 1130511268005314572) (lf 3825639449) (lf 3825639449)) (node (lf 17248821469) (lf 9076545764274534137878) (lf 17248821469) (lf 17248821469)) (lf 3408207)) (node (node (lf 29140078370853) (lf 123157382692916) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575607) (lf 130849265942555) (lf 12953575607) (lf 12953575607)) (node (lf 15638249700) (lf 140753998102560) (lf 15638249700) (lf 15638249700)) (lf 89620398850072))) (node (node (node (lf 13356032135) (lf 1008922877850550356) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 7084360464600666636328) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920488879339945998) (lf 1130538762238869612) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986913337) (lf 1153030369411907652) (lf 7986913337) (lf 7986913337))) (node (node (lf 9731956877) (lf 86871619387416) (lf 9731956877) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 963865983540903982) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761931) (lf 9003056021156922195982) (lf 761931) (lf 761931)) (lf 3178785)) (node (node (lf 31338296188951) (lf 100066161770526) (lf 31338296188951) (lf 31338296188951)) (node (lf 833265998702641304) (lf 1130504671069667342) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1925283) (lf 828752495148040224) (lf 1925283) (lf 1925283)) (lf 3285391)) (node (node (lf 30239724216359) (lf 138551351017536) (lf 30239724216359) (lf 30239724216359)) (node (lf 140750441922744) (lf 1062939682415673380) (lf 140750441922744) (lf 140750441922744)) (node (lf 68726792233005) (lf 8560172045895129923620) (lf 68726792233005) (lf 68726792233005)) (lf 1335368)))) (node (node (node (node (lf 1597573) (lf 1134996726899245086) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 138553498501216) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026932878448541828) (lf 1130511270958104632) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407344877742) (lf 9002839861568947552294) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7453250302387237781643) (lf 105562780467216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362461201) (lf 1134999473396236328) (lf 4362461201) (lf 4362461201)) (node (lf 134705007206597) (lf 7231952416195958210572) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445872513900345131228) (lf 1153051260267364422) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99516071190661) (lf 9297870665461944008728) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669479) (lf 1008906378532159542) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956932425629850) (lf 8560036929110215540756) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408183)) (node (node (lf 86441664369572614550798358) (lf 138549740404776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1400987) (lf 1044920335634071572) (lf 1400987) (lf 1400987)) (node (lf 16443547845) (lf 1107986671322202144) (lf 16443547845) (lf 16443547845)) (lf 3441023))) (node (node (node (lf 4630683653) (lf 918841537910636588) (lf 4630683653) (lf 4630683653)) (node (lf 3154485291) (lf 783713201413275678) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 1062957274601717828) (lf 1663051) (lf 1663051)) (node (lf 8389566517) (lf 9076897053841562697766) (lf 8389566517) (lf 8389566517))) (node (node (lf 918828891648401546) (lf 6420223621556246741008) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12282405043) (lf 7896071249239915102252) (lf 12282405043) (lf 12282405043)) (node (lf 135804116164807) (lf 9076473702282449567758) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162371) (lf 9076897093423981297774) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546404981246148614) (lf 783709903281045528) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655861) (lf 1135023662652096584) (lf 3825655861) (lf 3825655861)) (node (lf 6376054863) (lf 9076861015148939018260) (lf 6376054863) (lf 6376054863)) (lf 3342661)) (node (node (lf 53330676293657) (lf 112161863598126) (lf 53330676293657) (lf 53330676293657)) (node (lf 16980091053) (lf 140754333909014) (lf 16980091053) (lf 16980091053)) (node (lf 16577847527) (lf 1071984262045827104) (lf 16577847527) (lf 16577847527)) (lf 878307490117713936))) (node (node (node (lf 2617434119) (lf 819754099167117364) (lf 2617434119) (lf 2617434119)) (node (lf 103915460010125) (lf 7084324435803647606824) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 1130533264412213352) (lf 130305886871749) (lf 130305886871749)) (node (lf 974903) (lf 9003074058645175894072) (lf 974903) (lf 974903))) (node (node (lf 96217938911367) (lf 819734301850910736) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322573477) (lf 7527136368864564609070) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839069209) (lf 7305739393590442262542) (lf 5839069209) (lf 5839069209)) (lf 3244303)) (node (node (lf 118209782210711) (lf 1008889885857742872) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719541) (lf 1130531059214909452) (lf 106115288719541) (lf 106115288719541)) (node (lf 106994141370981130044981282) (lf 1153022669743390742) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211609)) (node (node (lf 88255274414894044026257412) (lf 112162400469046) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 135250333057056) (lf 12819292319) (lf 12819292319)) (node (lf 15638249640) (lf 8560036937906308562980) (lf 15638249640) (lf 15638249640)) (lf 13087522846))) (node (node (node (lf 10268844165) (lf 6198790635077291409424) (lf 10268844165) (lf 10268844165)) (node (lf 131403384971431) (lf 819747496393097256) (lf 131403384971431) (lf 131403384971431)) (node (lf 1671312) (lf 1108016360619688046) (lf 1671312) (lf 1671312)) (node (lf 958569) (lf 9076843027138708570180) (lf 958569) (lf 958569))) (node (node (lf 1543675923) (lf 98966247473176) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796951) (lf 8265105211006091182126) (lf 31339772796951) (lf 31339772796951)) (node (lf 680011) (lf 1153051256509267982) (lf 680011) (lf 680011)) (lf 3195173)) (node (node (lf 2214797333) (lf 10603839518) (lf 2214797333) (lf 2214797333)) (node (lf 499763) (lf 1130512367651176462) (lf 499763) (lf 499763)) (node (lf 1876069) (lf 1071946878649925664) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 88859811120682653817520134) (lf 14362001480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 140754334023716) (lf 581699) (lf 581699)) (node (lf 139104127590605) (lf 8707755005684329529380) (lf 139104127590605) (lf 139104127590605)) (lf 1335374)))) (node (node (node (node (lf 1597575) (lf 878297596123529256) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 7084306415907579953182) (lf 7046897705) (lf 7046897705)) (node (lf 98531217785703672605851654) (lf 1130531062167699512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909421) (lf 8560172046994641551398) (lf 909421) (lf 909421))) (node (node (lf 81000834017446539126980612) (lf 117657408552976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3020234769) (lf 8265105207707556298792) (lf 3020234769) (lf 3020234769)) (node (lf 1098999269653364884) (lf 8560172032700990390284) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 210014640652382) (lf 1153056757825585222) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 810731505810817156) (lf 7084306412609045069848) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802505322663) (lf 105558351347776) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369941) (lf 8560117993903508357140) (lf 8389369941) (lf 8389369941)) (lf 3391803)) (node (node (lf 999886538786652302) (lf 105564659515436) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548349) (lf 747682760361295894) (lf 1548349) (lf 1548349)) (node (lf 7449944167) (lf 1062957271447273504) (lf 7449944167) (lf 7449944167)) (lf 1597475))) (node (node (node (lf 1351813) (lf 963864889196724268) (lf 1351813) (lf 1351813)) (node (lf 11745452171) (lf 864777994706092062) (lf 11745452171) (lf 11745452171)) (node (lf 15772246155) (lf 140754334285892) (lf 15772246155) (lf 15772246155)) (node (lf 139104664461525) (lf 8707746009480191049784) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 43432789811215) (lf 6641602564839673528336) (lf 43432789811215) (lf 43432789811215)) (node (lf 16308953267) (lf 7822338316140471222316) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553951430) (lf 882783596853854222) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3350935)) (node (node (lf 118207768879251) (lf 7084360455804573614104) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772715033) (lf 698136016963354636) (lf 31339772715033) (lf 31339772715033)) (node (lf 6375989279) (lf 1044917583901622294) (lf 6375989279) (lf 6375989279)) (lf 3260743)) (node (node (lf 87046201075363972919787536) (lf 138550143057966) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4362592287) (lf 101165472088096) (lf 4362592287) (lf 4362592287)) (node (lf 16577781927) (lf 1071986461069115424) (lf 16577781927) (lf 16577781927)) (lf 756694357796782104))) (node (node (node (lf 1237127) (lf 1135006073083625524) (lf 1237127) (lf 1237127)) (node (lf 1062952877763674276) (lf 7895981175048344272936) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15906480269) (lf 1130537662458789992) (lf 15906480269) (lf 15906480269)) (node (lf 135805928259798) (lf 9076897063737167347768) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 783713206245908614) (lf 7822284257551779889168) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101716973625493) (lf 8265006131814288850990) (lf 101716973625493) (lf 101716973625493)) (node (lf 696393) (lf 1153022669206519822) (lf 696393) (lf 696393)) (lf 3211543)) (node (node (lf 7896026205551489900690) (lf 7896161310237346398232) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719513) (lf 1098963530625744908) (lf 106115288719513) (lf 106115288719513)) (node (lf 1876163) (lf 8560181045397803286550) (lf 1876163) (lf 1876163)) (lf 3318163)) (node (node (lf 99517413499013) (lf 123157516910646) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362543137) (lf 747687708499165220) (lf 4362543137) (lf 4362543137)) (node (lf 15906726091) (lf 7231952429390097743908) (lf 15906726091) (lf 15906726091)) (lf 13087637548))) (node (node (node (lf 756688309946728580) (lf 7084234350616960499728) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 1071961176664260774) (lf 7527136365566029725736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430150867) (lf 7231763265011608305676) (lf 14430150867) (lf 14430150867)) (node (lf 1693418338862825528) (lf 9076861041537218084932) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 12013723795) (lf 112160387203096) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 98961281581108) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810635) (lf 9076897040647423164430) (lf 1810635) (lf 1810635)) (lf 3326245)) (node (node (lf 101715094462613) (lf 138549069316126) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564861) (lf 1071941932995690510) (lf 1564861) (lf 1564861)) (node (lf 7047258149) (lf 891803990382395424) (lf 7047258149) (lf 7047258149)) (lf 3187075)) (node (node (lf 100617059360903) (lf 116561923440716) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 891803996086911014) (lf 1663171) (lf 1663171)) (node (lf 1135037413930598604) (lf 9003056033251550101540) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 14362001475)))) (node (node (node (node (lf 1335443) (lf 1134999476013858856) (lf 1335443) (lf 1335443)) (node (lf 128105521160359) (lf 8264898036627138740254) (lf 128105521160359) (lf 128105521160359)) (node (lf 126457193447558) (lf 1130537659237564472) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577896691) (lf 8781695105466144456742) (lf 16577896691) (lf 16577896691))) (node (node (lf 112709673787531) (lf 6346391609265000529936) (lf 112709673787531) (lf 112709673787531)) (node (lf 368657) (lf 7895990184446622285868) (lf 368657) (lf 368657)) (node (lf 1761367) (lf 8707754992490189996044) (lf 1761367) (lf 1761367)) (node (lf 1720439936224313406) (lf 1153052362060709992) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 954862087049461892) (lf 7084324427007554584600) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925142) (lf 7896125303430559924288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980386013) (lf 8560172037099036901396) (lf 16980386013) (lf 16980386013)) (lf 3408193)) (node (node (lf 18144022437905) (lf 116559775957036) (lf 18144022437905) (lf 18144022437905)) (node (lf 4094074925) (lf 891797948437413910) (lf 4094074925) (lf 4094074925)) (node (lf 7449927719) (lf 140750642249760) (lf 7449927719) (lf 7449927719)) (lf 774708755769425936))) (node (node (node (lf 13221601413) (lf 810743601377476654) (lf 13221601413) (lf 13221601413)) (node (lf 3020251173) (lf 8265006123018195828766) (lf 3020251173) (lf 3020251173)) (node (lf 59928551661581) (lf 1130533262130511942) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135041812513980628) (lf 1153029269094957112) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 81604190059559036492267526) (lf 6715398548333900709904) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64325255864357) (lf 810743595270570030) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553853078) (lf 1071934784021987342) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3547567)) (node (node (lf 100615582834823) (lf 819738700300075032) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953542169) (lf 747682759690207244) (lf 35737953542169) (lf 35737953542169)) (node (lf 14967038111) (lf 8560027923010472411158) (lf 14967038111) (lf 14967038111)) (lf 3391821)) (node (node (lf 1368227) (lf 112162266251316) (lf 1368227) (lf 1368227)) (node (lf 516151) (lf 138001997414432) (lf 516151) (lf 516151)) (node (lf 860233) (lf 1108016358136594464) (lf 860233) (lf 860233)) (lf 878297595049787416))) (node (node (node (lf 11208351879) (lf 1135007172595253302) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 7084333443002902364200) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 1130534364192292972) (lf 61028197523471) (lf 61028197523471)) (node (lf 135805122822326) (lf 8707755023276515573828) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1140973581) (lf 954842291477479440) (lf 1140973581) (lf 1140973581)) (node (lf 134702322458773) (lf 1008901980485648430) (lf 134702322458773) (lf 134702322458773)) (node (lf 794649) (lf 8560181040999756775438) (lf 794649) (lf 794649)) (lf 3440927)) (node (node (lf 1253401) (lf 92369580261406) (lf 1253401) (lf 1253401)) (node (lf 101716973658265) (lf 738675560569667598) (lf 101716973658265) (lf 101716973658265)) (node (lf 1892547) (lf 1153049058022850582) (lf 1892547) (lf 1892547)) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 12885540928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115624304824) (lf 891802896575283236) (lf 106115624304824) (lf 106115624304824)) (node (lf 1941613) (lf 9002839860469435924516) (lf 1941613) (lf 1941613)) (lf 12215148598))) (node (node (node (lf 92369178460294) (lf 7895891089861657165840) (lf 92369178460294) (lf 92369178460294)) (node (lf 8781505959233624260750) (lf 8265006128515753967656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 738667307118886924) (lf 14430134419) (lf 14430134419)) (node (lf 2072701) (lf 8707908146763358076998) (lf 2072701) (lf 2072701))) (node (node (lf 29138736029715) (lf 123155503644696) (lf 29138736029715) (lf 29138736029715)) (node (lf 93696104730989123407855638) (lf 8265105214304626065460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827019) (lf 1044916484389994516) (lf 1827019) (lf 1827019)) (lf 3260711)) (node (node (lf 1269787) (lf 100066832859176) (lf 1269787) (lf 1269787)) (node (lf 2056381) (lf 140754333843470) (lf 2056381) (lf 2056381)) (node (lf 6778560549) (lf 1107976775717404704) (lf 6778560549) (lf 6778560549)) (lf 3416479)) (node (node (lf 8486322021408760414342) (lf 14362001486) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115943860034904130) (lf 1062940781927301158) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1135037413527748780) (lf 9076861023945032040484) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 756694358199435294))))))
set_option maxRecDepth 524288 in
private def p25625 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x143a7c9c1bf040316dc1004f9187923c927c5c38304ad0fa61f48f8a8e331e541ba87230e313e3e17f8f8d8f1e1c463ba87109f1723fc0cf89749f13196432b831909713e1e18884b89f0b3e140d581a511cd3e16479819f12d13e0e0c480aa9f0302140694f7f84ea18427bec1c10466008a7bdcebb06c2045a7bcc2f303dd3dde1e483de9eeb097c3074f73802a15b27b8c5a5082f0fbc20b4f6f8cde19d472b4f6d8b62182a7b5c3ef00a610627b4c2af07293d9e0df85b30ad93d9610e85b300b207f2465c22304a923267b288cb0c5a23227b2c62f0c622392384c76f0e113d8e11882749ec30fcc01c84109af315b433d86250a1d1dce2d385c88d731ae43b9440187da1002398c7770e6135966b28d79040a35aa6b2c213041a35927afc1b903953d764ed896b034223d27adc05700f13d660c6889c9eaf09d43074f5587421a0a7a9c5a70b8d188633d8620979f2f3c3348bc08c4318842874ed58c761a42058c0f1023102be057800901611a5e1e78ed48d2706041de8125031d18de0c083c1017a0642319c6370c6615b22f3c64d0d2d111e1d185e70d0d06660c281988887110c273844687d306b40d388e682431494349411b8236002c09043e7837a00dc2c882d904460782040c3e906ee0f9a03fc081000e01fa7a8c0430819008623f8021002612ec25c85b5083d108e03284229e9f150c34e8ebd0eb1108e1fa84b50b6a108a7a6c5850815087e0df830d043e07fa7a5c5770395123e18f84bb055e11dc08f426d891a123c2874089811209b40684f498b0617227a3c2b707293d1633a866d1c453d0e7a18ce90cea33527a1c66d0cd233427a0c4770a1d3cfe118825496ef2de45bb850e9e7b164c022840e8e5b1d5c39646ef8ef21bba79dc5ab1e6d1bde07983948d6f1adc37b408f8312023a79cc08b01a510761fa841c9e6f0fd420f4f358b623cc62dc82769e530fd479846e583a6008a35fc6e50a861afc3b046db9e521b6a3a5c60104f5118e23186e18d761b82371c6e30e953cce2ea860a9e6316e420f4f2f8b6e07fa796c1bf04013cae07881529e531e2c3ac4f27821604440114f25846209ea791c3f5084536de6db85429e430fd42dc84229e3f06fc2dc82008d8f1dbc36347458f161d1236ac7670da93c7630f863e9e0719e434947278ef21c9a6dec5b903fd1aee35d874a9b6f1df43ad474d8d721d326d6c72d0eae1bd2559c3a71df11d3e39387790e9d238e0c2818901a507d623581f5135a184e14988908be718bc1d0868483eb151423586131e0607d478e83df064e17cc75d836106aa22444f589bd11ea273429a819f077e193c155896b0d3606140cc878f0246233e35c871105fd07d678186a10c2611ac2a2851d03ea17ce44882a5130507d678e83df1d760d540fa86190c3617cc22588e30cde233a551c5af1e2a1962471c5890c8219ec3108f151792143a467cdbd0cd217546e185af0c1517ce6db8ab51e2a19bc3208db883eb07d478d85f30b122ad46d686171b5d17ce5e18bc10c92190423c8f150a1e36bc22586171b5907d60fa85550aba19ec78a85c71b5e2f0455186170c4a36b4225850e83eb17cc4718aa30b8e07d42d388cf155308c413b4aa39b6219946d948e38cb2156c2d485b70b5e36bc13b8617046217e46d648dd8b52171a2f9c551156a19642f988cf919e0a7c46e45f3846217cc0ea825691bb238c5518ab3155218bc301864f1d5d233e46e88cf0c06193c6df4f1d874e224414f89989e37160c320855d0b8d3c662a886588ba319bc3398d868b9f173c2a885d09e2f363433a8db09e2b15742b1860a956b15442a9860a91c7238c14f8ab49e2714d47674f118b5e19623c4c7890f161da23b5c6bb0ed53c3e75e877a9e1b14d430186969e170e9c1ef4f0986c20f7a783c35d1d713c161b782fe9e0711ac780cefd13b53bfe1c4827e9dfb0a9c4484efb8382070c1ca4ef79dee0f6277cc23104b53bde75b869c9deb10d42874ef386f609da778c679075e17d434a4eef80aa01ec00480d29db70ecc76d4edd9dba0f62776c1d107560952775c0cf03353ba607c81988e171dfc3854ee787ee0fe42874ee585963b7a771c2af1dbd3b861ce89f29dbf08c41d583949dbb1df438f4edb85560bfa76ac1850276066258bc5830b8d28de2c784108df31bb435ec7770df1184e23586bd0c26224246fc0bd146d184e15388de8c2318442ad8612946f181c65f48df91be28dc1e48b1691bf062c1e588de962f3b5476c829315b128de58b8a371db302dc76146bd88d6151435e88911db206944ed47218d7e1c8276cc46b0a8a1af444882a711bd3b5e302864f0d3133c630185350c9e1a5a46fca3707a20a4c56646e38eda1e4235ec3b1070e0e1428e86a107960f1c1e48ed711c6237445388cf118614dc3018181017a1a743c887930d761af43a586e308ce11a40c9842f0826048c095850f11c212fc23e84770cb2237c2a885af0c5a18fc67880d780aa035a76bc29313591c163b687049dab0a4c5174ed38c0a3b4629c869c9d9f180c34e4ecd830a066a765c477092d1df63bf877c9d9301540694ec78e3a3b163c586da9d8714dc0c08603078a1a740c88ec18f263afe3af86e29d7b1e2c3c446c18f121e4436086bb0ef61d2c34384e708cd3aee1ad8eb9874a0f7a75bc7890f161c72294c5290a85) (q (ReplayFast.packedGroup 6 0x34ba81fcf3b1d1940f601c807aa07719d474d5039864e0c841788a70a06f19d40bd8e50a06b19d47284ff78062100c0e684831fed40ce3378eaaa0631694029902f8d7a3ef40f64feb84e616cc796405180a23faa816c35707bd40ae1e383e082d7128c0b55029855e0b82813c5b703f9409607d8022948306342558a408da31bac36850238ab617da810c20b0ebd407e27e8494a03b169c80d4fab81de3eaa0b5c16b10fd406e2c085c88d1f147c3474307860e056280cc51b0929405e08680faa02b09840f65013844201f2808c039201f16142074d3384c234ca806c3cb03293ea61788fa89bb72b9c0958ac49b93088402c807a8eff1dfc6ed820d1b91402e29e81968923124451b500980b61072802c05b0ef13f7621a808e9f7f2f7c5f0850e8d6b1ad43804faf834223e27d6c04b04c2166c0f64fa99ee23e9e3b18fa09f1316042e34f4b8b16103a791cab51ea53c5e78a8ff09dd70f3c76dc53d1d993b562d38f329a6703047d381ec8f171cec38181ec8eff085c1058dce800b1b5400247798b563c8a3bbc5b71f11108602884208eeb012c7d4459d8b3a3efa3b6c0531a651b3e0b786ce8ba3174478b476787e640123b2c3f31f5d1d7e0298fdc849703cc125475d83723d2a3abc6791da9179e29885e6832306040c841cf8372073a0e4c1b9039107360dc81cc87ff0fb41ff440587da10123aac3291db5064e0c08192831f06040c741e9837607a220cc3ef083107b60dd81ec83d706ec0f5475387a23baa20dc3ef08351c8e2158fac8e271c8c38947178ebe1c5a3a8c75f0eb91d0e3af87428d6b1d5c35a47398eae1ce2365c7570d951d063b687408e7b1dd439e45d38efe174a359c77f0d650dd63bf83748e7f1dfc39f470d8f161c32375c7670dd51b163bc86c48d5f1ddc35745d38eca174a278c75309e11c5e3aa84f08d671d4427843758e2e0dd2002c6b300091ac635880048d5f1abc00246b58d6a00127dbc6890b123eda7e1c5630bf13e860298fc286470fd419142eb87ea0baa7b2c1bd1f4115e60df8f64839715e40e54f7180a63dc2090c679024118de29b86369ea30fcc7a8500787923c2a7a6c3f31e99022602f808881f7061c07d41fd837e07f221cc3f70871078e0de81e283c306f40f041dd837a07720efc1bd03bd07ee0df81fa881b0fcc20645dd8cfa1772348c6790d211a3e33c868e8573070c15c448187f212020edc1bd03b5065e0c28196833b06140ce4195830a065234ac6790d29103e1f9840e88170fcc2054f2f80c63cba10fc063043d3c7e0338f1e9e7b0fcc79e4ef18a4a3bc2802c453081d400e1c4838306394006327888c9fff11dc25b425d8266008a12cc25906f609727fec0fd02f93fee2da8f369eb303847ac4fad805e3eb2771c05b05ab16c479b42718b160b52137c3cd1dc507fe10e8059037e3d942d9826f04e207fa7fcc23d01293fde15d811c8e37016410e8fca8e071c6c3814ff589ea12da7f9c2ed093e05620ffc1ff060a0e527f8c5af0cad3d3e2958f4e9fdf002406a4f2f837e0c647974fcb837e3f2a7d6c3ed0aea3eb27f5c3ef1fd53fb60338f209fbf03d4287440387da100a0f7c1bb03dd3efe0dd8fdf04d23efa100c063037e0c641004fc98b123f227f5c4a308313ee60dd8fb89f9716dc7e54fe98b6e195a2ebc5d70a1d3f8e0bd8fe29fcf148424b4fe58b56107e1fa805b083d1b363bb86cc9a670bec2558d331f853f8e01a807c8e2b1e2c38a8374800705a40014fe181de0594243802f02093f7e2ce845f082d3f761788fc29fb700d403c4cfb8c3e19623b7c1bf19f512760ba807c8933126427a849c8b43014c2d046cf805603bc2438102800701341f784a3031a1064210873500061dbc36780be88230fcc2084fd98b5217227ebc1430cad3f561bd82749f9f0f1c18d837907bd116e2d682211f9d0b561f9845a859b0b5416683948b4316843b18f7983763de27e9c55f0ac2008a7dec25f01a91d8e7de873888b700fc22d840e8c47188c1ca4315862a0c5c1ca454f8ef21d8c2a74fd1837e07fa7e7c5850b993de62d18f789f9b17542fd4fcb861e07fa7dacfb50bed3f2630f86890c7d3f1e11c83949f8b187c32b4fc3837616940f7421f8b5a087a7e0c25f01b13efe39c8fbd03d916861f785a1094210627dec7570e013eee2d786610ac618527dcc26303d93ede2fc8fb58ac618fa25fc3ed0af6121420144bd897a13f425f4fb380ce3ca27d8c47709753ebe30f858f0ad93eb62438402946f0fcc51b442187de106409686d90e6d0c8e2da805b08410c8619083810645197e01980e50cbd3eae024818d02593ea60dd826103da02fc7d3c6fd1f4b1dbc3674fa38016001c0a94dbd800e0552699c12f0dfe1b663b386d885d7018420f42e785d60de41734cfb80ce36f267cc13d0a7e12ea0adc5850b8d055e0ad801302ad19266e28d73058634121a6c34d069224da0b8c17119f605ac67c417182e20594699464381e2045a2ffc6490aaa190a2fec5ff0aa617f27d0c59303c53e7e2ea860c9f3b187c3204f9b8c3e163c320419b86fa0ddc29e819a9f330f3418d4cd18ad6008a168c2d119a13e5e078815499cf15442a9860c99a333443378cd285a319d43398ce684970b4408b41cb837200a412581ca8cbf0214056465b8cb6157432f4f958bea1a8a774c1851dd2) (ReplayFast.packedGroup 6 0x2c46ff866f1d5619d41f38e50816300b4074854d1ac2015c0588e8d1e7622dc74d40b199da00b40758ca50106090c01481c504b202c42a68d610842015c01c80db009a1adc74d90110876025c36186cb0d7a1bd47af81c90a961cdc80a816b00f91ade3ae859908521bb4528873100ea106426889208a9b048c67681c5005a036c0758ca504b236ec1218169031a04c4697854d00ea05ec728821107ae28448068a4e8a9b240c4908197201614fc49284c7124504c60c68083048600a402481b901de025436186c90d961b3435786eb0dea02fc2a681b305123d7a058c1b9005a39dc0588d610262080c109820504223a6c7148e5100b216b407480eb19da32947f18f490092020c6978eab0586410a098ce77006215fc01680db01d203ac6768ca50106090c7af81078de21b1c04a40b19cee00b405880eb1949040e018857f10fe0af439786b7039902c6210810300ae00c42bf82431ebe1bd439688a710fe100c697848302ea02c2081c1c5005a00d4019807100de34bc6528259048624440b78dba805b040c0988e8d0db21bfc6ff802d004a00e401a80331cee34bc6528425090e090c46c402d820604c474686ff0e063a6c6ff802d084a39dc2c28dbb0ece329412c824301c6221a016c10302623a3437f87031d3637fc36c80570f1615bc2bf857d1cee3aac39d849100f21044697815f090600b43d081c90de61b5408347a18486411a3c5c7031d3637fc36c805711a6231c3c58e7701e200c4697887f0e5e1adc0e68737057a1e8403b48d38e063a6c6ff86d905763d6c0ba81791a5e0b9c0168583039a1bb437a86bd0e5a21fc73b845b1ea638a475380530b4a3ee243fc48708051e2e36c805710fe1bec39988c71cee00c43c5872f0d6e073439b8077044238a402985a51f423fcc20c473782ea05e439b48c78b0a1cec4638dbb01c6411a43fc6d900ae1c9c377878b1cee1cec03c81cd02ea00b4697478b8062100c24184871a5e05d408e473b80ae40f403c822902ea1cde72882bd1a5d1c0e6ff87370e0640d239bc025007200d40198e771a5e32942438243049d1c0e0bc8f5a8dff040c01b86ff1d3619d4728822320951bfe01b810300ae089c03d46d980ae319c6328203084237fc01b904b1ca2085c105887e8843084c10282111d3638a410f8e508263040c02b8131004a00e401b8035006639dc6ff8d2f194a121c12181ff049f084c21588d883ff3cec74d41318206015c03c81791ca240ec097c0571e75040e6b08103194a00cc0978ced00921084746805b03fe3a6c6e4877900f201ec714849f02be080c11482611ca20bc40f486ff0db2413409841ff8206329409784211d1a1c0c2cd8e290b2e3a9c127903519da35846338c65043a07fc1bb81951eb236ea127c05b0066319c6328203042e084c03b876f1ca237fc0ff8353049e076a381c4211d1a1c0c24f90088e071084746805b1ac204bc67680490206329401987031c52098410681ed0df61bfc39386d900f2057c39b8e7711c205ec2488f6e8e6f1c8c81b470388423ecc74644219ac204bc6768103194a00cc3818e2900b2372403d84211d351c0e2518049006609842d2878b1d36234c39b873b0db21c0c80a90210406394403f815f02f623866dd8fab1a5d234e2518419084a39dc2c287668f171694214820d0f161062210c21d206904be0818ca50066015403d8d610206329402a803300f2057c0978e51043a08a41b0817b1c523a6c6dd8d2f0b3603bc45b8e8d097a10a425188e11632069421048b78c324112097c055006601e40af8203010a358433a86731d363aac11085831c52013c17888b70dfe1b642e3855f0ac216ac0118e8d01da128c09748b79f7a07a20b5c2211c51040e6b0816b19da234c081889f8446089c8204103913e234c1018055012237fc12c8029048622ec4538e77007201e40af88b71ca208a40bd8e9b1a5e1d7426b80ef0de61b5408148b782be00e445b84910ce63aaa45bc3271bfe34bc07782bd116e072417386f30b1e1b542088483020923662bf8f5f1b5a100a469c055012201ec01c80371cee37fc12c8243114e227c45d48a78856109481f8e9a913f038c6dd487f9d361ec47144879831a220a3d8c5ad0b0e1ac67e881fd03c209bc0ef42418b2607820b5c0df01223584120816b0d6212f402d8079006e00d46ff82591a5e090c0b288708d63358435884e1099a21fa358c8e110f2049c453416b8d6205ac47084d110f105ae03f8d6120123a34214816b1d361e861148e508d63358425e853f00b612ec03c8477007200d473b8d2f090e059443e424181be02cc0488d610d6234bc01a817b1b7639441eb818d113e229c452824105df0e9c1ef82478706096a120c0df1ac236ec0c683d7114a1ec46ff80b318c61e84123824105de3c1c0ed8f65044e39dc2158e9a85df0ec41e483c71142228c13282ef0e321a6244fc195032e402c1e5853f11a6236c26388d88f63037c0598091038a090c12c87a19172403444f46b182be037c0418d610092024407780271ffa1ec46ff82590372090c3d080950d8e1ac23d8cd6101de088c01b83e700f63aac02d84891d1a12f408183ef09461ec4002504f8b26077a826c18d1b75412e02b817900ed412601b81daa08f1d9c652504585aa3a9a821c02f07da03bc0028fe0a08340d474d5037a06e))) (q (ReplayFast.packedGroup 6 0x1a1c28c9062a1633af4857cecf13d542b609590ab8d3e42a676081928e9702cc3a550a791ea068c4f85055a0aa23d2852c51b1f55428e0f88276a14316bc30641dd83ba16442c68694888f1464223509f86e608fc16344458862111284ec1f71f3141ce2989072a1370ee434d46138c2625aa816c3c7205942661aa83dea12f074415882e09ebb14ac7de46138c263d744ed5095878a41ca846c0a32119424e75e8ecf8a6e0f1476750918b5a171a847c6050d39423604e8022a1170a444d64f5d8c263d740d28891211301d483a50878b161042842c77b1d7a420e29c8fbca1031e2430e507f83ca0bf283ec58f081d3fde327869b1fee19da83dc47b01f541e60fb80c904e941de075825aa0eb0a8c4c150738c9a1a6a836c77b0be541a629b80bd0325419612a8f058b1a0782309c61320d241948038f05135a41b403a8890a0e30744838868904ad41c60e882e2a0db0a344c150659e0a0d5c4e68f0506c20c9c309906d20c941be1d38ff2a0db14e41e289830b82193c34d878f0d7219dc3158ef108d941ae23b84b8a0cb184c782906506ae0d744e6906b13e541964f99065074e0f7c1e389cd20d714e47de878d0efa27c428985f3137941961d383df078e27344f983a707be0e0429c83c51f7a193c3c6878f0efa1c44835906513e2144c4f6811305ca0b8431581d10d0a260c1b7833903ce0bf2835c4d513e141a60d389f0a0cf0aac32781e705fa1c443c78fbc966319343278b0c8c270e9c782861301020d847f98983051a26b2309c539078a3c14309835716621a7434d86030c9e2c2a598c6a11e0a184c1ab835d06c20c9c3c786b913e627344de89830c9e18bc82e4b2f8b821e3c35c87110f1a0f140c0864f05560dd414682ff05fa19dc1168ae1024604ac0f28631166209dc13a8b2f0a7611dc58c84b88c27401c29c83c50c26414c34e46138c26419680389ac8c271a8430989f2a0c310c423346138f1a1df41d3861307be0e04830906388d627a282fc6870d06145c315862f20bd418628c85e10be61a04315862d20bf27b44de811305c941762e08676a0a718143018ad89e0b23d40af81a320a641547828f5ca0b7029412d4f059e0a11ac4f850598a2e17ca782c9e913e2415c29c83c50d3a1e343c787930efa1c4475f905901020f7c35083c713e6273428c85e1024a0cec3278f050d0d41661e2832720b21a844f985190bc217cc34389bd06de3a6c4e681250c9e0bfa82cc539078a0f947f983c7135a27340928193017a27aa82bc60313d541560cf8890a0a70e9c7ae46978a7a1a5a828c3a91fe53e961e88fa4a09b0f1434d90479d820642822c6e308c1410629a903f8862176a81dc6090d39118e29b812b082a118c0c950378f1a40d63be85f28bb71a743718466811b096c04685db08713e2e7c583dea067145c3168684a05f193c7594ffd9e1e1a127fbc6b90f1d1d0e3a187928e2f1c5c3c94ff387920f927f7c3c904f53fae328869a9f7b0efc7dcc64f0d353eae29d85489f4b032c76d4f978a3615227b2c36101013d66065827a9e9316d420f47858e861e1275cc4390a1d3aae12a82350bed31960208c649d4f162432085630bed3a6e1e3834f1d713a3602081da9cef048c325831e9ceb324c3398ca29ca307c413a4e2980ca10721f1c3c706ae0f8a6ffc57f083537260ba8f969b7721ec43980bd10d935862c38d33806e077a697c211083533b62c185851ce932962d281ec98cf017c7f54c6581ea045a631c53f03312c6603082d489e3145423386bb09e129d613082a8914f164c453478b80821e2a490c57f1fed244629f8ecc9207018c1868fd091c301042c882df03c1236601f840c91a715dc20d48c7878e3c1a45bc5630aa61912453c0450821227e2c987668f6316143b34491808612423b3c03f0ecd1d06222874109e115f62be841a8f43167c7dc478b844a161c39dc2d703c11cbe15f872e8e6f15fc20047358b560baa397c57d03991c0e2dc81fc8dff16b42e446f380b201f2375c0e91fde01e236cc45f1a651b3602a80e5010a40c22a6c2210b9d106e01482431ebd07fe81786ec82d7013c17881ee816316440f0402d89e612ea001c16b0006016c0588dff006e00b40f085511e6d00b6001805b08363a6c0b580b11bfe00dc03e81ff005a153479b85b90b6238a4753826301d62984364855103bd1b261d58ef88a9b085c1068e511c520d4c3b7441b9fca000a0ffc00300b6106c0ff44c782263b2a20dc00300b605ac0588dff006e01f41fa802d085639dc2c9841101d607840ef81130756402412d847707123df40e4c13701f505ae058889f1bfd000e001816a818308341308a608007072474680b11bfe00dc01680db18ce3194113858703c20eac2a68e290b4a014c00184251cee3cf407480eb08d633b46528ef90b96098404185a71d4e117c0608ae91f4a131c39a841a8007319463380b11bfe153471481c9044e00dc2c381e1075600b40018ced00aa039403e8dbb04b60e0c78386c91ca20f5c1058a748d933a340bc8d61097a128c4f740039d1a319463380b11bfe153471485a50392089c01b858703c20eac01680db04c203ac77c8dbb14c2000c1058d611ca21ade02b817900f91536113803700b21ec20e4c0b11bfe227c0e4442187923aea0e4c0b11bfe00dc0ef85870b2240cc74d416b9d36) (q (ReplayFast.packedGroup 6 0x105c5b887031782212412a8be30262090c5c787d7006a008a424c38f030e0e140c4858d006e078407f8023051a0a8c3ed87e504ea3a6c7e8413181be1acc5f185b3042204c460a890317451c0e2e78b4d071e061c1be81890fa6008c01b825517c6090c4bc448b8b9e009424584170b9e31441c7838504f62dc413285cf18a22d341c7837d21a61c0c0fe8b71187203fc22f803704aa2f8c1218a9c89173144615838f030e0e1427d850903122fec13b826312f61acc105858d006e078460a802307ce0b5c62a849b171e122c4244dad9b5a1002874cc2b04262f6a7abc0371ead43868708b44a1cb2ec41088bb69047439441150e78a1a140c27d85091692090c7df50e5916a01c452450e3830e06241f98039004543861218bdaa1bf06f401b8022a1bb061c0c488111026008a86dc2550bf5436612188b494970afc52550d19fb212ea867c37d070a0f7a7e9cfd305220a1c45c4fd39fa622d2849c52921261d627e9c29d11813d9e37c81ec84fb010413e4f3184061722668c38f070a06240c280d909e33cc4175443d88ea10f42784b93830a184c5d84b578b66182a59ec5af1e65234e10988d2954b17547b346c3861e19622b4c55b0bf50b0e0eb8254843f061c0c4856919a1073e2c581b988a2103a0bfc2c30fb903fe0c381891fa500960bf837d071e096c10f8b51007230bc01b8757167a2a9461e803717ce15fc0dc803517260fb4012808301be0134443809500de1b0c36588eb0d5e1bd407f81ce967b0b5410f8c5d1e7618646264aa5882e2dd2419c0e30263058409848038c262f1204bc08301be025a10fc37d071e096c0bf8803154a092401c80351066433c5c38bb901c6221c038806f12f223ac1028211042605845f98c0d1856087c5cd483389f6143401c845d10652ce65de842717812a9601c8037006a1d5c30d8b4d21a22ce459e8b4506fa13ec1c5850916ae0ba424d8aa4a1a3160c7a94aa589160b0c55247078dde1c1a867c039006e2f6a7e0c30d1f45200e0bf837d071e096c7e086170eae00e45a9850d09f611744018c309f8300dc0bf48338492200e21f899a82ff0df41c7825b030e06240bf8803037a3d5c01188331f82092430b8b529f830e3c1c28c5d043609dc5ff82630fb5200e0bf837d071e096c0c3838503123f044018277037e008c3ab87d690071d5c0c38189104643644018c5d17ce098c5ff81bf0046157c86781fd189a080c8684803904606240c280d9030e062486b81bf00460fcc40150d9904606240c28b5304ca036459b4757a1b21d5c5a84fc182fe0df41c7825b0a1a061c1c284fb031211741f98023037e09dc86990d7104643647e08b50a1b3090c1248be6a1af435c13282611801435e286850309f614245b090d584c62dda869c189030a03627e0cb3f166e2cf4130824510453d5e0c381891f8105fe0bf90d3030e0624419824504922cf40de8023082e15942af838f070a3d5a7e0c1df037a155c011483386fa0e3c12d8fc0905f0edc1ec4803830a20cc4178803017a2da421f8b369f83061c0c488e38faa1f5c01146b38d66084c1068bd68d672f8c1028bfa882f03a4471417f830e06245a8817f004606f45f3824306fa0e3c12d87d482ff0df41c7825b21a62ffc5a88601031206141f983f5185e30f401585a500a605fc5f382430afe08147af84170dd905fe2ab81df02fe089c62644178d7a40547e0417f84062ffc1fa8c3d00a616941f98c2f00560e3c0bf8385084e15d486a872d0e72100c20084170832145421e84750a5e1acc3a384670166098413a87daa1ab014c2d28189030a1c047d68fc183da3f045ba50d3830e06240df85b30046159430550d18486088440950cf87ea30f41f98c2f084e20b2411c1870312208c41080228eaf091459e41b18a460eb43ab41a78362069a866c58b0b12124a865c5131dba1a1a864c1c1037e09d231cc147029a008a13ec2df04f918d631a86390ad9431e1e7853f029e0662862c55d0aa21912861c3cf02760652860c53f027a065a85cc53f027a06620a5c3cf02960652854c50509fe12ea0d3c1a712d142561e290a884fb16440f1427984fa0e0c13c4a618a664252309ca610c2642e285fc621090142ee0f89003a00609da85cc999053a276a859c64d08ea10c428a87170d3542be28f90b2a15b0f2413b505f8a2617ca82ac47f01f5414e1e48f08965f00d403d46c18a720f1405b86c096230ea435083e296170ea47814afb87521a841f24ae18a720f1432890ac94c341544b5861314c22662543c05f03f5298685c8a871eca3fcc8298ff30c22173c74f85c1050e2982543d0b9215e2c2c350878d0efa2a1c2f183a30532260c1b083df0702417a543ca87050e2b82543d02d16220f2485a8f7715f60c9c1b0839f165e2a1a585d0bb06ae14e47678fbd161542ee85c8f7720a63b4285cc37906ee0e5c1d483a521720d844f985e3137a18bc1e285390d061dec75e869b1f7a192c32689cd13de050c18f4ed1878a3b42857d0af133242ec1d490bd8d460202857c999215e42ee1b090b98532260a857cf77215d3b4e1e08ed28d83180c3608f12a16f16340ef50b587923c1a859c6a11e05429e28c86868e33193c15587190d350b1611f82c4a0ab25ac30990a7133241544f983a90d423fcc857c2871359415685390550746178c857878d0efa) (ReplayFast.packedGroup 6 0x19c35981bf21c6008c1fa81850fb5019e02b81310066019c07f8f309207240c5d98059008e080c098887921c9240e023820b176d1bfe1058b968a1b082c5fb421f842e08345f840478406140c2848185008e05e410f850d037e3f2c87184bb0dfe3c843eb8613179d1f3e3e787d3834a1f923abc4571f051bfe2c086fe8a1b011c0bc82030a06142428687570b0243448024757843e14341fa89030d65162e07281308a1b087c02382030a1a162c03780ff2035162e3ab807a8a1b162c0c2861303721f5a10fc04702f2080c0c2805500b2016c10f858b0fa6184a10fc5030a1212e41c78385071606142c0901d1fb209fc192821f0a1a2ecc6038b6117ee300451ac45f148114362868b6d188e310413482fb094a2b22286c5030a1a13ec2848185166e31bc5e48b7705f612ac0c68a34966f061454e8b7b1627128c17d8ac90c122c4a54ec26908be376c518421f8a060e3c1c2827f0a1212e45ad8b97173e2ea45d684a104d2087a023c203008e2a7402c8057172e08342e78ba2953b080c098803301d601da43cc2531ead011e0238803800e1d5e01981308e073e144354067830e0624381404784061d5c075813100b2019c2c681e105ae011a033c2030b9e1aca023c75701d604c402d805901d206e4101858d03c204c402381230a06142425c806703760aec4018b6d184e2e2c5a480832085200e0c28803170e2e0421286129007128c0b288fc8eaf080c03f40678a1213ec24a8503024612e45fb8bf3170a128c243816512ad0096012806700aa2dd2033c02500ce015c5d3406780ce30bc54e818510f21d5c03580248eaf02cc4018bff00ce30bc0128007071e0df41c28185166e2cec075827504b62f14130904f031a1d5c5114b3b830a21e643c8bc4966f019c6178a9d81b62cec5a880dd1789200e02c802480cf0614401802500b6109461e4025804a03ac0198b37189a2cfc61e82d518ba165c1fa8b3b185e15d40c3818901fe02a4033802305d608f45ff81bd16ea2f9c02582690062082454e4b3f966e31340c28803084e30bc59dc03308a63e0a59bcb37004a2ce6075803300f52cde1c7837d0312089c098825701d600cc0544067830e06240df806700452a767b38f5e9207061c0c490de91c70b5c24b48ab81fe3cda430c18513be3ebc4b7482d8a720642411cec707b11f4e0dc805b0fad1b660dc805b16d2109c5b645ed96e208345b0458b978208345d945798a72420c7608692820b0c6c10582f114b900160028104882f063425188aa843f117c57340df81be04c407180e100aa2cda06fc1311676037c02a8b5c826300940dc8131071e0df41c2858b082e09540ea81d30bda06f410d80ff043e15b42bc8025037204c41be838f082e09540e980ff03aa06f410f858b0bda15b41fa8223044e0e141ef8823054e218220bc025037204c40c383850312105c0de858d006e086c11381e300460fd436c8ebb0fa6208e42280e309151f4e430829b10591b6607f838f070a15e63ce80e904ea3e7c3e944178b1600940dc8131030a15e4481861301c6105c41182430db2238c01a8073170605bc43548e3830a184c121802501fe3cdc87384271f122f8a36cc243040603a40388b5f01fe3cdc04190e7084e01345f182211daa2f5c5f585a50db1208e0c38189110e01c4471441781c610ec01281b902622f6c87084170052080c1c7838516d2025c36586f511a630ac110827517e609844114903804a06e45dc8025037204c4101858b0af210ec0158bb1048637fc37886c7012e240a528c0310afe36b46ff4903882e2d722bccb3b030a184c48190d3166e2944070857894a30614309890321a62cdc01281b902620df41c2807101fe3e7c79b8b53108a2d24132822908be2d0c1ef83d715a1240e01281b902620e3c1c28a5104f609dc668890294a300940dc8131071e0e1420b82d504ea240e11088448af30df41c290d3166e2224132826116a62cfc2bc884987be3f4a422cb45169a109c5a4458b804a162c0dc813100e211ba3edc6130faf1f6c21587d68fb7309c2148c2a8faf109461c458b830e06242c587038aae1564011458b804a06e4098838f030e0df40c4858b00461594381822721b51c0e0c481870b16008c2b280250e0617ea3e9d0d70fb51c0e0c481870b16008c1fa80ff004a06e4098838f06fa0e1412a821b0e061f5c6138bf30fa609dc61890d304c621145b44703871e0e1438183f518722fec1c7838504ee3144869826316e2211622f88468faf0fd41c783850fae09dc86990d7108a109c30c8c408faf03fc3e9c38f070a1c0e20b82751f3d162e012838f06fa0e140de81bf04aa3f3413b90d321ae1f620dcc58b007206e2098c5cf026206f40df86b30fa104c6098838f06fa0614381803704aa1f4c3eb897921c210ac30947d78fa60df41c78703006e095409885cf0fae2cec5dc824314a22ce416a861917911f5e01b8bb08fa71c0c01b81310b9e084c5c986b31e522122381c1310312061c01187d30aae0fd42e7820d0426085c07f818500fa1f5c309884903c2240c2138bf30e063032481cbf70e063042424c21321d2109c5ef47d781fe2ec45d98bb703c21c0e1a98fd089172ce45dc41318916438c098448b8b9e2d341c7837d037a00340df825517c61acc12190dc8263173c5a68025071e061c1be81890916)))) (q (q (ReplayFast.packedGroup 6 0x2cb24a7c95909ae253a80ac5830c7e15742e44ff7874a3dda7f5c4570bf919762db865c9fb307040df82769f9b3b441e28539208d3d9e1708f6703bd3f2e2fc845c9f8f194434f4fb58cfa3f1a38ac55b0bf10be675e82f90c023b4217cc3bd03023b1475e882d05f202cc38a822d04f53ebe7d6806304e90be61df853916760be40c742b38cf60aca7d6c27b04ea3e0e2d98fd09e8314847a04f7f800e03527b9c61f1e3218fa24dc47704e2126a7b7c47f0a1d2fde29c83c51d8a3af45fb4f6785c216441724bad85c616345d6470d8456016479641278f263afc093426787763af438682670e293d7e29f819c9eaf14fc0a7819c9e6316d432c4f298b6e1962790c3cb1e0d33b6676831e9dd33b1c813831e9dcb13cc24a4ed78a0e13e424a45db8a6a176a5cbc05500b209d209fc13f21390b3e1c482cf04ad13ee33c83ab172e095c27d82d90d2939de1dd8ed685970eac1658e7697ff192c0918bfe98bb16a462e86589cb7193c72d4edf8c9a21fa5fdc3c50a722fec7684ed58c9a2c5261ec3c518793b1e157831a9cef09341ca4e51833201747664ddb8d460f926e4c63f05c536de02b81529b5b0e2412a4d61806601e2676c5b700be07f2668c5a90cb1329675f8793167531be29983c5124204ac5fd4c5d8aaa17225d3c3c1174d315602b815898a300cc12a4c3d846209d455480b30c0230f44164c4d84f609d42d98c4780b23f42620c22b00b23e4a5d3c605174e30f67608ed09873049417f46938a721a4a618c1290ca20c02617c39d0d0930ae30286111b81099e1338698983704f40be4c1582260b9a608c353043d30361d69070980f14d481d4c01809e3d9a5c7cb8f0f292ffe59d8bfb9d82063a5fbcb3b1cee063a5f9c4f50a0a11725f8c1c317512f8e1dc8be28e973b443a5882c97d70e041704be78cfa08d41ca4ba78a722e9a5f1c77b0f0e0bd617a8b8e84bb04e412e4bdf80aa01ea5edc1d104552f5e0be805700f5099e1b9826705f92ee60c382b11dbd033e0678bb8979f18ac3424bc9803a034a5e2c63903312ef61c4837b05c52ee60668022976f04240114bb383323ba40ac4bb19b2219d46da4bad85c60b9402081de97530ac401142b385660e525d3c0b503212e5e1d58b969747208c3494b9f803205625cdc05903f52e6611883ab004a3b9412a4b9784ae2e4e165839488f311e42494b8f8e420f625c5c53303212e1e2f090a6970b08c412b4463877a118a5c1c3bf1fed1ace2d286b297030e748654b7b873e427a127c031049d2dde1e1908e8a1b067c286487f8a724132017c02f10fd0c1e07b830696eb012c80a4b3b8a722cea490c3bf12412dc602d8b388e6f00c439b4b6d80a632925b4c58119d92d9602b8dc896c308347d64b5f87963b6a5aec6691edd1d4e0c28752889f16342274b5b808a413a5a9c3a9215d2d461138d6096930f147628ebd16912d361e590b8969314e459d818f0c96048c25d4b458a22150a5a1c53d0a912cfe79e827104a92cee1e2869a948307c47cc49218a623faa17ac5391d8a3af40c782f50d3524361c1837704ad001604180270009049e2998127031d22ae1e68e50909304ec1e7831a908b3b343094459873a40ca090c5f50241113e01e825303c50dc622784590a1d0c0e2c48aa486030c0c1b883009007163412881de8f3b1c9c37789208ec700e403e4757806215fc20146d980ae03c40ba81588d6701443b1816a8b3b16247da450d83462262245c18d1425037e5dc842517790306359879c804b009402d88031155011e05285f6804b200c42480df008e00941c7838503721d5c286813100b2015413a848b00ae01640608bf716922ef45cf859b0b39122e02a81850db2184c5ae40c180ae0164422848b17660304130806b118521162cc81850c26109c4228bf30b3a2e6a424c0df008e009461c88030eae14345e08131169a016402a805717f62dc45d185a50b3b020c0c6877481ff014c2ce40df804a160484880250b023d4c023838f070a09dc07f805521ae2904424890d01be0e3c1be88b5115e2cde11382549093037c1be8385047a173c03582291091290601280ff000e1d5a486c06b0b9d1d5e075875690c300c42bf8f5e81ff009443080250b0203fc2e3450d81b61432481c0171ee521e60d488e690c3001c098858108ae3e242ad85fb0146115c23744018aea10023edcdb70d0d1f3e2288f3c8dff16c43074047808e00922f6c03d0fb5117e0d18a00843f050c0be406796e203745a640479206011c1c78385030a019c3e7805500b209d410f806908be2e645b28bf101c2063413088a088bf1f3c10f8069008e0e2c1c2806700b20c6c02a800712060df41ef86ff148206140c6845f0a1b1d5c06f445f914a0cc4451421f8f9e016c02c805512060e14023837d07be243443088790bda087c286845f1802083c628421f843e305243cc7cf00b6140c02a890d070a0e3c02c8275008e0e2c033831b040614240c2901b0b52130443c8b9916ca2fc46088a9d183521e628180670f9e016c2848203203616a42608903030a184c1c2804706fa0f7c02a886100b221e4520c20b16c124361c287cf00aa0e3c02c8f7e90f31f3c02d805900ce240c0c2850d0dfe10540c6816712191f6e2c6825303bd1f3e098820316711ace0c287ce80cf240c10181870312015c098803310f2) (q (ReplayFast.packedGroup 6 0x306435181f50bed466633a86691845465e30c8c42a32b186433a8c1c8ae715d42b98c34a32716941028b750df22182866c3a92199464602c821d00f507fe0ff8860a31f016401b821b00f546362c78ecaa31717843ed431387120c4a7a7c6051e9d46260cc8612a0e30cd483850478a7a0f2c0cc46cb85b2411a359c2070d65127602b80350939152e0148243012e1bf4365854b0dea34ba8c3c0db08dd1bf65ba80970d8e1bf28c2c05500f13dae2d28f6aa307391c2128e3e9baf375c2128dd8a303180c4aa517f8a0a13dc249517d8a7641aa8bdc521092545e602c81fca03b004c80e5177814a096252dc5e514b52f161e58bc4a19b1a843484ecb8a363b2a2ebd0cd0bee19f42eb50e9855643a28bac3a7205945ce2a08472a2e3150435550d78732435a8b7c54122db1aac090516b8b82361a0c9c3c50325434e1ac90d2980f0f0c6035169871e00942ef837d04b51c661df8718a073048c81c47db8a261f6a265c8e90996262a89fd13f0fc5459e32b8320839304240e451658a2226128b1c5b90ad90eb61d68694a2c314ac84d515f87020ddc171515d81ea04628abc1bd22ad456e1dc8f4e8a1b1504286501788f6405a8acc47b02b9455e0e08256a2ab177c01241c988fe07228a9d153132e0a3c4c8515385360a144d5515189ba1faa7a8c4dd1359102e26e898285cf3cf42058f510b1e0b9a8a7c35b0d4d14361f4850d0a820fa4441450d8a1a21aa8a6c64f13a90b3e1d582cea2970ac40ae5149875a18d434a50178562405a8a3c58d1a65072615881c8a2873cf48a151458a2614444fe5143892a0b7c2495141930206a44af513f83521f2a43cc9dd035225b20d7c1af227e25a40d7c1af10f144fe0d188f2976f00d45db807ca27b0ac41744a25806a0ba2508ca11144944ee1cd839d134944e60bd8179204944de02d803700f52e4e01b8bde85a70b4c5c9513187120dec17448b98562042407d405f80ba017c76348b5916a22e25d4cefb17520e525edc35f17b544b613282611af922e689888b9225a293a898ca9914be0a5c46048b5a26222d289ac55d0aa218fa6e4c1bd03863722899d13522660a3c1508a12a26b22844528289113944ce516828b142d37262b585591b91289650b8a2d0502289276ec459073a3b7236dc52d076e150c36d8190a25b0a0414288b2942344b45098283142144b61448295144522d689688b5052a22ba898c29b051e0a845244875866a21d2897c33b11992e7e0088b9ea25b0a0c14488ac91730a2c14088b88e973af47628231079a1d2a833c28d05322a82195c32b20cd44ae61c82ab22261c3a894cb771e1e2e1a7c6c2ff1f1a39da893cf0f0d0d2c06155911295fb0e541828274929316443204629929218a458049498c5e2bf2198c33114e629ac1948a7e9273252449c8af49eff00247bf512582f20662069c009000e034a891c5c70455448629a80b9221941b60c0897484cf099c8365031a0621bb2869c13521a5447e4f281a512e940fe29a8603207d44763178b82a2370d5c040412b8256212288cc32b0786419a5e2c53f17893f1e1df8fc6a22f169c6b246e18dc241825fbc3cd17ed2bf63168afca21f178c887493987aa24e288ac04104a913b61ce868684cf0e8475e826709da3ef26bcc47f01f60e3428746df8b6a35e2349c6930dbe44463889110a22708bc1cf8374a223193c61c510f8c5e1a0a61cc2ab065a30e2886c60920c1049e1e2812720e5442e3be8b8697ff0f340f883c50a7229045ff831c82430ebc090493992920d2c49c40a783a6029a884c6011f1d441e1d78394a20b09542ea91038b1a17da880c0190026035281ac4e520692cd619682fe8c5318c459a40a7814e095215cc62908fe0ae287fc3af0bea413477850fd83e20f3461e4f8f83e20f345544ef787723bda094c3bf1f8e19440948f8ea1f7036c23950f9a172196a7ecc3d10ac2159c3058fd8a1ef15842b3860aa1eb3b1475e874aa1e71a8c83750f18732438284cc3c721313f1e2988fc684cf0aac13350ef87422e1a876c1bd037e08aa875c6111ca92ba6302860315d13c261e58f08a1d304a442450e7856a0c7a872c3cb074e0f92133c64f04cd43861dc90d6a1bf1c7475e907290ff193c43f46b587de1ad24a4c341068e252243fc3bf065e0aac0c08539167621fc38c878f016608b4388907f04e943761e3835507c1400e2d5856c858f18ac1634f57879e3d5a35ac0530d6a2db2416c3cd03e20d544168ebf0f262cec768864b0c02400a416c355078a14e4416818f0166048c86dc8ab0712290286bc34107b1434e15a8a4099db0d540404849877e19447c789208277430c09d8ced1091434612a909f8b1a427a865c1f704e90c4e1898274a15f0ad41ca50a78b0e078284fc03703c12fde7628ebd17ee0e243a542c7838a0b1a84ecf0f20e542462c185c90aba1902847c58704b141c61d983d88e970f143a542c985561e343c7870b0e220b240b282fea09f154432040f781ee0ae2120c04504810cf62c1864086630cc4579833d16110cc6195833115e901de005801300ed413612d8257208f00f40585043807a00ec1704ed58c9e3b5281dc3b91e2540760038118975b0eb45d68694a03709ec13b805f1f013d9e29c83c5031d2cb61d6863b0a461a52416c3c5105925667b3803705c1253e4a784e109b6) (ReplayFast.packedGroup 6 0x19ac638889f0cc5014633e8679220500be1f480511292141c27c8493005e00140278573150212142438077172915ce3618051805e076c002804f09f2141c61683e90926315c2428a80805f0fa40ed84f90a0e124c0288c2d18ae00bc3398c16805f12142bd8413000a140433c850700ee2e44017872b0daa15cc25c8ba509463f843178b328ae700dc02786b680a3141c27c8493006e00140278391070e16642b9866f186a1cec0288bab0d86197c1068c048d8719bc361473b800a1ccc393802f172a01dc361c675183d01de027848b05ae01dc2c683ed1d19197e02c904b061a03a47d68b9a8b2b0bb424f86d88a1b46245ea411d8cf616dc3614077806e0b5c0bd807702390fa62c883e88917010439d43e9809e19ec33c88e107d10fb61c8837f20ed0fa676b863e820b0fa42868898800b31ac0278037020a429c12080050b4230ea002c04f020a090401b90a7070e001402a850100ae067402c8425185a122c5ce4105870e001402a850100ae067402c8c6b009e0e441bf810500fe03ac1f68595084e22c4245865f16b5122e1c3839104ea2fd45b58bbb04c2083424548b1809e073c5ce459598d6001402a805900ae013c00b85950b9e2e922cac3ed070e14040ce867d0cf6141c0de859517fa2d8c5da85870ada16a42d384c1181228d4601459587da0e1c1c882750cfa19ec280838d0a0e06f42ca8b730b0e15b42d485a7064a13045be8b1316f116561f68387072209d4458818d04c21652458c3870a02067433e867b071a141c0de8bc30b0e15b42d485a7064a130454e8bca8b2b0e1c1c88275070e14040ce896287db0e1c1c882750a0206745b78bf917422efc130818d12c504161c3800500aa140402b819d00b2005c635867d072219ec1c681bd00d204145b78bf917420fb461d85870ada09d42d48261064a312417d8ac5117e02dc51543ed800a015c6358ba100b22fe402a8b6f00d2013c2808387071a0fb40ce8327041e0bc418d88b1142a02dc5374105885204121f6cc6b09f2141c2d08595114e0f9c4714105800a01a402a805700b2013c08281db809e173a082c387072209d4280819d16e62ff45d28261020a0d745e1818d226504165d28bfd070e0e340828c16800b31ac027800507e6155c2af85a10b9630ec2128c2c800b013c01b807b0722142c00281bb96723eea002c04f006e01f40af807b18d60e441bf8387071a141c0de802301da2ce407481db05762edc07d8179026a25647d6825b173606e45a38bf916962dbc6148b8d0376012c1f68004968f10945a38b6b17ea2e2460780270d6b020c0dd826104161ad2635c04f006e016c03e913707ea0e4428581bd16e203a4047802303b6072480441db809e0e441bf81db03c2163412d46638cc631aa0e7c1cf16b53eee074808e9f4f06ec15d807d02be0fb41c8850b01d203ac5b98b4f011e012c0118bb701da2e44002c48700092b6e0de858715b53e860c68bc296af19f433d83f522c5198633e8b56863319ec2db83190cc13dd633d8fe89e6319ec79849498cde30d20e7c04507220dfc0e746ff8cfa1bfa44fc67b0cf20b644a441cf913e073c12d4c238cf6195c32c849f05da2d9a60ec539212930663268b679f4e3daa56dc67d0cf60fd48014ac38cfa3db2338c64d159103fe1bf83870cf20f7c352404f8436088c02780ff1e920e341c3831b0a02141c25c865a8b2b10a460940ff844603fa0d7c1af11fe25d40d089e4809f013c111842301ff466407f404f8446013c2ca80fe8cbf06e412d45a1885210ac6144595885212fe33a8c1287ff11ac207416b8c3231ca07fc223044e0dfc1c383df0cf21a9462d404f844e12fc07f804f187503fe25f8227040603fc35e821b17fa1cc402985a516da3e847b587a116ea097c17685a1093e3eec629404f897e089c10180ff0d7a088c60b821b17fa013c5d2867b02d62dcc130804b16ea07a47bc859505da197c62c416b844e086c11184bf040603fc35e8c1717fa013c5d2803707220e1c58c827707fd013e33e804f02d60bc43d0859503d23dd462946678b6a0baa32fc4b50cc1168610180ff0d7a1e8439882230b42308c5b38c1d1632304c3288f6a8b43080c07f86bd04460dfc1c38f7907be2f441eb89da8b27186460144bf844630621ffc05701d2035c03c90b91c5103fe39282230436089c1018c19182e2ff41ff8c3b0b42089c10d8203044630645fe872507fe30ec2d2805318b212fc0f687010e723dac24f80ff0b5e164a07fcbfd07220e1c13b8c5301fe2dcc02a80e901aa02145a78c1706fe0e1c1ef8bc301c60f5c46045938cf6195a2b7c5510cad12fe1138c5904362ff433e825f04c6428462943ff844e086c5fe82230cfa0e4428583930a020e1c27c8507037a0fd42c98c2d0cce316436f856f0b2207542498c57090a12fc1ff802b08762d3c32f827516e6098456d4667844e086c11183f5182e19f433d8387071a06f4325831d0ce215b42c8866718ad19c65fe82f307220e1c2d886708b270fd45fe8c170cfa0e44285867b072614041c384f9071a06f42c986df0ada316418e85b105e619c613b8c5304c62b0a335c67d0cd618647b68c1c8cd70fd433e850b0cf60e4c28084f9037a19c436f856d0b6218643358c7098c3186462f46718b1a164430d867118c130668ca86750cfa19e430d8ab5184a))) (q (q (ReplayFast.packedGroup 6 0x4b6327833903ce3842083c523092902b6157834f012f0f1c18d40898862180c1e280b70bb5020e29d84b8801f1fac2af85570b8e003c21283f30852020c61683f50fae0fdc44f408389ba1fea024c3cb122100761d38f8a802f115c2fd400f8cd6020c1f983f50fae0074614800f09ba21941fb8e66801f00741fa83f3001e005c04187d7011201e403d8e5d06c20122044c3f307ea3974614855f0aae005c00780e901d6336464a808900fa025c6f281e10d6238541068261103a42d440b409787e60fd42af80170426234c121881d0dda204c35e83a716c240b47e88e1481130fd41f980eb192a036c72e85650abe080c0448de511a6090c37887090552186412f860f1cc102261f983f51cba088c024c6750e750076041855707ea005c007842b003a01e403e80db01d203ac1018da119be32740248e1b04c202246f682231c8205cc3e287bf200e3fdc0f1408984861c1c6ff404987ea32746d0821d043639046f6817304861f143dd83a707be0e0c12a401d87ea10ac61d83f30fae157c2ab8017001e0124720801d040608441058ded0d62386a00ec3f5085630ec1f987d70106157c2ab8017001e02246f6801d01d201d466f881d03c21ac485a8e1b04c2205a00ec42b0106155c007918f012e078c3f283f51c36003c00b807b074a3c2482983f5002e00740688cdf04c21e9c40380b7108d025e1fa842b1c36003c00b807b012e0e9c78480ad19be098406087a701c23682060c3c91ec502b600b8bc8812f020c3f2408987ea10ac0248e4118760fcc3eb8083001e00742bf80310182386c08380890f5e04b464e8097047a218437a872d1b4202ac21d8455080a1f4c77384d3101614f4432409787ea003c00e80ad105502261fa842b009239040608e1b001e020c08380310afe0fcc3eb801d0112025c11e80ad848a10040564097801e00c42bf83f5085630ec00e88610dea1cb404083f7012e20ec05684d30876101204bc55f002e401c8ba8f2c81130fd4007801700f6071464e824308361bc4363812d0f460e9c12a8f0908de022421d809719bd04b61fa80e31b41041e2af83f5002e03ac03a8c9d103a07f412190071025012621583f5002e003c0bd8d25090e041c024807a820f05ec041836110c60fe426e886480930fd46d080e901d601d40248cde818307940e2842b01060fd400b800f064e03043788709045601ec59c80db01d2327466f824314e9030619381e5085607141fa80171bfe08ac59c8c9c81070fac21480c110d20fd41f980830cd61f5c61683f7020e04b439d408387d610a4060855f0aae0fcc04185c7025b0f5c6ca4083802e03ac09880e901b60fac21480c110d20fcc096820300ea15f437f821d185a365466d8c971c2e0fdc04185a50eea06840d487c88afb080c07580e90abe0fd41f9873b191e33341138221162e375c7038e3b0b4a2dd437c857c825b157c2ab812d0b961cea096c00f002e01f40af80eb01d2036c1f584290182155c1f986ff0d6e3f8c6ca8cdb192e354c68f804d0106128c0c680ef1066009c0968de70dae077c3628ff887d7030443483f507e630a461383f722a21fea083c017001e01e40bc817b099a137426b88668183109421583eb07aa041c06086af001e005c03c842b084a21a41fa86cf0e7630ec0bc817b07ee3494266848709ba219a367c00f002e01ec1fa822918261ca2357c42508560f5c1f54107884a10ac1f583d7020d0fae1fa866b1b41041e215842507ea22c408386ff1b41041e07580e901b610ac21283f511621bfc64e8cdf0056020c02482030446041c6f6404987ea3274041802b07d6005c00786b71fc6355c69286cf009203bc36987970d5d1bfe11486fe916310ac212855f0aae0fd42e38e4090d321a437f889e90d321a4114889f87e622c2434c86907ae227a458c8b1084a10a473848b187ea0fcc733842b1d0d227e1fa8dab07e610946cf486987ea0fcc8c143f987e60fe480c486787ea0fcc433857b10d11cee1f9873b084a10a471a473b87ea0fcc720842b1c651cbe12288608e570f4485c40958106090c04a47078e0e0aa2394c3f708e5041e12181071bfd1bfe2af85570b991b7e33f86a28dab0f4476643f787ee0fe42a285470a1d1b0e37c872e8cd7157c2ab85c68cc70f440cc45ed874a0f922ecc5d50bb209ea2b4c5510ad11706179826303d5166602c8fe28af711dc772906a8ae71a5c87c44bf807228da200c4571cfd0fb626684d714890fa61f48d35094a36a21f4c4a3094234e21c9c39319fa121468043938912121c6cd427f892a41f424b42698cda3a120fad1411319076e04083df07521a8a0e7c5c10b7e2a12027c51f2199001602781cf000901de0fa854880a3122c7f3402f84be1bfa002c02f00a2177c0ed80771876185c0024077809e161c56d8b510ee60fb403b8c4283b7186401781db000a12fa0edc1db000b00140278501070e44dc77180e9108a2f2a0edc89f005e19bc6224077806e1804002804f072214041c3918f17be01ec5fc8b6f04fe015c1348ad91186067405b8a2e80a300bc03b8c29187e013c8a3823d0bda2d2c01581db18760014028843b08021ca4363809716de03a45c94077809e06f41fa8adb00ee30b4627858d16ae2ff401b805b226e3e9c0f040778cfa3db41fa867d0a160e4c28084f9037a318430c858d0dbe) (ReplayFast.packedGroup 6 0x18e2245c00f1e4d106e0078634882f003c846438d801e3df2192c00f0c650c66007856c8047003c01142eb89161742138c0e917bd099601c840c83ff409c18f81fa83d703c40ba80350f3903fe7a484b8812b17fc7cd8494805f00bc04a80fe837716042fc411d8b5a088462340ef82ea190a04ac12f023a025461d800517ca14041c3850703d6015407481ff02be05e40bd9125174a12e45e18b910c2603bc2128c2d037640f45fe84c106b21db432d8c5883ff03a402a800517ca01fc0ad8079040608745a7800900722ff41218c2d0b4a014c0ff41eb987600145f2839106fe14041c3867916e607ac0758b4f04aa2f0c7668243108a09941f0846b0bfa10946278c2d037609d430b861118a509960028be502f205ec5d28833172107ae0f58b73187614041c3850704ca05e48928ba50972105c5e1426583d62dcc0028be507220dfc1c3807f043a2ff413a826104ca015c0ad8b4f04aa4362132cb730a020e1c5d2819d1f4222820f5c26516e5025608e812f03d62dcc04a826581c22f0a04ac11d025e07ac5b98ac318a600145f28391070e3ecc13b84c104ca2ff404a80eb064a22fc798864f18b102562cf8b750df61b140028be5169e00a404a41eb8a02141c17585b5201212ec0bc8319083504760f5812f023a2b0c1c8838704ee09c4278817908360e32278c501070e462430c8bca84e32b0c138441b80b61baa1f0c79713450c9602d8b7106b2056a138c6190c36317c21581b9186507ae0f58271023a0c9433484290cf614042838c4907c23c447c38ff087c30f845df8bf9072214041c3850704ee310c1318a490836196c270891d02f212e220dc501070e0c441aa835903322a6448e81a114450f860028be10cf209141218c3f1fd62d2a138c2710b4107ae08e800507220dfc280838703d613c41f08bd9176a4624422805702f203a40ad825508362d02278c00507220dfc280838717c22efc8c4884500ae05e4074815b04aa2d2c20dc24301c622ea1f0c64f023a0c9460c41eb864a00141f0841b03d615dc2ba857117ba06e45f4441b8cf614041c38bb523120c44788859283d70014285850109f2141c0f58fbf184618642d78bec83d719ec280838703d62efc8c483111e22465a0f5c501070e308c30c85610b5e2f2c8c4884500ae05e407481eb00f22d54004903108350f86002867d0722142c1bf8501070e13e433c8bd12312211430c805702f203a4638815b00f22ad412a80391f9611ba192c005042608345ec411d823a14041c381bb064a0f842d091890cd22f421c6c501070e2114278432580b208741c88387061a05e435b8fc11736157c03f41bb801e08742cc8059037e0e442858387071a141c01c903d0cbe06ec812426584ca0c945b144f1979618645e144c1842608145fe44ab8ffe2014140880087c31404283871b09763fb2192c50b0a0213e4283826121a909c6002839106fe095413884d286330e441c38b1909e107ae0078033071a141c0728085227201e20b5c6030c0a2b9a097c2290b9d00be0978c5b0b9e04bc62d8229005d04be0b5812f189619ec280850703d6302c3bb831883d70c640028bef041210a43e4415b81d63582097cf4918ea14041c3838d0a0e056c61b812f175e12ec2528fed18160c9417d8b0d0856401462d412f9e9231d4334812f18b5056e7a4815b0b5607aa18cc66918e907ae0f58c7482b73d2463a815b03d719a462d415b8cfa19ec2c289031e6d00be612800517de0e442808387071a141c108802f00aa016402d805716fe09d46058c4b175e0c6c13082f10b8231d426084ab159100be0178c0b1f6619ec280850702b61ddc25b415b9896056c1f08c25063207aa1f0c501070e14320adc00f037e19f433d8429084a316c61b85ad0b0a15b2017c00517de3094108802f175e056c62590210d661bec37787d682b70e1c1c681e506363cc45d781e5000a2fbc61282110a02141c63a84bb094a1de41159038805f3094017842303d500be612802f0df61bbc0f2800517de08441bf838707c20e4462585a302b631cc13b82630fae2b341eb8bd48faf00145f78429084a316c61b87b103722d640e58c688b83001433d8a5d19a231022d1cc2503d719b463a415b800a2fbc10885af184616bc214842518b6056c61b402f800a2fbc108867d005e312c0298b6d0f423de412f8c73214231d2017c00517de08442118c750b460bcc2e081eb005e31ca3e9c03500ae05d403c47c98b5e308a3e2c47709251b96007825b04ae0214372405f801e0f3411882af04de2ee40c491692086008c02f90ca8f7f0e241bd82e08f771eec48b834112251eee1a3834b14cd1ebe007858d15491e9e0058dbc8f4721e44fd479792c2068c475477f980e3b0431b47758196430a39dc0cb07a23c92394c399067e0f62384c3d11eb11c1e29f866a8dff14ac5bb46f987863d3a378c3c915511b5e75782631c5d1b561d390528da71dfc1088213040a382a367c1790979134e1c884d28d8f3c3c22343eb874a0faa358cdfb041a3752357c3a71e1119ae06586d48afb449c768456586f60c3413a455f81963eb22abc0250c362f02269c00504ad115e002839106fe095a22ac39d170d101620a84608803193c00143f9800a1ac21fbcf0f1da10fd61e58dda87e70d6c04042a987720aa21f5c34f20550aa61cc90df21c1)) (q (ReplayFast.packedGroup 6 0x12f211fc7f31dba1ff20d1c1bf03820f4415e412d825a0a9c14e879e825b1eb414f8828812f025c410829d1085025e14382911051007e2b58097078e158432c823f03460f241e583b1037e005400f812d06b60d740a984ab0a720afc40a87b70c9e04946a3826104c642aa15fc1bf037a193c15f87bd024a35041028d46857f06fc14081e70f7204946a3412d812e15ac1e385610cb208fc1e481bf057e0cac171812d10210cae0df81bd102a193c19c8e11040a3782171c2810fa10afe0d183dd012e0ddc0e181bd067a0b8a11fc097078e1f7a0d1c09707920f1c0d18401104e1d4c42041a3812e0f1c1e484011082209c19581a30cfe08fc2b085590ad6190415f83db07ef171c87642bf874606fc0de8e31057e098c1fb86828803068c33f823f012e0f241e385670ac215642b5860d0cb219042b385590cfe17e42e688210bc610022e6c1bf0c9e1b5a195c09707961f2a0d1c09707961f2c04b832b0b9a068c04b83c70762185441382850f55185630a8285104a1ee40cf86928c2b06043d4879f0f32193c89545cd812e0f1c3ef80970302068c2e683b10c2a1ea43cf82ab22261e3473b461583460a4c2e6c0970792005400d83cb01a2208441f87a5078e0f2442085610ab206fc2b581bd0cb2193c2e681c7102a0d8489145cd998e03846b841a3812e068c195c3c90fb1068e04b83c70346192419585cd0efe21622e6c01f078e00541e581530ad6158432c83b10b9a1f0432781251a7117360c082ab22261a4c3dc432b80ea192404b83c70ee2025c1d8832b104a0a0440c432b8a72060419541a38c92060404b83c9078e0f2c1d881a30f3a17342b585610cb2159c2ac80150036013c3508645214a185406c87af10b2216c30480bd0c9a33ca3d7c1810556444c41885cb106d1e762ac856b10ae213c02786a10c8a429442888530b97182405e8ae083471f7429c8181012e0f1c1d881a30b963d941958771904e1d4e140881a8b97025c1e383b107b601d419585cb10350cae1559113065620422e6c83d1602217a0d1c1810b9a2c040d146498a72025c1e383b10f1a1924427864f0d3e18244284649812e0f1c1d886490ea61f7c387878d0a72193c34f8c390c121f1a3a9c097078e1dc411f87530f1a14e404b83b11f711d4e2ac856b10be013c350864501023d9485283271036216c326905c8c931e3429c81810c923d743ef464990721d4c42e41a39072068c3dc45cd90ba068c3e1423f8c56025c1e483c707620ddc2b08559037e06f4324804f047e20944138821107214ac318832b106a2044291869107b6448a11fc6490ad6025c1e385610cb218ac1bb823f0d22148c3ee86310fe508fe1e583c7079218ac02785cd07b608fc1438840847f14ac0de864f0f3a0cbc610823e8f3b0a1c41f423f8c9e0e7c1978719047e37822e6c80d10ba212c2e688548ea708bc358c39f0e31192604b875307960f1c1e486490c5e1f72324c857101e217c42685cd873e060429c822f0e31025e017809687bb0d6c876433d8ac22c5a04bc0970382070c1d483950f3a00540758130812f025c3ea85e30ff90b060de81bf0da6080c2b085590b910afe1228e04857b032c13a41bb837e06f435840e5837e06f46f982051c39025e0128efb074a1ebc072809707ba1e6c3ee85590ad619043ea81bb0f9206f470241bb8f9215642b58641048603ac654417f9bee08346e94097812e1e6a0b6cddd0486324a04bc5670ab2003400f856b037a025c0b690ed00ea17e419e81171c9e37740bf8d1882db05b42b38559037e06f42fc8ddd040a38320b6c5670ab215ac40c881f0c8218bc2fc8e4e812f15840df856b038606f40b690ed0da620641a3832f0f6e206c04b8fd7063905b62b385610ab215ac2fc833d02da01d42e6416d801a007c0de811702da06ec3ee416d837a05b43e082bd058237f2072c0e5040615842ac81bf037a17246b240e581ca1f420ddcd191a5a0afc68540e5874a1564006801f0ad619242b381bf001a07042b581bd003643b43f2833d037602a40728d891ada35ec6dc8275197a0afc130883e8c930f747bd8641037a19223d7c7af0fad1f962b381bb0fd51f5e006801b01b602a43eb87e48fd715ac0de8c811b1235b4278833d104a0afc6dc47e5837a320427887d48f5f009477d83a50f5d1f5e2b385590bf11ebe006801b01b602a43d747c98c5e1ff23d7c5670ab217e42b5864101c60a7c3a98ca28f3b003400a801b015204c23cbc1c103860e9c8ab915507291de62fa83af22ad172e2b08559037e06f42e586d2812f06fc0e180968eef1f8c0d2879a8e83145421887408edb15840df856b22cd1d4e412862f10791c6e15487dc8c9319243ee44f18492090c6b644d386ee0c6a263c2ab16690c0e31d84c684f709ec278827480bf0abc02f867b000a134c18182e28dd7004400380aa8d670f2c57d467d9046063a32fc21b188d168600880070b41190e0898eca8c730abc1a982e48c6b363c3348d868c670f4476d45c187a2032c0ca45a396921c722d0c53d04ba031c0cb45938462164a2cfc2311e4a164e13a8ef90f5e09522b8c53d0ea5094612682510729100e0158402893718ec24d8b2c8adb14ec7ff400f801e2f122afc00f229114360078bf089f3003c5d4425d801e0972067c00f019d13c60078aa48607003c18144c1801e) (ReplayFast.packedGroup 6 0x73446986ed0dea186c35e87310e5a000c5b08f711ed606e42978d9d14a210f43ab41ef885236ca0e6cdb30852320c2bb820503de1bb4392861b0006371c0dc8d9d006221843ab81cd047a120c3188fb71b8507be35e86cd16c233020f5c5a5040a03ac0748c831982090c0148b750dfa464c37d843b1b3a1bbc808875d1b65040e0f581031a0507ae2d2805303d61bec39981ef0b2a3daa0fccda9040a07e411482b7897a0fa454141f99a7215fc1028bcd1b1e1d7c7d482f10df62d9c39386ef094e12a43ab87370e5e34bc3a041f78cea363a0acc3570cb5002e005800702b107d601b86f280a30f9c11180508377061c20b916880bf08c4455805f1f4a3d5c86184cb1319017e11888ab03f2257c0fa83cd219208c413a81f7056e11642559169072a0e5c792805f115625f41a081bb105d07e61e690c9046209d40fb82b708b212ac8b48395074e22ac4c041f5879a4324118827503ee0adc22c84ab22d20e541d38f2503f222ac0fa8fa5093601bc27282590bb2182a272cab507f107d611888ab079a3c9413a81f703ea19ac86184f309fe3c5455a876304f6117423644ab879a3c9411890c904ea07dc15b8459082e061c1ca83a7014a017c30084011156263c4c0898512fa261c1dc85190a6a40dc34e449b91d2257c0d0898088b30f3411882750cc23c9215bc3cd06f20ad415b84170b3d10061e6823104ea07dc33c83af0802105c0c390ae88030ebc33c83cd046245a47a3859e80bf0eac02f412da2ca0f540964251800a09421fbc52309350c4e1c0831287bb0cb487443bd8a361f1217dc21d0b31064e29c819285930cbc16442d39ca22eca165c3cd15f90b060f29038857b06a436d41c3873e443a0e0c005059506fe00282d2834f069c88f41bd877a30e2096d17101ca048409641bb97ee1c72096c979053a2602072c513131d02a623d8494812f0ebc2fa905a802b1f540558014808f0cbc04b4015815200543ea81bb008e039409687d881cb03943ec41bb837e07041bb82bd0fb103967ec80e481531f5405482910fc502ae1d783dd015503963bb8177101102ae0e081c3001a068a054c3a7015206ea00ac7d501ca02ac00a83a70fb206ee02382930f35068e33c9106825b06fc87b86f081cb1f542b38561037e02ac30586f081571f8c00a8176812f0aac42440478ace15640e081bd04aa011c8ab400d81ca1f4400a8377015200340e081bd0156068c04b80d981d60952055c0a9001a01d40964015802a02a43f1800d03460a443ec40158ace15840df860b002a09e405987ef1d861f2a00dd12d0155005600a801b01b2159c2b0860b080103962b08559040603942e481bf037608141098e24825b1f8c3e581a10f69039625582c104060ddc054800d0ac215642b585c905f6068c1e783f70cb20da4072812c85f706fc2b082030ab2172425582c106ee02a42b384590152158410185590b9200542b581bd0cb20da42728205041a37e40bc8d3f05f63cdc25284bd10b513960de81bf1aca158400a80e51b9e184c2148f371b9903962b081bf002a070c0de82131c4605ec0bc82e91a8a1a2479b84a522ae039425e8245106d12ae16082030152159c2b08559037e17241b18459879a18341fb812d0426116470f43f78ace158430681bd040a08346fa82a3095504b62b385610c1a06fc0de8dd10c32373a054c5610ab206fc0de80a907ee080c2e4812d07b61b4a1fbc0a90ac2156409683db07ee1f42096c6790f2e007a054c3a907ca41441e3856b0ac219642b3860d08b240bc3ef400d8f3602a406d800c815732cc1318cbe801b003400d84e5015604b2255c605108502a605484aa89cb07040de84ab025a0ebc12a44ab838206f41d48255003d02a606d800d003602a4055c7790155116630287d888031f643e588df0fdd0ffe0bc84ba87bb45548ab433d837e070404b82bda1ee09da0bbc1770f6a0af426887f4857b0f5415e833d0d4a429219ec1770f6a136c3f942bd82ee1ed426f87f8847f08141098e2082ef0f743ef823f0c9e05da11fc3dd0ac215ac32c4177847e05dc1ee87df066a1ff41d983d5038606f46f082bd067a11dc08982e107561f541ff8cf9227e09145c043ff8ac200543fc8f370ad90cf63fe85590ad61fcc31f833c857b15642b586410fba1f2472b417782ee08fe3fa84cd0fcd05de1ee87df066a1ff41d9839d07aa0af40918177027a1f2c20087f9047e139428b867d0fe60ffc3bb423f8ffa0e741ee87df07660cd415e8123027a1f2c20087f902ee0f5411f877707fe1fcc842845887ff1564006851b08ee0ffc24a423f866a1ff41d9839d20e208fc38f8ecb0efa2f3a200c3d5227e14b433e42bd87ba158420f82bc87bb0f741ac82a30fa10f761ee87f5028610043ee87c9068215642b5864107aa1a9472c4401837e070c0de83531d8e0ddc17081131b910f761ee87cb0d2e13243fc43dd8ffa0e741ea83b707ba0d4c3ee87c909921fe420087770956427434244ab8ffa146423587ec88030f741a9871a87bb127c3b681230a660edc3fe839d07aa15640df856b037a0f7432087dd06821f2433e8e0f1bbe1ddc10280750fa10f7624f83dd09861fca1eec561037e15ac0e181bd02260b841bb865706390cf63168e56865713c464082e38492091463f424f8486093a15fc513185d0af62b0856b0cb2))))) (q (q (q (ReplayFast.packedGroup 6 0x12523b6c05700b641aa3b2c25b0e8217da0a4cfb31e920c8207fc0ff0059014e0a4805285f70e9c29f80491ca206640a38f7f071a0bea3b1c095092d1d7e0e98f3e8ebb154481142b98a120ae237bc1870ded1d5e75582588ea73c7c7c984bc8e8f02d405c890a8e83096c2c682548573141c15c839482ef2f9c0bb47258e4a36d239cc9451db2241a181c52306051cde045850e8e6711dc25b80651f611cb62d584bc8e4f144c4f34725884e36aa38dc8a704b112ae09e853f095633e20e5c23103951c061e686f586ca116c6c846cd830e3dba050c6cd0142008a379c3b721ad1bb643a88768dcb0d2c897404184b60964020838c88b71bb422d86e48ddb116c376415182a2052401146ed86960d0449a46e592760d1c57846e18c06418217ac3b90eb20bd43b0402d89ea00b2366c6cd00451b6e1c6808e833b0f440ce46d7848202c424946cd871a3f7235ecfb316322aa235bc01908fe3ae2349c7610e42435a25dc141097519f60a0805b097119ee15a81a28ce314fc1e88ecd0332051c06745e98b7e184a25dc137004511c67a484ba860f3d247d841ad912e0c1c30a805d0d42282c2f482310c2a017435083a9035a42d48298470835b06b430a805d0d4217a474d8231200e0d54238d0ff08e106b644b865b11fa45340d680168ccf074477682590d122ef2312c60312a5120631280f9090119862f885eb02ed017644b805d060d19263278b0680bb017444b8615074e17a482986488cbb0a9414f8a568c930a944c541ab83560a2c313c64f14e1188e18a86270cb9185644b82a713c5153e2aa8fc2888314742a284ca85373c3c767428f87fa11020d5c64f0ce1017650688fd0356017414d88968357017414788970356153a306cebd207627fa2fcc67b1e8d172607d80228a9f0a841ce89ff131614d41a585771dee44244ea428f80ba26cc147889687df0fbc2a7405d91fa01744f14307853e268202ec89700ba25cc0cf8ed913fd01762e48897030a0f2c5af904700ba0a7c4d083a70bd208c48038307005e0e522f4c897052626ca2e6c6030a6a10c4830849d0e8e0db4885429b853626822e4c5c9141515362a691208b93137c47e433386662e8a2d0c3c91bb5167e54381fb00c640322cec3d10c66066409980ce8b3714dc30380bd0dc218da2ccc61722b51656301915a857f1c743bd83d90ce60afa2bfc2af06a22ffa2bbc39d1f7a3adc838456b8d4241ba2b3c66d002d0d3e1a78ff68ac31994342455f810a015401980228a9b1aec3c88c06837b06f4388854c818f031c06180228297031c0a5455983ce0c021f7c3ef0fd213343fb454d8f1e2cea24dc51f0d4215221f7c3ef09361fc21f7c7cd218e1f843f883bf07dd01de28e807689f314ec7d844f184a6008c204849489cb18ec77844cb805e143a260c40f077912ae33384b8895300e4253c05b00f10fbe78986e307dd0fc61e185da87df14d41f783f10c06118224ec6030bb5126e29c83ef07e23b3c301904489170e74417419d819e067201ec03d0045120e2f4817688b70cd419d832f126d11666c18d87084e361221ec51f0d29106e28990371eb9105e1e683552175100e1dc839d0a260f6433686731ffa4582200c237011d0f4e1c08efe867b12846d24325819609e20f4d03b0c064202080c9bd11ea04044f6404b84c2012c0f441f5843607d2006c00d080106ee00681ba863300342d042fb801a1b92007c00d001d0b8e006855e84bb003412e40cf801a033a160c00d21c50ade00684c084a700342454251801a106a127c00d082d07e6006876483ef00341924177801a0c62011c00d004502ae12881de803f188c3484015851e23b2006c00d002a007a006c7e302ee02ac006833c802b08f400a41ef87a613e20f6c64f002d07ae3268016839b3ff453041cb87a2068a0e2c1d5170901162928694804f00dc1154017808a36cc0138d9d002e109c0e28da882071a242ce4017808a36cc00b8d7f020608740fb4103839607340228db302060adc35b81f6839b01146d981cd042635c20e6c2030206005c6bf80451b66009c01b82171b1e0f9c35b82fb07d212641c984bd1655072e0228db3004e36740198035006e320c6818d71090e093a081c01703d5014e15a9054802f040c6b880271b3a01146d981cd000616340e58da90c3236fc2ea81ed1982014c6418253002d014e2ba8b6100a6166c380873908321bec39384c3080507b60228db3020635c401b8271044607da0e6c0450c3636ca022c5cf0a9a07bc6bf402783da36cc0e68045004e07b46d981f9093a0fa425e8d39020635c43c58d8f04160b020fcc1ed1b6607be11381ee808b3f9402241ef820635c20f6c027092219bc6e141eb9f6635fa013c027008b36cc0dc861b0005009e0138fe51b51009e0228cc11a061ec46418027039a1ec464185850b4a040c6b887cf1e7a000c21d82490dfa080c3b986171b7d01160f58d71008a089c13841eb8206073622d8d7e8207040c6d481cb9fca072a0e2cee30389072e7718db3038b18646df4103820607142128d9c838b07342c28053040a06e43d880031906072c37686bd0f423d4c6df4103839a16940298205038a07ac0818d9d03721ec4001825919060b8c0e588bb0dda1af414981ec820707340f58413040a07e40818d8f045205e403f41cd9b6607bc30c8205179a) (q (ReplayFast.packedGroup 6 0x21dc0f489450a9a180c29a892b0c6602cc8209061077e1aec49d8791218e179c30a40bb86e623fc00a81d303d2062c06d81b70dce1cc47d2892b0c0a0f0c4a28431180e410429a8791016602ec35d876b08c2053424f814708321eda0a6c947080a25020a3cedb0336402c1c1814d028e1eba1b9c01511fe074c0f4829106e60f44476437387720dcc1dac60311f10dce3c38eda83d31c0c47981e911ee0e745c3877b1d7a40ec47c41e983d223ca156c5bf0c3907a648088f7076a23b411888e70f6623e41db8537086240ec30185db0f1a1e3c3c880b3031a1cfc38886bb001a118447883350c9e0bfc180875506e60ab40f285a511de0a8c13a8b7511d21bec0e88eed121a02442ef844303d2174c2ba83ee876b0ed430288e708b7116c47c41d391fe074c27681ed83da23ca276c5771f4a13b449545779f4a0a74276891c83a7074c47b428f8a2a10c414741d3802a074c48f85e5128a180c48383c51e2614be3c8876b0bd21872276c291050e247a23cc60508b710c422d42f785ee064a202c52f08621012162c71905560b1222dc0bd0bb51166478865111f90e4e326892286d31934498433d8a36125a175d04111f1068e069918480bf2e3c84d401591fe017c00a82cf0d42068a167c6a120a1005600a87d083db0a74153887083a70a74475401f8e7221da00ac05f002a007a06fc0170cca19a46d840d9859e4132049c3af0be2160c34a401581b207b400a8545075e147c33c861105d6173c0e985ad0b56156c2d4801701be1ea479e87771e9a0e241c782350ada09b417480930c0a0cf4148894681bf0ebc33c80df01d603a4114822700d601c400d866704aa0e3435b809285d716fc6d786050c2e24ac0f4892e83a70ebc2e38b170be210f206cc46f01b213b406c82eb01d6155c1d782310f5219e477c825502060da42bb8eed03a616c408d847908b60d941c98459129511e6006824b0f75036617583af046219e423c85df0be217ac08180250b8e182c1b4857701b10da62e8836b0f9a0da22bbc1d11f1e0d942e8447985d60ebc118851f0cf21a5477c8257162e02742ab8479209a1b2c3e68cfb11ea005c2bb85c30cda361a2bbc917122a0cd431a44798b22074432288b70872151431042eb875e08c43d4847905d613b62e785ad0b4e09e40738231075e2cda175c4790aa208c41d7851f09da1a2424c84930aee0bac06c4577846203ac12a8eed18c911e61d7851f08f21a5458b851f08f213b628f84ec88f31a2423c866089db08c41d78b2d0d2a3be482680e711560d9422d8d890c36361a17cc2a7122d092e11883cd0cf5007e00f81a38c220c246e0401f80be11bc28f8231075e3c0c59f8fa50a3e007c1188bd3075e1a4433c854909fa14ec0d190c50f9a055c32d8d3b002e12944ab84d71299068e1188bd3075e1a440d884950dea0f3400681a301ce4454125401f84622f4c1d78f030bd61a4433c866104a21c0400f41ed92820a4449640af8b623ecc13c4093925624a41548930802b024c495801510e5024e148829310ed017e47f88f700be24040f685fd015e178404940af91d60e8c223877b1d7a02bc4768c0711f102be1e48fa511ce0be414c87ce812702bc640886b012623aa0f6c8f709da07b4476829310d50c26302830883db24040f688e716be02cc2e688f883db07b448044ed91ee2404276857711da239c1e1860516be1e1e47c80b32081053e4858953208e053c73b893e8b7b24145af892f016614d43704577920213b4476859b11f113b67d288e703db08c41e485e1004a0e9c61e90f50ef643bc477834f056623c479481ec87e310c41f844198b7a16fc20c43d99db2255202fc4ed120215dc47988f7073a0ee45c3829d0ef61e1c14882a31d7a1c8481d83d9064e017c47387d111da43f4474405f925e3e94065805f124913b6276857791e60a9c43544ed89da23fc4798fa5052223b2276c57711ce23c448084ed11e50a6e14d90ee89db14641ce8be309d915de4a88943127a242429c85768fbb08dc01145598e2215623ecd1531fa50b1e12b82c70d29086610c8f048faf08dc3e647d587120dec172471f8db2065a2b0c0cb1f5e1702201c65b03d50afe1ce83b908060afc38f8ebd0efa15848b047418c062fea2fbd007074e08c42a5874115661d5c1b385f70432175437847d191d60a7447947cf91e220b447447cd879a3da23ddc0c50192008a1a6c36b1b221eec1a1834c89f72ee427d85df0be200945cc82b3049e032413d47cb8166064a19bc3370ab11f2631e84988f8f17842f289268f8b150423647c38c0628c23bbc0430eed1f060c38d788157163405547bd8756425a3d0c2311155152e8038231079245a41d387a0840b08142a544ed8bc213b23dcc51112d908d6119823508711ede2ef861c8f6b093c77647af849e096a3cec6051189029e053879c8f5b16ac25b47ab8236341237cc5110df10bee1e582fa8f533cf459f825682ef194c32a81768f2f1e5c25e459791a6165c1318c008f4b0e3412a45f9878e17e2346c68d0bd63ae205cc0b914311e860df82548613180c4974177861205da083c477020d1e7e2c0908e81f70e2407d838c8f3b0f2c5a690c706ce0f7a3cdc5551e311e665f9917a8f2f11f432c478b88ee1dc43b680788ef308cc04747779e96124434a47738d1201023b8c039006a) (ReplayFast.packedGroup 6 0xe0c75d40f792ea0a3c07b815f035e116a125c66700d6093a07bc0c101fa06f474d80f6837b19e4006826f019206ea073c0e715ae0a3453f40f7851e057c0d7826712e9030607e82cf018208c40c287090196072c2e08f15001a03da060c9c7060a092c16780fd051e10644eb89fb05560efc32781bd14863c4c81f878f01661c4483f80c0860b0b3c4fd80fd12ea0f141a742cf938e0b3c125828f060a0cc402480b313ae27ec4da8a01077640fa182c28f059e275c1ee8a0a85ef134457742cf851e0b3c86384d114150b3e4da89fb07860b3c4ba4117800e045a125c2c5051e057c49c824b06ca1aac4eb82f7035e1bd217bc0fd04621c2478a8f111cb5092e07e828f02be0ebc00680cb018a032435581af03760d34125824f0ebe008a162c2c513c90236287868d01190b6611a850e858b0a444da428f851e0b1423642cb85b2076a162c0fd057317d405282591de20f9c17742b5878a11e2147c0fd22da0c12141d0c10392031a135c3c5045e182405e837505ee09aa133c9b50efe2802116c07512b107760578f36828b0de4269412b856a042c83d4129852a0a0c53240fd93460a641d9814507523ddc1938129205a414c1e490b514d629cc133839f0c9e0efc0ee878d0f1e1c2c38882ff0246170450f828f030214e4095822d16f60b1454b82b90c5618c407e8a930a46125a0eec92116762a5c5a68a1e828b05140ee428f943e29ac53981810a721ac2133ca6b055629ca0a2c07502530ecc094814507963aec133870705960a6414789248597246c2688a9684cf0ecc094814507963aec0eed067072a29620a5cae914ca2a241f88a8c828b04a41d981dd028a108422183e0828b07741f783e082530774094830d07c104a61d9812907523ddc193866b0e0e17042938123028a3b5413383bf0d361e5438982ff05562bfc2668af8828b04a433584fd0b82032c0c283b307523ddc23685250cf2052c1658145046e008c01a8039092a253a186c1dd07660ea44e3844321320c9447f41298766077422c8925154e2a841f083cb15d20f0c1868aab05560cb40948abd0a7e0664091864f1f19116647f828709c22b7a20cc32d08b10cc65748330864b0c94198c975078a3b444eb91110f1d0c96301845f14850c4e164869a83bb07744d1430da18e0a3e2688abc83bb0ecc0ee841907963aec22141dd883207741478b4d075240b4249428f883207741478af508ea1c1c33585c10eea2ca4293812316122c8c32882ab077e180c34f80750f1e0cc446741dd88320ecc1e583a9030a13b47bb87070cd6032c2e084f309260c4c18690991f6a0c944c681dd222e182a276c8ff08320ecc1e584ed13ae124c574864f077e14fc34c81990f1e048c38884c7138d13b647f83b3138e18441a38ae91b160d542214475851e2b5c3558c2a8833268c23a8419051e0fbc85a8075053229fa249c65b1daa005a23ac419051e11d451f83a9050e28cc8298299143d11d620c83ef07660ea41e49053205a271c1cf829910fe29ca20cc9a312ea106447f845b8af2275a22cc34715e510661d98419105a110e14c898c88330ecc1d49099050e0a6453243b3851e2792199c3b303420cca202c14f05c90fbe14389b4872b0a1c53243939f8e1b8c2024369895643020ebc70b06ea08b40eb4267961e133458a414d8462099a084c35f029a04243de430593ca0c141b4437388ea1c5c7e34369854626321a7c00d016640fc500430580ea0052175c0b3207d0b3e23c8a00858f07240a6428f853a268a133c77507a201d42b041e9a1a607a43d0420180d2008a0f4c0c9018a01cc01141d7875e0b1a0a6c2310299073605e910c829f04240878022829b01b43da40e785460a445324015802a11ba05dc32f04cd00ee3a3892f016e2412012c62f0742073200ac14d017623fc00a88f71f4a0c245af80b30d66062c24f81e904020bac29a8b87125e1dec75e814e802b23dc47f814d0176005415681d7074e0da41e4906f200e08c42a3802f0f52009423b8493092a0b6c37b8ea7022e00ec77c40258c260da41d3828f005e0da411883c9074e00941ca80e70c020b3c47340e7a00e1bc47c8830501ce17da147c5df0bc23be44aa890f12b602447678743051d0b3e2978ed0855b14ec24d41d7859e1f1c309834f03ae2e1c3c1876b11f2180c156434fa30225544878ecf0f120ab2167c2cf16a61a8418486110ad23e2430985bf1d3d075e1d188ea829b02ec47f814d03ae062c5af8fa50d6602cc1a788f704030c240f482eb04010d3e298853512a50bae1b682ea84032e1c894877b0e8a16f20ebc20106e6401c19388f711ce23f448081d706de06dc095834f11e1075e2f08519170e15f43bd86031d7a075a1b9c8f706d3239c18483c508b623b2100c2cf0d422bec30883c70cb60c2422c8eb2836f0e84477414d81b602ec1ea88ff002a05340c58b5f208e3e9435981b7016617f4373873111ee18443e388fd061214c432685e700061e4410084230d761dac7138e890dc20ab47b841e9861225541f88932829b02ec47f88f703d2239c3e3814d1246257431283a30a3215f20a6c14d120107a61678b53009e1a842b485890bf6158c32b861106123acc1c9828706d1075e4858a6112a505361e2814d11d5074e0eb8022829b1b1c8394147830242ca05dc8f711fe00540e983730176))) (q (q (ReplayFast.packedGroup 6 0x40a409f81d283e70d9c040409b81360f4a0e5c5ad064106f6326914c83530a4c14f82a5149106561e58c62832308bc1ba413b883a38a40308194817b09740cb4097817a025a096c4ef08c103f605285f5075e3be2072c2eb218103663268626812f2c8458e8b05164a10c4231400181b2025c1fb800122ea039407e89a913b20fcc82f40fd81ca106c09680e5012e00041fb85410d4643947b280fc825b039406c8097083626da07ec977131e14b488c40e581b23d4404b80010a821a8c7b2808106ba0a344be40d98a820fdc00083a70b42025e1fb800105721f12000c0d901ca25a400080fd03f60fdc11880970766277207ec72705ed039606c83f7029a26ac00086f90dfe27743c9840b0ea2277c393852881b3036400080e506e2144c09d80fd052226da07ec3f7000203640728371027603f4289852d0732180c1518ef7025a0ca487e89d88277000406c80e506e20fdc09d85110a8245b4221413b87ee08c404b85110a5a27d4118809707323b0c30180b31dee003419489ce81fb06f450140e58002039407e8513083203f4288840b088a25b207ec00101ca165414889b081cb0fdc118814d01ca1ee404b824a81cb0fdc0a681a881b3000406c80fd01ca14b45a2875b0efa115428882f481cb03f400080d907ee03944e4813b0a5a0edc28986bf032202cc11889c10a521d84151872112fa122c4558335137106f61ce85130a5a16643ed40e581fa000406c813b00020fdc11883ab057e0294776916904aa00143e681bd054603920dec52d0b2a280c4e8839d039503f600080d9037a03f437c8f5081fb000406c852d037a2d143ac8ebd0a220af405983f7001a03f47ae89b881fb00042a086ab036203f42968b450eb23af428883f7072a0b1c84981f2837b0fdc13589bf02760fdc0de89cf18de09bc4fc426b875e02942fa8ef9027507ce151898681b30fdc06c896502760fdc1358977073a0a3c0f9896c851f08c40528eed0546257a135c3f70462025c3dc81a98b2a25ba000c0010f8903061cf80c0800309ac21d8435000206a44b783b91e261e343be828f0522258a147c39d0a261a1c2ef83f7014a1b242f9834c800310ec00041b386a60aca04dcf750135028e051828e830f19e43464177861605da04dc3890c4502660c386b680030fdc0a6818b014a10d433f80db047a057c2a086a90c220c340d989df13561ba430386c5194e026c0008098861b10d41fb80d9029a0e84289862f0d0a1dec75e830c886b150421a87a313ba11161fb814d08870a444d7443587ee102c4f381a912ee053420cc9b70522279a205d16f07ed0d361a680d9829a03621fbc3f709ba26621fbd17300ea0fda201c0e918990fde14c840a87eb2ad40f143f39e1e1bfa1f8c6050f850fbe7628192825704d409543c39db226720fdc1fb13550f063bf89ea857f451415f89fc86e314b41b885428767144417b439f83120cc21cacecf13fd0dc61db869286cb16fc4b5434d869a26ea1a7c11f030e3f7a1a6c1a912c90cc6290850f086a03020fbc4770a7e04f425c8fb10b6a061433c8f41086607dc8bd84ab06e23d7c1bb8044865b11dc1b443258c061e720a5c29102950c3637f903b13610c1681d89d081fb127c07e42f7a126277a17ad09314050ba631689d285af1dbc16b8fd085670abc09f814f027306243eb41338b8204e4099877501960f4403780750565027e11b80c5086a027c04742d78b6e12f2167cc4704f10b0e161805c859b178422242cb806e2892162c60316410b0e24f840285671f747d642b18f2e12e2147c23107560b0a141c2371fb900ee01d8dba84df0c0c26a89f6840301bc100426b89ba276a133c181180e1e343c887930e0a3afc135424b8a2625da0fdc77f13bd07ce295918a83970bd42a1419d86a6050c32a83210b7212f20a5c29d1321036606c813b22e6269c3e289ab074a0f2c2a08ddb07963aec2a0814b13220a644bd41158aba413a06cc7c5022a03648b9819d074e0f2c1ef90e50a821a8c7ca8ef107ce45da0cec2871325045606c813b137503de7bf918481b304ec0ce91731e42150435580f70c22036432d811503831934324419d827645cc3e2819d079615040e0814b07963aec143828d12f107061d2854107e9067626f88f282973bc42fa82cb22ed04ee1488f50822b181475940fd8992135450240f7879e0abc1a98075027503660378282818f0f0483440c18a4213c2031c06f02f61722024c13521cd003e07e800f057203f48b6800f81fa0ebc33c80c101ee061400782310e12032c1e881cb0566164c13a8bb90146093c2d981f300c619840ce80d909e60eb2007c0f7030a030414780fd075e0b141e590e507be092c3088e9b04ce2ba4007859f009218ec59681c105d20e24158825501460fdc063865b0c9e0bdc716826119e501262cf8ae90c2209bc688816f1af9003e07e83af058a03dc1e583df01823a6c14790e50496061433c82cd05ae08cc024810d022a031c00786d920190126574861102be40740fd826f1ba2012410985cf1c3d012654984c50092052a137c26704de136c576426f83ce09840a540498166012454b426795960a3453940f7818203f41d7867901ee099c1188ff7079213ea133c0c101ee09bc1f9826684df03dc06080fd0496099e4c6828d1369092e1ad82670562092a133c35b181a) (ReplayFast.packedGroup 6 0x3e9404482bb15ca3e9404482bb0d2e2b1c1df84cd15d6430423580b3207e2b8a15dc6971f4a0cb432d82bb099a2b2215dc6110576133457342bb8b7e193c30181d79d3a03f603a85ce81133e944d6402581fa0fdc01289610a7a075c4cb849b134a0e848238123011223ac31784d11342431c4ca83bf0c9e131c164869b206a1c3a0ebc02512c20fdc0eb8fa502950226012896101122d344cb872b05222642044c9a101fa00944b083f70d2e265415582bb0a7a02244248123208e06644cb83d1039a454c44341d7854e221a07ec02512c20fdc0eb88871f4a03f40a5899683af148407ec02512c2264c07e89a10796134478388ea81fb00944b083f716be02cc29e8185218e26541df80fd133e146c23b802f0a1e10bc24e899c81fb00944b08b4d09b623aa044c02512c20fdc1a3832f11d61a5c4ca402581fa0fdc044899f03ae265c35089a50c5a145c012899521061e343be8681098613c44d0853b09ae01da012c089133e03f41fb81d7132e1a844d285170a2223ac1e383570606264c82c80250ef6268475e853b02862cec10f864b006a0124247430383ae3a6c4cb41d783ae0f0a044c1d7110e0c0c044829313210c0e0eb8887054a25e2044c303132e0edc4d0847707ee1444475853b03ae221c036905306f20df41bf83050662266c044899c860b04dc085905486070edc4d0830301fa0f54352430388ee0fdc29d851111d6075c44380fd0d420c0c4cb8993034a0c121dbc4cd1331075e07e83f709f6265c35089a5076e144447583a1132642d44c8846b03ae266a27dc3b70a2223ac89d83991326266426b84cd133e0c0c4d043b78a2223ac1fb80fd076e266c4ce8ecf0f1a1df45c389a50d42265c151807512f10ede23583f681fb0fdc07e853b076d0f0e44381a507850ede1fb8f97133e135c4cc40fd8a2223ac4d08523110e144c4cb80fd0a660edc0c0907309f61e344cd877d08aa26940d8899f21662672291c5130a430a9c4cb45138a2223ac27d85130bfa266c4d285e10a3214841ae83eb1ca6265419c8f6512f114864d283f7132618bc0128ead134242942ff451387ee013c5a98b110b1217ec2b489950ac6175432c864f1d66180c4ce44fb87ee266428e84fb0a911446270899889f70fdc29d84cd134113c64d285e11335092e1258aba89df1b041cf44ed8aa21c52273c99b0bc627f2064c0c90312061476440c98192162a271c43506960bda26fc00f0d59137671a820b1c2d13561bc8dac80c705e403144d380d201d40fe446788561c8c3a784668003000457440e78002039a094c0010251003e000800e802b000400a44938002124a0e7c001039d13260008628898b000483644ab8002249223cc001154111d600088da88cf0004271446380022c9a22fc0011415116e0008b28836b00040da4459800225d2222c001147d110e0008aa6886b000447f441b80022ac220cc00114c9102e0008a5887ef00044d143f3800227c21ecc00113f50f4e0008a068767000444c43b1800226321cfc00114010e260008ad686eb000452343718f3623721b6d135162d0c162d186f285d31e3c4e882e92076272a174c9d1000214d418289d90e921e043c789d71d9e2ddc301896713523c4c7868b5f1f4a0db432580b308ce11a427384130d0a1934174856d00b90c161b8830513950dc64e8800113ae0ea4350878f0a6a180c34e83b107c90c163c7830482a303140a88f1686cf08c48828ef8848f0ddc123434d8002275a18cc001141d0c3600089b4817700044da89d7141e02ec4e3416d82da09141248c868617073417bc00113c90b1e03a80eb21a1075e15a899c839b0a7407e414793da184c76e40fd81fa051c0e68a0d039a075c306877a83af000450590ef08d627e20e6c34107320ee432690730f1a1e3c3be86b9099a27cc0a6c62f0d06186c33b41478002271c07e89c5077241cc3c6877d13920e745c3830c825700044e340fd85ee075c0a389c50002003c07e846b029a04ac4e089bf1372180c1c989bc829b0ee483987910d7614c44d389c112ca07344df4147829a0c2c26689bc81fb2714000800f058e14c41dc831901fa27044e18965028e26fa18cc001077241cc3c886bb0a62003c4d389c112ca0734186c46b137d0b1e18c8697029a107432d82c706170a4456042c78c22193416386031d2210541488abe858f133457b412b82560c320ebc1d70002003c23583b907320d0416389730a720c2c1ca89ff13f21e3c30182a3207e1c4477b898b031a07a44ea914d0ea90ca63a5871c861b003403787ba861705ac76887910d7627fc4d981cd13f1075e000814d001e147c30886970cb60c2c0b5830d0652075c8a68c6c86530a4457341d78b7e0d041dc83991e261e343c8876b0522187456485df0556075a186c29115b90c2e14884cd13590bde4c98001001e0bdc7d2830b0522133454d430b85222a7a17bc9a1058f0aa42668612857f0afc16342f58ace18d2163cb5d1c9219b475042bf8c5619945ae86731c950af622988d885730ae454a862f14d10ae6316863114d90ace74184251cd90a3e6ad8ce5031a36ba137c4251c8109ae29e859c84bb2f7c662424b8bc6178455b406580023b52030c06100ca40320e9c60503a5000600084df09ba23d20fdc3d9121d074e3018ad0800300048b9413987560d4c09c81b3055e)) (q (ReplayFast.packedGroup 6 0x39603b84c313dd02fe1e089ac80ef01dc05f889112d6184c76c89ea817f032c4ed83f308d627a403b896b0c2642c43bd8447133203944d6859b13d501de06589db00ee02fc1f9407787e614ec03b846e81973bf41b380cb13de422447a867f1dc214c4326834b00bd051e4de857f1305032e1cb89cd07e6431c4b586130a76422447a83b90cfe3b841a5882f0196051a1cbc67f1dc20fcc0f9861312d62f8c22a906287230684441438f881e4634206437d8cb62cc400b41f9946e163c0fc826d0866103a082c0db07ee04141aac343001e1a8c1aa4063840211fc0314355874e3fcc18683a707c60d34040835d21ca04ac7b284590a7244641d84345a0ca091a1a1d0fb07650c3e5a68492859b057c65a8cb7197605ec1e18caa85171464166878508a908e631b839e83cf0d340f3830c83b70ec4145830c8377193c1a6416f850a00920a9c41f0d9d044600790bc815f02bc20f4003800603961d383c915f6012423581da80c701a403140038a3604441c780e50a8a0e4411c823708d610e4287847700920f2457d85fd0005044607283c915f63e94024811108d61514017830f002a100c2108153172e03a40dd8275044208740b8816f0c25054e28d81571d96054c08a8cfb0e650c3e02483c900ea100a088c46b07922e5c1e4804902223e947958afb01ca17f42a281bb20d6000a0b9c32b02e605b20ebcc67156a3d4c0f1822a8223042c08887bb00ea3eb2072c08107920f94072837b06c2012420140e580920f2407283e506f6020410e80e904e906ee79a8f368007196c0de8025000605de2f284e682a315542b74089822a3f12024c08908d60f240448afb02a205dc024864b1f4a0f241ef837b06f2401c4bb802516761e4c75f8299131e0df4520417782a20d5c00a83c901122bec1cb4151811211ac1e4804902ee07c41aa90991f9e0dec45590a302a22ad47a9802682ef01241e481d7074e08c48038437061e06ec13b83e1156a05da0ebc1d70c5e02247d280490c960fbc1a284671eaa1dec75e834287df0224024864b1f4a075c1f7834396763c341a143ef8c5e0e843c6878f0efa1ae45c381c320ba294a1f0c3c904ee17e47f841d781123e94024864b1d36259459d87931d7e075c4be81f106aa42647e7837b06fb048c3e588aa83af075c803848283af3a6c1ab88ef09c226f2044c08905360df2044c08909060ec2044c06119d90126024800f03ae0c62024c04903ae0f2457d835701120e5e27089f2863f147c007429b8cfe43ca0ebc04906ae075c23580151f4a3a6c270896b137a27ac14d89e883af012436f835507620a64837802480933a6c1e68049082e3ddc803837906f60ea418f87091fde048c059802503ae0e5c4b281c713810e5e0e182990ef60fbc4af434394320a6451341d783ae071c51082991451075e55c8299151d071e60e8ece80930f3474d8f7706f20e9c18e81f120920e5c04f846b00920ec40e381d707c1071e23081c70532110a0e3c3431ace071c0124461853212aa1f0c29907c101260248200872f18047bb8379072e0ea41d3846d08c2120e14c802488eb119c52d8a8a88cf178c2f08a5288c33e941e6831d03e2257c768878d0efa263c5c38984886f0f3483c437580020dd2021c043098110c60b08d1a80870ef40218eca8833106468e842b1a49106621484251a3d0fc632789d282df05bc0b98d150852345a1e3cff50a910f0e2438466876f17bc2414393800243ec23a437d801e0c621b9c6030c0a298a1b3c1f30c2505a60b483f10342074a0b4c17302d235321a3c4a109463572198cef10d49024e28f809281b3196c06c8016839f173c0e78db485d7163c21e42d9839a260213dc27b14ed0ad61c782d884f729e450b82b514bd0116843840d146e0112112ca39159e2c7c58d85cb160507be09a81ee813b08cc04e808f086e1d920edc23101d603a477c825506ce076a0fac06900de03ac07486db0401054e23b81531f463cac04c84950aa6103a0edc2790eba197a02fc3b900bd032e38e8477169100060fa83cb001e013400080cb0e0e17040eb800b00ae01f435181db07ca08747ea41d78b82032c1e5800f0d46076c2b283e480c3003c3514001801e1a8c308800103ea003c0f990e501020184749827b1d3e0bac75481d7044a380c15dc2450049075e0eb82ba85d713b47c4427b884e186c73d81b91d5101860308f371e7613b474f861b1d5107d617583d101960d1c55a8f15066208c413a827b08da01340fa9176868f1cec198c2f7053a0092181c6a30bd90bae17b82c985220c320c1c603073d04ce744861b1d010136061804d0266003c3518182857711e414c841883af0a34143840a83073d9488d808102b2073c0c14133809a04cc03a80e6830701942e78ea4809b0aec0618697017e01347d286050c22060c32d81c103ad07ce0f983f305770a4402641f387e602fc4ed40c3a1820da4061847f040106d61b884bc830702fc2df804d0522276a072c5ed03e502fe0748b5e809b01340448fa509c226b2044c46b00290136235804d1f4a26ba026c6971f4a26a47d2861113620efc02680e505d62d7a026c4310a6a180c1df80890a2a057c0c580db207640fc3c880b30d764304230804d05760dcc0c18bc7036a1b4405f42bb9f4a26ca072c603077e3e9415d80e515a90aee1c98acc8113) (ReplayFast.packedGroup 6 0x2d66ab84a51d09025e02a815a811b023405c8a12811b02d405b8a6280e314ec1e3406b889a3d02026cf3d05ce3054246863d0ee2103a020c0e1199900a6186828905ed00667c28391111d00361d78679001e0c7c23583eb01d603a4006900900b602bc20f853b0ab602642a480ef04b2135412a8689070608cc15a838d1db6006410084b1006a0b2c1b5817100290066038806b00450036074800f009a0364006853d1db60f3c38f400d801e00341d7804d030e00d407580690226042c020838d058d003602680d916ca003c1d7846b05d603a407583eb008e0c7c00684ff0a8a1de47818691003201d4034817b03ea053c47080ed01e60b1c0e683830462074c0ff86110636089404b83fd1c72326466e8e191cc237a401486b480330ebc18f800f001a1514348804d01b22d9423582eb01d60fac023801502360b6c16f8f3f0c2205a40b58d99084a3692006c04d006a003c18f854900320464007831f0a9203640268019046a1a245b2804700ea05ec07d800f0b9e11ac07483eb008e023400686110589023632d82be803303ac8b4800f08d60c7c1d78679003203d404640d9809a00d407480eb001e11ac18f86790a760364083901d078201f2083c03500d205d407884b881b3003c18f853b0a920ebc23582eb01d61db41de839b0ee50136007846b009a0552061c4d9008d0136007831f009a14ec08383af08d60bac07480eb07d6011c33c8075018601bc03485cf01e20ad425b84b904b62cf4797817904f2036407dc4d70546262206cc27b01f603641468ad281f70a3456740d987fa16fc26e404d801e0ebc1f5831f009a3c0c348854909fa13fc159807503ea03ec0bc813501b208c412687bf173607342e7826e812f2b4c51d8097164109be369898081b30acc007831f009a152427f81f5075e1a4427e80fb026a05e403a846b05d603ac1f5804704aa0d4432d85bf04de005c06c82a3038109be32d826f07ae070473784251d0909be1378e3481f701a4037817d01f60f92159c00f030f11ac0aac0e500290136007846b01d645a4074854505660b9476d8247079e01340aa8b9f01f2061a172c057001e1514075916901d211ac18f83af0cf20b940aa87a7003203e41ca83e085cb015c007854501d611ac18f83af0cf201bc1ca825b0d12015c0378179072a0b1c31c914b05c90e5615a80f907190ace0078107075e11ac17580e901d60fac023900b01ca005403a85cf0566096412a8689046244c430881cd058b074c13d85bf051a0a3c51642b3808e003c03a85cf083205f4805831f07ce1a542ef82b30c0216fc30e87691d7a0fb42668394856716fc15983ed09120a3c16282a3099a2a420b8c61102e108d60759169001e11ac18f83af0cf210f412d8235217e0ad2083c00f075e11ac17580e901d60fac18f83ef0932125405481070a8a1a2428281f51df2091c12c801502aa18440cc83e702e305a40b842eb80720baa0aac05718aa3bac0aa43ef9e0615240dc901e87d7003c1d7804f07322bec1c183e581d60f9c12a43e38b7e011a127c24f0f490f860c3825a8783046c8ae82b51dd90e6e8b4831f075e19e400c847b011905ae268816a8733003c350808085d73d2c175840e872f003c1a1437d863e147c1a140f18a0a11fc3bc802281df00dc02d8f4920123f9429d80ef0756074403d807d08d6072401181f5071a0274282825b07fe1a2415f40ef883e154401b81e104461574804853b00b63f947a4916906ce03bc07885510aba191c15f40ef8a3611dc27c80ef09290d9e0028f3d114e11247a040f1875e00dc0f083670d12191412d84f9020e03c41c6436784460afa1a8c2270b9d0d2e02387251b3d0d2620a804686270094121c2431916091464f4243848609246f742fd80163d6a154c6e50dd907ce7d28000828f0a14082410187fa011a072c4e1008d032e1df8312817f193430a408981123a8c3348eb4811319bc3328ea480ef14e41e28ec51d7a3d9c34d8a610246192c27c861480bf13fc2a4404787e6011c4f980770c2625ac04486a113b614e402f89bd07320d0482b8ef680bf02fc03b896b07e6011c4f98089078a14e435089db0c26032c4e683350c9e005c84d805f06e21e3c1b7839b0e220bf44cc82a303ca2f6c4c140cb817e01dc4b583f3008e27cc04486a113b6184c1a980cb0afe422a065c3f3008e27cc04486a113b601dc30989830b9e0d248b540bf80ee25ac47a80bf21621c7205fc07712d60fcc02389f30112184c35089db052226b42bc89cd078a1ca41518146811301dc4b5861307e6011c4f9808913b6032c58888f5017e049c4f740bf8112276c1f9804713e6032c58883eb00ee184c05f40cb80ee011c4f983f30a3e184c072408980ee184c1f9804713e6147c065808901cb3eac1be40cb80ee184c1f9804713e6147c4de82a91f5627ba05fd0a502021eaa044c0770c2602246c8835120e9022603b896b0c260cd41a48341139a260c4de857f017d01de1f9804713e607cc3598f00808f0394044896b0196276c02389bd1e4223d2023c0cb13b60fcc044896b208e048c03b89ef01ca23d434b80471399039603b84d113dd022603b89ef0316184c0448c6f139902260c5861300ee27bc06589db0cfe2984093864d0f2623d475f83571ece005c09180e513da05f41918113137a022431784a31b4d)))) (q (q (ReplayFast.packedGroup 6 0xeac8b4823101461b241e680ab04a90236007837480cf0e8c012402980a20d740bd802902f2019c1568095011a08944e1408d80520144033808d02d60ab41ae817b02f202548238357064e0894076c9d312e2282429c911c812b146c7658477012a13e2046c1790052014403382ad06ba05ec8238357064e02341f1895f0a722e0c4bf408d8c563b2c15c406787c60144014806702b205e423585cf201202d428e80f300ba225c2fa865c80cf01440ac83e30052014423785cf02f2411c1ab814b037a005c6ae80e919d206344b94063a012196c1f44051805205e403185cf00a2019c014817902f600bc1b28bc119fe023408581f9143a0a8c51e408d86ca023451d82a31435023624484871b6212fc6ca40518b9e019c11a80390372023423791910476114c27e80ed04b21c6c12081d900a103b65ad81de811b08d401c827103720234033802902f601a407680eb04ca103c79e8259065603c42a8858f0a0a11ec10080fb011e07f48988d65039a293a11dc2350372019c01c846f2322114c11d88a704dd08ee0148067011a08d4237851d0a9205e4804861507d2114c01c91910372101c11d805104df09640ef423b891a08ec1a9865a8477090419881de846b173c0468067201209ea046c5cf005214ec033817902f600b47d5808d007208d40dc80ed08a640f48c8876d0cfa1044453847d0aa2077c13786a483bf0cac6b28a4f054e22b2046c179005200b42e7853b00ce05ec13d805b16e23d2416a8fb3083e42a42a887c1011a01bc07680e903ea077400d856903be08ea057cd651491023603385cf04f63ecc02d82d5093e062c1938eef226e0b34057808c84f7084c6d081711b2909be3308258811b006c6b2808d115d08ee6b2832b149108d601c838e8427069c1168d9282a73eac016c4f5005a3d24041409f997205c465b4067813e019c0a982130546223a109c2a502a7054c4af420d847e089444a81a513c1054e44281a5130103fe01c840d01e3146c13f406782f2019c07f81cd01e2173c1f186a51abe402474384a313c503c600685cf07c640240a980b51e2e083414c80f0841b2ab430183491d0107066f681711bcd054e53e8299155d052e80480b481ff03fc014817b0a7601a404f817901d23cec7a48fb303ba42a401687c103ea054c50840ff805201bc29d8067013e05e425c84bd0a0a11fc0fa80eb01d2173c10080fb011e0d8c11d86550c1e0f8c508828f0296074a078c1f914f9019e1a9817901fe019c074812f03820a8c07841c18cb607041f18ce9031a3572078c1f91315019e0e4820100d20d4c0bc82d700ce00a40bd806f071e14ec07f80eb01d204bc0a98f4909720ac428280f10b5e03ec0a581d3051e08b40d38e6082a705e401480e901d60804033817b00de0e3c034809f215212f40a981f501f60b542a881df029609ec0e9828f045a084c1068dca81ff01a4037809f005205e407f853b0392080407580e904de42a40fa823484df3d2425c850501e208d607d8a1081ff40241a9865b013e05e40978365016a25ca02fc4f700bd03ee3dd840080cf00a4235806681db11ac01440678052027c0bc817b01f608d40e7853b0b9e3bbc076802f034a26040b58067021603fa127c2a5130108d604f80291dde08d407d817902f6073c2e7802f06ca019c085823f844a25c2085c53b021641aa11ac09f110503ee07d802903f2185429d80ed81da05fe112889481f703ec0d2817f039f07e430a417f82f205ec5b884530af603fe11289e081f7027c0bc817b16e2114c0fc82250c2a15ec4b8409f82f200a4031c0632016027c5ef40c5818a22cc14688c0818b0a941498a5e813f05e401480630a7a06641e88f7f2015018e074900a80a70e0c1bb83448053018c1ab82350762003c037806306ae0d4c0bc817b018a014c35390c702d6003c07d809f1b6a357c22c818d00521eec675409fa122027a07dc22507a50316031835306ae0c2a031c06300cb07e422f406384de0ecc031835d06aa41240078069076205e40bd82d70b9e0314032811501f63cdc2bd40fb822a3e6c20f84bc818b17fc264823f02fd027e24c84771fce4042032c477092e13cc07f406386c609bc1d98063001e01a4037817902f60eac04f824f202e072489e9009146e019204fc17904de0ecc007809f202e0724453900900cb1a9c32d80651d2e05c473e409f84de0ecc037800f00c60eac10080e70f76027c04e40638762018c14a802480c70d8c13783b301f601a403783b102f205ac0e780c50f761434031901708b6130c23141cf83e6111400785cf0d5a33ac0e7818d1abd03ee1d880fb08360a041c4426f84de036c11ac23505ed09be1d8829704b70d54012423587660a841d842339c7605c47224047885a011a116c42b008d089626b804683ff133c02341f9899a011a0d3c429008d061e213804682e31094023416b8b8a011a04dc38b013502d61a380b482d30df45d64105820a069a0a7c397229d04d61be82e2825312cc240411b8b0a3d8208cc37d0759045e00981168217146c29d84f908ee3b2c2da84951e6e001c0fc410788d213ac23240fb825211e4144840a81eb0a8c14e8291149103ce0d6861516160172076c3b30a3a00bc23b80ed0182042c3668449015103b623b867c81b311dc3998fb1026e030205ccf07074a044c1ae83810459) (q (ReplayFast.packedGroup 6 0x13a438c40ed80ca0d340a382ab02560e5c18c836f0a72062c0a0830d02423ef43c6877d20660f4c08283b3029e03b421a83550171053e032834d02820c3429c8fbd0f263afc3c7871103760c041308192820b062c1428104828f062c0a0830d0242053c18c800f028e0eca0a7c5390302062c032834d02820c341dd81bb1f7a1e343c7871105fe03b421a8355004a019c0c84141829e05043bd8ebd00ca0d34678839e829f0e5c18c414182820a6c01241418cfe0f240e1830302550486032834d21f60ecc0a0830d03e61164090812b216a15e421a412180ca0d3487d83b302820c340f984590792003c18c812100ce21fa0a0c065069a050409582ab024200941dd814f098a116488986dd0471053e0a0806521f60ecc007831901960c3c21a414182821164090802521f60ecc007831900ce01941a68267073d0506090802507963aec14083b0824343ec1d9800f063201941a683a706aa10d419d8121079607cc87283df073e0c340dd80cb0926053c678819507621e3c0918558824301941a68355086a15e422c4065872e039421a8355004a0194024828706190196032831906aa00942f1806708b213bc1d94065a18e019207cc22d02e239fa076c34d024a1162069c1f911f903261e48231074e3e44378901b0192034c77c8255037e0862051c015024203b48378703076a007c05181fb1101028e05182a710d9028e1ce85391f9a2fec77b80b302460c9c05182a721b60aa2076c61101ae00ec1848cf48147028c43b82a310dd03661bb8fd4819706ec1cf834d025618bc29a83a1019503461cf854d061902d607c8db6807b00f425284a11959028e15282f8807b33842518cae804f278408089dc8027004c66c822d19bd004e0b881a719b5001e06d803d01c2038c00280070026009c043c02900662f5a013c5cf07c631e2009c03f01b600147774007800e001406d8b2e800f001401e80e121f6004c0038055004e047c1ae80810d42173c7a18f7305a1009e02d90fb000a021c32d802700ae173c1f180b4810f05048be402781b606b40148080800b009c00290fb06c20204350803f01b601b4113837100823c6c04387d3014603062dd822513a6270c19780ec810f01ac39a84bc80d707e402e40419e0e0e941c0915f05c2044c1b64027800a43ec01e80e106c202041b886a101b607e402e8027008219b43328cd2808333dc3398cd4804f0dc4035400586c200f407180e1007e036c00286d501ae461c02082ef08a2009a020c0050daa00fc01e808701b22f6c06d80d70c220384227804119c6185c6724041800a021c01f803d06c21b5406d80d703aa1d9c11686750081009e63b822d18f100161b080d9004e00141e4842120a60dec13b81d704e900161b080d900da009c043800521f6020435090cf007a038401f80db02b205f406880d71e86196c2598f730a7604dc06080f081a30afc168865b096615142a3873701a105661b08087007a038401f80db04fa035c16841158f360afa06cc21b010f021c36a81788147093c0be4087a1f60d8404086a118821c340439135022a3c1c1d2811317d5021e1b082be808744d415f403da1f6096c01e808706c2010c135801680870dc41b0865b00da3e4c3cd90cf01b63104013804308223fec13d40438086190c0f14087a1f600f41b090cf01021a8404380170cb61e6c7b9861f19f614ec7ce851b08ee3ca42d48113092a0d9c1154087a1f600f41b080810d42096c06d864b010e01ac051837f074a08ec2ff40a386c201b429d80810d420f7c1c3823b226a1c342c8863f08fa3cdc25b408781b6028a035c36101021a84036836d1e7615b201ed0fb00d6005c04382ad007a00a417a901504d5021e87d806b03d6056201ec25b035243ec28d83a700d6036c11a853b09f211dc09b802907be0e0c1c283870a1e036401e406b84b643ec06d81a90cb61e6c62e82ad0aae010c78e806b0ba20d741ed81ab1b8901ae0d483a700520f7a021c65b055a14ec28d90a508ee010c28584570882175a021c65b08ee429428d82ad0a76143c021838107060f6c182803d00d6112c123403d874e175c1778257010e1bac01e40438cb611dc29d851b0a1e0ab43cd8f071f3a0ef4224804284b7090412d85d104d60dc400b426b8cca19b46c6425ba1f609041e48afb1e0e045467d8f1b05e9093e7659159067909061b08028847714ec06c846e846b036c16141ab854a0ae20acc0db035a0174040815915f62c441b08017079206aa100c96f034a277a0fec8b517be2e4c62841d9834e05c4737416b86be00a20a5d0b921823dfc88083770706052c2af88ca829742e41c38383218204f429e80551836008c0a5808b1dda00b4196834e807f00fc0b582a7052626aa0b5c16b02f30a7c012416b807e1abc14982a512f500fe01f829f054e096c1c9403f83be00fa09dc60314f100fe0b5803f02f200a4803403f81b60f4485c8afb00ba09ac09d85cf03b208c41d3827b0f5200fc20484510e350766152829f0b9e29541f183491b4105e639581d90ae21074135869701c6077c32d8039167205e414f82a50ca229320efc07304d5076606d8615035a3d9432e4179993605c4650416b854e093a0a5c0851f0219c406a410b8a763d0207dc039081e154420f40ab9fda0c82030c06108e501de03b871c8147193402e4095855e) (ReplayFast.packedGroup 6 0x423580750052069c0b880eb0116173c71a408b83723cf40b6808a803700042358075005201bc00d80ab013e3612055c001003611ac03a80ad015606e48088da30c363682056c00101d601bc03a8029034e02ac13281b920223cf4207851b1ad60cac12c858f009a08445258db08157173c13d401b9fca0004235806f00ea01a4000827101d63b8c7d9841f03ba026c015801b06560964057409f834e05c46c1900f1b0d026e2b4800d0eb9023e000851b0dad020e68f81651aa501f678b809a806711fc041402d8002023c0178033028614ec2a3807d0292087c8358083006a00b4282834e8133173c1ac800f012502560a98000812701e40e585c6810f390408d8e3280fb0d6401440798b9e003c46e4033800200cc588807d00f100ce04780330d4901e6000802f012617fa019c0790002023c0a186890d1611bc04c8045012a00cc862841f0105011601c8044806711fc03c809517e600cc08f821f06b2021a04cc07d000101e6000853b028601e4000808f012a17fc35080010a7611ac04a85ff0a3e22dc017809900ea01bc028811f043d0256000802f0127024c608408f8002050c0a9402d805a3eac0a181c90a760d4c0a484b90a0a141c10f810f011e12f4329819d012a01d4237809f118e1a9204fc3b7023102561579179015a1a9408c866102d1023e1a982af027e290409c8023167209c40474093828614ec1a981490972142428284bd02a6043c0ce81c905ba3f240d983530c22024c18b831500b2134c1c683df0fb1024e76380ad07061a942ee825081170964012407780ee43c203ec53b028601e6183917c8017015c005406581d20b3a02fce4d1c7e061c723403d84621af413a400b8a3601e43c5800a8063173c00785c68057107c2a8900901d6016c01b8d3303c201f407781c900be07d200ec0f9012a069c72f400f8452007400785830c2e2ad472a86731d61007601e802b08de088411485870b0a16042c18065003a00c42c185810b0a161c114803d005611bc1d98065017600761d9851d003a0ecc0fc80f3044a0ef445e4065807a00ac1d9846f0a3a003c11085850b02160c11e85e300c900c601883b280cb0ecc11281f901e60ef447286a1006303443ec402b805603ac3cf800f045200c41cc86a3073211ac0324031805603ac3cf80750452161c2c084df08d6022a015c0eb0f3e03a40078551083e08842c385850b02080c0188313057637546468cc90b4a10fc124802b0df900c60758025048a0924644400f8aa2107c2c08583001e3a2c0b88b68801f16042c28229007a08842a8841f001e00c404980cb1e460c9474481711ce5024e235807502a900c62c185810b0e08a401e8221001e00c4347809301a21f6423580eb00ea022e00a8173004900c62c085850452154420f80311c8605c471b40318b02088435280311c56097c1318ce71d5100c62c085850b0e08842a8841f040638ac73c8e8f1c0200c45b6400f8766003c03a81110d5a138c729404f81ca089443e404b81ca00ea01ec03d009e012c1108ccb01c2360201ec04b0b0a1544110841f007a03846bb81711ae9013e04585850b02013a045c0b3044200f2042c08b010a1172018c0310d85012e0f285850b02012c01e8f23009e33bc30b8cf4809f036c239846f0a3a01545a180e6807b1544114841f01b611cc237851d0b021514076804f00ae027c7e7879b056200f4079409f8b020a4c153829f135602ac012404f8b06160406d847301da04142a88229083e161404f846f1e4609e4084804f06f20ddc0608007063a0c6c0a181508183038c0ad8e750c2e31ea027c583009e08a42c385850b020f7c84c915f000a056c3cc80c0821302ec8a9410596be066c21e86a481db036c239846f0a3a16142c0805501ce00fc07b80db04521604239858301960342073cf811e721172068cf230d4a10f41bb8ef281970f241ef8f231de502ee04986a4809702ec07082290b0e16142c1820304d6005c3cd8f2305da012c37d86170dde36643978d6e817703842a88587083e16142c0829f1b2e368c8c98d6c815703640e240a5864602aa047c353055e023c200838306f625640ba8ee8812b03e4734409184ca094c07f408d85be0afa033c34914f101960bb8024805b000428e81550002050c016406182261f22000c0610686019401280010756023417b80670122074479f82c881230254073400180c20bdc095834100c20d0c007808d03061aa400082f700ca009415183b103d20d648754001800204ac03082f7086a06bc19f808d000211641cf8343001e0c64032802500c20bdc3bf848b06520c32046c06105ee0b2403082f70686003c18c839d069a0e7c00084590a6e0ccc21a808d00ca0094084812b00c20bdc1a1800f06320e741a6839f066a06ec678878d0f1e1df435c814c811b0ec403082a305ed019e1cf8343001e0c64032802500c20bdc04880a505160f62000c00106850196030829d05ed0186032832700c20202032c067076603b422c83cb02820c340468ebb025605bc03283b302820d341aa90e5086a0f7422f80d105f63e541ec408d80ce0ecc0a081da80cf03b422c83cb02820c34032834d001e02341cf853503763ef43c7871100ce0d5421a80cb1d760ec40f383371862048c0ca845e80cf01941a68141061a0094033822f05020ec475d812b0176))) (q (q (ReplayFast.packedGroup 6 0x12c4017802b08dd00fe03980e3007e141c282803709ea0d3c257817b1f660234115403f82ea038c238403781c611dc0a58175060d00160028477029605d40a64005802200b4023803f000a00da023c011008e086c111803300e6038c001804d027a12ec01b813900c2014c5ed85ff1192398c1168e8280c308dc210900707ea42b2026c011008e086c1118033005a01cc071800302fa12f4000804d0f3601840f1842100a501865ed811e80a700941438888809b004403980e300060132023c01100e6038c001804706c2013601b80498ce205243ec40478066127c0af8047097a05d402980491cca19a472e4049845a09a2023c011006608ac01680e3000631042db814f006e04e40028421200e23242ff80250cb2398c6f882450a9e03e201bc03304f6038c001820c8067004400785c70b5601e408c855d003604f41148227005a038c0018033041a04e4020863f008e19b401b8232808f3a5401bc005119100ce00b866d1b09004e056846e802300cc008804d0052015c02a805b00b243040168037036a09ec0098d57031a08fa01bc5bb0426004c01b822d1aa2012470a4037845a38ca019c011009a00a40af8061006a00b40be8037006634546898fe5045a345a019c49f006616ec02984b5078619a471e4033806612d404f4033806638cc7f28e348067173c0198e4a806f00a4030803502fa00b401b8011009a01943b784b51fca01a403380471e8a081c2438988808f19d473780471c2e1cf417982e880cf01bc10a822d1a42019c686406f9a52343c179820712fd01a60348d07045a3422034cf4500de379c0348dea80df08b42438df905e6274a034c20f00cf0bcc4bf40658b9e00d40168011009a0f8c72e8d25090e262419c89d280c3038c001807a80a738cc72083c31a290136071800301b611dc3b6877100f50046071800300221db481e4011914e046c0718003002200e4014804d1bda37646b4802d00122f7c03d825d097602f402c8d3d1b9a01260c6820f0091013602683fb01c6000c0088029010e361401c800917be01ec25d80bd199e01646a5818d1c120af41048c9101ba2272026c11b01c6000c00880390cea3684016800917be01ec25d80bd19be01646ab818d1c36081c024c2f11429004601c805b00f50026004801100f5010e0218171045a3492021cd1f034e3472019c48707e100ae05681891de9009e071803100f21eb200ec4770295006e01880790e59003603a85cf00ea00a400180af010203ac0378271018201a407180d10a06140427f84fd0036026c799801d005645e40068d33213e200c12681f50ef207bc45c400d8da6009c006875707560b62015c0c1013601941e685d91e4a17ea00ec58902a2022200dc0750052000c057808101d601bc13880c100d2038c20e80d109fe13cc27e801b1e7a103c02680ff0122096455a81cd02ea100450881d3051e069c099401b803a186c74381711ce1000e03a802900de01a40608003003609c40758f3b1f66107c0ee802b01361b4c12c802781ea293c1438a5e803701d401485cf0272000c060806f00d209c407580fb083a107c7a4802b0aba154404d8259008604e408880b90c81000e013808b003601d401480030092020403a83d700650126060800304ca01d40138171034e022c00d83d70b9e00cc06580491cd6185c00e80530bf90126037807504e200a403486111eee01247c180d8806702ac1a4822514f62c9419c802d1609000e03780270116006c060812b00c201d401483d70066019c001828d03f226ca033c1f913c500ce019806714f901860a6847702ea03c2019c0eb034e000c06585cf0c2200cc0dc82ef08ea0dcc74c40338c2205c40d383731cd5009e045801b018201bc03a806901d604c407e83d7004e026c0dc808f006601840018f9f06e63a041168e6080c3030404d80751e6604ec1f18e80806701a403a806f011603ac09880fd0182009c04d81b9011e006c1eb80290066014c030408f842e082c0a98e1b0b1a0fe2029c00d01d601bc03a8271005201a40408f0b074e040c0298381013a1012030c075044a29ea019c09b216e17f40a9839914ee29ec799813b02023982013c08b0036030407e83d701d601d40148033003a0184013808f0486054c0ac8081149d023e8248d330aa2154c2c8813508ea085c72e8c9d1d060924242824a804f0f5c03a802905de186c0138e5c80c3030407580fd00360f5c019806f00ea04ac030825902d202c4047917f08f607d20b4c0db0226450c054850503e901860ac904900c234ca0acc01d0486054c52780cb08e9054e1088217038100ce79e825906250006019800080ef01dc000402b805600020a7c1df0001024604880008017002c000414da2fa0002078c0f1000103fe07f800082974064000410b821600020a4c14b000101c603880008007000c0004147855a00020a1cfab000105062b58000827f1104000413989360002095cf97000104865a18000823315b40004111877a0002087c573000104268238000820b2bec00040ef96be0002076d0a5000103a634b800081cf402c00040e38a76000206dc51b0001034629e800081971a8400040c188d6000205dc549000102be2a28000815b147400040ab844a2c82045c00108d601d4014808b015638cc0dc90111c86186c72040ab845a027e2e78e408117) (ReplayFast.packedGroup 6 0x4c01b80191119006e00280370015006601b8893000a00bc1df80ef01660f2c0008185015a127421782d3006200dc0274013800600dc007c877001e030c46b400f806e21dc0ff80190c29002601b8009001e233401b88c1114a3b4c3c98ebf11aa031c092800310ed003e01b8001001e0c9430883e30026009c05a801a802700dc06b804b19c9002600480030025007e1a4812d0959004e01b8011200e0f2400780c91e2a3c44019811902fd002601b8047002201041e4802500b23b443c8876b020a0f8c30e85e311350016071800f000600dc07180050cb618543268009002d001601b802301c618540048127006e00f40048029004200d401183c5000a03442938b3b003e1e4c75f818f0546048c00981f110de02dc48c4029806e008c071861501a200ec0148126807b008c0108ca5006e008c1e280e30c2a03440088b8a8027038c0094035806e038c05980230c2a002476f4029806e06840cf888e804700dc01180e30c2a034415384d1120d008e01b80d11105002601b80d10021001600480af0009008601b80e3017d002601b80d101c6055c18880090c29003e0728038801b00dc8004009802207aa003c0e3019a033c15b8020800b000c01b800f000e0f8c0028db50012039c8c280d1009100260d18ceb031a03844364007801e00dc003800502be01fc01e800d043a00240af807f0406008c771805b02b600a46da8d811ae637042cb8c848053058469586191a61008e1a581610046349a004c035094e00a400c8008807b057c0078037000e001401e8035094e017c0b3834a807b0114002400f806e0014007803d02be01fc1148045808a058c0b38d04808b10c46c8403d806e000c03f82290102005405680bb01a200f2007c003001e00dc03f8229006a46140738081007b028c0f6400f806e000c03f8229001e089c01a84a7230a00f4003800501ce020402281671b3e36ac6c08cc31ae6464c049829f0dc901160408d911c8e384c71f8de319ae464c0c680e1053a2292003c037000d0036001822300fd001e00381b908de02b405d80e3001a03ca021c615007300040694005800a357c01c8fe51ab100e620980051abe00e40008079008500e60028d5f005610ec01b80450452089c1108d4f1a8635240b88d550f6200e463e9185040a32c2002c037045a069c6aa8d592012001425440439ab200dc6b184bd09421852020c3b50c060192014c037008200a430a81ad00ba000406983a9008a437417e804302ca014c0d381710105011e01b8001111d00a60ff80288083000c01b8fdb005207fc0d6805d022e06c480e40298006034a011cd23030e34aa00ec87b11a20494454401386423e640a2807c801b13440694009a03a3f6a001c03708de000c00081ce800f001c00480d10cc500260008095006e185480480091b56128c69d4009812a402400080370019001e01b801d001218440008051000e173c5d840078002001c0098e54803b000400480d10332039c1bb838303f9004e1eb80c4801b1854014800107c618543268e9700f23a1a004c095001a01b4000861500260484308841d001100360068359014a003404c835902fa09ec24885d0801b00040318614800300040068241010207e40d64001828e0004002841301c6036c00e84771ffe05340ba8762803b011c020802f0056007420480370226036c0b5817d009a015c16080af0892114c287826d08f61f540118fdd0d4a108479080d6808f007401584511659010606d8037028606c4035401d8226036c0a5849909fa18ec05d816b003a173c11380410d49007608980db029613f405d84990c761a94089816b02fa015c023801d2012052c27e803700c2015474d815c80ab0f2c087805480cf1a9405d406592de067c44940618c2a04e402e40558c9a015202cc037110500a61a4802880ab0764732822d1d09014e6ab822d1aa1013601b803917ad01260cb819907a23dfa023c0db021a02a2022c03700fd00f602c9012806f030401540339f6600f2018c0e301b611dc265402b88de00340aa401981c6036c3c5401180321c0a004c029000e0d2474940078c0600a2001c005082602b400084770ee2053408c802f005500060168001000e038c001817e8003004401680050826038c0018001025e047400d8079004e00c42e78057026e04f403884f50b4e01cc23784bb041a005c01980850d4a1a24135400180220014209827b01c6000c0008009041a1cac860805501a900a6100889280030014209801104f6038c0018001029e0832000c06d00e6001420980e3000600b4014817500021d4c08f8bdb0fb100a60088029000a104c13d80e30006306c1064029800a104c13d80e3000600a40398049041900ce05082790fb100ae07184bb096600aa008c039082228dc08d802d000a104c3cd86cf057d00160718003002201cc036802d000a0b04019804506c2046c2088a37022900ce071800300660044039806d000a0b04022811b04ca421c2088551083e02b415e802f08921b3402380d70aaa229c01680371e2209cc367822a808f008c05082830fb10116076847708de00fe224813e806f04cc30c86171cfd00ce0028b4d027a42e41b4809506ee11dc02286a4800b00cc00880051e92038c001803f008e00dc0398049083e083417a80df02d64312023c07301c6000c1b0817d0976)) (q (ReplayFast.packedGroup 4 0x48c00e8021001e1df435d8025020e104c0a680110002050480388e911f624041ad81b72065004600188f2800b00640088004802f005c0028018804323b400089aa8033006400fc00f0049006600c88f90002007a00cc01f002e00641e480170af230f44e881f1001a261a00fc00b13bd006600c89b0803b00dc021401b806e03da002ced9000900665d38004802f067c0024013816e0012008c1a50009003e14f8004801b0a94002400b854e0012004c293000b00ac002800907aa02b40338005006e003433c8011030a005c0048013001e02cc76683cf0016065a007c03707720f54007849d0c2a10bc0854013806e005c004903b0f221aec3c7874d0a6a180c07481f7037a225c00f800f024602cc0734011802e004c01b8883006e0024008829d004a139444540118012000c01b83d5002201da00bc03702fd004e002800907aa02b4033400f869240ec30187910d76041a006c0371125002601b800903f2225a004c03700120034016800e801b00dc00080e510d5002601b8009111e004c00083e30032006c0068016803700dc03c8d37003a180c5518dae8033001401b81231f46006c32780170016006200dc03711461d04468401980f21e6c211841104f5004e00081850212006c1f1800d002e01e409484231b6a00fc13d40098012) (ReplayFast.packedGroup 2 0xc00080e5001623ca000c00501ca0004004800100360394007800d0072001c00f80e50002005401c83a70a9608c4053400f81ca001400088e6801b00340008096801b00140728001001303bc47340058032004c00b8005078a180c789800d038e07e4004878d0f22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25625 : (runProg 6 (evenMask 217) (s25625,get4 s25625 0) p25625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h56 h60 h63 h64 h68 h78 h80 h88 h100 h103 h104 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s25625 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4194,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z988,(R (R (R Z5167 u14 14) u78 78) u103 103),Z988,Z988⟩,⟨Z1735,Z6434,Z1735,Z1735⟩,⟨Z2787,(R Z7560 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R (R u68 Z193 68) u100 100),Z4749,(R (R u68 Z193 68) u100 100),(R (R u68 Z193 68) u100 100)⟩,⟨(R u24 Z1202 24),(R Z5375 u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2133,(R Z6941 u80 80),Z2133,Z2133⟩,⟨(R (R Z3179 u61 61) u64 64),Z7783,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z475,(R (R Z4919 u14 14) u78 78),Z475,Z475⟩,⟨Z1384,Z5645,Z1384,Z1384⟩,⟨(R u109 Z2320 109),(R Z7199 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3505⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5077 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),(R Z6174 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2549 113),(R (R Z7422 u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4314,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1025 68),Z5206,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R Z1815 u100 100),Z6525,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2927 113),Z7620,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z283,Z4770,Z283,Z283⟩,⟨(R u24 Z1218 24),Z5426,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u44 Z2197 44),Z7007,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3306,Z7840,Z3306,Z3306⟩⟩,⟨⟨(R Z511 u78 78),(R Z4956 u100 100),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1410,(R Z5725 u103 103),Z1410,Z1410⟩,⟨(R u109 Z2360 109),Z7255,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3619⟩,⟨⟨Z783,(R (R Z5096 u14 14) u78 78),Z783,Z783⟩,⟨(R u29 Z1507 29),Z6260,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2589 49),(R Z7455 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3991⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4374,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1098 24),(R Z5286 u103 103),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1946 u40 40),Z6586,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2994 u124 124),Z7699,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z323,Z4815,Z323,Z323⟩,⟨Z1323,Z5515,Z1323,Z1323⟩,⟨Z2241,(R Z7080 u80 80),Z2241,Z2241⟩,Z3341⟩,⟨⟨Z547,(R Z5002 u100 100),Z547,Z547⟩,⟨(R u60 Z1426 60),Z6052,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2435,Z7318,Z2435,Z2435⟩,Z3675⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1567 29),(R Z6326 u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7485 u64 64) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4516 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1154 24),(R Z5330 u100 100),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1998 u40 40),Z6680,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z3051 u127 127),Z7737,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u24 Z361 24),(R Z4862 u100 100),(R u24 Z361 24),(R u24 Z361 24)⟩,⟨Z1354,(R Z5549 u100 100),Z1354,Z1354⟩,⟨(R u60 (R u44 Z2262 44) 60),Z7143,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3464⟩,⟨⟨Z566,(R (R Z5058 u14 14) u78 78),Z566,Z566⟩,⟨Z1456,Z6118,Z1456,Z1456⟩,⟨(R u113 Z2514 113),Z7390,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3764⟩,⟨⟨Z933,(R (R Z5141 u14 14) u78 78),Z933,Z933⟩,⟨(R Z1654 u88 88),Z6368,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u56 Z2748 56),Z7520,(R u56 Z2748 56),(R u56 Z2748 56)⟩,(R (R Z4143 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4210,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z993,(R (R Z5176 u14 14) u78 78),Z993,Z993⟩,⟨Z1756,Z6444,Z1756,Z1756⟩,⟨(R u63 Z2807 63),Z7579,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4754 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1206 24),Z5385,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 Z2152 44),Z6949,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3195,Z7787,Z3195,Z3195⟩⟩,⟨⟨Z488,Z4928,Z488,Z488⟩,⟨Z1390,Z5658,Z1390,Z1390⟩,⟨(R u109 Z2324 109),Z7209,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3547⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5081 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),Z6196,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2553 113),(R Z7439 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4326,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u68 Z1035 68),Z5220,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u44 Z1826 44),Z6536,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2939 113),Z7625,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4776 u103 103),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u24 Z1222 24),(R Z5444 u100 100),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2207,(R Z7035 u64 64),Z2207,Z2207⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7845 u64 64),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z522,Z4966,Z522,Z522⟩,⟨Z1414,Z5738,Z1414,Z1414⟩,⟨(R u45 Z2384 45),Z7281,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3635⟩,⟨⟨Z787,(R (R Z5103 u14 14) u78 78),Z787,Z787⟩,⟨(R u93 Z1530 93),Z6278,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2603 113),(R Z7459 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4396,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1111 24),Z5313,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u104 Z1951 104),Z6596,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2998 u124 124),Z7720,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z332,Z4831,Z332,Z332⟩,⟨Z1330,Z5526,Z1330,Z1330⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z7094 u64 64),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3376⟩,⟨⟨Z554,Z5007,Z554,Z554⟩,⟨(R u60 Z1431 60),Z6066,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7331 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3683⟩,⟨⟨Z904,(R (R Z5125 u14 14) u78 78),Z904,Z904⟩,⟨(R u93 Z1581 93),(R Z6334 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7490,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z4104⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4676,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1167,Z5345,Z1167,Z1167⟩,⟨(R Z2002 u40 40),(R Z6688 u64 64),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7754,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u104 (R u68 Z386 68) 104),(R (R Z4905 u14 14) u78 78),(R u104 (R u68 Z386 68) 104),(R u104 (R u68 Z386 68) 104)⟩,⟨Z1358,(R Z5561 u103 103),Z1358,Z1358⟩,⟨(R u45 Z2301 45),Z7161,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3470⟩,⟨⟨(R u44 Z572 44),(R (R Z5062 u14 14) u78 78),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R Z1464 u124 124),Z6130,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2518 113),(R Z7402 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3826⟩,⟨⟨Z957,(R (R (R Z5148 u14 14) u78 78) u100 100),Z957,Z957⟩,⟨(R (R Z1658 u80 80) u88 88),Z6384,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2768,Z7527,Z2768,Z2768⟩,(R (R (R Z4151 u14 14) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4254,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1000 24),Z5193,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1762 u100 100),Z6498,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7586,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z247,(R (R (R Z4758 u14 14) u78 78) u100 100),Z247,Z247⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5397,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2182,Z6983,Z2182,Z2182⟩,⟨Z3207,Z7792,Z3207,Z3207⟩⟩,⟨⟨Z500,Z4937,Z500,Z500⟩,⟨Z1396,(R Z5670 u100 100),Z1396,Z1396⟩,⟨(R u45 Z2331 45),Z7223,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3575⟩,⟨⟨Z748,(R (R Z5088 u14 14) u78 78),Z748,Z748⟩,⟨(R u93 Z1497 93),Z6212,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2557 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4338 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),(R Z5227 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1873 45),Z6554,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u60 Z2962 60),(R Z7631 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z299 u78 78),Z4787,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1286 93),Z5459,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2230,(R Z7067 u64 64),Z2230,Z2230⟩,⟨Z3321,(R Z7850 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z537,Z4973,Z537,Z537⟩,⟨Z1418,(R Z5777 u100 100),Z1418,Z1418⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7289 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3642⟩,⟨⟨Z797,(R (R (R Z5107 u14 14) u78 78) u103 103),Z797,Z797⟩,⟨Z1553,(R Z6294 u80 80),Z1553,Z1553⟩,⟨(R u113 Z2613 113),(R Z7476 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4025⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4438 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1139,(R Z5317 u100 100),Z1139,Z1139⟩,⟨(R u104 Z1962 104),Z6658,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u63 Z3018 63),Z7725,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z347,(R Z4841 u103 103),Z347,Z347⟩,⟨Z1343,(R Z5534 u103 103),Z1343,Z1343⟩,⟨(R u60 (R u44 Z2252 44) 60),Z7122,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3386⟩,⟨⟨Z558,Z5027,Z558,Z558⟩,⟨Z1441,Z6082,Z1441,Z1441⟩,⟨(R u113 Z2506 113),Z7353,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3735⟩,⟨⟨Z920,(R (R (R Z5130 u14 14) u78 78) u103 103),Z920,Z920⟩,⟨(R u93 Z1593 93),(R Z6344 u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z7497,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩,(R (R Z4126 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4736,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1192,Z5357,Z1192,Z1192⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z6696,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u60 Z3067 60),(R Z7758 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4909 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,Z5587,Z1368,Z1368⟩,⟨(R (R u45 Z2312 45) u61 61),Z7167,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3491⟩,⟨⟨(R u44 Z581 44),(R (R Z5066 u14 14) u78 78),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1473 29),Z6146,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2523 49),(R Z7409 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3859⟩,⟨⟨Z967,(R (R (R Z5152 u14 14) u78 78) u100 100),Z967,Z967⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6406,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2778,Z7536,Z2778,Z2778⟩,(R (R (R Z4159 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4262,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1017,(R Z5200 u103 103),Z1017,Z1017⟩,⟨Z1789,Z6516,Z1789,Z1789⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7593,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4763 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5420,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R Z2186 u108 108),Z6997,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7833,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4944 u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1406,(R Z5711 u100 100),Z1406,Z1406⟩,⟨(R u45 Z2337 45),Z7243,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3596⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5092 u14 14) u78 78) u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1501 29),Z6250,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2578 49),(R Z7449 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3974⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4350,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u93 Z1083 93),Z5259,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1920 u103 103),Z6578,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2990,Z7693,Z2990,Z2990⟩⟩,⟨⟨Z310,Z4802,Z310,Z310⟩,⟨Z1304,(R Z5486 u103 103),Z1304,Z1304⟩,⟨(R Z2237 u108 108),(R Z7073 u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3333⟩,⟨⟨Z543,Z4986,Z543,Z543⟩,⟨(R u60 Z1422 60),Z6034,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7305 u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5115 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6310 u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2617 113),(R Z7480 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4062⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4482 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1144 u88 88),Z5322,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1967,Z6668,Z1967,Z1967⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7731 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),Z4853,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1348,(R (R Z5543 u100 100) u103 103),Z1348,Z1348⟩,⟨(R u44 Z2257 44),Z7128,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3427⟩,⟨⟨Z562,Z5037,Z562,Z562⟩,⟨Z1447,(R Z6100 u64 64),Z1447,Z1447⟩,⟨(R u113 Z2510 113),(R Z7369 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3758⟩,⟨⟨Z927,(R (R Z5136 u14 14) u78 78),Z927,Z927⟩,⟨(R Z1629 u64 64),Z6352,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2714 113),Z7513,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4134 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),(R Z4741 u100 100),(R (R u68 Z189 68) u100 100),(R (R u68 Z189 68) u100 100)⟩,⟨(R Z1197 u88 88),(R Z5365 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2115 109),Z6895,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7762 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4913 u14 14) u78 78) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,(R Z5612 u100 100),Z1376,Z1376⟩,⟨(R u109 Z2316 109),(R Z7173 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3498⟩,⟨⟨(R u68 Z599 68),(R (R Z5073 u14 14) u78 78),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u93 Z1485 93),Z6156,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2529 49),(R Z7417 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3868⟩,⟨⟨Z980,(R (R Z5159 u14 14) u78 78),Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6416,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2782 u120 120),Z7555,(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R (R Z4170 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4196,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z989,(R (R (R Z5170 u14 14) u78 78) u103 103),Z989,Z989⟩,⟨Z1736,Z6436,Z1736,Z1736⟩,⟨(R u63 (R u56 Z2795 56) 63),(R Z7563 u64 64),(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4751 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1203 24),(R Z5376 u100 100),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2136,(R Z6944 u80 80),Z2136,Z2136⟩,⟨(R (R Z3180 u61 61) u64 64),Z7784,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z481 u14 14),Z4922,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1385,Z5654,Z1385,Z1385⟩,⟨(R u109 Z2321 109),(R Z7200 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3506⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z5078 u14 14) u78 78) u100 100),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1490 93),Z6178,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2550 113),(R Z7434 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4316,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1029 68),Z5208,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R Z1817 u103 103),Z6528,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2928 113),Z7621,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z285,Z4772,Z285,Z285⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5433 u100 100),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u44 Z2198 44),Z7028,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7841 u64 64),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z512,Z4960,Z512,Z512⟩,⟨Z1411,(R Z5727 u103 103),Z1411,Z1411⟩,⟨(R u109 Z2361 109),(R Z7256 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3620⟩,⟨⟨Z784,(R (R Z5097 u14 14) u78 78),Z784,Z784⟩,⟨(R u29 Z1509 29),Z6270,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2590 49),(R Z7456 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4378,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1107 24),(R Z5287 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1947 u40 40),Z6588,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2995 u124 124),Z7700,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z328,(R Z4816 u100 100),Z328,Z328⟩,⟨Z1327,(R Z5522 u100 100),Z1327,Z1327⟩,⟨(R u60 (R u44 Z2245 44) 60),(R (R Z7081 u64 64) u80 80),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3372⟩,⟨⟨Z548,Z5003,Z548,Z548⟩,⟨Z1427,Z6058,Z1427,Z1427⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z7319 u64 64),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,Z3677⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5120 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6328 u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u56 Z2647 56),(R Z7486 u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4528,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1155 24),(R Z5332 u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1999 u40 40),Z6681,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u60 Z3054 60),Z7738,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u24 Z367 24),(R Z4866 u100 100),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1355,Z5552,Z1355,Z1355⟩,⟨(R u44 Z2264 44),Z7158,(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3465⟩,⟨⟨Z568,(R (R Z5059 u14 14) u78 78),Z568,Z568⟩,⟨(R Z1461 u124 124),Z6120,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u113 Z2515 113),(R Z7397 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3767⟩,⟨⟨Z934,(R (R Z5142 u14 14) u78 78),Z934,Z934⟩,⟨(R Z1655 u80 80),Z6378,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u56 Z2749 56),(R Z7521 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩,(R (R Z4146 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4212,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z994 24),(R (R Z5178 u14 14) u78 78),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1759 u100 100),(R Z6448 u64 64),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7582,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4755 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1207 24),Z5388,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2156,Z6950,Z2156,Z2156⟩,⟨Z3197,Z7788,Z3197,Z3197⟩⟩,⟨⟨Z489,(R Z4929 u103 103),Z489,Z489⟩,⟨Z1393,(R (R Z5664 u100 100) u103 103),Z1393,Z1393⟩,⟨(R u109 Z2325 109),Z7210,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3564⟩,⟨⟨Z724,(R (R Z5082 u14 14) u78 78),Z724,Z724⟩,⟨(R u93 Z1494 93),Z6198,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2554 113),(R Z7440 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4328,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1037 u88 88),Z5223,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u44 Z1832 44),Z6546,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2946,(R Z7626 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z295 u78 78),Z4778,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1255 29),Z5449,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,(R Z7038 u80 80),Z2209,Z2209⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7846,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z531,Z4968,Z531,Z531⟩,⟨Z1415,(R Z5768 u100 100),Z1415,Z1415⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7282 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3637⟩,⟨⟨Z794,(R (R Z5104 u14 14) u78 78),Z794,Z794⟩,⟨(R u93 Z1531 93),Z6284,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2604 113),(R (R Z7460 u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4402,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,Z5314,Z1114,Z1114⟩,⟨(R u104 Z1953 104),(R Z6600 u64 64),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2999,Z7721,Z2999,Z2999⟩⟩,⟨⟨Z334,Z4836,Z334,Z334⟩,⟨Z1335,Z5527,Z1335,Z1335⟩,⟨(R u44 Z2249 44),(R Z7106 u64 64),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3378⟩,⟨⟨Z555,(R Z5014 u100 100),Z555,Z555⟩,⟨(R u60 Z1432 60),Z6068,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u49 Z2490 49),Z7344,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3684⟩,⟨⟨Z906,(R (R Z5127 u14 14) u78 78),Z906,Z906⟩,⟨(R u93 Z1582 93),(R Z6336 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2677 u100 100) u120 120),Z7491,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,(R (R Z4122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4733 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1174,Z5347,Z1174,Z1174⟩,⟨(R u104 Z2071 104),Z6692,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u60 Z3061 60),Z7755,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u104 (R u68 Z392 68) 104),(R (R Z4906 u14 14) u78 78),(R u104 (R u68 Z392 68) 104),(R u104 (R u68 Z392 68) 104)⟩,⟨Z1359,Z5566,Z1359,Z1359⟩,⟨(R u45 Z2303 45),(R Z7162 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3472⟩,⟨⟨(R u44 Z575 44),(R (R (R Z5063 u14 14) u78 78) u100 100),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R Z1465 u124 124),Z6132,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 Z2519 113),(R Z7405 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3829⟩,⟨⟨Z958,(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),Z958,Z958⟩,⟨Z1659,Z6386,Z1659,Z1659⟩,⟨Z2769,Z7529,Z2769,Z2769⟩,(R (R (R Z4152 u14 14) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4256,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1002 24),Z5194,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1765,Z6500,Z1765,Z1765⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7587 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z263,(R (R (R Z4760 u14 14) u78 78) u103 103),Z263,Z263⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5398,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R Z2183 u108 108),Z6987,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3208,(R Z7793 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z501,Z4939,Z501,Z501⟩,⟨Z1400,(R Z5681 u103 103),Z1400,Z1400⟩,⟨(R u45 Z2332 45),Z7238,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3579⟩,⟨⟨Z750,(R (R Z5089 u14 14) u78 78),Z750,Z750⟩,⟨(R u93 Z1498 93),Z6214,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2558 113),(R Z7444 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4340 u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u93 Z1076 93),Z5230,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z6556,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2978,Z7688,Z2978,Z2978⟩⟩,⟨⟨Z300,Z4788,Z300,Z300⟩,⟨(R u93 Z1287 93),(R (R Z5465 u100 100) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2231,(R Z7069 u80 80),Z2231,Z2231⟩,⟨Z3323,(R Z7851 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z539,Z4977,Z539,Z539⟩,⟨Z1419,Z5841,Z1419,Z1419⟩,⟨(R u45 Z2395 45),(R Z7296 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3644⟩,⟨⟨(R Z798 u14 14),(R (R Z5109 u14 14) u78 78),(R Z798 u14 14),(R Z798 u14 14)⟩,⟨(R u29 Z1554 29),(R Z6298 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2614 113),(R Z7477 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z4049 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4446,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1140,Z5318,Z1140,Z1140⟩,⟨(R u104 Z1963 104),Z6660,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3041,(R Z7726 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R Z348 u103 103),(R Z4849 u100 100),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1344,Z5535,Z1344,Z1344⟩,⟨(R u44 Z2253 44),Z7125,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3412⟩,⟨⟨Z559,(R Z5030 u103 103),Z559,Z559⟩,⟨Z1442,Z6086,Z1442,Z1442⟩,⟨(R u113 Z2507 113),Z7356,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3738⟩,⟨⟨Z921,(R (R Z5131 u14 14) u78 78),Z921,Z921⟩,⟨(R Z1604 u127 127),(R (R Z6346 u64 64) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2705 u61 61),Z7498,(R Z2705 u61 61),(R Z2705 u61 61)⟩,(R (R Z4128 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z181 68),Z4737,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1193,Z5358,Z1193,Z1193⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R Z6700 u64 64),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7759,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4910 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,Z5593,Z1369,Z1369⟩,⟨(R u109 Z2313 109),Z7168,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3493⟩,⟨⟨(R u44 Z584 44),(R (R Z5067 u14 14) u78 78),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u29 Z1477 29),Z6148,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2524 49),(R (R Z7410 u64 64) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3860⟩,⟨⟨Z968,(R (R (R Z5155 u14 14) u78 78) u100 100),Z968,Z968⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6410,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2779,Z7552,Z2779,Z2779⟩,(R (R Z4162 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4266,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1018 68),Z5201,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1791,Z6518,Z1791,Z1791⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7599,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4766 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u24 Z1215 24),(R Z5421 u100 100),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2187,Z6999,Z2187,Z2187⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7835,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z508 u78 78),Z4947,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1407,(R Z5717 u103 103),Z1407,Z1407⟩,⟨(R u109 Z2356 109),(R Z7247 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3613⟩,⟨⟨(R Z774 u80 80),(R (R Z5093 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1502 29),Z6254,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2579 49),(R Z7450 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4352,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1088 93),Z5261,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1924,Z6580,Z1924,Z1924⟩,⟨Z2991,Z7694,Z2991,Z2991⟩⟩,⟨⟨Z319,(R Z4803 u100 100),Z319,Z319⟩,⟨Z1307,Z5492,Z1307,Z1307⟩,⟨(R Z2238 u108 108),(R Z7076 u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3335⟩,⟨⟨Z544,Z4991,Z544,Z544⟩,⟨(R u60 Z1423 60),(R Z6042 u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2409 109),(R (R Z7306 u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5116 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),(R Z6312 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2628,(R Z7481 u80 80),Z2628,Z2628⟩,Z4064⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4490,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1145 u88 88),Z5325,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1969,(R Z6672 u64 64),Z1969,Z1969⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7732 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z353,Z4854,Z353,Z353⟩,⟨Z1349,(R Z5544 u100 100),Z1349,Z1349⟩,⟨(R u60 (R u44 Z2258 44) 60),Z7131,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3460⟩,⟨⟨Z563,Z5040,Z563,Z563⟩,⟨Z1450,Z6106,Z1450,Z1450⟩,⟨(R u113 Z2511 113),Z7384,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3759⟩,⟨⟨Z930,(R (R (R Z5138 u14 14) u78 78) u100 100),Z930,Z930⟩,⟨Z1639,Z6362,Z1639,Z1639⟩,⟨(R u113 Z2726 113),Z7516,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R (R Z4136 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),(R Z4743 u103 103),(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨(R Z1198 u88 88),Z5366,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2116 109),Z6897,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7765 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z455,(R (R Z4914 u14 14) u78 78),Z455,Z455⟩,⟨Z1380,(R Z5615 u100 100),Z1380,Z1380⟩,⟨(R u109 Z2317 109),(R Z7191 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3500⟩,⟨⟨(R u68 Z605 68),(R (R Z5074 u14 14) u78 78),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1486 93),Z6162,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2530 49),(R Z7418 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3873⟩,⟨⟨Z983,(R (R Z5160 u14 14) u78 78),Z983,Z983⟩,⟨Z1712,Z6426,Z1712,Z1712⟩,⟨(R Z2783 u120 120),(R Z7556 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R (R Z4172 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4198,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z990 24),(R (R Z5172 u14 14) u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1737,Z6440,Z1737,Z1737⟩,⟨(R u63 (R u56 Z2796 56) 63),(R Z7565 u64 64),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4752 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1204 24),(R Z5377 u100 100),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u44 Z2150 44),(R (R Z6945 u64 64) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7785,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z483,Z4923,Z483,Z483⟩,⟨Z1388,Z5656,Z1388,Z1388⟩,⟨(R u109 Z2322 109),(R (R Z7201 u64 64) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3540⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5079 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),Z6182,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2551 113),(R Z7435 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3878⟩⟩,⟨⟨⟨Z35,Z4318,Z35,Z35⟩,⟨Z1030,Z5211,Z1030,Z1030⟩,⟨(R u44 Z1820 44),(R Z6532 u64 64),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2933 113),(R Z7622 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z289,Z4773,Z289,Z289⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5436,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u44 Z2199 44),Z7029,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7842 u64 64),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z518,Z4961,Z518,Z518⟩,⟨Z1412,Z5732,Z1412,Z1412⟩,⟨(R u109 Z2363 109),Z7259,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3632⟩,⟨⟨Z785,(R (R Z5100 u14 14) u78 78),Z785,Z785⟩,⟨(R u93 Z1527 93),Z6272,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2591 49),(R Z7457 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4384 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1108 24),Z5292,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1948 u40 40),Z6592,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2996 u124 124),Z7702,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z329,(R Z4818 u103 103),Z329,Z329⟩,⟨Z1328,(R Z5524 u103 103),Z1328,Z1328⟩,⟨(R u44 Z2246 44),Z7086,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3373⟩,⟨⟨Z550,(R Z5004 u103 103),Z550,Z550⟩,⟨(R u60 Z1428 60),Z6062,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u104 Z2469 104),Z7326,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3680⟩,⟨⟨Z883,(R (R Z5121 u14 14) u78 78),Z883,Z883⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6330 u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u60 Z2648 60),(R (R Z7487 u64 64) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4536,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1158 24),Z5335,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2000 u40 40),Z6682,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z7739,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u68 Z380 68),Z4887,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1356,(R Z5559 u103 103),Z1356,Z1356⟩,⟨(R u45 Z2297 45),Z7159,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3467⟩,⟨⟨(R u44 Z569 44),(R (R Z5060 u14 14) u78 78),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1462 u124 124),Z6126,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2516 113),(R Z7398 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3803⟩,⟨⟨Z936,(R (R Z5143 u14 14) u78 78),Z936,Z936⟩,⟨(R (R Z1656 u80 80) u88 88),Z6380,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u56 Z2750 56),Z7522,(R u56 Z2750 56),(R u56 Z2750 56)⟩,(R (R Z4148 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4234,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z996 24),(R (R Z5181 u14 14) u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1760 u100 100),Z6494,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7583,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4756 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5392 u103 103),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2170,(R Z6958 u64 64),Z2170,Z2170⟩,⟨Z3198,Z7789,Z3198,Z3198⟩⟩,⟨⟨Z495,Z4931,Z495,Z495⟩,⟨Z1394,(R Z5666 u100 100),Z1394,Z1394⟩,⟨(R u109 Z2326 109),Z7217,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3572⟩,⟨⟨Z729,(R (R Z5083 u14 14) u78 78),Z729,Z729⟩,⟨(R u93 Z1495 93),Z6200,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2555 113),(R Z7441 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4332 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,Z5224,Z1042,Z1042⟩,⟨(R (R Z1841 u4 4) u40 40),Z6548,(R (R Z1841 u4 4) u40 40),(R (R Z1841 u4 4) u40 40)⟩,⟨(R u60 Z2958 60),Z7628,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z296,Z4784,Z296,Z296⟩,⟨(R u29 Z1267 29),(R Z5456 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2215,Z7059,Z2215,Z2215⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7847 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z534,(R Z4969 u100 100),Z534,Z534⟩,⟨Z1416,(R Z5769 u100 100),Z1416,Z1416⟩,⟨(R u45 Z2386 45),Z7284,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3639⟩,⟨⟨Z795,(R (R (R Z5105 u14 14) u78 78) u100 100),Z795,Z795⟩,⟨(R u93 Z1533 93),Z6286,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2605 113),(R Z7474 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4414,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1128,Z5315,Z1128,Z1128⟩,⟨(R u104 Z1954 104),Z6654,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7722 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z340,Z4838,Z340,Z340⟩,⟨Z1336,(R Z5532 u100 100),Z1336,Z1336⟩,⟨(R u60 (R u44 Z2250 44) 60),Z7118,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3382⟩,⟨⟨Z556,(R Z5015 u100 100),Z556,Z556⟩,⟨(R u60 Z1433 60),Z6078,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u49 Z2493 49),Z7349,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3719⟩,⟨⟨Z907,(R (R (R Z5128 u14 14) u78 78) u100 100),Z907,Z907⟩,⟨(R u93 Z1590 93),(R Z6341 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2678 u100 100) u124 124),Z7492,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,(R (R Z4123 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4734,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1186,Z5350,Z1186,Z1186⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),Z6693,(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z7756,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z406,(R (R Z4907 u14 14) u78 78),Z406,Z406⟩,⟨Z1360,Z5567,Z1360,Z1360⟩,⟨(R u45 Z2305 45),Z7165,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3488⟩,⟨⟨Z577,(R (R Z5064 u14 14) u78 78),Z577,Z577⟩,⟨(R u29 Z1468 29),Z6134,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2521 113),(R Z7406 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3830⟩,⟨⟨Z959,(R (R (R Z5150 u14 14) u78 78) u100 100),Z959,Z959⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6388,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2770,Z7533,Z2770,Z2770⟩,(R (R Z4154 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4258,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,Z5196,Z1004,Z1004⟩,⟨Z1770,Z6510,Z1770,Z1770⟩,⟨(R (R Z2839 u103 103) u127 127),Z7588,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4761 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u24 Z1212 24),Z5401,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2184 u108 108),Z6992,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3209,Z7794,Z3209,Z3209⟩⟩,⟨⟨Z505,Z4940,Z505,Z505⟩,⟨Z1401,Z5693,Z1401,Z1401⟩,⟨(R u45 Z2334 45),Z7239,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3589⟩,⟨⟨(R Z771 u80 80),(R (R Z5090 u14 14) u78 78),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1499 93),Z6224,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2575,(R Z7447 u80 80),Z2575,Z2575⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4342,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u93 Z1077 93),Z5252,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z6560,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2979,Z7691,Z2979,Z2979⟩⟩,⟨⟨Z308,Z4799,Z308,Z308⟩,⟨(R u93 Z1292 93),(R Z5471 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2235,(R Z7071 u80 80),Z2235,Z2235⟩,⟨Z3325,(R Z7852 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z541,Z4979,Z541,Z541⟩,⟨(R u60 Z1420 60),Z5845,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z7298 u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3645⟩,⟨⟨(R Z799 u14 14),(R (R Z5110 u14 14) u78 78),(R Z799 u14 14),(R Z799 u14 14)⟩,⟨(R u29 Z1555 29),(R Z6300 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2615 113),(R (R Z7478 u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R (R Z4050 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4450,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1142 u88 88),(R Z5319 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1965 104),Z6662,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3045,(R Z7729 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R Z349 u103 103),(R Z4851 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1345,Z5536,Z1345,Z1345⟩,⟨(R u60 (R u44 Z2254 44) 60),Z7126,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3417⟩,⟨⟨Z560,(R Z5034 u103 103),Z560,Z560⟩,⟨Z1444,Z6088,Z1444,Z1444⟩,⟨(R u113 Z2508 113),(R Z7361 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3739⟩,⟨⟨Z922,(R (R Z5132 u14 14) u78 78),Z922,Z922⟩,⟨Z1606,(R (R Z6348 u64 64) u80 80),Z1606,Z1606⟩,⟨(R u113 Z2708 113),(R Z7500 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z184 68),Z4739,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R Z1195 u88 88),(R Z5363 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2084 45),(R Z6712 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z7760,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4911 u14 14) u78 78) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,Z5603,Z1370,Z1370⟩,⟨(R u109 Z2314 109),(R Z7169 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3495⟩,⟨⟨(R u68 Z593 68),(R (R Z5068 u14 14) u78 78),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6150,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2525 49),(R Z7413 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3861⟩,⟨⟨Z969,(R (R (R Z5157 u14 14) u78 78) u103 103),Z969,Z969⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6412,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2780,Z7553,Z2780,Z2780⟩,(R (R Z4166 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4272,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1023 68),Z5202,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6520,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z7618,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z276,Z4768,Z276,Z276⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5423 u103 103),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R Z2188 u108 108),Z7003,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7838,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z509,Z4952,Z509,Z509⟩,⟨Z1408,Z5718,Z1408,Z1408⟩,⟨(R u109 Z2357 109),Z7248,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3614⟩,⟨⟨Z776,(R (R (R Z5094 u14 14) u78 78) u103 103),Z776,Z776⟩,⟨(R u29 Z1504 29),Z6256,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2587 49),(R Z7451 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4362,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,Z5262,Z1095,Z1095⟩,⟨Z1931,Z6582,Z1931,Z1931⟩,⟨Z2992,Z7695,Z2992,Z2992⟩⟩,⟨⟨Z320,Z4806,Z320,Z320⟩,⟨Z1321,Z5494,Z1321,Z1321⟩,⟨(R Z2239 u108 108),(R Z7077 u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3337⟩,⟨⟨Z545,Z4993,Z545,Z545⟩,⟨Z1424,Z6046,Z1424,Z1424⟩,⟨(R u109 Z2412 109),Z7311,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3654⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5117 u14 14) u78 78) u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),(R Z6314 u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7483 u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩,Z4066⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4494,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1147 u88 88),Z5328,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1975,Z6674,Z1975,Z1975⟩,⟨(R Z3049 u124 124),Z7735,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z355,(R (R Z4860 u100 100) u103 103),Z355,Z355⟩,⟨Z1352,(R Z5545 u100 100),Z1352,Z1352⟩,⟨(R u60 (R u44 Z2259 44) 60),Z7133,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3462⟩,⟨⟨Z564,Z5045,Z564,Z564⟩,⟨Z1451,(R Z6110 u80 80),Z1451,Z1451⟩,⟨(R u113 Z2512 113),Z7386,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3762⟩,⟨⟨Z931,(R (R Z5139 u14 14) u78 78),Z931,Z931⟩,⟨Z1645,Z6364,Z1645,Z1645⟩,⟨Z2731,Z7517,Z2731,Z2731⟩,(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z4744,(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,⟨(R Z1199 u88 88),Z5367,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6931 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7768 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z459,(R (R Z4915 u14 14) u78 78),Z459,Z459⟩,⟨Z1382,Z5633,Z1382,Z1382⟩,⟨(R u109 Z2318 109),(R Z7192 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3501⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5075 u14 14) u78 78),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1487 93),Z6164,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2531 49),(R Z7419 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3874⟩,⟨⟨Z985,(R (R Z5163 u14 14) u78 78),Z985,Z985⟩,⟨Z1723,Z6428,Z1723,Z1723⟩,⟨(R Z2784 u120 120),Z7558,(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R (R Z4182 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4200,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,(R (R Z5173 u14 14) u78 78),Z991,Z991⟩,⟨Z1755,Z6442,Z1755,Z1755⟩,⟨(R u56 Z2797 56),Z7578,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4753 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5380 u100 100),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u44 Z2151 44),Z6948,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7786 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z485 u14 14),Z4926,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1389,Z5657,Z1389,Z1389⟩,⟨(R u109 Z2323 109),Z7205,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3546⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5080 u14 14) u78 78) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),Z6194,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2552 113),(R Z7438 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4322,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u68 Z1031 68),(R Z5214 u103 103),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1821,Z6534,Z1821,Z1821⟩,⟨(R u113 Z2934 113),Z7623,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z292,(R Z4774 u100 100),Z292,Z292⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5438,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2204,(R Z7033 u64 64),Z2204,Z2204⟩,⟨(R (R Z3313 u124 124) u127 127),Z7844,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z519,Z4964,Z519,Z519⟩,⟨Z1413,Z5733,Z1413,Z1413⟩,⟨Z2382,(R Z7264 u64 64),Z2382,Z2382⟩,Z3633⟩,⟨⟨Z786,(R (R Z5102 u14 14) u78 78),Z786,Z786⟩,⟨(R u93 Z1528 93),Z6274,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2602 113),(R Z7458 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3996⟩⟩,⟨⟨⟨Z88,(R Z4392 u103 103),Z88,Z88⟩,⟨(R u24 Z1109 24),Z5305,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R Z1950 u40 40),Z6594,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2997,(R Z7704 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z331,(R Z4828 u100 100),Z331,Z331⟩,⟨Z1329,Z5525,Z1329,Z1329⟩,⟨(R u44 Z2247 44),Z7093,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3375⟩,⟨⟨Z551,Z5006,Z551,Z551⟩,⟨(R u60 Z1429 60),Z6064,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u104 Z2475 104),Z7330,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3682⟩,⟨⟨Z894,(R (R Z5122 u14 14) u78 78),Z894,Z894⟩,⟨(R u93 Z1580 93),(R Z6333 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z7488 u64 64) u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,(R Z4090 u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4656,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1161,Z5341,Z1161,Z1161⟩,⟨(R Z2001 u40 40),Z6684,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u60 Z3056 60),(R Z7740 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4904 u14 14) u78 78),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1357,(R Z5560 u103 103),Z1357,Z1357⟩,⟨(R u45 Z2299 45),Z7160,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3469⟩,⟨⟨Z571,(R (R Z5061 u14 14) u78 78),Z571,Z571⟩,⟨(R Z1463 u124 124),Z6128,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u113 Z2517 113),(R Z7400 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3823⟩,⟨⟨Z941,(R (R Z5146 u14 14) u78 78),Z941,Z941⟩,⟨(R (R Z1657 u80 80) u88 88),Z6382,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2754,Z7525,Z2754,Z2754⟩,(R (R (R Z4150 u14 14) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4246,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z998,(R (R Z5185 u14 14) u78 78),Z998,Z998⟩,⟨(R Z1761 u100 100),Z6496,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7585,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z244,(R (R Z4757 u14 14) u78 78),Z244,Z244⟩,⟨(R u24 Z1209 24),(R Z5395 u103 103),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2179,Z6982,Z2179,Z2179⟩,⟨Z3205,(R Z7790 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z499,Z4935,Z499,Z499⟩,⟨Z1395,(R Z5667 u100 100),Z1395,Z1395⟩,⟨(R u109 Z2328 109),Z7221,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3574⟩,⟨⟨Z747,(R (R Z5086 u14 14) u78 78),Z747,Z747⟩,⟨(R u93 Z1496 93),Z6210,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2556 113),(R Z7442 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4336,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),(R Z5225 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,Z6550,Z1871,Z1871⟩,⟨(R u60 Z2959 60),Z7630,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z297 u78 78),Z4785,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1281 93),Z5458,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2229,Z7066,Z2229,Z2229⟩,⟨Z3317,Z7849,Z3317,Z3317⟩⟩,⟨⟨Z536,(R Z4971 u103 103),Z536,Z536⟩,⟨(R u60 Z1417 60),(R Z5772 u100 100),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2393 45),Z7285,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3641⟩,⟨⟨Z796,(R (R Z5106 u14 14) u78 78),Z796,Z796⟩,⟨(R u93 Z1535 93),(R Z6292 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2612 113),(R Z7475 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4422,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1138,Z5316,Z1138,Z1138⟩,⟨Z1956,Z6656,Z1956,Z1956⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7724,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z343,(R Z4839 u100 100),Z343,Z343⟩,⟨Z1342,Z5533,Z1342,Z1342⟩,⟨(R u44 Z2251 44),Z7119,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3385⟩,⟨⟨Z557,(R Z5016 u100 100),Z557,Z557⟩,⟨Z1440,Z6080,Z1440,Z1440⟩,⟨(R u49 Z2505 49),(R Z7352 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3726⟩,⟨⟨Z908,(R (R Z5129 u14 14) u78 78),Z908,Z908⟩,⟨(R u93 Z1591 93),(R Z6342 u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z7495,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩,(R (R Z4124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4735,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1187,(R Z5355 u103 103),Z1187,Z1187⟩,⟨(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),Z6694,(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z7757,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4908 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1363,Z5572,Z1363,Z1363⟩,⟨(R u45 Z2306 45),(R Z7166 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3489⟩,⟨⟨(R u44 Z578 44),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u29 Z1469 29),Z6136,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2522,(R Z7407 u80 80),Z2522,Z2522⟩,Z3854⟩,⟨⟨Z960,(R (R (R Z5151 u14 14) u78 78) u100 100),Z960,Z960⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6400 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2777,Z7534,Z2777,Z2777⟩,(R (R (R Z4158 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4260,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1007 24),Z5197,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1788,Z6512,Z1788,Z1788⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7591,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z270,(R (R Z4762 u14 14) u78 78),Z270,Z270⟩,⟨(R u24 Z1213 24),Z5403,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z2185 u108 108),Z6995,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7796 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),Z4941,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1404,(R (R Z5709 u100 100) u103 103),Z1404,Z1404⟩,⟨(R u45 Z2335 45),Z7242,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3591⟩,⟨⟨(R Z772 u80 80),(R (R Z5091 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1500,Z6242,Z1500,Z1500⟩,⟨(R u49 Z2576 49),(R Z7448 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R (R Z3902 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4346,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u93 Z1082 93),(R Z5258 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),(R Z6568 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2989,Z7692,Z2989,Z2989⟩⟩,⟨⟨Z309,Z4800,Z309,Z309⟩,⟨(R u93 Z1293 93),Z5474,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2236 u108 108),(R Z7072 u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3328⟩,⟨⟨Z542,Z4980,Z542,Z542⟩,⟨Z1421,Z6030,Z1421,Z1421⟩,⟨(R u45 Z2397 45),(R Z7301 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3647⟩,⟨⟨Z802,(R (R Z5113 u14 14) u78 78),Z802,Z802⟩,⟨(R u29 Z1556 29),(R Z6306 u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2616 113),(R Z7479 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4058⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4462,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1143 u88 88),Z5321,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1966 104),Z6664,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7730,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z351 u103 103),Z4852,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1347,Z5537,Z1347,Z1347⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z7127 u64 64),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3424⟩,⟨⟨Z561,Z5036,Z561,Z561⟩,⟨Z1445,Z6090,Z1445,Z1445⟩,⟨(R u113 Z2509 113),Z7364,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3756⟩,⟨⟨Z926,(R (R Z5133 u14 14) u78 78),Z926,Z926⟩,⟨(R u24 Z1623 24),Z6350,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2713 113),Z7512,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4132 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z188 68),Z4740,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨(R Z1196 u88 88),Z5364,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2110 109),Z6891,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7761,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4912 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1374,(R (R Z5609 u100 100) u103 103),Z1374,Z1374⟩,⟨(R u109 Z2315 109),Z7170,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3496⟩,⟨⟨Z594,(R (R Z5071 u14 14) u78 78),Z594,Z594⟩,⟨(R u93 Z1484 93),Z6154,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2526 49),(R Z7414 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3866⟩,⟨⟨Z979,(R (R Z5158 u14 14) u78 78),Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6414,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2781 u120 120),Z7554,(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R (R Z4167 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4306,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1024,Z5203,Z1024,Z1024⟩,⟨(R (R Z1814 u100 100) u103 103),Z6524,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2921 113),Z7619,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z277,Z4769,Z277,Z277⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5425,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2189,Z7004,Z2189,Z2189⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7839 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z510 u78 78),Z4955,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1409,Z5719,Z1409,Z1409⟩,⟨(R u109 Z2358 109),Z7251,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3615⟩,⟨⟨Z782,(R (R Z5095 u14 14) u78 78),Z782,Z782⟩,⟨(R u29 Z1505 29),Z6258,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2588 49),(R (R Z7452 u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4370,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1096 24),Z5263,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1943,Z6584,Z1943,Z1943⟩,⟨(R Z2993 u124 124),(R Z7696 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z321,Z4814,Z321,Z321⟩,⟨Z1322,(R Z5511 u100 100),Z1322,Z1322⟩,⟨(R Z2240 u108 108),(R Z7078 u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3339⟩,⟨⟨Z546,(R Z4994 u103 103),Z546,Z546⟩,⟨Z1425,Z6050,Z1425,Z1425⟩,⟨(R u109 Z2421 109),Z7314,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3672⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5118 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6316 u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7484 u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4506,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,Z5329,Z1148,Z1148⟩,⟨Z1996,Z6676,Z1996,Z1996⟩,⟨(R (R Z3050 u124 124) u127 127),Z7736,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4861 u100 100),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1353,(R Z5546 u100 100),Z1353,Z1353⟩,⟨(R u60 (R u44 Z2261 44) 60),Z7139,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3463⟩,⟨⟨Z565,(R (R Z5057 u14 14) u78 78),Z565,Z565⟩,⟨Z1453,Z6114,Z1453,Z1453⟩,⟨(R u113 Z2513 113),(R Z7387 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3763⟩,⟨⟨Z932,(R (R (R Z5140 u14 14) u78 78) u103 103),Z932,Z932⟩,⟨(R (R Z1653 u80 80) u88 88),Z6366,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2734,Z7519,Z2734,Z2734⟩,(R (R Z4142 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u100 100),Z4745,(R (R u68 Z192 68) u100 100),(R (R u68 Z192 68) u100 100)⟩,⟨Z1200,Z5368,Z1200,Z1200⟩,⟨(R u109 Z2122 109),(R Z6932 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3158,Z7782,Z3158,Z3158⟩⟩,⟨⟨Z462,(R (R Z4916 u14 14) u78 78),Z462,Z462⟩,⟨Z1383,Z5638,Z1383,Z1383⟩,⟨(R u109 Z2319 109),(R Z7196 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3503⟩,⟨⟨Z618,(R (R Z5076 u14 14) u78 78),Z618,Z618⟩,⟨(R u93 Z1488 93),(R Z6168 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2532 49),(R Z7421 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3875⟩,⟨⟨Z986,(R (R (R Z5166 u14 14) u78 78) u103 103),Z986,Z986⟩,⟨Z1733,Z6430,Z1733,Z1733⟩,⟨(R Z2786 u120 120),Z7559,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z4190⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25625 ok25625)
