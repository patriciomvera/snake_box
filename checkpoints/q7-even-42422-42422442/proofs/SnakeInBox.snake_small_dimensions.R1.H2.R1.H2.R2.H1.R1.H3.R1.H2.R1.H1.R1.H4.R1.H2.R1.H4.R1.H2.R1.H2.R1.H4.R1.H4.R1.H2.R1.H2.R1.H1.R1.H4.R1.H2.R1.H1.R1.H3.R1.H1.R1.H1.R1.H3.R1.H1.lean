import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s15226 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 78074720927756) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 91277957943850287122169870) (lf 1540295949585891398) (lf 3441023)) (node (node (lf 112710479093899) (lf 6789194542823244169252) (lf 112710479093899) (lf 112710479093899)) (lf 135802102669491) (lf 7047258149) (lf 100059182333968)) (node (lf 5838921751) (lf 4362592311) (lf 16443662547) (lf 7822284264148849655836)) (node (lf 1026919682161262724) (lf 15638012103) (lf 3375389) (lf 123157382692916))) (node (node (node (lf 1409392645) (lf 1212436) (lf 1409392645) (lf 1409392645)) (lf 26941189365777) (lf 1827037) (lf 1335336)) (node (node (lf 9597698182) (lf 108862791794726) (lf 9597698182) (lf 9597698182)) (lf 1515577) (lf 16040927463) (lf 1144009971319816208)) (node (lf 31337759301653) (lf 1581121) (lf 16577880279) (lf 918829986595848232)) (node (lf 26940786663433) (lf 59928551710733) (lf 3457327) (lf 8265105220901695832128))) (node (node (node (lf 11208302727) (lf 1343524) (lf 11208302727) (lf 11208302727)) (lf 3288670225) (lf 15101304989) (lf 13087719478)) (node (node (lf 14161207443) (lf 135253084520516) (lf 14161207443) (lf 14161207443)) (lf 12953526455) (lf 128108541542600) (lf 17046683664)) (node (lf 1279072873654419468) (lf 1630403) (lf 16577798329) (lf 17046683688)) (node (lf 3154485291) (lf 183625824387086) (lf 3408207) (lf 123159664394326))) (node (node (node (lf 900803497552822404) (lf 127555697705016) (lf 900803497552822404) (lf 900803497552822404)) (lf 31339638464533) (lf 1892581) (lf 702645106632753168)) (node (lf 99516071190661) (lf 1466539) (lf 8523735087) (lf 7527136356769936703512)) (node (lf 417827) (lf 5839069255) (lf 1843393) (lf 98967723868206)) (node (lf 130304007577765) (lf 12544308438262509879364) (lf 3514795) (lf 6494001586253917896712)))) (node (node (node (node (lf 1335429) (lf 101164465455116) (lf 1335429) (lf 1335429)) (lf 131403519221903) (lf 135804116164759) (lf 1335312)) (node (node (lf 112711552835717) (lf 8560118002699601379364) (lf 112711552835717) (lf 112711552835717)) (lf 135802102669479) (lf 16443580645) (lf 327696)) (node (lf 118207768879239) (lf 516151) (lf 2007157) (lf 109961632350236)) (node (lf 100617059360903) (lf 13490495625) (lf 3408159) (lf 8265006136212335362102))) (node (node (node (lf 10000343173) (lf 134150485868566) (lf 10000343173) (lf 10000343173)) (lf 3288719401) (lf 1827019) (lf 864785697394393132)) (node (node (lf 9346855575561) (lf 8560118009296671146032) (lf 9346855575561) (lf 9346855575561)) (lf 35737953558569) (lf 16577847527) (lf 864791188308672528)) (node (lf 1261038683667202056) (lf 1441187619047702576) (lf 17114783927) (lf 12080021544)) (node (lf 57727112241161) (lf 112713566560397) (lf 3391803) (lf 112163608428616))) (node (node (node (lf 13355835527) (lf 108862791794726) (lf 13355835527) (lf 13355835527)) (lf 105564995961004) (lf 15101321431) (lf 1144021520621748288)) (node (node (lf 46731190542357) (lf 129757942218856) (lf 46731190542357) (lf 46731190542357)) (lf 12416622745) (lf 15772246187) (lf 864774695634141208)) (node (lf 120956816359564) (lf 46734412128261) (lf 135256306679992) (lf 7896026213243641315372)) (node (lf 11745452171) (lf 1835208) (lf 3359063) (lf 78074452492296))) (node (node (node (lf 1006739467) (lf 1622086) (lf 1006739467) (lf 1006739467)) (lf 103915996881045) (lf 1876131) (lf 954846689523597328)) (node (lf 117108525670533) (lf 4362575917) (lf 140203773452463) (lf 8265105198911463276568)) (node (lf 1466531) (lf 1035945575462789314) (lf 3350935) (lf 112161863598126)) (node (lf 8707709976289488486564) (lf 121510330671253) (lf 3285391) (lf 8560036922513145774088)))) (node (node (node (node (lf 1335431) (lf 96766553096206) (lf 1335431) (lf 1335431)) (lf 8781505959783715651750) (lf 1108007568553951382) (lf 10201096216)) (node (node (lf 1171471) (lf 135250937036836) (lf 1171471) (lf 1171471)) (lf 135802505322663) (lf 15906676901) (lf 819749693805658128)) (node (lf 819738705199775878) (lf 1040447) (lf 16443547861) (lf 117658213859356)) (node (lf 1035923583015338118) (lf 1663051) (lf 3522847) (lf 116560447045686))) (node (node (node (lf 11074117765) (lf 96767089967126) (lf 11074117765) (lf 11074117765)) (lf 35737416605737) (lf 6510321749) (lf 11677319203)) (node (node (lf 1224988445433233416) (lf 129754184122416) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 35737953542169) (lf 16577781927) (lf 1144019866924613648)) (node (lf 101715094446217) (lf 106115557171377) (lf 140204310421687) (lf 12885426216)) (node (lf 31338833158153) (lf 121509793800333) (lf 3506497) (lf 116561923440716))) (node (node (node (lf 1122313) (lf 135251071254566) (lf 1122313) (lf 1122313)) (lf 12282405043) (lf 1843297) (lf 14362632278)) (node (lf 99516071190675) (lf 499755) (lf 130307900154029) (lf 95667712540696)) (node (lf 157234323701774) (lf 112713432342661) (lf 210015244632126) (lf 9371810775139363586092)) (node (lf 59926403964941) (lf 16309199059) (lf 3391835) (lf 96766150443016))) (node (node (node (lf 13624500363) (lf 1949806) (lf 13624500363) (lf 13624500363)) (lf 9002839869819446395028) (lf 1892515) (lf 810733698323546128)) (node (lf 7822230218758660702340) (lf 4094009373) (lf 139654017630382) (lf 6641602571436743295004)) (node (lf 88255274414891845003001860) (lf 1646665) (lf 3547567) (lf 139649654702126)) (node (lf 8707709976289488437388) (lf 1098999269653364884) (lf 3195253) (lf 8560081958509419560968)))) (node (node (node (node (lf 1597579) (lf 135249460641806) (lf 1597579) (lf 1597579)) (lf 8781505959233624260750) (lf 761939) (lf 13087506460)) (node (node (lf 3154255887) (lf 8560081975002093977638) (lf 3154255887) (lf 3154255887)) (lf 9076653869361651925142) (lf 9003074085041038983332) (lf 1144008871808172048)) (node (lf 963870386017198214) (lf 12819292335) (lf 2023543) (lf 864785690750451752)) (node (lf 31338833174565) (lf 13758980235) (lf 3326245) (lf 112163071557696))) (node (node (node (lf 13221798021) (lf 91270471270436) (lf 13221798021) (lf 13221798021)) (lf 4362477613) (lf 6241820701) (lf 1144021519413788718)) (node (node (lf 1225005488064790536) (lf 135252279214136) (lf 1225005488064790536) (lf 1225005488064790536)) (lf 106115288719541) (lf 7047028777) (lf 14227767312)) (node (lf 101165338640520) (lf 581699) (lf 2023669) (lf 1144026463994478632)) (node (lf 57728186064937) (lf 7449665551) (lf 3293509) (lf 139651667968076))) (node (node (node (lf 40134926082057) (lf 129754184122416) (lf 40134926082057) (lf 40134926082057)) (lf 16308953267) (lf 2883681) (lf 15033983072)) (node (lf 117110136283283) (lf 1548467) (lf 130307833036972) (lf 98966247473176)) (node (lf 157234323701774) (lf 8412634141899923931268) (lf 17114718399) (lf 116559775957036)) (node (lf 90673421238059478307602444) (lf 16309182611) (lf 3408225) (lf 1114120))) (node (node (node (lf 42333143965709) (lf 6494001601647080685604) (lf 42333143965709) (lf 42333143965709)) (lf 65424767508519) (lf 1990851) (lf 1144000075715018768)) (node (lf 5838675991) (lf 12685058221) (lf 7315726385) (lf 98966515908636)) (node (lf 125906229436549) (lf 57729259970569) (lf 3457297) (lf 105565196386356)) (node (lf 61026184060943) (lf 1761367) (lf 3416479) (lf 108860778528776))))) (node (node (node (node (node (lf 1106053) (lf 90169349013516) (lf 1106053) (lf 1106053)) (lf 91277957943850287122137102) (lf 1540278906820018198) (lf 3473791)) (node (node (lf 112711552835723) (lf 96768029491236) (lf 112711552835723) (lf 112711552835723)) (lf 105015777091735) (lf 7852564517) (lf 105557411561488)) (node (lf 100615582834835) (lf 4362592303) (lf 16577880275) (lf 8265006121918684200988)) (node (lf 8412526040113556504708) (lf 13490512009) (lf 3391773) (lf 139650057355316))) (node (node (node (lf 2483200005) (lf 108861718052886) (lf 2483200005) (lf 2483200005)) (lf 3288719405) (lf 1810643) (lf 1597480)) (node (node (lf 95667109314694) (lf 127554489745446) (lf 95667109314694) (lf 95667109314694)) (lf 35737953558581) (lf 16577798375) (lf 954862082686615568)) (node (lf 31337759301641) (lf 11806208975238779568176) (lf 16577880247) (lf 1144009971319816232)) (node (lf 57727649128487) (lf 12249124504285601153036) (lf 3522863) (lf 117660629778496))) (node (node (node (lf 13355786375) (lf 127554355527716) (lf 13355786375) (lf 13355786375)) (lf 4362477585) (lf 14832804045) (lf 12886237248)) (node (node (lf 945853788350218387) (lf 129755660517446) (lf 945853788350218387) (lf 945853788350218387)) (lf 12416639129) (lf 7449960523) (lf 85772107743256)) (node (lf 1279072875734867988) (lf 1663171) (lf 2007273) (lf 7084333445201925619756)) (node (lf 11745468587) (lf 15101173961) (lf 3457359) (lf 139652339056726))) (node (node (node (lf 109960357789828) (lf 108864805060676) (lf 109960357789828) (lf 109960357789828)) (lf 64325255864357) (lf 1925349) (lf 83565568262160)) (node (lf 117108257235077) (lf 104466222563498) (lf 909359) (lf 105563317338136)) (node (lf 1351843) (lf 127008023060679) (lf 17047486656) (lf 8264961095818015064110)) (node (lf 103915728511117) (lf 12544308438262509879316) (lf 3539297) (lf 6789149491433807593480)))) (node (node (node (node (lf 1597573) (lf 82472901722126) (lf 1597573) (lf 1597573)) (lf 131403384971431) (lf 135804116066455) (lf 548880)) (node (node (lf 112711552966797) (lf 108862657576996) (lf 112711552966797) (lf 112711552966797)) (lf 100617327796375) (lf 15638241477) (lf 139646432772112)) (node (lf 118209782161559) (lf 8523341879) (lf 1675403390463279188) (lf 112160655638556)) (node (lf 127005875364007) (lf 128106595131529) (lf 3440927) (lf 105565330604086))) (node (node (node (lf 11074084997) (lf 135249997512726) (lf 11074084997) (lf 11074084997)) (lf 35737416622097) (lf 1728715) (lf 11544059948)) (node (node (lf 26939175854093) (lf 107763951239216) (lf 26939175854093) (lf 26939175854093)) (lf 35737953558553) (lf 16040911047) (lf 12214255632)) (node (lf 84122774184073) (lf 1441187619047669808) (lf 16577781975) (lf 864791188308672552)) (node (lf 31339370061861) (lf 15906480325) (lf 3375425) (lf 9371864833728054919240))) (node (node (node (lf 11208417415) (lf 1359910) (lf 11208417415) (lf 11208417415)) (lf 12886352046) (lf 17114603743) (lf 14228414548)) (node (node (lf 46732801155093) (lf 130857453863016) (lf 46732801155093) (lf 46732801155093)) (lf 12953526425) (lf 1071986469458493610) (lf 10200875032)) (node (lf 120958896808084) (lf 97926681115941660810297348) (lf 2089087) (lf 100067101294636)) (node (lf 15772016811) (lf 1728595) (lf 3424599) (lf 82472499068936))) (node (node (node (lf 9597722763) (lf 127556637229126) (lf 9597722763) (lf 9597722763)) (lf 6936804533563976614036) (lf 1925351) (lf 10200743952)) (node (lf 117110136348821) (lf 4362575901) (lf 139654017663206) (lf 123155503644696)) (node (lf 1351717) (lf 963880284776317062) (lf 3449251) (lf 116559910174766)) (node (lf 8707655931444491223180) (lf 134704470204565) (lf 3375473) (lf 6789194527430081380360)))) (node (node (node (node (lf 1597575) (lf 1163278) (lf 1597575) (lf 1597575)) (lf 8781442908838841073806) (lf 1108003719927611542) (lf 878297595318222876)) (node (node (lf 1140973579) (lf 6789194543922755797030) (lf 1140973579) (lf 1140973579)) (lf 135801968320663) (lf 16443547845) (lf 864785690750451728)) (node (lf 963853893275631750) (lf 12953575607) (lf 16443547829) (lf 123155772080156)) (node (lf 1035927981061849222) (lf 630859) (lf 3178789) (lf 123157516910646))) (node (node (node (lf 13221601413) (lf 101165136543766) (lf 13221601413) (lf 13221601413)) (lf 26941055115281) (lf 6510321741) (lf 11678277678)) (node (node (lf 10035244958226898321416) (lf 130853695766576) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 31339638497305) (lf 15503777959) (lf 13422362640)) (node (lf 84122707067016) (lf 12953526449) (lf 140204310323383) (lf 1144019866924613672)) (node (lf 57728185999397) (lf 8707854107422429315212) (lf 3522881) (lf 9371900864724097204300))) (node (node (node (lf 22541666230281) (lf 101166881374256) (lf 22541666230281) (lf 22541666230281)) (lf 12148170899) (lf 23623114844) (lf 14362001475)) (node (lf 117108257235091) (lf 516139) (lf 130307497500845) (lf 6715425574329711493144)) (node (lf 19193315342) (lf 117111747289221) (lf 1720444884563640382) (lf 109962706092076)) (node (lf 59926403915789) (lf 14295916691) (lf 3473755) (lf 101164197019656))) (node (node (node (lf 909820592747806859) (lf 1998964) (lf 909820592747806859) (lf 909820592747806859)) (lf 9002857885867424645268) (lf 1990891) (lf 819740897712504848)) (node (lf 7822230220957683957892) (lf 12953559221) (lf 7449976937) (lf 94568469331996)) (node (lf 88255274414894044026257412) (lf 57729259987013) (lf 3178765) (lf 7084369478396991160372)) (node (lf 1433647) (lf 1098995421161226388) (lf 3449251) (lf 7231952413996934955016)))) (node (node (node (node (lf 1335443) (lf 8707655914397899292686) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 761931) (lf 1144021518205829148)) (node (node (lf 122887) (lf 7231952430489609371686) (lf 122887) (lf 122887)) (lf 9076626847213796245654) (lf 7986815079) (lf 810743593928343568)) (node (lf 963870385950048390) (lf 17114325175) (lf 69826975260759) (lf 900814488306286632)) (node (lf 22542605918217) (lf 15772246155) (lf 3162407) (lf 9371864829330008408128))) (node (node (node (lf 1105927) (lf 96768029491236) (lf 1105927) (lf 1105927)) (lf 3288702993) (lf 6241755165) (lf 12080930868)) (node (node (lf 10134659219) (lf 108864805060676) (lf 10134659219) (lf 10134659219)) (lf 101717107974297) (lf 13282128667113555558440) (lf 1144030862041055248)) (node (lf 101165338624136) (lf 614467) (lf 16577896633) (lf 14227767336)) (node (lf 57727649128457) (lf 183625824419910) (lf 3342661) (lf 117661971955796))) (node (node (node (lf 110511187370119) (lf 130853695766576) (lf 110511187370119) (lf 110511187370119)) (lf 16308920467) (lf 1843423) (lf 17046986878)) (node (lf 86321931657349) (lf 1548459) (lf 130307430383788) (lf 7084369463003828371480)) (node (lf 303139) (lf 8412670170696942895236) (lf 1148553160883421374) (lf 117659287601196)) (node (lf 97318390292645) (lf 8929188018558074372242) (lf 3440993) (lf 127552476479496))) (node (node (node (lf 42334217707533) (lf 6789149506826970382372) (lf 42334217707533) (lf 42334217707533)) (lf 65424767508503) (lf 1990819) (lf 94560953106448)) (node (lf 47832447000599) (lf 12685058205) (lf 202317522370608) (lf 7084369465202851627036)) (node (lf 810742502000967812) (lf 13490512069) (lf 3490065) (lf 112162266251316)) (node (lf 61026049777679) (lf 47834326425623) (lf 3359103) (lf 127552476479496))))) (node (node (node (node (node (lf 1138821) (lf 91268860657676) (lf 1138821) (lf 1138821)) (lf 131403519221927) (lf 1540295949585891350) (lf 3506559)) (node (node (lf 95118293049477) (lf 8560081973902582349860) (lf 95118293049477) (lf 95118293049477)) (lf 135802505339063) (lf 6778560549) (lf 109955994943504)) (node (lf 118207768879251) (lf 532543) (lf 16309182643) (lf 105563585773596)) (node (lf 1368103) (lf 128106595147913) (lf 3473693) (lf 7527136373262611120182))) (node (node (node (lf 4630814725) (lf 1228822) (lf 4630814725) (lf 4630814725)) (lf 35737416622121) (lf 1810635) (lf 783720904101576748)) (node (node (lf 11678113930) (lf 135251071254566) (lf 11678113930) (lf 11678113930)) (lf 31339772813353) (lf 15638257863) (lf 12080021520)) (node (lf 31337759285257) (lf 11806208975238779568176) (lf 17114783975) (lf 819754091852234792)) (node (lf 31338833174537) (lf 13758980293) (lf 3424567) (lf 123158187999296))) (node (node (node (lf 10134610055) (lf 96768163708966) (lf 10134610055) (lf 10134610055)) (lf 106114751783085) (lf 14832803997) (lf 12885450816)) (node (node (lf 1220629) (lf 130855172161606) (lf 1220629) (lf 1220629)) (lf 106115288703129) (lf 16040960235) (lf 810731499300388888)) (node (lf 1279072875734867980) (lf 1728707) (lf 2007225) (lf 95669054717996)) (node (lf 11611234443) (lf 1671368) (lf 3539279) (lf 139653010145376))) (node (node (node (lf 109961364447366) (lf 1605700) (lf 109961364447366) (lf 109961364447366)) (lf 99517816152213) (lf 1990885) (lf 774702701744422928)) (node (lf 117110136316053) (lf 1548349) (lf 8523735087) (lf 112160387203096)) (node (lf 1368227) (lf 118210990497927) (lf 3162371) (lf 100067235512366)) (node (lf 130304007577741) (lf 117112149942421) (lf 3309923) (lf 7231871349203642138632)))) (node (node (node (node (lf 1138823) (lf 90169483231246) (lf 1138823) (lf 1138823)) (lf 131403384938639) (lf 1108007568553951430) (lf 1597456)) (node (node (lf 774704907278172292) (lf 127554355527716) (lf 774704907278172292) (lf 774704907278172292)) (lf 135801968418983) (lf 15638241445) (lf 783720896249823248)) (node (lf 118209782145171) (lf 516143) (lf 16443662549) (lf 9371864809538799108124)) (node (lf 819750800901554310) (lf 15638012041) (lf 3473695) (lf 109963377180726))) (node (node (node (lf 13221568645) (lf 90170020102166) (lf 13221568645) (lf 13221568645)) (lf 4362477615) (lf 122060556353738) (lf 13087637548)) (node (node (lf 26939175854089) (lf 108863462883376) (lf 26939175854089) (lf 26939175854089)) (lf 31339772715033) (lf 16040911015) (lf 1144014369366392848)) (node (lf 101715094462613) (lf 1441187618913452080) (lf 16577781943) (lf 12214255656)) (node (lf 26940786647049) (lf 13758931085) (lf 3408193) (lf 123158724870216))) (node (node (node (lf 13355901063) (lf 127554489745446) (lf 13355901063) (lf 13355901063)) (lf 12886352044) (lf 17114587351) (lf 14227767363)) (node (node (lf 46732801187861) (lf 130857722298476) (lf 46732801187861) (lf 46732801187861)) (lf 864792845495992472) (lf 1941613) (lf 7822194189957278826520)) (node (lf 120958896808076) (lf 117111747322053) (lf 210015244697710) (lf 9371765739143089799212)) (node (lf 15771984011) (lf 5839167571) (lf 3490135) (lf 90169080578056))) (node (node (node (lf 13624254603) (lf 1900648) (lf 13624254603) (lf 13624254603)) (lf 9002857885867424759972) (lf 1990887) (lf 85764591550480)) (node (lf 6641530511650192507012) (lf 4094074925) (lf 1144045712696983726) (lf 139648178307096)) (node (lf 29140078370853) (lf 1035937878814244998) (lf 3482023) (lf 117659421818926)) (node (lf 8707709976289488486540) (lf 1098999269653364932) (lf 3457393) (lf 7231916385199915925512)))) (node (node (node (node (lf 1204363) (lf 129751902421006) (lf 1204363) (lf 1204363)) (lf 8781505959783715651726) (lf 1108007568553853078) (lf 10940022812)) (node (node (lf 3154255887) (lf 7231916401692590342182) (lf 3154255887) (lf 3154255887)) (lf 7010591510958326464662) (lf 16443547813) (lf 900814488306286608)) (node (lf 963870386017198226) (lf 12953575599) (lf 16443416757) (lf 139648446742556)) (node (lf 8486322024707295297670) (lf 614411) (lf 3260709) (lf 139650191573046))) (node (node (node (lf 11074183301) (lf 107762206408726) (lf 11074183301) (lf 11074183301)) (lf 3288703017) (lf 6510321693) (lf 11677491246)) (node (node (lf 1225005488064806924) (lf 135251742343216) (lf 1225005488064806924) (lf 1225005488064806924)) (lf 35737953443865) (lf 9076870068535266164902) (lf 13690830864)) (node (lf 101165338640532) (lf 869299194305118384) (lf 140204310192311) (lf 918844280247222312)) (node (lf 57727112224777) (lf 5033746447) (lf 3547567) (lf 117661435084876))) (node (node (node (lf 40133852274697) (lf 1441840) (lf 40133852274697) (lf 40133852274697)) (lf 16308936883) (lf 23623114844) (lf 15033720928)) (node (lf 99516339626131) (lf 1414164371881738282) (lf 130307833233612) (lf 7084360455804573614104)) (node (lf 19193643030) (lf 8412670172896167502018) (lf 17114783983) (lf 112161729380396)) (node (lf 90671650296583557193433100) (lf 16309215443) (lf 3318163) (lf 107761266884616))) (node (node (node (lf 1155085) (lf 2015350) (lf 1155085) (lf 1155085)) (lf 1499191) (lf 1925315) (lf 954848888546885648)) (node (lf 1237015) (lf 12953559213) (lf 7449976881) (lf 95667980976156)) (node (lf 99517413499013) (lf 40136939708425) (lf 3375377) (lf 8264961099116549947444)) (node (lf 26941189316623) (lf 9003002017000365523092) (lf 3187075) (lf 101164197019656)))) (node (node (node (node (lf 1597587) (lf 8781442890692871716878) (lf 1597587) (lf 1597587)) (lf 26941189365801) (lf 680011) (lf 94568939094056)) (node (node (lf 385039) (lf 7305739406784581795878) (lf 385039) (lf 385039)) (lf 9076653869361651826838) (lf 7047274535) (lf 864786790262095888)) (node (lf 1253401) (lf 17114325167) (lf 69826975031351) (lf 11543085096)) (node (lf 57727112241189) (lf 1053954476615417994) (lf 3391789) (lf 116561118134336))) (node (node (node (lf 9597689991) (lf 101166076067876) (lf 9597689991) (lf 9597689991)) (lf 35737416572945) (lf 15101305045) (lf 13087703092)) (node (node (lf 12013707411) (lf 129755526299716) (lf 12013707411) (lf 12013707411)) (lf 12416639157) (lf 15638257865) (lf 14362001424)) (node (lf 1286173) (lf 680003) (lf 2023657) (lf 14362001448)) (node (lf 57728185999369) (lf 183623408467982) (lf 3457357) (lf 123159530176596))) (node (node (node (lf 110511187370117) (lf 108863999754296) (lf 110511187370117) (lf 110511187370117)) (lf 8929043885775664726162) (lf 1843421) (lf 17046683715)) (node (lf 99516339658901) (lf 1564851) (lf 1957999) (lf 8264961083723387158552)) (node (lf 319523) (lf 8412670172895966150788) (lf 2089185) (lf 123156845821996)) (node (lf 97318390292621) (lf 1744981) (lf 3473761) (lf 6789140484234552836104))) (node (node (node (lf 81000834017446539126980612) (lf 91270471270436) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 93696104730989123407855638) (lf 8929278100447367282850) (lf 95660598951952)) (node (lf 5838659603) (lf 12684992669) (lf 202317522337840) (lf 100066027552796)) (node (lf 1026919682631049378) (lf 128106595147973) (lf 3408153) (lf 8265105214304626065460)) (node (lf 91276186993368266130636814) (lf 65426781003799) (lf 3383707) (lf 129751499767816))))) (node (node (node (node (node (lf 1204357) (lf 96766418878476) (lf 1204357) (lf 1204357)) (lf 131404458762415) (lf 118211661586583) (lf 3539327)) (node (node (lf 112710479093893) (lf 8707655926492527198244) (lf 112710479093893) (lf 112710479093893)) (lf 101717107859607) (lf 15906709733) (lf 112155286634512)) (node (lf 100615582834823) (lf 8523358271) (lf 1108019665060905138) (lf 9371810766343270563868)) (node (lf 88859811120685952352403462) (lf 15638012101) (lf 3359007) (lf 7822284278442500816950))) (node (node (node (lf 9463472261) (lf 127553416003606) (lf 9463472261) (lf 9463472261)) (lf 26941189333009) (lf 1827027) (lf 810742501865848876)) (node (node (lf 11678113926) (lf 7231952435987167510576) (lf 11678113926) (lf 11678113926)) (lf 31339772813337) (lf 15638257831) (lf 1144013269854748688)) (node (lf 1261038683667218440) (lf 1441187619047702584) (lf 17114783959) (lf 864790088797028392)) (node (lf 57728185999399) (lf 13758980237) (lf 3277113) (lf 139650862661696))) (node (node (node (lf 11208351879) (lf 101166210285606) (lf 11208351879) (lf 11208351879)) (lf 105564995961004) (lf 14832738461) (lf 13087801408)) (node (node (lf 29139004497941) (lf 134153707094086) (lf 29139004497941) (lf 29139004497941)) (lf 12953526453) (lf 16040943819) (lf 819738698689347608)) (node (lf 103364630315148) (lf 55531042086981) (lf 1908921) (lf 98967589650476)) (node (lf 15772000427) (lf 1835212) (lf 3391829) (lf 76974940848136))) (node (node (node (lf 109961364447364) (lf 127556503011396) (lf 109961364447364) (lf 109961364447364)) (lf 101716973625493) (lf 1876163) (lf 810731499300257808)) (node (lf 99516339626117) (lf 4362575925) (lf 140203773485231) (lf 116558433779736)) (node (lf 1400995) (lf 127008023044231) (lf 3293443) (lf 105564793733166)) (node (lf 6936768500368374268044) (lf 134704470319253) (lf 3211625) (lf 91268592222216)))) (node (node (node (node (lf 1204359) (lf 91268994875406) (lf 1204359) (lf 1204359)) (lf 7010555477762724118670) (lf 999917328870719638) (lf 10939990040)) (node (node (lf 918828891447050372) (lf 129753378816036) (lf 918828891447050372) (lf 918828891447050372)) (lf 135801968418967) (lf 15906676933) (lf 810742494416699408)) (node (lf 118209782145159) (lf 8523341871) (lf 16443662517) (lf 116558702215196)) (node (lf 1035927981531652258) (lf 1044945627757707400) (lf 3490079) (lf 9371864823832450269238))) (node (node (node (lf 10000375941) (lf 91269531746326) (lf 10000375941) (lf 10000375941)) (lf 3288719377) (lf 1810525) (lf 864786796906020910)) (node (node (lf 26939175837705) (lf 127555160834096) (lf 26939175837705) (lf 26939175837705)) (lf 35737953542185) (lf 16577781959) (lf 12885426192)) (node (lf 101715094462601) (lf 12953575601) (lf 16577650871) (lf 918839882200645672)) (node (lf 57727649128485) (lf 15906480269) (lf 3473729) (lf 139651399532616))) (node (node (node (lf 13356032135) (lf 130853024677926) (lf 13356032135) (lf 13356032135)) (lf 3691421747) (lf 139653010940118) (lf 14228676692)) (node (node (lf 86321931657363) (lf 135256305746036) (lf 86321931657363) (lf 86321931657363)) (lf 516157) (lf 7315497005) (lf 94568200896536)) (node (lf 990895282651824268) (lf 125907840344261) (lf 210015244697662) (lf 105564659515436)) (node (lf 1417261) (lf 14430150867) (lf 3359067) (lf 91268592222216))) (node (node (node (lf 13624270987) (lf 1933420) (lf 13624270987) (lf 13624270987)) (lf 9002857885867424759956) (lf 1892547) (lf 774704900767711248)) (node (lf 7822122132367603810436) (lf 4094074909) (lf 139654017663150) (lf 10469310492)) (node (lf 88255274378863047984037892) (lf 1035945575395639430) (lf 3514795) (lf 123156980039726)) (node (lf 8707709974640019669132) (lf 990909030104334484) (lf 3482023) (lf 96766150443016)))) (node (node (node (node (lf 1335435) (lf 130851414065166) (lf 1335435) (lf 1335435)) (lf 8781505959783715618958) (lf 9076798001593970114710) (lf 10469531676)) (node (node (lf 139279) (lf 96768163708966) (lf 139279) (lf 139279)) (lf 9076653869361651925158) (lf 15369543845) (lf 11543085072)) (node (lf 7896026202252887867526) (lf 17114341567) (lf 1103514964915290292) (lf 783720896249823272)) (node (lf 26940786663461) (lf 15772262603) (lf 3309861) (lf 109964048269376))) (node (node (node (lf 13221666949) (lf 134150485868566) (lf 13221666949) (lf 13221666949)) (lf 35737416605713) (lf 6241820749) (lf 13087653934)) (node (node (lf 1225005488064806920) (lf 108863999754296) (lf 1225005488064806920) (lf 1225005488064806920)) (lf 11511025036863824265240) (lf 1908841) (lf 1144026463994478608)) (node (lf 828746454143238280) (lf 565315) (lf 9372058511608756486326) (lf 13690830888)) (node (lf 31339370061833) (lf 7449698319) (lf 3178821) (lf 123158993305676))) (node (node (node (lf 40134926016521) (lf 127555160834096) (lf 40134926016521) (lf 40134926016521)) (lf 12282388627) (lf 23623114844) (lf 15033172035)) (node (lf 117108525670547) (lf 1564861) (lf 130307833233580) (lf 8264952076524132401176)) (node (lf 19193643022) (lf 7822338331541218279556) (lf 17114783935) (lf 8265096202707324796972)) (node (lf 90673421184014633310388236) (lf 14430134419) (lf 3375457) (lf 108860778528776))) (node (node (node (lf 24740957921293) (lf 135255903092846) (lf 24740957921293) (lf 24740957921293)) (lf 31339772698647) (lf 1925283) (lf 10469212176)) (node (lf 3691192343) (lf 12953559197) (lf 7449944113) (lf 8264952078723155656732)) (node (lf 125906229502117) (lf 57729259986953) (lf 3408145) (lf 8265006135112823734324)) (node (lf 61026184060967) (lf 1098999269653250196) (lf 3219847) (lf 8560117987306438590472)))) (node (node (node (node (lf 7158066364012550996100) (lf 130851414065166) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 35737416622125) (lf 190221686292554) (lf 105564055535656)) (node (node (lf 95667109314694) (lf 8560118003799113007142) (lf 95667109314694) (lf 95667109314694)) (lf 9076653868811560468630) (lf 7986864231) (lf 11677319184)) (node (lf 13745439023113) (lf 1144019871287656622) (lf 17114783987) (lf 864786790262095912)) (node (lf 31339370061863) (lf 1679437) (lf 3359023) (lf 9371900858127027437632))) (node (node (node (lf 10134560903) (lf 108862657576996) (lf 10134560903) (lf 10134560903)) (lf 4362477609) (lf 15101305037) (lf 12215148598)) (node (node (lf 14161191059) (lf 130855037943876) (lf 14161191059) (lf 14161191059)) (lf 106115288719513) (lf 15638241481) (lf 15033171984)) (node (lf 1279055281468375052) (lf 1614019) (lf 2023609) (lf 15033172008)) (node (lf 1400875) (lf 183625824419854) (lf 3359055) (lf 139652204838996))) (node (node (node (lf 83572078723204) (lf 1507384) (lf 83572078723204) (lf 83572078723204)) (lf 1482805) (lf 106994141370981130044981282) (lf 17047249022)) (node (lf 117108525703317) (lf 1564843) (lf 1040495) (lf 100065759117336)) (node (lf 352291) (lf 1630279) (lf 2089153) (lf 139649520484396)) (node (lf 97318390243469) (lf 64327135043605) (lf 3490145) (lf 90169080578056))) (node (node (node (lf 95118293049483) (lf 8560036937906308562980) (lf 95118293049483) (lf 95118293049483)) (lf 101717107957911) (lf 7852597349) (lf 98959536488464)) (node (lf 5838659591) (lf 1564735) (lf 7986913395) (lf 7527136358968959959068)) (node (lf 1026915284114751620) (lf 110514274869385) (lf 3424537) (lf 117659824472116)) (node (lf 91277957880799342247591950) (lf 65426780905495) (lf 3408255) (lf 130851011411976))))))
set_option maxRecDepth 524288 in
private def p15226 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x266e016838900c5247624b817e912300ac0bd48898082017a1c2c043070a018a442c0431335220606e882d85f6111c0a545f58bea20b243fc2bf066921ee22a85650bb121e6128826a8397072c23e45fd8af623522fcc2f7029517d61ff88908b6b16d4444887b034622022f7c4470291179611c85b687d70fac14e45e180860daa2efc39900e5175618c891c890f121c26045d3894213042ae89228ba311040a445b58b6a22140cf887e8b6b069c0dc88788183243c0604187867e269a0b9c02700bd056e0ad817282bb05740c345918b6a16422e7c5e10bbd159e2ea85668b7b17bc2de45798bde15e22b2c5f90ac90b562fc82d48b5317f42d440018bea000222fc5e508bd107e2e9841e8b53173c20f45658ba2107a16ac5a905a900062b280008acf159c00049ab895609ca0c1c163030525761a1895c804706cc011491f862a247a4a8c04b12a126a62538954832305940c8418f82ca063a1cec343073906060b1818082fb058c0be417f82c605fa1abc33f06ad0d7619f835c84bb05a412e43db868a0f6a0bdc16302f50d6619f835886ab0cfc1aa4195809e06524d3c3ad06b1269617082df052d07c61e7840c83d707ac16d81f0934712ac49f490986322422496c44d12ad136e22384da8513059414445c78bb215562fc85c682e3160c19140c182e210b406083da87d3013c496434b817e10b2142c3e905090cde19b834a851312c414444c5898a15524d0c44307e10db61a0804306d9267e25084c0933b022c077499b868212941c2836c9253059449443f78a5e0a6a1f9c3f308460fda4ccc52f08250d6e19f835a932f11140a4451f885610a420643b185c2083a1d4c3b1075210b2148c51f08f90a36146829105c50df61be84c0832705940c942898512064a4b7c1cb05c5078e10480a483bb078c0ee82e2882b0d041bf896e8827104c2138414926f013c49b48ff879e104214ec33f11fd0a6e14d82dd0539008e0ad8022932b001c001811086d3000c089427386820da2138c27305b209c24c9c3111323153c4c7c8e702a924a60278928931b037c22283f093171de4092c2e705d21d1a08cc85f024a208208ac119001e04524c4c9891316210c0d88860931706d40de883c93131f6c3e981b30f99261e0b1803102f52616182896493070acc15282af0db52606410885f0242209226dc0150102240a26cc4db08c613624bfc1490176240a0c1c49703050a161f2842c85030a1414082e292fb0c6414a497b8176044a47cc8f9040125e605d80f092c301ac04f45e780d6023a06bc0d70bcd17de18a89608be709f42d2c6010be616922f8c33f09260d7422283eb0295179e222814a8a17142c2f385f70be125de03580a08aab1554275497582ce071400f44ed862a0cd2103c2070ab213b24b9c25105c525c60e1820e92df00b41ad496d86060c92240c48112da21340cb884292db06bc0d18838890320ec42b819d108905be0ad816e82e31404216402384c21204011817092d702ec0774969861203dc0aa4967861a02740ab496588ae0ca44b1c5df0bc216c24b0c1c3048a0852033c56b0b150196033800300c9257e00a800f01412576263839c874f01b41d3808e86df01341b7495b88ae15444acc8e50bad247e122891e8aff17cc2bf436f8682102c257836e92af0c742ad4955891a13024a8c16512a1254e0b284b3032125461438192929f14542a4494d84a20a5a2f4c03701e1169e2f485a6831b05940c6494b88a20f1a4a4c3cf085916e62ea85b88d8b0a8c3624947894a24fa2ccc0bd05c515a62b4859880df01bc050436b86820daa49fc34106d924de1a0893e8ae3164422b85710bc5161e49b8586928b137410a4943877a25062b6858c91fb175c22b45c391fa170a49fc4b306d924f605d81109277110446c493985fa0cb249bc5fd0bad24d607480d7003d24ce06980e3003d0cb6222832c9263110c1f7492f86820dba496c34109660dba0cac16509660652495c55d0abe1e922dfc5fd0b7d24a625981928b9317f42e445cd8af617622b6c56d0b8516762fc859c8b9717842e6456b8ad6172a493c44705ee0532492c5b90baa165a46dc2f511c117ee22388da89f717ec27d447388da11cc275492388c2118c275492189fa17ee2fd85fd0bd517b62b685ec8a9b137c2a6491f85ea0cd248ec29f05c2086248dc16702d20b8a48cc30709be237646e832691c3070c0f648dd91ba15422dbc4df11c1166e2cd85f50b6d245e1cc842c922b00f403180050141244e02280a0922315b42bc80b48b0716b42bdc5f90b0515be2d880b50ade15ea487c343068a10b2486c3cd0809242e121832892130944483c1c305f20b8a482c2fb01ba052a481c14d02920bec078490181ca04ea47fc49306b523a62fa859a89e3237419544ef89de11ac27840a7812e23a2052c0a5001a029a2d9c5710b65168e2b885a291f323e42a848fd8bde180a47dc107027123e630185a18bde16822cfc5fd0b3d23de05d801e91eb0f3c1f848f3807a0282478c243060a0ca4477c15711db16ac475c5fd0b0d23a626f83110aa2055c473c6050b1f17842c748e58bfa17ea471c2f903d12386183855111bf0ca446ec5fb0bfa16aa46dc08b11b30bf40a648d78b0617e42bb432d81be052a195c32d059e0caa46ac43505d6050a469c30502a9234615583010655) (ReplayFast.packedGroup 6 0x1f3c0cc87cc85230a440d381a50fb50a4642681bd0f9d0996437887109e621b210bc26505c5082e1288529052d07f6020819283af22cc45784f3116107561b884ba832b138453388e7141504fe09f86eb0e7e0ad41218a6f0655063e2228a60831b063c0ca818d0096104a0e5c2eb0b6d06fe545832a82d714d42ad413f827e05ac3ae823705d20c1c538416b82d6037417d808b078d061628a80e504e105ae38982eb027e054612185b6827f05443e2816b03961c4c175873f060a295c11e8589121204fa0b5c7930602090c4ab8a56827f1d7403b86590caa0b242bd859d027e14942a782170f6e1ef42178515084e0fcc1f88271092e0f440b581d703aa13340df8a590522297a0a8c2c902a209443e2876f063614a41158303052e061404a89610b1a23ac2d085ab03fa0b44194415184161dbc04a80dd059208ac3c987630b3e02dc028813701ea05444abc8eb0b5628f439f420b8ec61dbc115871305d60ca42d588eb12c21dba0e5c25105f60c64171890901ba0aec13589e3092a1f1432c81cb052e082c4ab45af94ae025c488459f8aea15e4475859f0b5e0544195832904ee0b440fe475794f6149209fc0c501ca050c09f843900ee1d5a16fc2df03dd2a4e4948412952304241b28412951f08dc53849cf91d623942a689cf02a92a36211842b07652516505894502ad2a2e2d58a8991d629aa298c03d00c5022e0458530950f05dc2898270922324442c64a8591da0552541c13b026a00fc031498d879e2632483c253120d29f625f85130a91286e0738a1a92af094417d80dd13c609ac24a81cb02fe255c0188a7c92c3025418681568bcf258400185e69503012c0c84a7f81aa039c00f4a7d8842053a53dc583065129e64758966933b00bc4ce434f89a60d3a53bc0a1043129d617082db04d9095612a850694e709b4137803502fd24b6293892c94e30ca4537c5ab0bdb23ac52b45338bda16ba298c447029d072e18e85330a62072a534c14b14d205320e5c91b03960b8a536c09713911d8e181876294d70c1452b4a69805e023a3b1c3010ec5299e04a815694cb26544b44a6391da0c8a530c0eb029d297e4ab8a5d89d211f24ddc1c71375296e04b88f094b3139c4dd4a57812e055a52ac5b30651294e0e384ca93af0bec4eb4a5182020552527c2f901d6022c0a74a4d81ca0fca525c0eb14950d3e1a7849894970d341f94a49856a0caa291c47d0a46062c14b4a47860a0ca2296c1eb03de070c12545238a4614b423e44db800a136a254c515095128561e78a1493c70bec4f149db85de276a4dec48b1379275618589d493af11144eb4a4585ee0cb248ec0391239060e01c8182948727ec4ac845681d303a40a744a984a203ac254454f8872085a13dc8eb11ca055413d854e8a4b10ec29249f185fa27c2520c529053128fe21a8454947b0aa419549c982ae272405b4a3b81f2055251cc45712b6175c26e88eb0bee02440ab49f388aa25642a744278842109c28a89f28a4b01e40a242918a4a0a4251bc94302a528d6228856282df0094242816e946728cc33380c90ce128ce06680cb0cc128c615e82c9022928be0858134945b04ac02f4a2b8a761042514c02700c52656476832692a7013c4a9437d894a0df2262c96308ad12a615e826e80fb12a4262406980d202ac03e4287850e2652513c305064d23e607c8152838310d44ed40998382026447c4a25886a085a47cc221061e23e2511c435042e28862e68456943f025c0ab8a1d8b0e116250dc087029d28662158429082107662b8815683af076416881d6842f0bc403b81448427085c16f8212942f037c4cb45a385f6168a50ac0df07dd284e0848138942308e42678a02941f1104482418f8962063a061c3d7018523e627088f8940b0c4428e8a04941b1384505c3110aa1168e06e8146840308042d183be9413027440e4a07817e140e28183da940b04042a988e702b12516048894482fb12440be4a03860e1692225c44b0ab528060c4897c92db0c1c2a7487f855e25b22e5c31310fd10162e5840493ff23944fd49fd8a4e0d7c20649fb862227a24fcc2af13e927de247835a93eb08fc19245a589be13ea13ec51d04fa16942a749f381ca0fc24f8c4411276052c017807f019e007a4f7c49306b127b6220814a93d70f4c06149e989be15424f3c1e713cb12440c049e381ba09ba2f6c5ed09f927861e7840e93bf039413744fb89f615424a0c941077d0cd618982c10669170625782728b23027427283bf0b8217142b685650b22180c0ac83fd0aa527761c985c293b7031c0a145c38aa2170c1df49d9879e0fb24ebc0eb0295275628e854e933f248c4cf45a38b4617122e5c5cb0c09274e257836c93a312540be457d8af615f20bdc03502f5273e07a851905312736220814c939701341b549c98af216321bec48b06f923de02288f6938f02f412e49c5865e0b8a20fc497083d270e01a89c292bb00cc1ab45bd892e00e41ae406d80da2572133c0bb04ce03c220fc03906b5061e2458387030d0fae01b83ea830f00cc0c343a3874616f420f49c3891a27061338180937f01344a349bd870e13024ddc397099526e61288298924b0dc449249b7892a06024dac25106320a624d9c421082126c617c88e0935f04140614925890a05bc4928336935b064c0c88181121205fa4d3c4970301)) (q (ReplayFast.packedGroup 6 0xd163068a250c5903ae0758344949b114c2e681c0921f111c487489792ce0e4c44b45a39102023c2d149ad88de119c009800b04a225344d6826c87eb14545264345867e0d1422283f495c70bcc5714a4184a20c6c5204ae586ea1f6a41bc3ff106d160e2c1814295c7094415c826e8c83173422c46378cb21834311843104862b7c22b8985012a178c17382e90c6e16cc31e862d121228f43204ae190e6217c131884095bb06c40cd420b8636082a419c3ff106516461c9859091b7091446d45a5862216922e1c0970b8520c641888ac92e3112420742c5858a13b245ac31512e10ee61dc8812875f113421641e5875e079404743ed8a860fb21a1c343068a116c0b0c45d0859057e0af816105a91f261838326834b1f240d24831916a0ffc41841b990da21540dc885e94e30b0c09a4a2d857a253a4e0c03f145917ae01a89c089fb13f453885ea84cf00d41334a7f883e0f0c2de4a59899e1ad2272c30f12ce13942c78a58949713844ad47d3812e2b7a0cdc83d108e066c3e9415b804a056a51cc44913c1276621e89d8935f133c38e495981ee250618487ea91df10f447a48a784720ca2192c2390649226e25282729133256422c4897813a250244ac2ef0285082e15e820a828310ec0a044a98a2a292a0acc30902b10f6617d84a883830bbc0e0425b84b60f623f1c311147116461888590835b06b43f148018a5e10323fbc73307e21caa3f9c4350c311fb60858998830b0b240c247cd81a21fda3e4c7c9113606843f947c9836e1f320d2c7ed112a06944534221812a0882057c305147502ae025897a815302a405587c9015e20020e6c1cd09950b7616e82d704d9005600a8007011d0fd628a83f4911b02fc077488388661cda276c2f309d921f621a8676831f0bec0c748578fa2215c0d488448fbf29fc0a541bd8fbe06f20a2c2eb02891fde1eb888c89131224246826c8fd3122c1ad47e588621e723f1c883112e066c3f747df8fca1f7c0d181b90fc51f7e3f287e9033e1fda0d6c1ad0fce065c3ef41ad835a068443e488d84a626ba2b8c57102a5218621a84330e15213e21986b48f8f218441e448f886a10c438743558f1629443d140ad891e0d52055c0ad01561f1a41dc2eb05d21bca3f8c0430056018a3f5c57102a91f8618288ee8e8700ac29841b58e861f840ce81b50fcd1f863ef81a910f91d0e44687fb0336228a0dec743112622640de87e08e871d0c3f881a70fd51d0e0d481a51151089e23683da843f066441d421d843e08720fcc4330f3107d60fc81f5109d08763a18227043a1c623a1c7430e3e08cc34e421f95ba087a56fc30503b1088618681d8843b087411086828f6310cc21887b08d1b173c22c421f843e1a34118867c95bb08dc115823d0e2d087e10f82250cf5089e113821d0d251446007800301e5056608081588a1b14342884adb85ce296a56cc10703120a6a405c0971015051e4c3817b028d2b5e06f814e942b111450a4ad5888a0532569c0450225276e4ed8780900f021406d81468153201c3e880a910212b46002800301412b2e015805e95370c1454d4a95863e0b8a4efc311012e27424eec44701b62b2a4e8c4df13b910ae28a89de84fb040413e403d821200f409c408b85fa022a074c44505fa0214074418386162a520bec9d102fa261c0c1817b08552b3e0b6883a959b0b640a64acb810e0522564c5fb078d2b1e2d588e515492b1629083d508192b0e3db84cf0eb92b061758a5a957f0a8c5314abd802e004404f4abb8a4e23fa55cc09511e1237629a88fe84bb14141eb825c85a723ac169425984b20a5a283c30711b90f661ec8506956f11c423b84ea928b23ac47289448eaf0bac3ab4ab585ce16da4edc2a30f252646158899113b52ace12b82988b0b16142bc80b48adf15bc195416b863605aa558c3110b5d09f6185827c85a70c4452b40318062080e246818083ff080c16981fe955f14bc08583f712a6104a556c2ef087203340a14aab86020c9a4a2c311128929461848a50955315ec0a14aa78072269a458c007001e017a288c51108f92186458886087db0d1419f83ec949f293c2d54aa5860e27a252ec4e714b92a8e137803504d9011e10a8211008e25da550c00d0006023a13dc27b0b012a7e1888154953b0c4413d492b8622055a215c443076610ac1fa413f92561e94182813e953729bc191492b864224ac05387c49533010c0314179879e0d3449840e781ce05e41384a9784d612540bf4a958a3a154a287c2510a26143c2914a7b879e110c1a683ec94e323945054a6d8612295a533c44311e9252622189489437111c17d8a1a94c30f5c216432985d20ca252fc515088a297a4e7c311139d1256135849504dd297e07588f494b318142a94a4f91ca1532500c3070651278e01e805e816b025c05a49c983662262148c2910fa6211c0d488609323160c19348d791ae02e22bec57d025122ce21c88b2931f0c244e4495788720bac459c0c9028522c60ce884690df00f4020820e90b7041c500482b81ea26420a0c07902811f960db81bb0342227a3e6c19f0fc909561ea85210a1e09523b1c30914d9167e188898f1415167607d882a8ab7017c0b98029028d153e422881103f6216a279c03f022112ee2228a4e884f00fc02f43f186222754080898e87a30c340ca41b187a206c40d2883887a3) (ReplayFast.packedGroup 6 0x1d04168c0a70d110a5e18284310e760f3c344841b089a025c52b858d0ada27f41de42018606106c1df82010b8a0b4452a4185830a24741fa421f8c5a11520fbca790bad06ae4388559156d065e127827c803b00742a7881703ee203a0b2c19702ca058c2a38480832f05940b18197043e06ac0cf8838852b0c1455f8a5082cf08b42788a0c80bf2af40b38169012a2ae440882e500be0b8a103c2ef0a49027e18c829e80bf0cbc02f831b0ac5017e10d832f08ee11c41038295063e155c3218011002e027c0b286090c66017c04a880f0c7a09e431f4295865e0c742b1427b825e1042118c2c3155d088e0da81fb8a8e2b7208bc3050c35006e32a8009822e006c30a863b00120be417582230aba07ea111c62b0462188208bc2a10c2a0bac31d82bd0c7e188418089f50036183c2d588eb0c49006e0b2801b0c760b241238163030a185431d855d05d60c8408b82d705f2088c0fdc5b70cb5045e18282eb02d2058c13580c50cb6192c31f843903f609ec0a1401b8aba006c08b860f056a1882111c16502ce086c1118ab70421045e00d861502c618ec0c282a105d605940b486510cb6192c1838439079a045c14b83b705ae20ac14a43b7860e18ec175816902c609ac06281430b0223ac47285a902ae0edc2a942978cb619441f8863e8037185400d830502c618ec0c282c905d6194432d864b0872045c30d80f5052e040431f4297859205940b4897d09ca18ca08bc16502d2058c28c851d0c7e0a6c14b80f505ae05541358589018a2aa200dc63b08e20594008801b08f605a408b8537057a002416b81130529045e31d801b0022192408b863f0ca2196c307851d0b3919260b282bd0c920a6a317c2ab14c91316262832a8c5316cc23a462592d218fa111c2230c4a08e43174223844608b431446498022006c0894647874e10b231dc6210c1215842ae8643047a18ec55a865a8c4f029c32d461f887a0f3c51588f487db0b9c1f6461d848616ba2fac23f0b6d1646434887507fe20921d1c5f511150cc621b8590848f042c1fb41b187260e8a0cdc2ef132106661bf840c81df113455d40098012006c0b4816304da09ac28a80ee811f0c145428474811b066c30f808d0c3a0b04314823d048d023630e8009002e0664046808f0c8e065a047c009002e0234047861d02ca00440b181b1066205cc3148881055e189a30fc6210c3e066c004801704660664046821f0c8f0cc4126421f843e065a0ccc16502c6200c40281991011187e16086470c3e08dc1234647858208cc123c24d10a9069e12388548337025c0cd81a70022058c00b80a103a720340e988148c7b1f84195419b833618720d3c47708d2135a0cdc1a703350cc618982f71235066e31e819b049a0c4c198891a8c7b090442a419782ca058c41e8847032e214a0d3c0090022058c0b281b100c6069c004801102c605940d88063033206cc1c6884c843f05940b1821f1089069e41c81a7071a210a0cdc165001200440b187c703360e34031463994b21a5a31bc3c707920e1c1d94623848202e230dc99502a9171e12882bb04dd160e21880ea87c70f3422985c707c507ee175858303f5148e07a88eb11a501ae02e805b003d002e035802f001511ae23582bd04a211b423085228c3301241b5461388621152306c3cd080507c622481f08017002c47b45fd80161f7a286c00b0a19143e005850e8b6b002c52e45a3801627c2291c00b0a451546005893288fb002c49a4479801625d2237c00b08f9007e005801e86af00b41ab446785462aaa227c18b09d50fb615886468773090c4b24369807224744d889a68377001c1b441a390ae068c3ed81a11099068e0dd81a30f9d0d1650688e712cd0d0e15d89b4868308f4195433f876e21ea194c2e713f10b4e11b8328835f09444e740eb88ae0b4c2eb400b95ce03ac00586370c9211642eb88e5067e06bc2a8433f801618dc1888648864f17f42ec430f85ce0ac419342b9857a273a0fdc2eb0f9106be00584df0c910076048801c8017002c3064195943a28ea005c1af00160d0c32c8637032a0c5412281c30fe6197a0cac3430cb206bc31b81950c2618e40fac435148506560d783430cb218dc1a18659061a02540ab88eb0bae115c0ca84350c3502de1208053016d06be00583431591004e189801282230ae44a640a3861e292a02fc85110ee07ec40c401d83ea153a005c00b0689006617888b280270ae44dc400b80320c54449834308f20cfc32c8637121e111c17b8467003a004c005814b01e20b1c0bf805f0c4626242a1853d135a044200cc0190026028c2378341035d0cfe22283ed002611e4005805f06860d0419f838f079106be43883b910d104461a0801d00260444209844e833b16d40ce81ab035e065c44f419d833a06644e4447988f20d161a183450cb111e6165800b08ce05fc23c8a450b46145c570863c8b47002c00c85a2868b186421a8a210689197e32f88a9928a23f22e5c2f70b95224e1a183c6833b224c0ce88a895cf0d0c32c4a63857e247a453ca63015d11d618288a688df11d42378ae709d522d612288b495cf0d0c31b8658949b0c14175890a8c9f10d45264647815e23b4513463781d6157c32340eb8c1a090c2be861908a2296c173863d01d618dc327457d85d610d44c240c9916603242be496381f21faa316c963064d))) (q (q (ReplayFast.packedGroup 6 0x76428a845114f60f22103c63f091e1f4a0ecc1d90d5e18fc0ec887d040e15cc22b85d90bc615ec2d988d50382119c062866b0caa1aaa2b9c63f03b215cc103c63f03b221f422b85e30b66081a2b9c2e70ae6178c2d98a27055e19b22b9c87d08ad081e2eb85d911d615ec32b88d283b3194431f865b0cbe0764382843508ae175c2ec88eb0af6081c44a81c1018a05e437080eb14da1e6c272878483b3197c32d863f03b210d422b85d70bb223ac2df857b155a03ac04b8a6d0f3e15c43c3844d01ea15ca0ecc7010862025c075845703b215c438385d7061203d422685bf0ae61bea32fc65b0ef1197622685738a6a05ac2b984128cb72b6c31f86598b061be22b9c4dd06be0f02000c0010ae5195e07a867105d6235451380c50542048409a86668cab0b0c5174653886a1c12328c45107911936208840d0212268a325c2eb0e29192617586768c8b1914324837315c9192643583790fad1916431886706ee1f52321c5270ac5177e01680370265020e2ef8083003d031e51986750cd2031c351430d8fd60c14186869c8c7f17ec4a5463d8fda24dc123463b8c762852211c423136518ee4f7898c89a3134c268805e8bbf177c00f463588621ae2310c9e50c41126624c850c8bd317a4014838e8c6712f425f805e87ab0f5420845df88f2177a11ec23d147918b6085834288cf0b9c233460f8212183a2bec07f0af9185e21886168bdb17b422b461788661eca30ac01f152214fc2c246118086104a307c105003d16de08280cf0269161600f806b1425109603f8073084a23620c5c00f000603c204fc18b013d160e21a87d28afb021400f4339857a26d2093c0530566049a03bc6bd067215f43ad86bd0b061c4403b861115621f0a2c1c5830ac21e8c2be875b0c2e160c507877f05da18442c245838f8215f435e860f0b6e1af430b87c10c221f0c52285830f7518462af85b78afa1af43ad82d30f4515f635e86150aba15f22c2c5b70f8515f63e085850afa17ec316855f0c2118b63e086bd0b0a17ec388843504421db22bec5850f821e8c2be85fb0e2116163e086bd0c2e1ed431686330eda0b143bf8ac90e2201e42c282068c6710cc051855f0f8518b63e084330fa61e8a315c43f0c4f116c216411b807e046a1f9c24503860bd446d81e7092217ac55383f28a0b10b428283da8c4b0bf440345678596247a162c2450589117e2b3845e8b0f115c2c38a6c8c432a9c1d946178d7a18542ae86168673090439e408f81ee023a000c3390001117e19c845e8acf0ce42b340b980aa02e230ec9111255186e21a87108c2f1af430b861b0dd21e8409f83050efa29bc187461b8c2e1af43d18305143d185e2af86bd0c2b029c3e146118e221f0c21a87e28c1f1c44511875a8157146400980ab0221182e27188968bcb0ba42f2401b845a006a2fec2eb0be913b612282c709d90cf62c485ff0a9a2a7c28c80f500250ce619c85fd086a0cf2304c0f501dd17c628a8a7a8ab31454571450d8a56148402f44d7820e021a192cac70649021e0408087003d00ce01985f088ef22644fd433988ee0ce2237c311143d0cee130885e8673135c32e83390abe191219cc653060a11bc32b84590ab2175c31a85bf125a137419c833b0775135e30b84d70c122914305850d0c8918262fe86090c9917b62f685d68c1310c419e44d789ae184219ec33d067621ea2fec46f0cad17160b189968b87031453845b5889223fa0b2c165003e0d4c1f745af82022944033c0670805168e026893e8a1b0c1404b850c8b3b00b402180608ab30274286455184861d5a005c44105fa24ec005814a853f083414f450d86720cec4a1815689af0ce419d80f90c16025c51b447d89be167a237c55d08dd11de188833b0c16137c2e1446f8c16029c32e412980a60acc094446b827e1afa056c3ab01590c96174832488d308e42be442b803e03b4078807f15a90efe01a8202862f070c10c4295924227a2004c0090ab1002e004800a80d700240354201801211aa0eec009077d074e004850c835700242154169801216d20b2c0090aa1058e004847c811b00242d1405f801211ba00fc01f0013188400481648037138c04e820115bd005e4b488ed11a1004617382948013086c0088643001218542be801a8013004400b8009063a246c17e824c80130044304821b001218cc02f86428013004412486330c8605a4004893b0356077200bc65b014e1822008c6090c4e0c5c00882f512350046304821b08ee11a4008801709ae18ac046863f061202840b185af012e074a0d5c4e30355163609187d88ab314342ac45818a8e068a2acc44508fa23d22abc4970bd5153e016837f153114de2e68a3e8a1f0ba427844e5889a1392278c239130910ae15e842a89cb042c46e42478586091a23dc02913810446189811088e30af45204267825a099a0adc48502b510e626889ba88570c6428743bf85f617f21dbc2c908550c7e04b8a1d11f10c0e03a82e5860a1872169c2e914b50b4606f808a852f0c141694195886a10c437788830e761a2417287410622065436580df148a022c1688730832b0b943a08311052e065439e42e5852e1cf434484310e76220c21a86ef05ca157c3658731060a02bc4eb88eb0e5216ac18742e58abe037c398808b060a0b4638e82e9151d0a5e14b873105a2157c3a04297852e) (ReplayFast.packedGroup 6 0x23ac47285550eca06440ab85c70ee2024c284854d12b60f842d4849f0a36130c0d143f3834e06141f943f78b061bd21f9c76b0e8a10c43b3869f060a0ba41dc43b5879a03e421884530bae176447585c90aca0ed447c41af8862290a0d3c761034e1b442af82c70ee206bc189c5d708b106be47589690eca0c4c0d7433f87fa0cfa0d3c6d1034e1d9c09086f4834f252c2fd821d034d0f8e080894087a728744b443bf88621daa0dec19d112206f21dac3b50c19006600c875e876719041c643af891e115a06cc3d301b226821cdc43505d60ee21c6c7150ebe2894360437f8a2a299a1a7c6fd0f1a12a43c8434d860a229a004c44d125a149c274857300110596221816482e30c140b8434982062aca12bc04d022506360c6842c833710ec0cd40d384ae034c4f541838622040428e85f3030509f612782a304f90d1e175891882e30bac0b840e182f6224409d40d181a2038400f434589c208bc27e433989be28120bac175003d0aa619c82a90d890ce636382af0da50cd616d81c914d105c655682af02e10cbe11c82430cc90c9e255893704250bd652886bc859f0b3c2ae86ea859f1bb4053866a857b15f449d4111802a2a8408940fb8616147407d841913e503ee4ea80fb02210a4615882e706450a2e174843309e109b6167852484ab151c0da41e9839209620ecc59901e1044628e84048027004c08881bb009625ec54b410d8622258a073c52f06320bec15e81d904a2095419c842512de017c08681ab092a039c00f826d039207a2090c2eb086a0c1422a821f02421faa135c235159d09a617482e70d1d096e11a816d110d096618c89728463184c2e68018842f290c3b84201873a1324171412182420c9a04ec097013907de23c834e83df112430f40d785fa035a0f4c269042d0786018807683b70dfc2ce41d9863208020e6c43107c5071e175870a82ef0aac0bb41c5847e29220d1c349068e117a0c8c76508e21d820c6c1c5038e0e720bbc2eb155505a61cd81cc81db14fc20940a38a7e1042018c1690146159c018408984ba0eba018c169014613b40188169079e028c18a81c305ea252c48f85fb0a8a0fcc4d080890b3203b2018c16901460c5412281c30062157c31a88a90d8102f61a2869a813b027435040a383460f3c32880a312a606342978177133210340ec80a50caa10841a68173071d028e01881690abe068c32884ef032202f4051419186c612f40c841d982d2157c01880a2834700c40b4855f0c6a068c0cac1f708b1028e42781a3014606520dcc6a7155a19e20d1ca430d41065630586b6832314ac25a416b889a05aa06bc0d70af905ce016802907dd046601f804313c102f653d843903a501f64df840c806305a42af82f50062070c2768245062a12b456880bd008e25dc4918049008a0604209807d03d102f612281c305ea279c46d4031814a00c2041c1190fb100c632881690c7e157c05e84ef0062252c21c8173059608c402d805d031a020c1eb87cd020a06442a1853d04b618ca0c8c19500a206744db8a7b091e0e0c20784210852188422b80750bba15e4311417382d2157c01880bd05ea0cd4458819509e612645658043082614f429f81b8806305a42af84ef129610e405e865105ea0cd40c681950152068c2c08add0062095431940bd8ca205a419981730322016c02e894b0106041409a8499017a07620c8c173046206340b4832f0666157c17a813b032a0a4456e81db042e0efa0b9c1690666194417a845103c214bc1d981731112254c0bb8041005200ac4cc854903220a2c1e3846d08c209ac25f417382d2157c17a8651066607841d984ef0a5e0cbc22883f7134a096401f817315960e0c0f7838d096a13441e343b383c214bc0b4832f066619442af845109de06541d9895302ee26644c4838f021a043c01c8083078d0ece12c82910c6610e41e341e182d2157c22884d3116213bc279849903c2076c0ef8acb0086132c1e38a8d081e108421483b28997104c24b850d0872132c2de842913c112660b4855f09de19442288383082614e429e852b0a420f1c1c4843909a21262269c18d02d20ccc328855f08a206541488add0a7a07840ef83c7070e0e04546851f081a108431b44bf82f2145a232c54908ca11b426044ad8bee22d4256891f058214fc4a88a92832b065422b82210bae27fc39143df904221cc1ef886489232a7442f446788661b920f6c53d071d067e3f3819f0fe9079e0f6849103cd10960c4810f07ed097612e82e2869f007c2be8072840f071421241d985ea076c4e2417792a6129c540899882d328d410381d904aa24b40b481770a26194425f834f12950d460fb8456840f0d4410386ae86a3134c23384510c7e076432884d30ac6123c226864304aa02941a880f5012e15c2269c2070d5e081c31f88610793115c2eb88eb12c21d9a103c207146909be128852f06320af431689b904de2a8c4b54207840e076418e8907089a0954496852702d2114426982c914fa0f22269c17703860be44a584d303de238c044821b0412020c2b9899d150e0a8419586578d1a16c232ac10f021a020a186c22d0cf9081e51a8527089a252c0ec82550c7e081c43e8651014a0d4407a830c86a3108c50c8413082229841b28363010613440448351151915ce1e7840d009a23fa103c63f040e119c43087d288cf)) (q (ReplayFast.packedGroup 6 0x10d406e408b816a022c52281030abe1c52081c0a7011602d4522867680d701ac47d801e81c3248c108408b81161d6404580b50abe10c407340cd85de0332045c10301c202d42af808a82071ae4070c1030ca210c409b80b50596035407080770b6e044c4a540e190be03841318261039904de05a855f01aa1a9407587828227277449380810b09040e05a855f0206288c081843101d61c52070c0e11081040e06a86a505da19dc066c431019a08c422a40b582261d3c081843302261abc22b85dd0af21cc403d82330169040e08981030f31044e0a98137022610cc06a812508ae178c2d98a27055e1c720a9c0d502261d1a09bc11302061d52089c28b02060ba452d86b4820704dc3a784590bae085c09b8103041616fc475809714da054c07a865d0f15040e10585d711d6025c0a980f5022617742bc82170206111c11d80b500ea0c6c1618529159a0a6210bc20b026e029c3d3420b8d5e04de09b820b0b562a2409b420b860a0354092890a826f04dc34b410d821a1f4a09bc2d301aa040c51a86a5026e01dc23a850f0b56082c31a413784b2037c22384750b5608e4475801111a61aac07a82c301a614a418d813705360a64020821684b318d4287421f860e087a10bc08705b2053a081c259042e1abc511874e81a7040c06942598e0a085e10b858308d21a5a10bc0d5042e19bc56d86f0842f0ba41828475047216ac4b288eb14d621f2105c52301dd07b629481aa835f0d2c07941ab85862b6418c8349003d0646221842d073205920c2c6af027b09f4355412186de07b207fc2390989035612f80d501fd046e08d87a302021e2a08dc5d711d6234c0aa83090f15044e03b85d70bc623ac2d98a5106aa0c1423a8157012e1a4206ac013030a004c08d80d4821b10c43ac40d5821a035434b410d891e11542f185b301aa11d43578a430abe1b0206eca430d81035606a86f301aa123c22a85d700260b242c1810d01ba01dc089825102420c644e787508243094418a89cf0ebd044e22a85d711d62944047874c81bb043406a848f08aa175c00982c901ba1d2c248875e821b160c06a855f0e9d0356086848f08aa178c2d98297144617642bd85d711d6004c16480d500ee1c1452883150dfa09444e7838c821b123c22a85e30b660a5c51180fb8abe1c12073ca430ebd0356511848f0026035406ec52f0c590366183839a81ab161c37e40d194d61aaa05cc25110b607a406840ab8f2227543df40138026097c07f89090026078404980ab08ce115c2eb88eb14a21b7a055c25f01fe004c27681e1012617ec0c880ab07c61b6a055c66b0b061b0a049c01304be03fc4848013006204540f080f91049023e22a85d711d60c444ad89f312560cfc54f401988621b9a009c94b0032004c4eb808f0d9e1b8c373823905d210c44c2408f8126004c00c882d01aa275c50d82fb011e097c07f845104b2072400f81890416158a047c08f12b21e2c1bf87908127097c07f80130032275c073808f12b21e2c287874a811f10c43f28759011e1e4200cc019012601dc12f80ff062a0c4c16388eb14a21b7c128855f139e1bb2049c0190026157c52f86e7035e1bb200cc013003201dc09e809307ba063c1ec807508b2175c2ee88eb0af225a41a7874b0d5608ec05c409381f2024c21884590bae23ac54f855f0f7d024e07c825f01fe0c5417d810d08aa25642eb85c9012609442af896f0f7e06ac48680ab15c5024e1da87908033004c12f80ff0abe297c0738019086218d4045c0a70f7d00664ac8a430f29004e00c80130dc61b0c23486ce8033022c009801901261c1438882f10de5024e00984350242024c3d3851512b21e2c10584710096036408940198622006406e870505e21c4206ec435024204343d1408b81f6022c06e883b02420c1431784750e2a1bf42d5852308e1022e009809301161e9a07dc01304be03fc18881f50e0a1bcc41d862f08ea1bf42d5831904a20ae2009c55f00261bb40c88a42802709bc009875f062200663ad86f3086a258a009c01300321c5421a845512b217643ca857b077e156200cc7150a6e0062009c26f058e0ecc07d833d0ab2004c2bd80c50a32085c4c980f90e2103ee17984350c3603ec37e42f386220bca1dfc0c5042d0ece188848f05e7258c03b426f87661d7c12f80ff062a0b1c17983bf04a209bc4e78a730bae14543098758877f1bcc3a5843512b10ece1d9825f01fe0c5416382f3077e0944137833d139e29cc2bd85d70a2a184c3878a250d710efe5218435076f0f4c37e426f8a5e094416382f30a2612244a7826e86ff0c14218861312c6178c314874885e302bc476847483fb24a40fe84b10825004e12882f30025094e4af8ad2846b08fc11a869284632aa42ec421785e210d40a141a783ae069c27a84f71191069e46684f91195068e46083ff1069064621a86c2823722044a540198f7e006438a40ff832a01a206ec6cf02421bca049c74f0dc61e7411887048117113429380ef0be20f3c1bf8573081a24f44a38a2c80d31d840d38069011607d43b8408b8dea2414217821680d3157c0454001800201a2045c1a705920fcc17c80310116039428a83b70b8e094c09a811b1201022e045876707ee1a7a045c3f303c20be40d380dd011618c43b3869f0ed60efc3b48305079a114c3f585d70bb203d408080fd01fe) (ReplayFast.packedGroup 6 0x1e4c00c87c4818f004c04a806905ee298c0a382bf0e7e031c223892713ba02042fc81ab019e14f403587ad097221b2063c0130eba1cfc0b684d91586223a05cc0130d7d0256009808b15b61afa03dc07b099e10dc0d840698172283c03487610172158406380b900d2032c04a80c70172283c034877913162ae204aca0f127601d43bc809504561872065c0b90aba283c0348782818f02e450780690d4902e603480ab016f004c23540ab80261e0204cc013027d024e06f85d10586034c26b813480d301a417380930d3e02640a887708133004c049855d0edd024e049806905ce2ae2049c06905ce024c2ae86c109c2282c30385b301ce1a22049c01315721afa034c0930ac2004c05585fb00d21afc3b780990eb902ae04985610026024c52280690f6e1afc3b787bd086e13841178311012a0f34505834509f617fc30185650af216841d080b303fe06a439f409380d2024c2fd821d0492152c05284ef09be207404b854b09de1a7426f8a08812701a435787670f32025411780931272285c26c82490bce1d3c267881a81271e64198879c811f271c54a408b80261e92034c0690abe004c2b087c480d3004c3d280318aba1e9a00cc2a5032d004e034801901aa004c16280b6803300640fa8030803300640744031803200c437c401981260064045808f086a11542ec857b038210d422a85d711ca19ac36f8a2313aa0784367408f8126006401883b70d85022e0498019017203aa00cc0690116070c0558a3f0bae0064047810d015628fc2eb88e5003227540c280d90f150066055810d147e175c475801914a21e52055c0c701d5024e05b8093015610d422a85d90af6070416080690cd6288c48f86ce8173006432786ec815702ac05b809300621b0c4a582c101961bbc089817d0171032e160891f00d1024e04980b6818f00c42378676816f006451a40ab8062006424780b708aa175c2ec88e50af6032c0638aad0155032e01880cd016e1bf43878031091e11542eb88e513aa043406540b78062123c22a85d90af602dc0e080ff0062123c06684550bb215ec05b8aad05de024c07d821f055e1cea07dc031091e11542ec857b016e2ab43ce40b780621c3c018848f019a02dc22a80cb8bb615fc2ec857b01fe19dc06581290ddd02de018848f01f60b9c10f82af016d03ee045803100d2298c38240cd803203ac06687be81d700c407d40c783c20434018843508aa17642bd81c1112a2ab40638a230d9902de01886ee811f0c54047409380d2298c04540318062029c0754031816e00c404986a481d702dc018809301d300643c140b7806202dc15882e70cae289a05cc2b3107902de23b80b701720064074879507a600c2074c2f7003200c44a584470126047403482c101d2078403b875f084a1d040e6855b0566014c0b687dc81d300c400c84590bb615fc07c81270e8102e600c87a6811f09144a24031811e029c018408f80321bb41198031014e023c219808b05fa006430b8a4502a60c0c3cd408f81d61f4c086808b00d200642f6809708ae0c242b885d7011e0e4c3cd878f048a172a047c5bf046216a2018c66b016e01a4045810d0ace00c41f880b9021a02dc31a808e8063043435780b7060e046c018884f027a022c17e815300fe03a403481ab0a3227ca08dc63505ce1a24157821e821b078404540ff8d862ab437340fb80321c5205cc6ab07b21a9205bc0190d8101a605b80a700d102de05b80190ee102de1058069832a1a7a018c2d10115006e17e857d11c1006622c801b003200c406a81e10bae23ac528801301aa0c74483806901a100c600d801901aa0c74483801300d2157c0fc84570062046a034c2f9057607a405c825110f2216c0ba4019803202dc03486590d4902de05b80fa801324b427389490732002207dc01900d2157c4c58a5b044902de2fd8069060a0064352877b086617b2034c0190abe1de200dc0690032006a034c0190abe01a4049877880d300642af821700d207e43714069803201a4110855f01fd006605b864f016e03ec15882e700320fb451381170e2216c407a85cf01de0eba07dc01901f502de00c80b705ce296c43e814e81ff0d4434e40b78032157c38286530d5e1b8c22b85ed012e176418485710af61e2c07a85c31129006600c80ff011602dc173810d14b619aa086c2e705620fb408b860900ed03fe2fd80b705ce296c427814e8033006401880b701fe0b4c08640ff811619ac34b863501fd006600c807681ff0ac407f4019816e058c04582e707da0c14197801912c9058e2fd80b70f62053e22b85e30b660b9c18283b906521a2205bc0b7029e1134293894b079e25242b9839902c617141d48930829f157c03b814f0d5e0c7c371414f8abe02dc222808b01be0bf40fc80e9029e1abc03f83c908ae175c47581ed06a902de2af82590062022c3f286af08ae17742bc86e3012e02dc39842598abe01dc12c879d076a1b8a12cc94b046717ec045423187f60ef20fcc1f90fca0b44329422581aa1a9210bc08b01aa1b62105ca1d12c107364c3817b029d054e2228ad68293261c0bd8148826f210419d882082271bcc37c816d0ddd040e20e83ba81cf0b9c112887e8037006c03440b9857602e2049c11d012503762f480f0816b137c14a408b8116157c05a408b8116037421a80e681bb02d42af808b1446)))) (q (q (q (ReplayFast.packedGroup 6 0x2c42ba857711d615ec1368a5681bf068c45d401b819a04bc09885d1004e004400d807707862a64076401b819a04c42e88027003604bc0088aa100ee018c06dc38301d9036606c868304521a7206cc241045e1c7a066c2c30172033406c80510ec5033612080cc81b3036416580da81b302e406682a101ab2a2c1a040d186e20cda061c4b90185031e1bc80c280af015c06140b786ee030a055c375018502861b980c2810f0c840434095894a0352049c48b01d1022e15a82b105561c92035c2a9021a1b22024c4410ba200a448140098aba061403583c70abe061405c80490486113400480c68093061405c80b70abe02ac1218049012e0342024c3c715a202dc04a895f01e2157c05c81850156090c063892d0412111c26d814b01420b640228049012603b4045885281a320441e380cf8bf60932063c0b9014a025c4088ac9049102560c280b9016e157c04a80ab818e296c05c408b81be0342035c0b701560b9c073808b00d6289c08b85ad01ea15ec077811e811702dc055855f011603ac06680cf02e2139406c40b78aba02da067c0cf024a033203ec8ff079e01f20c2c55f011505f61e7857311fe04140c841798a420f520baca7f03d505b6343868b0cf62844341416b840210b20b2c4df0d15015602a80c282c71cbc4ef873282a7137c27186a082a304ec0418012827f0d8406140d58702255202cc0590185034606882a301a9034e32280c3818615843cb86b305a61d4c061855d0d66054438480d30bf604fa0a8cac10d65051e183830f0b56239415883ed0a9a051c08b40d381a6054411f80a70bca1a542fd81cb0e11034e3d480d30d650546342815101a61cd20a8c68502a21794175871b0bf61c220a7c243037d051e07a85190b6a01da09fc0d30f5504f6156877281a7030c4ef855d0f5d006e507801a81970c7422540c78196034c17580c681970b9c17780ca80e301c41714129864e0db2093c9af0e6d049604582b5047e022c0df80b88133049404c80aa824b2b6c045411f955a036206fc2ab0562037a08dc8a1114a0ffc4174113917220cc45b410d8552260c36a410b85ae0b7a084c85f0b1a2092083c8210fb2047c4124103879e0f5c07840eb81d6022a07fc51d011903ee05c80c18abe029c06040eb847e0332074c38b005a0d6a009c013059d039e009871281bf004c3ba40db80261e2206cc0130f79035600986d681a7004c3bb40d180261b72067c0130dd50336009873e8197004c38140c780261bda061c0130f59030600987c48063004c3d286af014e00c2059c441120a01ca046c5530c02180c2b5856d02061002043c01100ee021c2ae807300f61a943608239060e280c192863905460f0c31e86aa810f004c35f807380f602543a78015002201dc06083c30c7a157403d80950ef20bb43d380730f2e1e2c188823b09be27ec04b824f016a17fc30182d50af215b40e883c106ee02ca040c0df131a0f3c1968a1702f2023416c8081010e04bc06181650a76184200ac0c10aba025400a40c180261e9404ac07b024a296a049c31d02d614d414f408d93ba04cc2f780810c1d021e22280df079e285c0b9863b0b6e04d4084808681130eb44ae407b80361584564401b802201dc2fd862500f6004403b86430036158a034c60f003e1614209813906ce0db200dc01100ee01a404481c30c4a0bf4226831d125a097432684111522183c00d82068113189417e852f021606ac211807f029901a6008807700d2149c31285fb0ac601ee046800d001e18541e24069814a004403b862505fa081c3078a190846052c0348a910bf60f1200dc1c305fa004403b831d125a257c4bb806f09ce078c106801b03ce091c26a8447011101ae00989da80d3036c06781f68023004400cca0f016d004604a85610022025400c85fb131615743bc86a502a21e0a00cc011003201a404a855d0ef61e0c508874680d3025400886a5060624ea008c0950ac2004200cc0950aba005603487a68023025400885fb002a157403d806b0031004600a801100d201ae182806b0b5623ac47289d501a1004604a80150aba1e9c3608243002101ee3d386c10ebe08dc008406b81b204f2008c0110f29006604a80150aba1e9c3c580190e6101a63cc89df0d5d011e18388df12d900560348095018e005450b82c301be04d407a8093088224e419a8319049a011c26e859e802b0254161844100d20fe400a85fb13ba01ec126806b12be14c409c810700de0302035c2c30aba032c03580cd05b6273203dc09507860052039c74f0476169200ac015078901ae16183190196083c10a84731246267c28b8549052604d409c80db00c500560638095058601a42ae844107f2034c19a80150ba2273406d80cf05b201ac42d8149049a01cc03780d508b610b41e5850307b614042a484b700f60c1c12180b480f71d3c3ce807b0f31035604884d90c72035418389d10d6901ce18c8073041e0854263844e802b025422080690586034c19a83190aba0fe400a824d008e11cc03683db0c4d0366173890a81ab0934341825b0d25034e046893b0c4a01fc007806a8183116c31580c10a0611941ed40cd93ba021c03180cf0275032e18c81890762216a063c095018e11042ae8149049a1d7c1358740818f0b0c046893b0bf6189403f800f00d60f1204ac0ab00260254063855f0e7e) (ReplayFast.packedGroup 6 0xcc08d40e1827600b454140c7872e0e6402f8367003d01f6081807c80c70f3c070810302e6046403140bf849a0c5c12540b7806e02fc481888c815b151c09c40ab86d609cc0078226808306440cc84f5118a010445f4093915e1fbc05b88ac80d31f6443680c710c9016e3ec80b710d1010e07d824d0496128c1e280b100ee0574014803d0351010605587fe807b070c0c384a7094202b43f4841f000a000c0858a768053008c1af806b01be00341e7817302ea016c0ae400d801a008c1af803d0051003601e800d0256008c1af80a10a860f7c29e812f020a01a4479802b102609c409b8196807b006c07d835700d6040c1d28a61011200b414e835b13ee024c021805b026a003400f803d00820024491811d0a2204f4059824d037a05ae34180870cf5047620f82dd14ea0864125816f043a075a02dc1030c1e10240c44043805a024c14e85488047008c0d0803f0086016c014c19f0141008e00d885f00360694014813500ba18f4015811d10d224a420588851082208443682610366008c2ca85a7109605ac43a41a580c60e0c43441a18206068408c899a8343052c2a7883f0342153c00d885c8343024c2a7886b005a006c0d081b30a9e04ac1c4899b0c7a0104411884904ee1cb20d0c3891505067e29e8412801b00140068062832f025c3514193907628020c4c06b122d06161758a46830719dc36081cb0d5d05ae13c82b6813305ac04c4087810e02620c0c5d3013104f609e809882c3058404c40f181e202620baca390131040608080988093012404c4147828e02620b7c175013102ce059809882c716d404c415d83e202620adc9d9013105364778098829729fc04c411b939a0262089c5d10131040e224809881c310f404c40df87860262069c45d0131032e22d80988117110404c406b887e0262027c0cb0131002e04c844105fa052c045804f001601ac1448099027a25ec03b83e90b2101ae04c813d01160bf407d81c301a601ac18c859901af15f406840d38132013c09e808b12f60bf403b800b03860fa408984b1051a064a045c099027a004c04c813d01f6002c0c482cd0082012c084404f81320bf4220814b0132002c09e808b0006013c025810312e1022e04c82bd0016003c1eb80bb0116064c297809908921042045c099089212c4259841680170264045800b01f604f4035885e819b03e403b408b813204f407d800b059901ae045806a80db157404c404581320bf44f6403b82c61a0a005c09905fa1104005814a804b0e3c069400b8132067c04c813d019a25e401d81c30632002c101802507ca0df40c1897b008a086425089bc804b02642a1847b07ba02ec09e81cf13b2095c0d48add10ca210401289248017026418c82fd0386110406b854907ce116c2fd814d001610b4036821881af0c6414782e2819b026401d82fd027a0a6c29e819707ba004c06880d7021201940c281df039e0e2443280cd1081034649d8098819b009424280d10b7615a40b7815b05661f1a01dc0990aba0c6409e82fd038611040d0819705c6166414083dd04fe16d403b814d0856038401d85450a8e09d40e781f3019a21d443281a501bd03860e181df01c2060206fc54704aa2104012848502de164c2cb88e90b72057406887e7018e228a066c03b04ea07cc03281850086077c1d180cd10da037c08d8483004a12740ae859b01a1069624d886c8343026409e82fd032e17ec0e182fd05020c64171827f078a026409e82a1013216d403b8aa7002616440ed83dd01f2088c0d8419f810a24ea05cc547034a06440cf81b7034202ac44e4099813202e20dfc0050006009c2e240c1925206d204cc0c1013106c642f853f0a8e151443a88271052126c27f847f0a16075207dc56101f5048e42f8123104905ae1eb8970803b084c00e84810e421c7c3918a110e2d021e5078086827b283c03d412789de054c438407180e205aa045c08b0279014e3e8885900a6049a0d5c30d0d05036611f80d883531f6443280ab10d106460c888ac80fb14f403e41a385ce0d32096c9370b8226ac4e585d481e3112407883cf025a028a038c071085906663fe88bd0156230a064c2b50191065e0e18319121207620cac3a5050906463f780ab1155061618c81c310dd060e224880082e315042c8413d80d604f439582a70e4d04f64c1813c82b30904121873082a3047c0f58369024904c600d802715050046008807682530f342d741258486036208fc2410476090c38c410d827e1fe2080c4491291019e1e68101027e019c0ac40ff827e03fa078c449087a0f3c47783ef0926151429c8151033203c2066c0cd118d03c61ac83eb02e60542064c059019102d606180b481df093c0c140eb8706104a066c837119d006e165801b019a178409780e980ee039e29f859081b70be429640d58b2201da050c0a110d90336161812f019a03b44948043001204c40f784490036274c4d1836d110a28a413d8461082a0f1454689150fe2133440980d50252086c04b86af14061b0206ac24b003a120404b867c816304fc43440a190d20284432401b81b601dc00d80b10cee1abc175830505421a2411f83230b5623ac52882c30d5502c606683c300360a8402880d501ce02c439780970482263c161878481cf0a8400d80d504860bac54d40d58e0a035437740db825e036a058c079012e)) (q (ReplayFast.packedGroup 6 0x10c26f847d0a0e17d407a82a10012198a001c0430bca1a5a000c00101be000c42f400d82ce141c173869a80031b0400080df001a163423e400181be010c00086bb0d7a008401a8091027e04a4356812d10d100d635e813f079a0c8400d80670d5a055c2c4858b0af615ac20084030a3203d407c86ed00220d0c0dc4021814a054c277809d103d000606580430d7a01ac09f8aa509be180c2b683bb07220004277842d01562312000c6bd09be04fc0218aa50c0615b41dd83950836011c2ff832100360e7c01a82eb02be0bac55286070b6617fc2bd809b030a179423e8145028603f40108000806b1af426f813f00862a94301856d077610741c886010ad60c8400d806b0092004c0088035011a100c33980030a3203d418c8299069200f2024c6bd00862a94302858f015d011e09f8aa509be180c2b683c0808703ec357404180da1b0201fc321030500f60658504806b0c2c07f402d811625fa015c08b0291001e0df8006804f022c0ee402381f602ca00dc311060a1ac200ac0f500290026011813880070024001801b004e00b4030803f005303b407440278a8e000c05040098006151c02d40038012151c032800300d1003e09280268007003c0048065139609cc1e2836b08c2000c1ad8013019606540834009801e01dc0368273078a11b40048046804f03640d5400f8a8e14fc01482c901a603ec1af810502060f14007817d005601a41d28a61004e04cc2ef80f2805702cc34440298a7e0d7c082854700d20f14069835f020a0eb41d28013004e040c2088163016e041a013c103080e0582007c103023200241e24007800e009c024400981be03ec014800f001200ac01a803d0082004c021806d09be1ac433c82eb01921aec03e810c8087003c01a8029008206043ff404180b2004a01ec0570052002408680570482002401480350a7a057407d810b091613043f7824b007a093201ac00f0026030c01480590ff500ae07d8029001200ac01283ab075a00d40a580410496093406d800a808300d40148009005600941d683ab01f6024c0a8816f046900d60148009005600941d283ad075603ec035804106a6063c04981510c4207ac11a402b81f600a4007800900d614f40c0806d005601f403b8041006a129c02180d91062064408a81bb075a0e941ec86210359010e109804f0122094c4188159047e1aa419c86b08083092c12684bb001500ae07d80cf005500d60c08034805706040148009005600d6260848709160102015c4a70172129c0a581ac8053003c06f8064801f037c007800900521d0c0158025091a26a426080b900860092014c00f005200ae55380e5083d00a60078009005200d40158025091a26a42608043042500d6004800f03020094015c02b003600d4541402981f6092c06c8854801f0024007802900ee037c058404f84260c6410882e10392244c04f400f801e037c00481a901be122c26084a703f5003e004800f009e0eb4012404f801e00d406f8130801f037c004800f006a006c07080a0801f037c01283ab001e06d407d824b040a00941d58264801f009407d809303d6054411a400981be013c00780090fe201a2027c00f126e013c2f081b4809f0024085400d80ca018c006400f8012025444d400986fa003c1d289a3000626ac080835b0012248a007c54f126e003c0da403986660932007c3a5001e052c24b803902fe10e402f84af020203ec4e586190436153c49b824b017e013c17f80cb074a0a140998107016a1bb2007c3ab034e003c23189ab09560024275400f9346000c00789ab02060d6c0638948806f0ac40d140358256008a00ac015004604e40998035006e030c2ab805100ee21b42a0837d0b2101460118139058602b406080ec806b008c09c803500a2017406f80f080bb008c09c82c300ee01740da892901cd014603680230266038c09c82c9138617ac4f2892304c900d6011813905860b240998051020602b40768929036a05ec01a813d01e60f5c0514051804604e4164813300ee0044288805080bb0e040b840518a7e164449783e908c217ac1114037804604e42a38068802b01b401180fb027200dc06f82c900760c1400a812e806f014403b83c5004604cc09c810301f602b405182c900d20f5c1e785df006e03cc17e807302d501460118139008f0fe407d82a105860b243fb814f0111008e011805d008e0e1429e80eb01a9011e01180df01de146400d80fb023a011c0458011003204f42978149049a07f40ce404780da006c09a80c500a203ec09b824100f2011c09d89df0e0d04ee120813b047a0cac157871503261bf437c83d112121bd209dc5ab11ca153438a40478dfe1c340e3804680f301e43cc87b9149e293203cc07911ae050209bc6770d5e17f4360411d80da03ec01d8305023a04be344812f014e1ce2097c5510ddd047607d8019002b005409e816c81df008c075807707061642011c0ef06be008c2f040ef878a00a403b80ef0a7a1642077c3c5005201dc2c8801b026a0f1401480d3019602841d2842d032a281a044c6bd0d021a2c33f816501dd00de035803701120e9408d81ae81cb039416483f50712240202dc05b10d903961fa80e505920382086c10d00ed046623685a302f1042e08580958232151c0d48937012a2b7208cc02900c9042e050806906be041601180648067) (ReplayFast.packedGroup 4 0x140dd8ad1050e009c1b18407085a00ac01c800900390056065800100221364026836f01160f141c08023002601b407d80830a9202ec4bd8363080e10b40378009002a00bc12680a8802b0004011801f074e05a40e9802c8023000401180df0026000402a802300ca1f62001c001012e029c07d806d0f4e000432588f0800303ec35780010026000c00c807b010e1a5a001c677000616ac4ff80408007000c0c2400180221ae400086ab00da1b0400a867707b21a941738146802b01b43608689056a0d1a000c0110d72000435a8301002a192433b843b033605dc35285ab0b5a1454475857b028603140a682f4802b03dc03686c10556004435c83f1022e01dc1738a5f0d49004600889570af616b40e28688802319dc03686c100021ad40938a1108fa1a5c07b800b12121aaa006c9090015002626384ea800301b40008043007e000e11f86888003010c190801b00120034021800109761a6411c80030dda005c1ec86ac801b000400186ed00861a9c0068239045a1a6400586a0801b032c0218001052200dc2d5807711d625a40aa86ad01ea14bc47f40098002010c00489d70bca00440058153001a0ac405e401184d2051c34740098cd6000e0408010800300043608003001204f433540098d8200040048661002a11f2004c04305d6))) (q (q (ReplayFast.packedGroup 3 0x22c0118011000a0bf40688045010a02ec06b8009009601fc00983c500da03ec0878ac500160e3c09084b70c66147c0ac885503be07941118a530e5a00ec26e853311a1002e06580450176035c08780d100fe021417e808b078a01b407d8033070e1524204842d031a0e74231835d13ae002c04740098002012c03a806d01f60a842a3853f004a00240ae82670446056401d80970add0026065811514620a0c13f818b07ca01c2002c04d000a011405d80d6800b00040268011078a0dec01180150a8a0014004897b0222044a004c0010196008c045815b080e191c01640058002032c026808b078a0e04036802301f6) (ReplayFast.packedGroup 2 0x260400687cb00160004011800713c5003600080cb000a008c0088013078a03ec066841313c2026429e80dd05f6046c03a803105ca0002005c80b000100160008023000a001c21340058002008c008801301f60014004c00109b2047c1268052800b000401180fb000a0454006800f04962152002c0cb0002)) (q (ReplayFast.packedGroup 1 0x1400383830212032c00080230022004c00283c5070603ec005836501460f5c06b80088017033441240078006001401480010006008c00980050246) (ReplayFast.packedGroup 0 0x10006008c00883c50026)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15226 : (runProg 6 (evenMask 217) (s15226,get4 s15226 0) p15226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h15 h16 h39 h44 h56 h62 h64 h72 h79 h80 h84 h103 h104 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u61 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u128 := (R (R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80) u108 108)
  have good : Claims4 f s15226 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6886 u16 16) u80 80),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1172,(R (R Z2210 u44 44) u47 47),Z3883⟩,⟨⟨Z282,Z7501,Z282,Z282⟩,Z1390,(R u49 Z2526 49),(R (R Z4787 u72 72) u84 84)⟩,⟨(R u15 Z531 15),(R u29 Z1554 29),(R u113 Z2927 113),Z5141⟩,⟨(R Z933 u84 84),(R u104 Z1850 104),Z3451,(R (R Z5645 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1204,(R u109 Z2313 109),(R (R (R Z4306 u62 62) u84 84) u126 126)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z7598 u44 44) u108 108),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,Z1413,(R u113 Z2602 113),(R Z4825 u72 72)⟩,⟨Z568,Z1606,(R u124 Z3028 124),(R Z5331 u84 84)⟩,⟨Z995,Z1934,Z3540,Z5738⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u56 Z1220 56),(R u109 Z2359 109),(R (R Z4508 u62 62) u126 126)⟩,⟨⟨(R u65 Z447 65),(R (R Z7752 u44 44) u108 108),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u124 Z1446 124),(R (R Z2677 u84 84) u120 120),(R (R (R Z4903 u62 62) u72 72) u126 126)⟩,⟨(R (R Z693 u13 13) u16 16),(R u113 (R u65 Z1701 65) 113),(R u124 Z3087 124),(R (R (R Z5417 u62 62) u84 84) u126 126)⟩,⟨(R u29 Z1044 29),(R (R (R u39 Z2002 39) u40 40) u47 47),Z3682,(R (R Z5855 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z7438 u16 16) u80 80),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1321,(R u113 Z2506 113),(R Z4733 u72 72)⟩,⟨Z499,(R u93 Z1493 93),(R u56 Z2796 56),Z5003⟩,⟨(R u49 (R u1 Z850 1) 49),(R u39 Z1770 39),(R u128 (R u124 Z3309 124) 128),(R (R Z5519 u62 62) u126 126)⟩,⟨Z1134,(R Z2157 u44 44),Z3763,Z6806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6935 u16 16) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1184,Z2231,(R (R (R Z4042 u62 62) u72 72) u126 126)⟩,⟨⟨Z292,Z7516,Z292,Z292⟩,Z1395,(R u113 Z2550 113),(R (R (R (R Z4797 u62 62) u72 72) u84 84) u126 126)⟩,⟨Z547,(R u29 (R u15 Z1565 15) 29),Z2946,(R (R Z5155 u62 62) u126 126)⟩,⟨Z979,(R u104 Z1857 104),Z3462,Z5658⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7304 u16 16) u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u56 Z1208 56),(R u109 Z2319 109),Z4326⟩,⟨⟨Z354,Z7637,Z354,Z354⟩,Z1418,(R u113 Z2612 113),(R Z4838 u72 72)⟩,⟨(R (R Z591 u16 16) u44 44),(R (R Z1630 u16 16) u64 64),(R u124 Z3032 124),(R (R (R Z5350 u62 62) u84 84) u126 126)⟩,⟨Z999,Z1957,Z3591,(R (R Z5759 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7414 u16 16) u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1251 u72 72) u120 120),(R u109 Z2409 109),Z4552⟩,⟨⟨Z472,(R (R Z7818 u44 44) u108 108),Z472,Z472⟩,(R u124 Z1455 124),(R u113 Z2726 113),(R Z4941 u84 84)⟩,⟨(R (R Z719 u77 77) u80 80),Z1730,(R u124 (R Z3102 u108 108) 124),Z5448⟩,⟨(R u93 Z1082 93),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),Z3716,(R (R Z6733 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1350,(R u113 Z2510 113),(R Z4744 u72 72)⟩,⟨Z503,(R u29 Z1502 29),Z2831,Z5042⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z1812 u103 103),Z3328,(R (R Z5557 u62 62) u126 126)⟩,⟨Z1143,Z2180,Z3823,Z6812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7070 u16 16) u80 80),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1196,(R Z2238 u108 108),(R (R Z4115 u62 62) u126 126)⟩,⟨⟨Z300,(R (R Z7550 u44 44) u108 108),Z300,Z300⟩,Z1404,(R u113 Z2555 113),(R Z4801 u72 72)⟩,⟨(R Z559 u79 79),(R u29 (R u15 Z1569 15) 29),(R u124 Z2986 124),(R (R Z5181 u62 62) u126 126)⟩,⟨(R Z985 u84 84),Z1871,Z3467,(R (R Z5691 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7336 u44 44) u108 108),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1212,(R u45 Z2330 45),(R (R Z4413 u62 62) u126 126)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z7668 u44 44) u108 108),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1425,(R u113 Z2616 113),(R Z4858 u72 72)⟩,⟨Z605,Z1643,Z3038,(R (R (R Z5371 u62 62) u84 84) u126 126)⟩,⟨Z1003,Z1968,Z3618,(R (R Z5800 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,(R (R Z7421 u16 16) u80 80),Z141,Z141⟩,(R u93 Z1281 93),Z2435,(R (R Z4686 u62 62) u126 126)⟩,⟨Z488,(R u29 Z1470 29),Z2770,(R (R Z4977 u62 62) u126 126)⟩,⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z1751,(R (R (R Z3235 u47 47) u61 61) u64 64),Z5463⟩,⟨Z1105,(R u109 Z2115 109),Z3735,(R (R Z6781 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1357,(R u113 Z2514 113),(R Z4755 u72 72)⟩,⟨Z509,(R u29 Z1508 29),(R (R Z2838 u103 103) u120 120),Z5089⟩,⟨Z907,Z1818,Z3339,(R (R Z5586 u62 62) u126 126)⟩,⟨Z1147,(R Z2185 u108 108),Z3843,Z6823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7080 u16 16) u80 80),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1200,(R u45 Z2298 45),(R (R Z4184 u62 62) u126 126)⟩,⟨⟨(R u39 Z310 39),Z7572,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1409,Z2574,(R Z4812 u72 72)⟩,⟨(R Z563 u79 79),(R u93 Z1590 93),Z2999,(R Z5316 u84 84)⟩,⟨Z991,(R u109 Z1906 109),Z3496,(R (R Z5723 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7398 u16 16) u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u56 Z1216 56),(R u45 Z2336 45),Z4420⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z7716 u44 44) u108 108),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,Z1440,(R u56 Z2647 56),(R (R (R Z4887 u62 62) u72 72) u126 126)⟩,⟨(R (R Z616 u80 80) u108 108),(R u49 (R u1 Z1675 1) 49),(R u128 (R u124 Z3079 124) 128),(R Z5389 u84 84)⟩,⟨Z1007,(R u39 Z1996 39),Z3639,(R (R Z5816 u62 62) u126 126)⟩⟩,⟨⟨⟨Z161,(R (R Z7429 u16 16) u80 80),Z161,Z161⟩,(R u93 Z1293 93),(R (R (R (R (R Z2460 u16 16) u40 40) u44 44) u47 47) u64 64),(R (R Z4704 u62 62) u126 126)⟩,⟨Z495,(R u93 Z1485 93),(R (R Z2784 u120 120) u126 126),(R (R Z4989 u62 62) u126 126)⟩,⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z1761,(R u128 Z3246 128),(R (R Z5492 u62 62) u126 126)⟩,⟨Z1121,(R u109 Z2128 109),Z3759,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108)⟩⟩,⟨⟨⟨Z262,Z7489,Z262,Z262⟩,Z1369,(R u113 Z2518 113),(R Z4767 u72 72)⟩,⟨(R u15 Z519 15),(R u93 Z1531 93),(R u56 Z2853 56),(R (R Z5125 u62 62) u126 126)⟩,⟨Z929,Z1834,Z3395,(R (R Z5606 u62 62) u126 126)⟩,⟨Z1158,Z2189,Z3875,(R (R Z6849 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6932 u16 16) u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1173,(R (R Z2211 u44 44) u47 47),Z3884⟩,⟨⟨Z283,(R (R Z7505 u44 44) u108 108),Z283,Z283⟩,Z1392,(R u49 Z2531 49),(R (R Z4788 u72 72) u84 84)⟩,⟨Z541,(R u29 Z1555 29),(R u113 Z2933 113),Z5143⟩,⟨Z934,(R u104 Z1851 104),Z3452,(R (R Z5652 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7298 u16 16) u80 80),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u56 Z1205 56),(R u109 Z2314 109),(R (R (R Z4308 u62 62) u84 84) u126 126)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z7612 u44 44) u108 108),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1414,(R u113 Z2603 113),(R Z4831 u72 72)⟩,⟨Z573,(R Z1627 u16 16),(R u124 Z3029 124),(R Z5339 u84 84)⟩,⟨Z996,(R Z1948 u40 40),Z3543,(R (R Z5741 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7405 u16 16) u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u56 Z1221 56),(R u109 Z2360 109),(R (R Z4546 u62 62) u126 126)⟩,⟨⟨(R Z455 u77 77),(R (R Z7777 u44 44) u108 108),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u124 Z1449 124),(R u49 Z2693 49),(R (R Z4919 u62 62) u126 126)⟩,⟨(R (R Z694 u13 13) u16 16),(R u113 (R u65 Z1704 65) 113),(R u128 (R u124 Z3089 124) 128),Z5420⟩,⟨(R u93 Z1070 93),(R u104 Z2067 104),Z3684,(R (R Z5862 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z7444 u16 16) u80 80),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,Z1322,(R u113 Z2507 113),(R (R Z4735 u72 72) u84 84)⟩,⟨Z500,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u56 (R u39 Z2797 39) 56),(R (R Z5010 u62 62) u126 126)⟩,⟨(R u113 (R u65 Z866 65) 113),Z1799,(R u128 (R (R Z3314 u120 120) u126 126) 128),Z5527⟩,⟨Z1135,(R Z2159 u44 44),Z3764,Z6807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7053 u16 16) u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1187,Z2235,(R (R (R Z4043 u62 62) u72 72) u126 126)⟩,⟨⟨Z293,(R (R Z7532 u44 44) u108 108),Z293,Z293⟩,Z1400,(R u113 Z2551 113),(R (R Z4798 u72 72) u84 84)⟩,⟨Z548,(R u29 Z1566 29),(R (R Z2967 u60 60) u62 62),(R (R Z5163 u62 62) u126 126)⟩,⟨Z980,Z1860,Z3463,(R (R Z5661 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7305 u16 16) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1209,(R u109 Z2322 109),(R (R Z4362 u62 62) u126 126)⟩,⟨⟨Z356,(R (R Z7645 u44 44) u108 108),Z356,Z356⟩,Z1419,(R u113 Z2613 113),(R (R (R Z4847 u62 62) u72 72) u126 126)⟩,⟨Z593,(R (R Z1631 u16 16) u64 64),(R u124 Z3033 124),(R Z5352 u84 84)⟩,⟨Z1000,(R u104 Z1962 104),Z3614,Z5760⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1252 u72 72) u84 84) u120 120),(R u109 Z2411 109),(R (R Z4666 u62 62) u126 126)⟩,⟨⟨Z475,(R (R Z7819 u44 44) u108 108),Z475,Z475⟩,(R u124 Z1458 124),(R Z2731 u125 125),(R (R (R Z4950 u62 62) u84 84) u126 126)⟩,⟨(R (R Z720 u77 77) u80 80),Z1736,Z3211,(R (R Z5452 u62 62) u126 126)⟩,⟨(R u93 Z1083 93),Z2083,Z3719,(R (R Z6764 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7455 u16 16) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1354,(R u113 Z2511 113),(R (R (R Z4749 u62 62) u72 72) u126 126)⟩,⟨Z504,(R u29 Z1503 29),(R (R Z2834 u103 103) u120 120),(R (R Z5049 u62 62) u126 126)⟩,⟨Z883,(R Z1813 u103 103),Z3333,(R (R Z5570 u62 62) u126 126)⟩,⟨Z1144,Z2182,Z3826,Z6818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1197,(R Z2239 u108 108),Z4136⟩,⟨⟨(R u15 Z302 15),Z7567,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1406,(R u113 Z2556 113),(R Z4802 u72 72)⟩,⟨(R Z560 u79 79),(R u93 Z1580 93),(R u124 Z2987 124),(R (R Z5185 u62 62) u126 126)⟩,⟨(R Z986 u84 84),(R u45 (R u39 Z1873 39) 45),Z3488,(R (R Z5700 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7346 u44 44) u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1213,(R u45 Z2331 45),(R (R Z4414 u62 62) u126 126)⟩,⟨⟨(R Z376 u40 40),(R (R Z7669 u44 44) u108 108),(R Z376 u40 40),(R Z376 u40 40)⟩,Z1427,(R u113 Z2617 113),(R (R (R Z4866 u62 62) u72 72) u126 126)⟩,⟨(R (R Z613 u80 80) u108 108),(R u128 Z1650 128),Z3043,(R Z5372 u84 84)⟩,⟨Z1004,Z1975,Z3619,Z5801⟩⟩,⟨⟨⟨Z158,(R (R Z7423 u16 16) u80 80),Z158,Z158⟩,(R u93 Z1286 93),(R (R (R (R Z2457 u16 16) u40 40) u44 44) u47 47),(R (R Z4687 u62 62) u126 126)⟩,⟨Z489,(R u29 Z1474 29),Z2779,Z4979⟩,⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z1756,(R (R Z3237 u47 47) u61 61),(R (R Z5471 u62 62) u126 126)⟩,⟨Z1114,(R u109 Z2116 109),Z3738,(R (R Z6782 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R Z244 u77 77),(R Z244 u77 77)⟩,Z1359,(R u113 Z2515 113),(R Z4756 u72 72)⟩,⟨Z510,(R u93 Z1527 93),(R u56 Z2841 56),(R (R Z5100 u62 62) u126 126)⟩,⟨Z908,Z1821,Z3372,Z5587⟩,⟨Z1148,(R Z2186 u108 108),Z3861,Z6829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7113,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1201,(R u45 Z2299 45),Z4188⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z7578,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1410,(R u49 Z2577 49),(R Z4813 u72 72)⟩,⟨(R Z564 u79 79),(R u93 Z1592 93),Z3011,(R Z5317 u84 84)⟩,⟨Z992,(R u109 Z1917 109),Z3498,Z5724⟩⟩,⟨⟨⟨Z88,(R (R Z7399 u16 16) u80 80),Z88,Z88⟩,(R u56 Z1217 56),(R u45 Z2338 45),(R (R Z4462 u62 62) u126 126)⟩,⟨⟨(R u65 Z434 65),(R (R Z7734 u44 44) u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1442,(R Z2652 u60 60),(R Z4888 u72 72)⟩,⟨(R (R Z617 u80 80) u108 108),(R u49 (R u1 Z1678 1) 49),(R u124 Z3082 124),(R (R (R Z5401 u62 62) u84 84) u126 126)⟩,⟨Z1008,(R (R (R u39 Z1998 39) u40 40) u47 47),Z3641,(R (R Z5841 u62 62) u126 126)⟩⟩,⟨⟨⟨Z176,(R (R Z7430 u16 16) u80 80),Z176,Z176⟩,(R u93 Z1299 93),(R u128 (R u104 Z2469 104) 128),(R (R Z4730 u62 62) u126 126)⟩,⟨Z496,(R u93 Z1486 93),(R (R Z2786 u120 120) u126 126),Z4991⟩,⟨(R u49 (R u1 Z840 1) 49),Z1762,(R Z3263 u125 125),(R (R Z5497 u62 62) u126 126)⟩,⟨Z1122,Z2133,Z3760,(R (R Z6787 u16 16) u80 80)⟩⟩,⟨⟨⟨Z263,Z7490,Z263,Z263⟩,Z1370,(R u113 Z2519 113),(R (R Z4784 u72 72) u84 84)⟩,⟨Z522,(R u93 Z1532 93),(R (R u56 (R Z2864 u40 40) 56) u64 64),Z5127⟩,⟨(R Z930 u84 84),(R u104 Z1845 104),Z3397,(R (R Z5623 u62 62) u126 126)⟩,⟨Z1167,Z2204,Z3880,(R (R Z6863 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6933 u16 16) u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1181,(R (R Z2212 u44 44) u47 47),Z3885⟩,⟨⟨Z290,Z7506,Z290,Z290⟩,Z1393,(R u49 Z2532 49),(R (R Z4789 u72 72) u84 84)⟩,⟨Z542,(R u29 (R u15 Z1556 15) 29),(R u113 Z2939 113),(R (R Z5146 u62 62) u126 126)⟩,⟨Z936,Z1854,Z3455,Z5654⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1206,(R u109 Z2315 109),Z4314⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z7616 u44 44) u108 108),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,Z1415,(R u113 Z2604 113),(R (R (R Z4836 u62 62) u72 72) u126 126)⟩,⟨Z579,(R Z1628 u64 64),(R u124 Z3030 124),(R Z5340 u84 84)⟩,⟨Z997,(R u104 Z1951 104),Z3575,(R (R Z5745 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7411 u16 16) u80 80),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1229,(R u109 Z2362 109),(R (R Z4547 u62 62) u126 126)⟩,⟨⟨Z459,(R (R Z7778 u44 44) u108 108),Z459,Z459⟩,Z1451,(R u113 Z2708 113),(R Z4939 u84 84)⟩,⟨(R (R Z695 u13 13) u16 16),(R u113 (R u65 Z1705 65) 113),(R u128 (R u124 Z3091 124) 128),(R (R Z5429 u62 62) u126 126)⟩,⟨(R u93 Z1076 93),(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),Z3688,(R (R Z5868 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,Z1341,(R u113 Z2508 113),(R Z4736 u72 72)⟩,⟨Z501,Z1500,(R u39 Z2807 39),(R (R Z5027 u62 62) u126 126)⟩,⟨(R u113 (R u65 Z872 65) 113),Z1800,Z3317,(R (R Z5530 u62 62) u126 126)⟩,⟨Z1137,Z2171,Z3773,Z6808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7068 u16 16) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1193,(R Z2236 u108 108),(R (R (R Z4044 u62 62) u72 72) u126 126)⟩,⟨⟨(R Z294 u72 72),(R (R Z7546 u44 44) u108 108),(R Z294 u72 72),(R Z294 u72 72)⟩,Z1401,(R u113 Z2552 113),(R Z4799 u72 72)⟩,⟨Z554,(R u29 (R u15 Z1567 15) 29),(R u124 Z2975 124),Z5164⟩,⟨(R Z983 u84 84),(R u104 Z1863 104),Z3464,(R (R Z5670 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7313 u44 44) u108 108),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u56 Z1210 56),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z4364 u62 62) u126 126)⟩,⟨⟨Z359,(R (R Z7653 u44 44) u108 108),Z359,Z359⟩,Z1421,(R u113 Z2614 113),(R Z4848 u72 72)⟩,⟨Z594,(R (R Z1632 u16 16) u64 64),(R u124 Z3034 124),(R (R (R Z5361 u62 62) u84 84) u126 126)⟩,⟨Z1001,(R u104 Z1963 104),Z3615,(R (R Z5781 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7417 u16 16) u80 80),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1253 u72 72) u84 84) u120 120),(R u109 Z2420 109),(R (R Z4667 u62 62) u126 126)⟩,⟨⟨Z478,(R (R Z7823 u44 44) u108 108),Z478,Z478⟩,(R Z1460 u84 84),Z2734,Z4959⟩,⟨(R (R Z721 u77 77) u80 80),Z1749,(R (R (R Z3232 u47 47) u61 61) u64 64),Z5453⟩,⟨(R u93 Z1088 93),(R u45 Z2084 45),Z3722,(R (R Z6779 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1355,(R u113 Z2512 113),(R (R Z4752 u72 72) u84 84)⟩,⟨Z506,(R u29 Z1505 29),(R Z2835 u120 120),(R (R Z5056 u62 62) u126 126)⟩,⟨Z894,(R Z1814 u103 103),Z3335,(R (R Z5575 u62 62) u126 126)⟩,⟨Z1145,(R Z2183 u108 108),Z3829,Z6819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7077 u16 16) u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1198,(R Z2240 u108 108),(R (R Z4182 u62 62) u126 126)⟩,⟨⟨(R u15 Z308 15),Z7568,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1407,(R u113 Z2557 113),(R Z4803 u72 72)⟩,⟨(R Z561 u79 79),(R u93 Z1581 93),(R u124 Z2988 124),(R (R Z5192 u62 62) u126 126)⟩,⟨Z988,(R u45 (R u39 Z1886 39) 45),Z3493,(R (R Z5707 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7355 u44 44) u108 108),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u56 Z1214 56),(R u45 Z2333 45),(R (R Z4415 u62 62) u126 126)⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z7671 u44 44) u108 108),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,Z1430,Z2626,(R (R (R Z4874 u62 62) u72 72) u126 126)⟩,⟨(R (R Z614 u80 80) u108 108),(R Z1653 u80 80),Z3044,(R Z5373 u84 84)⟩,⟨Z1005,(R u39 Z1990 39),Z3620,(R (R Z5805 u62 62) u126 126)⟩⟩,⟨⟨⟨Z159,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),Z159,Z159⟩,(R u93 Z1287 93),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R Z4702 u62 62) u126 126)⟩,⟨Z491,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z2781 u120 120) u126 126),Z4980⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z1759,(R u128 Z3242 128),(R (R Z5479 u62 62) u126 126)⟩,⟨Z1116,(R u109 Z2121 109),Z3756,(R (R Z6783 u16 16) u80 80)⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z247,Z247⟩,Z1360,(R u113 Z2516 113),(R Z4761 u72 72)⟩,⟨Z512,(R u93 Z1528 93),(R u56 Z2844 56),(R (R Z5113 u62 62) u126 126)⟩,⟨Z926,Z1822,Z3392,Z5593⟩,⟨Z1154,Z2187,Z3866,(R (R Z6832 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7114,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1202,(R u45 Z2306 45),(R Z4254 u84 84)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z7579,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1411,(R u49 Z2579 49),(R Z4815 u72 72)⟩,⟨Z565,(R u93 Z1594 93),Z3018,(R (R (R Z5325 u62 62) u84 84) u126 126)⟩,⟨Z993,(R Z1920 u103 103),Z3528,(R (R Z5736 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7400 u16 16) u80 80),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1218,(R u109 Z2356 109),(R (R Z4464 u62 62) u126 126)⟩,⟨⟨(R u65 Z440 65),(R (R Z7749 u44 44) u108 108),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u124 Z1443 124),(R u124 Z2662 124),(R (R (R Z4892 u62 62) u72 72) u126 126)⟩,⟨Z671,(R u49 (R u1 Z1679 1) 49),(R u128 (R u124 Z3083 124) 128),(R (R (R Z5406 u62 62) u84 84) u126 126)⟩,⟨Z1009,(R (R (R u39 Z1999 39) u40 40) u47 47),Z3675,(R (R Z5845 u62 62) u126 126)⟩⟩,⟨⟨⟨Z182,(R (R Z7435 u16 16) u80 80),Z182,Z182⟩,Z1304,(R u128 (R u104 Z2475 104) 128),(R (R Z4731 u62 62) u126 126)⟩,⟨Z497,(R u93 Z1489 93),Z2787,Z4997⟩,⟨(R u49 (R u1 Z846 1) 49),Z1763,(R u128 (R u124 Z3296 124) 128),(R (R Z5501 u62 62) u126 126)⟩,⟨Z1124,Z2136,Z3761,Z6795⟩⟩,⟨⟨⟨Z270,(R (R Z7494 u44 44) u108 108),Z270,Z270⟩,Z1383,(R u113 Z2521 113),(R (R Z4785 u72 72) u84 84)⟩,⟨(R u15 Z525 15),(R u93 Z1534 93),(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R Z5136 u62 62) u126 126)⟩,⟨(R Z931 u84 84),Z1847,Z3433,Z5638⟩,⟨Z1169,Z2205,Z3881,(R (R Z6864 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6934 u16 16) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1183,Z2230,Z3886⟩,⟨⟨Z291,Z7507,Z291,Z291⟩,Z1394,(R u113 Z2549 113),(R (R Z4790 u72 72) u84 84)⟩,⟨Z546,(R u29 Z1557 29),(R Z2942 u125 125),Z5147⟩,⟨Z962,(R u104 Z1856 104),Z3460,Z5656⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7301 u16 16) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1207,(R u109 Z2318 109),Z4318⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z7633,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,Z1416,(R u113 Z2605 113),(R Z4837 u72 72)⟩,⟨(R (R Z590 u16 16) u44 44),(R (R Z1629 u16 16) u64 64),(R u124 Z3031 124),(R Z5341 u84 84)⟩,⟨Z998,(R u104 Z1954 104),Z3585,(R (R Z5752 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7412 u16 16) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1248 u72 72) u84 84),(R u109 Z2364 109),(R (R Z4548 u62 62) u126 126)⟩,⟨⟨Z471,(R (R Z7779 u44 44) u108 108),Z471,Z471⟩,(R u124 Z1452 124),(R u113 Z2719 113),(R Z4940 u84 84)⟩,⟨(R (R Z718 u77 77) u80 80),Z1729,(R u128 (R u124 Z3096 124) 128),(R (R Z5441 u62 62) u126 126)⟩,⟨(R u93 Z1077 93),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),Z3708,(R (R Z6716 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z7447 u16 16) u80 80),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,Z1347,(R u113 Z2509 113),(R Z4738 u72 72)⟩,⟨Z502,(R u29 Z1501 29),Z2828,(R (R Z5040 u62 62) u126 126)⟩,⟨(R u113 (R u65 Z875 65) 113),Z1811,Z3325,(R (R Z5540 u62 62) u126 126)⟩,⟨Z1142,Z2172,Z3794,(R (R Z6811 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7069 u16 16) u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1195,(R Z2237 u108 108),(R (R Z4114 u62 62) u126 126)⟩,⟨⟨(R Z296 u72 72),(R (R Z7547 u44 44) u108 108),(R Z296 u72 72),(R Z296 u72 72)⟩,Z1402,(R u113 Z2554 113),(R Z4800 u72 72)⟩,⟨Z558,(R u29 Z1568 29),(R u124 Z2976 124),(R (R Z5176 u62 62) u126 126)⟩,⟨(R Z984 u84 84),(R Z1868 u108 108),Z3465,Z5679⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7325 u44 44) u108 108),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u56 Z1211 56),Z2329,Z4378⟩,⟨⟨Z365,(R (R Z7667 u44 44) u108 108),Z365,Z365⟩,Z1424,(R u113 Z2615 113),(R (R (R Z4857 u62 62) u72 72) u126 126)⟩,⟨Z599,(R u128 Z1641 128),(R u124 Z3035 124),(R Z5364 u84 84)⟩,⟨Z1002,(R u104 Z1966 104),Z3617,(R (R Z5788 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7419 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1255 29),(R (R Z2433 u79 79) u103 103),(R (R Z4668 u62 62) u126 126)⟩,⟨⟨Z486,(R (R Z7830 u44 44) u108 108),Z486,Z486⟩,(R u29 Z1468 29),(R u56 Z2750 56),(R (R Z4964 u62 62) u126 126)⟩,⟨(R Z722 u77 77),Z1750,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z5462 u62 62) u126 126)⟩,⟨Z1095,(R u109 Z2110 109),Z3733,(R (R Z6780 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1356,(R u113 Z2513 113),(R Z4753 u72 72)⟩,⟨Z507,(R u29 Z1506 29),(R (R Z2837 u103 103) u120 120),(R (R (R Z5086 u62 62) u84 84) u126 126)⟩,⟨Z906,(R Z1817 u103 103),Z3337,(R (R Z5579 u62 62) u126 126)⟩,⟨Z1146,(R Z2184 u108 108),Z3830,(R (R Z6822 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7078 u16 16) u80 80),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1199,Z2241,(R (R Z4183 u62 62) u126 126)⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R Z7571 u44 44) u108 108),(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1408,(R u113 Z2558 113),(R (R (R Z4811 u62 62) u72 72) u126 126)⟩,⟨Z562,(R u93 Z1583 93),(R Z2997 u126 126),(R Z5313 u84 84)⟩,⟨Z990,(R u109 Z1905 109),Z3495,(R (R Z5715 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7380 u44 44) u108 108),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1215,(R u45 Z2334 45),(R (R Z4416 u62 62) u126 126)⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z7698 u44 44) u108 108),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,(R Z1437 u60 60),Z2628,(R Z4875 u72 72)⟩,⟨(R Z615 u108 108),(R u49 (R u1 Z1669 1) 49),Z3051,(R (R (R Z5388 u62 62) u84 84) u126 126)⟩,⟨Z1006,(R u39 Z1993 39),Z3632,(R (R Z5809 u62 62) u126 126)⟩⟩,⟨⟨⟨Z160,(R (R Z7428 u16 16) u80 80),Z160,Z160⟩,(R u93 Z1292 93),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R Z4703 u62 62) u126 126)⟩,⟨Z492,(R u93 Z1484 93),(R (R Z2782 u120 120) u126 126),Z4986⟩,⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z1760,(R u128 Z3244 128),Z5489⟩,⟨Z1118,(R u109 Z2122 109),Z3758,(R (R Z6784 u16 16) u80 80)⟩⟩,⟨⟨⟨Z261,(R (R Z7484 u16 16) u80 80),Z261,Z261⟩,Z1368,(R u113 Z2517 113),(R (R (R Z4766 u62 62) u72 72) u126 126)⟩,⟨(R u15 Z518 15),(R u93 Z1529 93),(R u56 Z2847 56),Z5122⟩,⟨Z927,Z1828,Z3393,Z5603⟩,⟨Z1155,(R Z2188 u108 108),Z3868,Z6833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7154 u44 44) u108 108),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1203,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R Z4270 u84 84)⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z7582,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,Z1412,(R u49 Z2586 49),(R (R (R Z4824 u62 62) u72 72) u126 126)⟩,⟨Z567,(R Z1604 u79 79),(R u124 Z3026 124),(R Z5329 u84 84)⟩,⟨Z994,Z1924,Z3536,Z5737⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7402 u16 16) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u56 Z1219 56),(R u109 Z2357 109),(R (R Z4506 u62 62) u126 126)⟩,⟨⟨(R u65 Z441 65),(R (R Z7750 u44 44) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1445,(R u124 Z2668 124),(R (R (R Z4896 u62 62) u72 72) u126 126)⟩,⟨(R (R Z692 u13 13) u16 16),(R u113 (R u65 Z1695 65) 113),(R u128 (R u124 Z3085 124) 128),(R (R (R Z5410 u62 62) u84 84) u126 126)⟩,⟨Z1042,(R (R (R u39 Z2001 39) u40 40) u47 47),Z3680,(R (R Z5852 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,Z1307,(R u49 Z2505 49),(R (R Z4732 u62 62) u126 126)⟩,⟨Z498,(R u93 Z1490 93),(R u56 (R u39 Z2795 39) 56),(R (R Z5000 u62 62) u126 126)⟩,⟨(R u49 (R u1 Z849 1) 49),Z1765,(R u128 (R u124 Z3297 124) 128),(R (R Z5508 u62 62) u126 126)⟩,⟨Z1133,Z2156,Z3762,(R (R Z6799 u44 44) u108 108)⟩⟩,⟨⟨⟨Z281,Z7495,Z281,Z281⟩,Z1389,(R u49 Z2524 49),(R (R Z4786 u72 72) u84 84)⟩,⟨(R u15 Z530 15),Z1553,(R u49 Z2895 49),Z5139⟩,⟨(R Z932 u84 84),Z1848,Z3434,(R (R Z5641 u62 62) u126 126)⟩,⟨Z1171,Z2209,Z3882,(R (R Z6865 u44 44) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15226 ok15226)
