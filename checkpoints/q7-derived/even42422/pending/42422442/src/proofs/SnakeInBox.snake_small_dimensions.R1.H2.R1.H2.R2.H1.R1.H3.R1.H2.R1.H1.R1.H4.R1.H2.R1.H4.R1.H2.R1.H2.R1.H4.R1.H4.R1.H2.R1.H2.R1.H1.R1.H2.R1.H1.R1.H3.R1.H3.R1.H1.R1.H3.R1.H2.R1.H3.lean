import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s28906 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878301994975412276) (lf 1098987168514834502) (lf 57349)) (node (lf 860199) (lf 7896125296833490157620) (lf 860199) (lf 860199)) (node (lf 119310502125765) (lf 8707529810309797806088) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407344877742) (lf 7305739397988488773654) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10268778631) (lf 711652309645639704) (lf 10268778631) (lf 10268778631)) (node (lf 925761) (lf 117661166649416) (lf 925761) (lf 925761)) (node (lf 16309215443) (lf 9002893888271801679880) (lf 16309215443) (lf 16309215443)) (node (lf 1720439936224313406) (lf 1107986671322202144) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 46732801122309) (lf 7379508364282998194206) (lf 46732801122309) (lf 46732801122309)) (node (lf 3825655861) (lf 1130504671069667342) (lf 3825655861) (lf 3825655861)) (node (lf 6510338127) (lf 8707908114877520871436) (lf 6510338127) (lf 6510338127)) (node (lf 3440961) (lf 882795692287361060) (lf 3440961) (lf 3440961))) (node (node (lf 119307280490633) (lf 11543363628) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575583) (lf 1130512370469748792) (lf 12953575583) (lf 12953575583)) (node (lf 7047274567) (lf 8781325800401094754324) (lf 7047274567) (lf 7047274567)) (node (lf 3252619) (lf 9076897053841562697766) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204363) (lf 900827140743299136) (lf 17181638736) (lf 1204363)) (node (lf 15772000427) (lf 8265042165009354391606) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 747672307484590088) (lf 15772262603) (lf 15772262603)) (node (lf 1153054011731837160) (lf 8781541974282720559126) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1207006484530044932) (lf 95667712540696) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 93091568025198314593337380) (lf 1080981565829988430) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748167) (lf 1107960283043332104) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178761) (lf 140750776483872) (lf 3178761) (lf 3178761))) (node (node (lf 47832447049751) (lf 105563719991326) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107974297) (lf 1130537656821645332) (lf 101717107974297) (lf 101717107974297)) (node (lf 1585320401457250336) (lf 140747018076174) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375433) (lf 1071946878650286116) (lf 3375433) (lf 3375433))) (node (node (lf 1302559) (lf 7896026214343152943150) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 1130537660042870852) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 828743700665794580) (lf 15503777959) (lf 15503777959)) (node (lf 878288798956634136) (lf 9076689898154307928120) (lf 878288798956634136) (lf 878288798956634136)))) (node (node (node (lf 13221568645) (lf 13423370312) (lf 1099005866923688040) (lf 13221568645)) (node (lf 846771849111306380) (lf 900825483825446976) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472097464516) (lf 738665111048454152) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 134706416615604) (lf 9076861016248450646038) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 43432789794827) (lf 105563317338136) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002839869819446395028) (lf 1130494775062216712) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441666201) (lf 1153002877862707212) (lf 119311441666201) (lf 119311441666201)) (node (lf 3211543) (lf 1099005860212703264) (lf 3211543) (lf 3211543))) (node (node (lf 100615985488007) (lf 131951999451166) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 14495776795) (lf 1548459) (lf 1548459)) (node (lf 1876163) (lf 1153012773601722382) (lf 1876163) (lf 1876163)) (node (lf 3408215) (lf 9076870031144286797860) (lf 3408215) (lf 3408215))) (node (node (lf 10625756967207516225560) (lf 918829986730311726) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 918844288368394372) (lf 138004682096720) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906726091) (lf 1098959680724140052) (lf 15906726091) (lf 15906726091)) (node (lf 878297595452440606) (lf 1153049060304551992) (lf 878297595452440606) (lf 878297595452440606)))) (node (node (node (lf 4765048839) (lf 131948912214083) (lf 1153056760107286632) (lf 4765048839)) (node (lf 131403384938639) (lf 8855401031261475225664) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523156041) (lf 7231952413996934955016) (lf 44535523156041) (lf 44535523156041)) (node (lf 1112522164304265398) (lf 882796790993436704) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 9530605704) (lf 6420241643651337650206) (lf 9530605704) (lf 9530605704)) (node (lf 135802505339063) (lf 1130484879725854732) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827027) (lf 7231952416195958210572) (lf 1827027) (lf 1827027)) (node (lf 3309863) (lf 8560036937906308562980) (lf 3309863) (lf 3309863))) (node (node (lf 31337759301641) (lf 7896026213243641315372) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058221) (lf 1130534359360454692) (lf 12685058221) (lf 12685058221)) (node (lf 7315693605) (lf 1062927584633421838) (lf 7315693605) (lf 7315693605)) (node (lf 3514795) (lf 8781541983078813581350) (lf 3514795) (lf 3514795))) (node (node (lf 8412526040113556504708) (lf 123156980039726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 1130534364192292972) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1080994218401956012) (lf 6789140491931134230550) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 878301994438541356) (lf 140750642348100) (lf 878301994438541356) (lf 878301994438541356))))) (node (node (node (node (lf 548871) (lf 98961684193332) (lf 1108004268877463622) (lf 548871)) (node (lf 303113) (lf 117659824472116) (lf 303113) (lf 303113)) (node (lf 119310502125705) (lf 675614713043927048) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584211053) (lf 8781478923887937257494) (lf 7584211053) (lf 7584211053))) (node (node (lf 13490135177) (lf 7527046284777389129752) (lf 13490135177) (lf 13490135177)) (node (lf 12282405043) (lf 1008918473160114252) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 972886380290555912) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248813248) (lf 118760409694240) (lf 17248813248) (lf 17248813248))) (node (node (lf 99516071190675) (lf 98966650126366) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655833) (lf 1130531059349127182) (lf 3825655833) (lf 3825655833)) (node (lf 778327) (lf 1153052355886694412) (lf 778327) (lf 778327)) (node (lf 3178821) (lf 9002893903664964468772) (lf 3178821) (lf 3178821))) (node (node (lf 972861642219094152) (lf 8855401020266358947884) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1581121) (lf 1130533261190987832) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 828743699054985236) (lf 7449927719) (lf 7449927719)) (node (lf 3449251) (lf 8560172056890246201400) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 107215269298240) (lf 1108013059601662032) (lf 7158066364012550996100)) (node (lf 1417261) (lf 7896125297933001785398) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 74772159660040) (lf 44535388921925) (lf 44535388921925)) (node (lf 140753663525096) (lf 1062931982679932950) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11610988683) (lf 810731501447970840) (lf 11610988683) (lf 11610988683)) (node (lf 101716973740181) (lf 14362001492) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 140751984984072) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178765) (lf 130849266335776) (lf 3178765) (lf 3178765))) (node (node (lf 87421443301523) (lf 918821190637289502) (lf 87421443301523) (lf 87421443301523)) (node (lf 105565532897460) (lf 1130512368188047382) (lf 105565532897460) (lf 105565532897460)) (node (lf 1153045214564942040) (lf 7305649321597894688782) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457357) (lf 1044953871812460580) (lf 3457357) (lf 3457357))) (node (node (lf 86441664369572614550798350) (lf 864786791201767470) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1663171) (lf 118760543928347) (lf 1663171) (lf 1663171)) (node (lf 925801) (lf 7305793440084505690132) (lf 925801) (lf 925801)) (node (lf 878297595049787416) (lf 1062950674377605176) (lf 878297595049787416) (lf 878297595049787416)))) (node (node (node (lf 11074183301) (lf 963882483530252364) (lf 1108016364713328750) (lf 11074183301)) (node (lf 1062952877763625100) (lf 918839882334961728) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854107422429315212) (lf 9002749773083725561864) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 1153056754604359702) (lf 2023543) (lf 2023543))) (node (node (lf 9961593105864873598986) (lf 109961363914776) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 31339772698647) (lf 891787497707888648) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866687640) (lf 828739301008474124) (lf 123159866687640) (lf 123159866687640)) (node (lf 3490073) (lf 1099008059235991584) (lf 3490073) (lf 3490073))) (node (node (lf 6715326495144419672198) (lf 783720898799976492) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056383) (lf 138004682096672) (lf 2056383) (lf 2056383)) (node (lf 1892547) (lf 8781478919489890746382) (lf 1892547) (lf 1892547)) (node (lf 3359067) (lf 7305739406784581795878) (lf 3359067) (lf 3359067))) (node (node (lf 1368227) (lf 112161863598126) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 138004280311912) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 1153049057888632852) (lf 1941613) (lf 1941613)) (node (lf 900827138461597726) (lf 891820483728162884) (lf 900827138461597726) (lf 900827138461597726)))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 1153056760912593012) (lf 13355786375)) (node (lf 1071952929991475342) (lf 131954281152576) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843434569) (lf 8560117987306438590472) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986913337) (lf 1044926379994693664) (lf 7986913337) (lf 7986913337))) (node (node (lf 1147016) (lf 7895981169550786134046) (lf 1147016) (lf 1147016)) (node (lf 135801968418983) (lf 1130504670935449612) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056403) (lf 1153022669072302092) (lf 2056403) (lf 2056403)) (node (lf 3391797) (lf 1153012775078117412) (lf 3391797) (lf 3391797))) (node (node (lf 31338296188937) (lf 7896071249239915102252) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362592311) (lf 1130504672680280102) (lf 4362592311) (lf 4362592311)) (node (lf 16443580645) (lf 1098997065864609806) (lf 16443580645) (lf 16443580645)) (node (lf 3309923) (lf 1044926379995037734) (lf 3309923) (lf 3309923))) (node (node (lf 100617059360903) (lf 819754093462863924) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 1130537662861443182) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584211023) (lf 972867689532129302) (lf 7584211023) (lf 7584211023)) (node (lf 918841537910636588) (lf 8707908145663846449220) (lf 918841537910636588) (lf 918841537910636588))))) (node (node (node (node (lf 1106053) (lf 12080144436) (lf 9003074066341757288518) (lf 1106053)) (node (lf 466953) (lf 7527136373262611120182) (lf 466953) (lf 466953)) (node (lf 128106595131529) (lf 675614716265152520) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722695761) (lf 7305793441184017317910) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476770955) (lf 6641611576436974796824) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 1080976068271833164) (lf 16308953267) (lf 16308953267)) (node (lf 12544308434414017740820) (lf 9002902895471056437256) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3162371) (lf 1107993268392067104) (lf 3162371) (lf 3162371))) (node (node (lf 12147925125) (lf 8855256897381701435422) (lf 12147925125) (lf 12147925125)) (node (lf 4362543157) (lf 140754333843470) (lf 4362543157) (lf 4362543157)) (node (lf 778271) (lf 1153003977508569102) (lf 778271) (lf 778271)) (node (lf 3293509) (lf 8560181053094384680996) (lf 3293509) (lf 3293509))) (node (node (lf 253979) (lf 131952938975276) (lf 253979) (lf 253979)) (node (lf 141300197728441) (lf 891820483057057819) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577798375) (lf 1062930883167911956) (lf 16577798375) (lf 16577798375)) (node (lf 3416479) (lf 9076680890955053170744) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630585349) (lf 12885450816) (lf 1108015258624950352) (lf 4630585349)) (node (lf 7315234829) (lf 12214452278) (lf 7315234829) (lf 7315234829)) (node (lf 59928551661581) (lf 1071931485487104008) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662515) (lf 1071975468637208598) (lf 16443662515) (lf 16443662515))) (node (node (lf 13758472325) (lf 7379517368183718068248) (lf 13758472325) (lf 13758472325)) (node (lf 134702859493557) (lf 8855446079352376918102) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061571270) (lf 9076842994153359736840) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211535) (lf 127557845188640) (lf 3211535) (lf 3211535))) (node (node (lf 100615985504407) (lf 1080950779504345118) (lf 100615985504407) (lf 100615985504407)) (node (lf 105565532881048) (lf 1130537656955863062) (lf 105565532881048) (lf 105565532881048)) (node (lf 140752589652184) (lf 8707601871202370748430) (lf 140752589652184) (lf 140752589652184)) (node (lf 3178833) (lf 1108004266595762212) (lf 3178833) (lf 3178833))) (node (node (lf 122058542669974) (lf 8855301942174068244526) (lf 122058542669974) (lf 122058542669974)) (node (lf 55531042086981) (lf 1130534361642156102) (lf 55531042086981) (lf 55531042086981)) (node (lf 1080992019110461640) (lf 891794095449096212) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 83568521404440) (lf 140749837041720) (lf 83568521404440) (lf 83568521404440)))) (node (node (node (lf 1543577607) (lf 13086916686) (lf 140753998905462) (lf 1543577607)) (node (lf 7449468967) (lf 8855355995265201438784) (lf 7449468967) (lf 7449468967)) (node (lf 44535523106831) (lf 7231871349203642138632) (lf 44535523106831) (lf 44535523106831)) (node (lf 974903) (lf 891802890870751264) (lf 974903) (lf 974903))) (node (node (lf 10671480967) (lf 963853888912998424) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407855654) (lf 138003205914632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778333) (lf 1044912086343483404) (lf 778333) (lf 778333)) (node (lf 3522847) (lf 140753461166112) (lf 3522847) (lf 3522847))) (node (node (lf 7896026205551489900678) (lf 6715425585324827770924) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1126004373065187498) (lf 1130494776941264932) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1925283) (lf 972885281181564942) (lf 1925283) (lf 1925283)) (node (lf 3490139) (lf 882796791798988838) (lf 3490139) (lf 3490139))) (node (node (lf 3557138469) (lf 1080959575597367342) (lf 3557138469) (lf 3557138469)) (node (lf 98531217785703672605851654) (lf 135254426697755) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507057873101) (lf 891795194289324054) (lf 132507057873101) (lf 132507057873101)) (node (lf 107212987596830) (lf 9002902928456405270596) (lf 107212987596830) (lf 107212987596830)))) (node (node (node (lf 11208417415) (lf 16107044931) (lf 11208417415) (lf 11208417415)) (node (lf 4362461229) (lf 112163608428616) (lf 4362461229) (lf 4362461229)) (node (lf 62128917192781) (lf 9076626821371245559816) (lf 62128917192781) (lf 62128917192781)) (node (lf 206716105818168) (lf 882806686598234144) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 12013707411) (lf 6715398556030482104350) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 1130531059214909452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 8560172032700990390284) (lf 6510321749) (lf 6510321749)) (node (lf 3359031) (lf 972878685588095012) (lf 3359031) (lf 3359031))) (node (node (lf 10330428900450345582600) (lf 900814488709169196) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4228309039) (lf 138003206160422) (lf 4228309039) (lf 4228309039)) (node (lf 15906676933) (lf 9076861011850404134926) (lf 15906676933) (lf 15906676933)) (node (lf 3244397) (lf 1044953871946678310) (lf 3244397) (lf 3244397))) (node (node (lf 1035923583015338118) (lf 7527136372163099492404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 140754334679156) (lf 44535120453641) (lf 44535120453641)) (node (lf 110620845065368920025317422) (lf 9076536757075279380502) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 11543273516) (lf 9003074065242245660740) (lf 11543273516) (lf 11543273516))))) (node (node (node (node (lf 1138823) (lf 963877534855512118) (lf 129756868477008) (lf 1138823)) (node (lf 1400875) (lf 105565330604086) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 9002686722688942260232) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507192107241) (lf 1153029266813255702) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 909820592747806859) (lf 7527055291976643887128) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 31339638464533) (lf 123158993305676) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 1044909887320621064) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 1044943972181000224) (lf 3350935) (lf 3350935))) (node (node (lf 30238650343447) (lf 864777995108745246) (lf 30238650343447) (lf 30238650343447)) (node (lf 532537) (lf 137998642053140) (lf 532537) (lf 532537)) (node (lf 1843297) (lf 78070694543374) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 1153030367264423972) (lf 3227975) (lf 3227975))) (node (node (lf 14765162636) (lf 7379517380278345973806) (lf 14765162636) (lf 14765162636)) (node (lf 140750441922744) (lf 138003206406212) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040911047) (lf 7305649324896429572116) (lf 16040911047) (lf 16040911047)) (node (lf 3441023) (lf 8560181064089500958776) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630814725) (lf 109964249645128) (lf 140753863868496) (lf 4630814725)) (node (lf 130303739125901) (lf 117659958689846) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 6125057697579801018376) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056519836713138) (lf 8707908120375079010326) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11610988677) (lf 864774696573861912) (lf 11610988677) (lf 11610988677)) (node (lf 103915996881045) (lf 1130480481410842632) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061472918) (lf 9076861008551869251592) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326223) (lf 135254426697760) (lf 3326223) (lf 3326223))) (node (node (lf 118209782161559) (lf 10603888670) (lf 118209782161559) (lf 118209782161559)) (node (lf 417835) (lf 138001863180320) (lf 417835) (lf 417835)) (node (lf 106994141370981130044981282) (lf 1153011674090078222) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391829) (lf 9003056033251550101540) (lf 3391829) (lf 3391829))) (node (node (lf 53330676293663) (lf 900815588623450158) (lf 53330676293663) (lf 53330676293663)) (node (lf 97926681115941660810297348) (lf 16846094416) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131957033566408) (lf 118757188567060) (lf 131957033566408) (lf 131957033566408)) (node (lf 10201096216) (lf 1108004267937939512) (lf 10201096216) (lf 10201096216)))) (node (node (node (lf 2617368583) (lf 1597518) (lf 1153051262549065832) (lf 2617368583)) (node (lf 131403384971431) (lf 1080969471202017344) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465414) (lf 8560036922513145774088) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 135805189939383) (lf 1062939679260966944) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 96217938911367) (lf 8855401009271242670104) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107957927) (lf 1130537656016338952) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827037) (lf 140746883858444) (lf 1827037) (lf 1827037)) (node (lf 3326245) (lf 6789149506826970382372) (lf 3326245) (lf 3326245))) (node (node (lf 13745439023113) (lf 7896017206044386557996) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074925) (lf 137999715794980) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 8707754993589701623822) (lf 1876069) (lf 1876069)) (node (lf 3408225) (lf 9076680881059448520742) (lf 3408225) (lf 3408225))) (node (node (lf 810742502000967812) (lf 11677630510) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 118210990497927) (lf 1130534363923857512) (lf 118210990497927) (lf 118210990497927)) (node (lf 132507057627309) (lf 1071939182068498454) (lf 132507057627309) (lf 132507057627309)) (node (lf 10603749406) (lf 1044942872669454404) (lf 10603749406) (lf 10603749406)))) (node (node (node (lf 1122313) (lf 7084261376612771282968) (lf 1122313) (lf 1122313)) (node (lf 7583834159) (lf 963880277192114248) (lf 7583834159) (lf 7583834159)) (node (lf 12396716473473078771784) (lf 972885280778911752) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2056427) (lf 1044936275599491104) (lf 2056427) (lf 2056427))) (node (node (lf 945853788350218387) (lf 7895990176750040891422) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653868811560468630) (lf 1130538755796418572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843421) (lf 118756651696140) (lf 1843421) (lf 1843421)) (node (lf 3522875) (lf 9002839860469435924516) (lf 3522875) (lf 3522875))) (node (node (lf 101715094462601) (lf 8855355984270085161004) (lf 101715094462601) (lf 101715094462601)) (node (lf 516143) (lf 1130537658029604902) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 6789077440436839301140) (lf 15369543845) (lf 15369543845)) (node (lf 3285391) (lf 8707908129171172032550) (lf 3285391) (lf 3285391))) (node (node (lf 2617548809) (lf 8265042163909842763828) (lf 2617548809) (lf 2617548809)) (node (lf 57729259970569) (lf 7305577260705321746440) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080995317913796782) (lf 8781397859094644441110) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 963877534318641198) (lf 1153055658179723332) (lf 963877534318641198) (lf 963877534318641198)))))) (node (node (node (node (node (lf 90117) (lf 878307492533633076) (lf 1107994367903793222) (lf 90117)) (node (lf 3825524745) (lf 112162266251316) (lf 3825524745) (lf 3825524745)) (node (lf 128106595147973) (lf 8781316786604770230280) (lf 128106595147973) (lf 128106595147973)) (node (lf 1974385) (lf 828744800177422358) (lf 1974385) (lf 1974385))) (node (node (lf 13490004103) (lf 7895918115857467949080) (lf 13490004103) (lf 13490004103)) (node (lf 1369155863667130412) (lf 8855446071655795523656) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 14430134419) (lf 9076680864566774104072) (lf 14430134419) (lf 14430134419)) (node (lf 141303419248833) (lf 140749836845088) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10182836929063844724740) (lf 7527082316872943042590) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4362543159) (lf 1130511268139532302) (lf 4362543159) (lf 4362543159)) (node (lf 794719) (lf 9003074034455920082956) (lf 794719) (lf 794719)) (node (lf 3506497) (lf 972885282657959972) (lf 3506497) (lf 3506497))) (node (node (lf 119309428007061) (lf 963864884029325356) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819292335) (lf 138001057972280) (lf 12819292335) (lf 12819292335)) (node (lf 7047274535) (lf 9002686729286012026900) (lf 7047274535) (lf 7047274535)) (node (lf 3375481) (lf 7305793459875714990136) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597579) (lf 918841539252813888) (lf 1062977062656868432) (lf 1597579)) (node (lf 11745452171) (lf 8855337975369133785142) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 828737101985218568) (lf 13758980235) (lf 13758980235)) (node (lf 132507124990184) (lf 1153030366324899862) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1155211) (lf 6715425574329711493144) (lf 1155211) (lf 1155211)) (node (lf 93091568007182266614972436) (lf 14362001486) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 135804250415315) (lf 140746615816200) (lf 135804250415315) (lf 135804250415315)) (node (lf 3211529) (lf 14496170016) (lf 3211529) (lf 3211529))) (node (node (lf 84022336846697872777953286) (lf 900806792127774750) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115288719513) (lf 140754333892628) (lf 106115288719513) (lf 106115288719513)) (node (lf 1585320401323032608) (lf 6125057700878335901710) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3457353) (lf 1098968476817162276) (lf 3457353) (lf 3457353))) (node (node (lf 18144022421519) (lf 100067235512366) (lf 18144022421519) (lf 18144022421519)) (node (lf 680003) (lf 1130538759554515012) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 972878684514353172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 774708756306296856) (lf 1153030368606601272) (lf 774708756306296856) (lf 774708756306296856)))) (node (node (node (lf 10000375941) (lf 112163272900684) (lf 1108013066178445416) (lf 10000375941)) (node (lf 1062952877763674276) (lf 8265042170506912530496) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 990904631520952460) (lf 972867688592605192) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443654324) (lf 1153051257046138902) (lf 16443654324) (lf 16443654324))) (node (node (lf 43433863667727) (lf 900803493592891416) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857884217955877012) (lf 1130504670667014152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622395033) (lf 1153003977374351372) (lf 123709622395033) (lf 123709622395033)) (node (lf 3277079) (lf 1108013059601661984) (lf 3277079) (lf 3277079))) (node (node (lf 118208171532423) (lf 6715398563727063498796) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056381) (lf 138004279394336) (lf 2056381) (lf 2056381)) (node (lf 1876131) (lf 7305739393590442262542) (lf 1876131) (lf 1876131)) (node (lf 3424599) (lf 9076897052742051069988) (lf 3424599) (lf 3424599))) (node (node (lf 303139) (lf 918829987132964910) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 138005084799056) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726059) (lf 140747421122580) (lf 15906726059) (lf 15906726059)) (node (lf 878300893987373086) (lf 9076861034940148318264) (lf 878300893987373086) (lf 878300893987373086)))) (node (node (node (lf 9597689991) (lf 1335380) (lf 9076870070726705397868) (lf 9597689991)) (node (lf 131404458745999) (lf 117660629778496) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412365) (lf 7305739390291907379208) (lf 53331750412365) (lf 53331750412365)) (node (lf 135805122822326) (lf 891803990382395424) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 9530605704) (lf 7084324430306089467934) (lf 9530605704) (lf 9530605704)) (node (lf 101717107859607) (lf 137998104789004) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827019) (lf 828739302619283468) (lf 1827019) (lf 1827019)) (node (lf 3326247) (lf 8707610890496253411364) (lf 3326247) (lf 3326247))) (node (node (lf 18143619751945) (lf 100067101294636) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548469) (lf 1130537657895387172) (lf 1548469) (lf 1548469)) (node (lf 7852564549) (lf 1071934784022380558) (lf 7852564549) (lf 7852564549)) (node (lf 3539297) (lf 9076689888258703278118) (lf 3539297) (lf 3539297))) (node (node (lf 1368103) (lf 131953073193006) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1130537662727225452) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1067481769849749676) (lf 7231862349700968775702) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 878307491996762156) (lf 1044953873959944260) (lf 878307491996762156) (lf 878307491996762156))))) (node (node (node (node (lf 155659) (lf 107214463991860) (lf 8707908146763358076998) (lf 155659)) (node (lf 860197) (lf 123157382692916) (lf 860197) (lf 860197)) (node (lf 128106595147913) (lf 6789077433839769534472) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856913489) (lf 9002839852772854530070) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 900803497552822404) (lf 774702704026288152) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12148170899) (lf 1080976068271784012) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262509879364) (lf 8560181037701221892104) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303352131776) (lf 1044942872669356064) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 12147925139) (lf 7527091324072197799966) (lf 12147925139) (lf 12147925139)) (node (lf 466999) (lf 1130534357884059662) (lf 466999) (lf 466999)) (node (lf 6376054815) (lf 6051198666989325418510) (lf 6376054815) (lf 6376054815)) (node (lf 3195205) (lf 1153029267752779812) (lf 3195205) (lf 3195205))) (node (node (lf 972878684850667668) (lf 117659287601196) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362543137) (lf 1130534360702631992) (lf 4362543137) (lf 4362543137)) (node (lf 7986798663) (lf 891794094777696276) (lf 7986798663) (lf 7986798663)) (node (lf 3539321) (lf 8707746009480191049784) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1089541) (lf 963877535526600768) (lf 140753058463824) (lf 1089541)) (node (lf 3020251173) (lf 112162400469046) (lf 3020251173) (lf 3020251173)) (node (lf 59928820162629) (lf 118756382867464) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986913395) (lf 1107967979624726550) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758472331) (lf 7896017195049270280216) (lf 13758472331) (lf 13758472331)) (node (lf 134702591025331) (lf 1080987063388209236) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441649815) (lf 8707908112678497615880) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195149) (lf 134148203872288) (lf 3195149) (lf 3195149))) (node (node (lf 100615582834835) (lf 112160789856286) (lf 100615582834835) (lf 100615582834835)) (node (lf 864792845495992472) (lf 1130531059885998102) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709958095064) (lf 738668409583337486) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490125) (lf 1062968270321975332) (lf 3490125) (lf 3490125))) (node (node (lf 86441664369572064459407374) (lf 864786791604420654) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1728707) (lf 138003206422598) (lf 1728707) (lf 1728707)) (node (lf 860233) (lf 882786896194338836) (lf 860233) (lf 860233)) (node (lf 878307490654584856) (lf 1071957873766563896) (lf 878307490654584856) (lf 878307490654584856)))) (node (node (node (lf 13221666949) (lf 1080976073842098252) (lf 140753462034542) (lf 13221666949)) (node (lf 1433647) (lf 918839882737614912) (lf 1433647) (lf 1433647)) (node (lf 1062970472097415308) (lf 9076536749378697986056) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 974963) (lf 747687700647411744) (lf 974963) (lf 974963))) (node (node (lf 9961593105864873598982) (lf 918817892505059352) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 65424767508503) (lf 1130512367248523272) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311374549144) (lf 882782497342226444) (lf 119311374549144) (lf 119311374549144)) (node (lf 3359007) (lf 1108015258624950304) (lf 3359007) (lf 3359007))) (node (node (lf 7895918115861830975622) (lf 7895990184446622285868) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466539) (lf 138005084799008) (lf 1466539) (lf 1466539)) (node (lf 1892515) (lf 9002839848374808018958) (lf 1892515) (lf 1892515)) (node (lf 3391835) (lf 8560118003799113007142) (lf 3391835) (lf 3391835))) (node (node (lf 1400995) (lf 95663149400110) (lf 1400995) (lf 1400995)) (node (lf 47834058006599) (lf 138004548747372) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129722466349) (lf 9003074038853966594068) (lf 62129722466349) (lf 62129722466349)) (node (lf 918841536971112478) (lf 972886384317087812) (lf 918841536971112478) (lf 918841536971112478)))) (node (node (node (lf 10134610055) (lf 14362894422) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664260750) (lf 918844280381472840) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192783) (lf 8707691939896383438856) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986815033) (lf 1062940778772611104) (lf 7986815033) (lf 7986815033))) (node (node (lf 1204243) (lf 8264916051025648255006) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 1130511268005314572) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056395) (lf 7305793435686459179020) (lf 2056395) (lf 2056395)) (node (lf 3424565) (lf 7231952429390097743908) (lf 3424565) (lf 3424565))) (node (node (lf 10330428900450345598996) (lf 8265006130714777223212) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362592303) (lf 1130511269750145062) (lf 4362592303) (lf 4362592303)) (node (lf 15638241477) (lf 8707908115977032499214) (lf 15638241477) (lf 15638241477)) (node (lf 3342691) (lf 1062940778772955174) (lf 3342691) (lf 3342691))) (node (node (lf 127005875364007) (lf 819754093865517108) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 1130538762373087342) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584210991) (lf 8560027923010472411158) (lf 7584210991) (lf 7584210991)) (node (lf 107213927120940) (lf 9003056050843736145988) (lf 107213927120940) (lf 107213927120940))))) (node (node (node (node (lf 1138821) (lf 13087703092) (lf 9076861042636729712710) (lf 1138821)) (node (lf 860217) (lf 864791189248278582) (lf 860217) (lf 860217)) (node (lf 128107668906121) (lf 972859992011096072) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584194665) (lf 882787995705966614) (lf 7584194665) (lf 7584194665))) (node (node (lf 13624254603) (lf 6715398552731947221016) (lf 13624254603) (lf 13624254603)) (node (lf 16308920467) (lf 13690896460) (lf 16308920467) (lf 16308920467)) (node (lf 12544308438262509764628) (lf 9076689871766028861448) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3187075) (lf 140750642249760) (lf 3187075) (lf 3187075))) (node (node (lf 810731505810817156) (lf 100066161770526) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639449) (lf 1130493676355878932) (lf 3825639449) (lf 3825639449)) (node (lf 15101321431) (lf 738668406630514702) (lf 15101321431) (lf 15101321431)) (node (lf 3342661) (lf 8781541981979301953572) (lf 3342661) (lf 3342661))) (node (node (lf 221195) (lf 7084360467899201519662) (lf 221195) (lf 221195)) (node (lf 106115624304824) (lf 1130512371275055172) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257863) (lf 1071938082556870676) (lf 15638257863) (lf 15638257863)) (node (lf 3359103) (lf 1153029269094957112) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483134469) (lf 13087801408) (lf 140753326932048) (lf 2483134469)) (node (lf 59926403915789) (lf 12214501430) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 1098953083653980168) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577880275) (lf 1098997066401480726) (lf 16577880275) (lf 16577880275))) (node (node (lf 1417357) (lf 819738700300075032) (lf 1417357) (lf 1417357)) (node (lf 101716973625493) (lf 123159664394326) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 1153049057083326472) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244303) (lf 129756868476960) (lf 3244303) (lf 3244303))) (node (node (lf 118208171548823) (lf 10603839518) (lf 118208171548823) (lf 118208171548823)) (node (lf 499739) (lf 137999715434528) (lf 499739) (lf 499739)) (node (lf 843877) (lf 8781388847497343172622) (lf 843877) (lf 843877)) (node (lf 3211601) (lf 140751985213476) (lf 3211601) (lf 3211601))) (node (node (lf 122058542669966) (lf 105564793733166) (lf 122058542669966) (lf 122058542669966)) (node (lf 46734412128261) (lf 1130537660177088582) (lf 46734412128261) (lf 46734412128261)) (node (lf 131957033582820) (lf 8560181044298291658772) (lf 131957033582820) (lf 131957033582820)) (node (lf 963853888912908312) (lf 1044953873154637880) (lf 963853888912908312) (lf 963853888912908312)))) (node (node (node (lf 2617319431) (lf 117660831105102) (lf 8781713156148537688168) (lf 2617319431)) (node (lf 7449468943) (lf 112163071557696) (lf 7449468943) (lf 7449468943)) (node (lf 61028331806735) (lf 7305658325498614562824) (lf 61028331806735) (lf 61028331806735)) (node (lf 7986798679) (lf 90165322481696) (lf 7986798679) (lf 7986798679))) (node (node (lf 11745222791) (lf 1080947480969461784) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 1130531058946473992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761939) (lf 1062926485121400844) (lf 761939) (lf 761939)) (node (lf 3178785) (lf 1108019656671526944) (lf 3178785) (lf 3178785))) (node (node (lf 7896026205551422750854) (lf 7379508371979579588652) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548349) (lf 1130504672546062372) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 8560172033800502018062) (lf 1990851) (lf 1990851)) (node (lf 3539291) (lf 972885282792177702) (lf 3539291) (lf 3539291))) (node (node (lf 88255274414894044026257412) (lf 11677581358) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 138005219836022) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057873069) (lf 82468741054486) (lf 132507057873069) (lf 132507057873069)) (node (lf 963857187447791646) (lf 9076689904751377694788) (lf 963857187447791646) (lf 963857187447791646)))) (node (node (node (lf 13355901063) (lf 16107724912) (lf 13355901063) (lf 13355901063)) (node (lf 7583686701) (lf 963880277192065096) (lf 7583686701) (lf 7583686701)) (node (lf 101553901350691461298487368) (lf 1153022668803866632) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 206716105719864) (lf 891813885987192864) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 14161191059) (lf 7084333437505344225310) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1130533258238197772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 1153029266142167052) (lf 6510321741) (lf 6510321741)) (node (lf 3424567) (lf 8560118002699601379364) (lf 3424567) (lf 3424567))) (node (node (lf 84122774184073) (lf 8265042159511796252716) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228309023) (lf 1130531060959739942) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 1153051256509267982) (lf 15906676901) (lf 15906676901)) (node (lf 3309933) (lf 1098997067475222566) (lf 3309933) (lf 3309933))) (node (node (lf 1035927981061849222) (lf 864790089736650804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 140754334695542) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192090799) (lf 1153011674626949142) (lf 132507192090799) (lf 132507192090799)) (node (lf 13087637548) (lf 9076861041537218084932) (lf 13087637548) (lf 13087637548))))) (node (node (node (node (lf 1204359) (lf 12215148598) (lf 130856380121168) (lf 1204359)) (node (lf 3154485291) (lf 7527172402059630149686) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296258696) (lf 9076473698983914684424) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 141303419363565) (lf 891795194960723990) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1155085) (lf 783709903281045528) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 131955086458956) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672326) (lf 1062924286098538504) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3449251) (lf 1062958370958917664) (lf 3449251) (lf 3449251))) (node (node (lf 47830836387863) (lf 864777995511398430) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543129) (lf 1130531059751780372) (lf 4362543129) (lf 4362543129)) (node (lf 1585320401457348688) (lf 118756785520654) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260743) (lf 118758262308900) (lf 3260743) (lf 3260743))) (node (node (lf 14765490324) (lf 7527091332868290822190) (lf 14765490324) (lf 14765490324)) (node (lf 140750441906360) (lf 1130531062973005892) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040911015) (lf 738671708118220820) (lf 16040911015) (lf 16040911015)) (node (lf 3473791) (lf 8707755016679445807160) (lf 3473791) (lf 3473791)))) (node (node (node (lf 9463472261) (lf 109956800512067) (lf 140753998102608) (lf 9463472261)) (node (lf 103915460010125) (lf 123157516910646) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 6789140484234552836104) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007157) (lf 1153049058022850582) (lf 2007157) (lf 2007157))) (node (node (lf 13758472325) (lf 7896071238244798824472) (lf 13758472325) (lf 13758472325)) (node (lf 6936804533563976614036) (lf 1130481580922486792) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798001593970114710) (lf 1153051256106614792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195157) (lf 17181638688) (lf 3195157) (lf 3195157))) (node (node (lf 100615985488019) (lf 8855401012569777553438) (lf 100615985488019) (lf 100615985488019)) (node (lf 11584834534455200006170) (lf 108856349032475) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1892581) (lf 7305658328797149446158) (lf 1892581) (lf 1892581)) (node (lf 3424597) (lf 9076843009546522525732) (lf 3424597) (lf 3424597))) (node (node (lf 53330676293657) (lf 8265042160611307880494) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681115943859833552900) (lf 138004279394384) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925227) (lf 1044916484390387732) (lf 1925227) (lf 1925227)) (node (lf 13087473688) (lf 8707908139066776682552) (lf 13087473688) (lf 13087473688)))) (node (node (node (lf 4764852231) (lf 117653516222531) (lf 9076870068527682142312) (lf 4764852231)) (node (lf 131403384971407) (lf 12885540928) (lf 131403384971407) (lf 131403384971407)) (node (lf 100948774286038799349235726) (lf 8707610875103090622472) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 135805928259798) (lf 1098968476816801824) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 783713206178758790) (lf 117657945423896) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669491) (lf 1130538755527983112) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810643) (lf 6789140486433576091660) (lf 1810643) (lf 1810643)) (node (lf 3162407) (lf 7305658340891777351716) (lf 3162407) (lf 3162407))) (node (node (lf 31337759301653) (lf 98967589650476) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559221) (lf 138003206144036) (lf 12953559221) (lf 12953559221)) (node (lf 7315726437) (lf 1153030365788028942) (lf 7315726437) (lf 7315726437)) (node (lf 3440993) (lf 891803991053746214) (lf 3440993) (lf 3440993))) (node (node (lf 1026919682631049378) (lf 8855401021365870575662) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023044231) (lf 1130537662458789992) (lf 127008023044231) (lf 127008023044231)) (node (lf 1080994218402152652) (lf 1107967979624333334) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 13087522846) (lf 1062957271447371844) (lf 13087522846) (lf 13087522846)))) (node (node (node (lf 1677795335) (lf 7379409281792660979736) (lf 1677795335) (lf 1677795335)) (node (lf 532525) (lf 1080973869248577608) (lf 532525) (lf 532525)) (node (lf 12396716473473078755400) (lf 8560172030501967134728) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 210014640652382) (lf 1062950674377408544) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1220629) (lf 8855220868584682405918) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 140754333827084) (lf 1515577) (lf 1515577)) (node (lf 1810637) (lf 1062926485121794060) (lf 1810637) (lf 1810637)) (node (lf 3350935) (lf 9076626836764408348708) (lf 3350935) (lf 3350935))) (node (node (lf 119307280507017) (lf 112161729380396) (lf 119307280507017) (lf 119307280507017)) (node (lf 516127) (lf 1130538757541249062) (lf 516127) (lf 516127)) (node (lf 9003074085041038983332) (lf 7305586274501646270484) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309935) (lf 9003056034351061729318) (lf 3309935) (lf 3309935))) (node (node (lf 7046750245) (lf 8855337974269622157364) (lf 7046750245) (lf 7046750245)) (node (lf 57729796874249) (lf 666607517010395144) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080995317913796782) (lf 9076545764274534137878) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 11677319203) (lf 118760544010310) (lf 11677319203) (lf 11677319203)))))) (node (node (node (node (node (lf 548869) (lf 900818886352986164) (lf 140750776565830) (lf 548869)) (node (lf 7046750217) (lf 12080234548) (lf 7046750217) (lf 7046750217)) (node (lf 110514274869385) (lf 9002677715489687502856) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856946281) (lf 972878684648570902) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268778629) (lf 86871619387416) (lf 10268778629) (lf 10268778629)) (node (lf 1466419) (lf 123158724870216) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 1153029265873731592) (lf 16309182611) (lf 16309182611)) (node (lf 17248944352) (lf 891820483057057824) (lf 17248944352) (lf 17248944352))) (node (node (lf 83418980840614172431630340) (lf 810734799580200990) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953558553) (lf 1130512367651176462) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510338079) (lf 9076861010750892507148) (lf 6510338079) (lf 6510338079)) (node (lf 3522881) (lf 8560172045895129923620) (lf 3522881) (lf 3522881))) (node (node (lf 119309428007049) (lf 1080958476085788716) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819292319) (lf 138003206307896) (lf 12819292319) (lf 12819292319)) (node (lf 7986864231) (lf 1153003977911222292) (lf 7986864231) (lf 7986864231)) (node (lf 3408249) (lf 882806687403638840) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1335443) (lf 107215269249088) (lf 1071984262045827152) (lf 1335443)) (node (lf 15772016811) (lf 109963377180726) (lf 15772016811) (lf 15772016811)) (node (lf 1053954476615417994) (lf 882780298318970888) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140753663541484) (lf 118757322784790) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11610988683) (lf 7084360455804573614104) (lf 11610988683) (lf 11610988683)) (node (lf 93091568025198314593222676) (lf 15033172046) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748119) (lf 1044953869933412360) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227913) (lf 127550328799264) (lf 3227913) (lf 3227913))) (node (node (lf 84023517438318590189256710) (lf 8265042151815214858270) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115288703129) (lf 137998775877654) (lf 106115288703129) (lf 106115288703129)) (node (lf 141302345490649) (lf 6789140487533087719438) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375437) (lf 1107975676206120996) (lf 3375437) (lf 3375437))) (node (node (lf 86441664234464075638292494) (lf 7379562416274619760686) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1614019) (lf 140754334285892) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 8707691946493453205524) (lf 1908841) (lf 1908841)) (node (lf 878296495538143256) (lf 118759604486200) (lf 878296495538143256) (lf 878296495538143256)))) (node (node (node (lf 11074117765) (lf 112155823800387) (lf 1071986468182671468) (lf 11074117765)) (node (lf 1062944631225090188) (lf 8855337980866691924032) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062962225558880396) (lf 8560027915313891016712) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 134706416615604) (lf 1153052356557783062) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9961448981879698046982) (lf 7896107267041817853976) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002857885867424645268) (lf 882780298318929928) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159866687688) (lf 738667307118886924) (lf 123159866687688) (lf 123159866687688)) (node (lf 3375385) (lf 140753058463776) (lf 3375385) (lf 3375385))) (node (node (lf 118209782210711) (lf 7084333445201925619756) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 138004547862560) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 828740402130911246) (lf 1925351) (lf 1925351)) (node (lf 3473751) (lf 1153055656032239652) (lf 3473751) (lf 3473751))) (node (node (lf 319523) (lf 7896125293534955274286) (lf 319523) (lf 319523)) (node (lf 1026930679425286276) (lf 138005219033168) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943819) (lf 8707908119275567382548) (lf 16040943819) (lf 16040943819)) (node (lf 878301993499017246) (lf 1153055657374416952) (lf 878301993499017246) (lf 878301993499017246)))) (node (node (node (lf 10134560903) (lf 688195) (lf 1153052362329145452) (lf 10134560903)) (node (lf 855780147877691534) (lf 8855446067257749012544) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843434573) (lf 828737103596027912) (lf 62127843434573) (lf 62127843434573)) (node (lf 1112522164304265398) (lf 91264834125856) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1163404) (lf 7527046288075924013086) (lf 1163404) (lf 1163404)) (node (lf 135802102669479) (lf 1130493675819008012) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056415) (lf 8707691942095406694412) (lf 2056415) (lf 2056415)) (node (lf 3309873) (lf 9002758795676143108132) (lf 3309873) (lf 3309873))) (node (node (lf 31338296188949) (lf 7379562415175108132908) (lf 31338296188949) (lf 31338296188949)) (node (lf 1548461) (lf 1130538757407031332) (lf 1548461) (lf 1548461)) (node (lf 6778560549) (lf 140747018469390) (lf 6778560549) (lf 6778560549)) (node (lf 3162467) (lf 1153030367398641702) (lf 3162467) (lf 3162467))) (node (node (lf 3691372583) (lf 7084369478396991160372) (lf 3691372583) (lf 3691372583)) (node (lf 1035945575395639430) (lf 1130538762238869612) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080994217999302828) (lf 7305649325995941199894) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 900827139401121836) (lf 1062968272469459012) (lf 900827139401121836) (lf 900827139401121836))))) (node (node (node (node (lf 548883) (lf 963877534721294388) (lf 9003056051943247773766) (lf 548883)) (node (lf 3825508361) (lf 131953475846196) (lf 3825508361) (lf 3825508361)) (node (lf 128107668906181) (lf 7231799291609604079624) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584211049) (lf 9076626829067826954262) (lf 7584211049) (lf 7584211049))) (node (node (lf 1006739467) (lf 7895981166252251250712) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 13690847308) (lf 16308936883) (lf 16308936883)) (node (lf 12544200348022960848916) (lf 8707754990291166740488) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141303352131776) (lf 1062957271447273504) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10268876933) (lf 819741998834958366) (lf 10268876933) (lf 10268876933)) (node (lf 3825655833) (lf 1130537656418992142) (lf 3825655833) (lf 3825655833)) (node (lf 778319) (lf 1153002877996924942) (lf 778319) (lf 778319)) (node (lf 3227973) (lf 891802891542118436) (lf 3227973) (lf 3227973))) (node (node (lf 972878684850667656) (lf 8855446056262632734764) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11806208975238779568160) (lf 1130537659237564472) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6912794663) (lf 81369229426708) (lf 6912794663) (lf 6912794663)) (node (lf 3187075) (lf 8781532985775163473976) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 1080971125838446656) (lf 1071986461069115472) (lf 872488965)) (node (lf 3020201997) (lf 963870381587415094) (lf 3020201997) (lf 3020201997)) (node (lf 44535388872717) (lf 1044909887320227848) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577896691) (lf 140747555340310) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155205) (lf 98966247473176) (lf 1155205) (lf 1155205)) (node (lf 99517816152213) (lf 15033172052) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 8781695088973470040072) (lf 135804250415255) (lf 135804250415255)) (node (lf 3244301) (lf 135247849717792) (lf 3244301) (lf 3244301))) (node (node (lf 118207768879251) (lf 86867056377886) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717040857240) (lf 1130533258909286422) (lf 101717040857240) (lf 101717040857240)) (node (lf 140752589668572) (lf 972867688995258382) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359055) (lf 1071975469576732708) (lf 3359055) (lf 3359055))) (node (node (lf 104464276177038) (lf 7896071250339426730030) (lf 104464276177038) (lf 104464276177038)) (node (lf 1613893) (lf 1130531063107223622) (lf 1613893) (lf 1613893)) (node (lf 132506789404873) (lf 8560172037099036901396) (lf 132506789404873) (lf 132506789404873)) (node (lf 918841536568459288) (lf 1098979471933440056) (lf 918841536568459288) (lf 918841536568459288)))) (node (node (node (lf 13221798021) (lf 13690830915) (lf 1108019663248212084) (lf 13221798021)) (node (lf 3154468903) (lf 7896125303430559924288) (lf 3154468903) (lf 3154468903)) (node (lf 44535523139655) (lf 1153011673687425032) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986896983) (lf 828752495148040224) (lf 7986896983) (lf 7986896983))) (node (node (lf 10671480971) (lf 112160387203096) (lf 10671480971) (lf 10671480971)) (node (lf 65424633159703) (lf 137997836746760) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008925627905540248) (lf 891789696731185164) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3440927) (lf 140753326932000) (lf 3440927) (lf 3440927))) (node (node (lf 7896026205551489900690) (lf 8264925065921484406828) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056371) (lf 138005219033120) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 1153022669206519822) (lf 1990891) (lf 1990891)) (node (lf 3440987) (lf 8707691956389057855526) (lf 3440987) (lf 3440987))) (node (node (lf 1466531) (lf 963865983540903982) (lf 1466531) (lf 1466531)) (node (lf 98531217821735768226848834) (lf 138004682965102) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429734148749317144652) (lf 9076861015148939018260) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 107212987547678) (lf 8560181070686570725444) (lf 107212987547678) (lf 107212987547678)))) (node (node (node (lf 11208351879) (lf 15033172035) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 918844280784126024) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395977) (lf 8781478916191355863048) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852597305) (lf 1071947978161569824) (lf 7852597305) (lf 7852597305))) (node (node (lf 1543675923) (lf 8855211861385427648542) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 137998105182220) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967398977738) (lf 882782498147827724) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3506485) (lf 7305739405685070168100) (lf 3506485) (lf 3506485))) (node (node (lf 10330428896601853558792) (lf 105564659515436) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592287) (lf 1130512369261789222) (lf 4362592287) (lf 4362592287)) (node (lf 15638241445) (lf 1153049057485979662) (lf 15638241445) (lf 15638241445)) (node (lf 3178861) (lf 1071947978161913894) (lf 3178861) (lf 3178861))) (node (node (lf 819750800901554310) (lf 100067638165556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 40136939708425) (lf 140754334629998) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960527) (lf 8781388851895389683734) (lf 7449960527) (lf 7449960527)) (node (lf 963877534184423468) (lf 9076843027138708570180) (lf 963877534184423468) (lf 963877534184423468))))) (node (node (node (node (lf 1204357) (lf 107214598209590) (lf 1153056757825585222) (lf 1204357)) (node (lf 860169) (lf 864791189650931766) (lf 860169) (lf 860169)) (node (lf 1044953874296258756) (lf 8559964864919107715080) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584194641) (lf 8560172038198548529174) (lf 7584194641) (lf 7584194641))) (node (node (lf 11476787339) (lf 7084333434206809341976) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 8855401037858544992332) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 1153030365385375752) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 108857020432416) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 7379562407478526738462) (lf 1237015) (lf 1237015)) (node (lf 466997) (lf 1130494775867523092) (lf 466997) (lf 466997)) (node (lf 15101321375) (lf 882783596853854222) (lf 15101321375) (lf 15101321375)) (node (lf 3162439) (lf 9002902910864219226148) (lf 3162439) (lf 3162439))) (node (node (lf 12684796045) (lf 98967723868206) (lf 12684796045) (lf 12684796045)) (node (lf 1153027620231151800) (lf 138001863278660) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 1107966880112705556) (lf 15638257831) (lf 15638257831)) (node (lf 3383707) (lf 891813886658396216) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 918844286085726280) (lf 1108016358136594512) (lf 4630618117)) (node (lf 95119232770189) (lf 8265105215404137693238) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 1107960283042938888) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577880243) (lf 1108004265656238102) (lf 16577880243) (lf 16577880243))) (node (node (lf 1679501) (lf 100065759117336) (lf 1679501) (lf 1679501)) (node (lf 134702591025317) (lf 131955757547606) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 8781713103371979554824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260687) (lf 130856380121120) (lf 3260687) (lf 3260687))) (node (node (lf 100615582834823) (lf 1008893184392724510) (lf 100615582834823) (lf 100615582834823)) (node (lf 516147) (lf 137999849668640) (lf 516147) (lf 516147)) (node (lf 876647) (lf 9002749776382260445198) (lf 876647) (lf 876647)) (node (lf 3244369) (lf 8707908128071660404772) (lf 3244369) (lf 3244369))) (node (node (lf 35736342749209) (lf 7527172397661583638574) (lf 35736342749209) (lf 35736342749209)) (node (lf 97926681115943860034904130) (lf 1130538759688732742) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 128108541542600) (lf 8707754996888236507156) (lf 128108541542600) (lf 128108541542600)) (node (lf 963877532842246168) (lf 1071975470918910008) (lf 963877532842246168) (lf 963877532842246168)))) (node (node (node (lf 4764803079) (lf 131954482479182) (lf 9003074085033454960744) (lf 4764803079)) (node (lf 61026049777679) (lf 105558754050112) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556295) (lf 747672310303211528) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986667575) (lf 118758261948448) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745353871) (lf 10201186328) (lf 11745353871) (lf 11745353871)) (node (lf 93696104703966975552176150) (lf 1130533257969762312) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 680011) (lf 1071933684510359564) (lf 680011) (lf 680011)) (node (lf 3244321) (lf 140753863868448) (lf 3244321) (lf 3244321))) (node (node (lf 1253401) (lf 7527082324569524437036) (lf 1253401) (lf 1253401)) (node (lf 4362575925) (lf 1130511269615927332) (lf 4362575925) (lf 4362575925)) (node (lf 1990819) (lf 9076680867865308987406) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 8560172046994641551398) (lf 3318163) (lf 3318163))) (node (node (lf 99517413499013) (lf 963865983540953134) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 17181925592) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057823949) (lf 118757322391574) (lf 132507057823949) (lf 132507057823949)) (node (lf 963877533244899358) (lf 1153030369411907652) (lf 963877533244899358) (lf 963877533244899358)))) (node (node (node (lf 13356032135) (lf 6420178589958019465240) (lf 13356032135) (lf 13356032135)) (node (lf 532527) (lf 1080973869248528456) (lf 532527) (lf 532527)) (node (lf 12396644407632502292552) (lf 7305793433487435923464) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 206715971502136) (lf 101160438923296) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 12013723795) (lf 783713201815928862) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1130534357749841932) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 8707754992490189996044) (lf 6241820749) (lf 6241820749)) (node (lf 3506487) (lf 8707691955289546227748) (lf 3506487) (lf 3506487))) (node (node (lf 101715094462613) (lf 8855337969871575646252) (lf 101715094462613) (lf 101715094462613)) (node (lf 516151) (lf 1130533259983028262) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 1153056754067488782) (lf 16443547845) (lf 16443547845)) (node (lf 3342701) (lf 1108004266729979942) (lf 3342701) (lf 3342701))) (node (node (lf 8486322024707295297670) (lf 105565196386356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 666607513789169672) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192058031) (lf 7305658333195195957270) (lf 132507192058031) (lf 132507192058031)) (node (lf 878300895061114926) (lf 1153051260133146692) (lf 878300895061114926) (lf 878300895061114926))))) (node (node (node (node (lf 1335431) (lf 12214362166) (lf 134154915053648) (lf 1335431)) (node (lf 11745468587) (lf 900819986267308086) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874296242312) (lf 1153003977105915912) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 141303419363561) (lf 8560181045397803286550) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9887797121270128132100) (lf 783709903683698712) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64325255864341) (lf 131948912214094) (lf 64325255864341) (lf 64325255864341)) (node (lf 12617996332616565440534) (lf 1071931485487497224) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3482023) (lf 1071965570347876384) (lf 3482023) (lf 3482023))) (node (node (lf 47832447000599) (lf 7896071241543333707806) (lf 47832447000599) (lf 47832447000599)) (node (lf 466969) (lf 1130533258775068692) (lf 466969) (lf 466969)) (node (lf 1585320401457348640) (lf 1071934784021987342) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3293511) (lf 1044925280483409956) (lf 3293511) (lf 3293511))) (node (node (lf 14765490316) (lf 819750794927980590) (lf 14765490316) (lf 14765490316)) (node (lf 565315) (lf 1130533261996294212) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 8560027921910960783380) (lf 16577781959) (lf 16577781959)) (node (lf 3506559) (lf 8781541992974418231352) (lf 3506559) (lf 3506559)))) (node (node (node (lf 10000343173) (lf 1080973874818842696) (lf 1062977069904658536) (lf 10000343173)) (node (lf 130304812884133) (lf 131953610063926) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 7231862342004387381256) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852433461) (lf 8781713111068560949270) (lf 7852433461) (lf 7852433461))) (node (node (lf 13758734477) (lf 8265006119719660945432) (lf 13758734477) (lf 13758734477)) (node (lf 9002857885867424759972) (lf 1130485978969063432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509769) (lf 9076870015751124008968) (lf 123709622509769) (lf 123709622509769)) (node (lf 3277077) (lf 1062977062656868384) (lf 3277077) (lf 3277077))) (node (node (lf 118208171532435) (lf 117658348077086) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564861) (lf 138001997414432) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 747675608838094862) (lf 1925349) (lf 1925349)) (node (lf 3473749) (lf 1153049058962374692) (lf 3473749) (lf 3473749))) (node (node (lf 1297071879269629976) (lf 8855337970971087274030) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 125907840344261) (lf 138004547862608) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449976939) (lf 1062930883168305172) (lf 7449976939) (lf 7449976939)) (node (lf 774708756708950046) (lf 8781695115361749106744) (lf 774708756708950046) (lf 774708756708950046)))) (node (node (node (lf 2617434119) (lf 117660831105108) (lf 1153052362060709992) (lf 2617434119)) (node (lf 105015105872015) (lf 1080969471202066496) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465358) (lf 9002758780282980319240) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 135805928259766) (lf 1107975676205760544) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 9597722761) (lf 123155503644696) (lf 9597722761) (lf 9597722761)) (node (lf 105015777091751) (lf 140754333794312) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810635) (lf 738667310071709708) (lf 1810635) (lf 1810635)) (node (lf 3211559) (lf 747687703466000420) (lf 3211559) (lf 3211559))) (node (node (lf 18143619768329) (lf 7527091331768779194412) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953559213) (lf 1130531060825522212) (lf 12953559213) (lf 12953559213)) (node (lf 7047258181) (lf 118756785913870) (lf 7047258181) (lf 7047258181)) (node (lf 3473761) (lf 972886382303821862) (lf 3473761) (lf 3473761))) (node (node (lf 1026915284114751620) (lf 117659421818926) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035945575462789314) (lf 1130538761970434152) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1080994218402152620) (lf 140747554947094) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 878300894926897196) (lf 1098986069003206724) (lf 878300894926897196) (lf 878300894926897196)))) (node (node (node (lf 4899151881) (lf 7526983234382605828120) (lf 4899151881) (lf 4899151881)) (node (lf 925741) (lf 13422461000) (lf 925741) (lf 925741)) (node (lf 1728595) (lf 8707745983091911983112) (lf 1728595) (lf 1728595)) (node (lf 210014640521278) (lf 1071957873766367264) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 46730922074117) (lf 95668115193886) (lf 46730922074117) (lf 46730922074117)) (node (lf 35737953558581) (lf 1130493675953225742) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 1062968268711362572) (lf 1826911) (lf 1826911)) (node (lf 3375425) (lf 1153022670682914852) (lf 3375425) (lf 3375425))) (node (node (lf 119309428007063) (lf 963864884029276204) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575607) (lf 140754334040102) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 675621313334919188) (lf 1892455) (lf 1892455)) (node (lf 3342703) (lf 1153049059096592422) (lf 3342703) (lf 3342703))) (node (node (lf 466983) (lf 109963242962996) (lf 466983) (lf 466983)) (node (lf 12101532526851584983048) (lf 972858892499451912) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 131957436268718) (lf 1153012774138593302) (lf 131957436268718) (lf 131957436268718)) (node (lf 11678277678) (lf 1044943972181082182) (lf 11678277678) (lf 11678277678)))))) (node (node (node (node (node (lf 90119) (lf 107214463942708) (lf 1044953874094161990) (lf 90119)) (node (lf 466981) (lf 12080283700) (lf 466981) (lf 466981)) (node (lf 128107668906183) (lf 1153002877594271752) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129856946257) (lf 8707691947592964833302) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13490004101) (lf 7084324427007554584600) (lf 13490004101) (lf 13490004101)) (node (lf 3691421747) (lf 131954818023496) (lf 3691421747) (lf 3691421747)) (node (lf 1089988771729391762) (lf 891787498379329544) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248944320) (lf 107757508788256) (lf 17248944320) (lf 17248944320))) (node (node (lf 10268876947) (lf 810734799982854174) (lf 10268876947) (lf 10268876947)) (node (lf 4362543159) (lf 137998239399950) (lf 4362543159) (lf 4362543159)) (node (lf 6376054863) (lf 1153051256375050252) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 8707745998485074772004) (lf 3547567) (lf 3547567))) (node (node (lf 828746454143238280) (lf 11543412780) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819226783) (lf 1130531062167699512) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 738671705165398036) (lf 7449927751) (lf 7449927751)) (node (lf 3424633) (lf 972885284000137272) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597587) (lf 105558753960000) (lf 1099005860212703312) (lf 1597587)) (node (lf 8633859947400709554314) (lf 918834385179476022) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 891787497707929608) (lf 1679437) (lf 1679437)) (node (lf 140753663541480) (lf 1044917583902015510) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13758472331) (lf 810731501045317656) (lf 13758472331) (lf 13758472331)) (node (lf 101716973740197) (lf 1080981565829988436) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 1071975467697684488) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326217) (lf 129749620490272) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546404981246148614) (lf 109961766567966) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 864792845495992472) (lf 1130493676490096662) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 141302345474265) (lf 7231862345302922264590) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391821) (lf 140748494864420) (lf 3391821) (lf 3391821))) (node (node (lf 86441664369572614550798358) (lf 7527136368864564609070) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1630403) (lf 138001997496390) (lf 1630403) (lf 1630403)) (node (lf 7584161865) (lf 9002839851673342902292) (lf 7584161865) (lf 7584161865)) (node (lf 783715955561054232) (lf 1044936275599687736) (lf 783715955561054232) (lf 783715955561054232)))) (node (node (node (lf 13221601413) (lf 112163272949836) (lf 1108015265201700972) (lf 13221601413)) (node (lf 1062952877763674252) (lf 109964048269376) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464460) (lf 8707601867903835865096) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443539636) (lf 1153055655092715542) (lf 16443539636) (lf 16443539636))) (node (node (lf 9961593105863866925062) (lf 8265042148516679974936) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1499191) (lf 1130511267736879112) (lf 1499191) (lf 1499191)) (node (lf 1008925627905540248) (lf 747674506507845644) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3424537) (lf 1071986461069115424) (lf 3424537) (lf 3424537))) (node (node (lf 118209782145159) (lf 7379481350381815316524) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564843) (lf 130849265942555) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 972878684111699982) (lf 1990887) (lf 1990887)) (node (lf 3490135) (lf 7231952430489609371686) (lf 3490135) (lf 3490135))) (node (node (lf 1351843) (lf 8855355985369596788782) (lf 1351843) (lf 1351843)) (node (lf 1026932878448541828) (lf 17181925456) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943787) (lf 9003056024455457079316) (lf 16040943787) (lf 16040943787)) (node (lf 878307491057238046) (lf 1153056756886061112) (lf 878307491057238046) (lf 878307491057238046)))) (node (node (node (lf 11208302727) (lf 1597524) (lf 1153056760509939822) (lf 11208302727)) (node (lf 1071961176664260774) (lf 123158187999296) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750412361) (lf 972878683709046792) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986913385) (lf 118758396182560) (lf 7986913385) (lf 7986913385))) (node (node (lf 1163400) (lf 774706002963824670) (lf 1163400) (lf 1163400)) (node (lf 135802102669463) (lf 1130494775330652172) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 9002839847275296391180) (lf 1728715) (lf 1728715)) (node (lf 3375413) (lf 9076545771971115532324) (lf 3375413) (lf 3375413))) (node (node (lf 31337759285257) (lf 864785691690139692) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 140754334023716) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 1044953870336065550) (lf 15906709733) (lf 15906709733)) (node (lf 3228003) (lf 118758396526630) (lf 3228003) (lf 3228003))) (node (node (lf 88859811120685952352403462) (lf 7527091336166825705524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 140754334613612) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 738672807629848598) (lf 1957999) (lf 1957999)) (node (lf 918828892922937388) (lf 1108004268743245892) (lf 918828892922937388) (lf 918828892922937388))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080930868) (lf 1153049061244076102) (lf 77978150488493595035746308)) (node (lf 7046733833) (lf 7379562420672666271798) (lf 7046733833) (lf 7046733833)) (node (lf 119310502109321) (lf 7305586267904576503816) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584211025) (lf 1153022669743390742) (lf 7584211025) (lf 7584211025))) (node (node (lf 9597722763) (lf 94568200896536) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 963882476215369804) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879316) (lf 8781541966586139164680) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303352131776) (lf 1071964470836232224) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 12147957909) (lf 7896026205547059920926) (lf 12147957909) (lf 12147957909)) (node (lf 35737953542169) (lf 1130538755930636302) (lf 35737953542169) (lf 35737953542169)) (node (lf 6375989279) (lf 6051207674188580175886) (lf 6375989279) (lf 6375989279)) (node (lf 3260741) (lf 972886382169604132) (lf 3260741) (lf 3260741))) (node (node (lf 972878684850651272) (lf 123156845821996) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 141300197744825) (lf 140754334187576) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040927463) (lf 118757188173844) (lf 16040927463) (lf 16040927463)) (node (lf 3219847) (lf 9002893914660080746552) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 12886237248) (lf 1099008059235991632) (lf 1409359877)) (node (lf 7315234853) (lf 1080963973643878454) (lf 7315234853) (lf 7315234853)) (node (lf 59928820162573) (lf 1062924286098145288) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662547) (lf 1044953870872936470) (lf 16443662547) (lf 16443662547))) (node (node (lf 11610988677) (lf 7084369463003828371480) (lf 11610988677) (lf 11610988677)) (node (lf 103916265447589) (lf 16107044948) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 9003056017858387312648) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162383) (lf 17180524576) (lf 3162383) (lf 3162383))) (node (node (lf 87421443301511) (lf 963857187447881758) (lf 87421443301511) (lf 87421443301511)) (node (lf 105565532897432) (lf 1130534358420930582) (lf 105565532897432) (lf 105565532897432)) (node (lf 140752589668568) (lf 8560027918612425900046) (lf 140752589668568) (lf 140752589668568)) (node (lf 3457359) (lf 1098997067341004836) (lf 3457359) (lf 3457359))) (node (node (lf 122056462221454) (lf 8265006131814288850990) (lf 122056462221454) (lf 122056462221454)) (node (lf 46734412161093) (lf 1130533262130511942) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789388489) (lf 1153029266679037972) (lf 132506789388489) (lf 132506789388489)) (node (lf 107212584894488) (lf 1107986671322398776) (lf 107212584894488) (lf 107212584894488)))) (node (node (node (lf 1105927) (lf 13691805772) (lf 140753864687732) (lf 1105927)) (node (lf 3154436111) (lf 8265060184905422045248) (lf 3154436111) (lf 3154436111)) (node (lf 61028331806791) (lf 6789149491433807593480) (lf 61028331806791) (lf 61028331806791)) (node (lf 974935) (lf 882795691481792544) (lf 974935) (lf 974935))) (node (node (lf 11745222795) (lf 83568521494552) (lf 11745222795) (lf 11745222795)) (node (lf 93694038668630720082395158) (lf 118756382826504) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159866572952) (lf 76971182915596) (lf 123159866572952) (lf 123159866572952)) (node (lf 3490079) (lf 1108016358136594464) (lf 3490079) (lf 3490079))) (node (node (lf 7896026202252887867526) (lf 95669054717996) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056363) (lf 17180131355) (lf 2056363) (lf 2056363)) (node (lf 1925315) (lf 882783597659455502) (lf 1925315) (lf 1925315)) (node (lf 3473755) (lf 7305793449980110340134) (lf 3473755) (lf 3473755))) (node (node (lf 1351717) (lf 1008901980485697582) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 138005085618292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110016382146554406048989228) (lf 828744798566613014) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 86867056287774) (lf 8707755023276515573828) (lf 86867056287774) (lf 86867056287774)))) (node (node (node (lf 13355835527) (lf 15033983072) (lf 13355835527) (lf 13355835527)) (node (lf 385069) (lf 8855355999663247949896) (lf 385069) (lf 385069)) (node (lf 62127843418185) (lf 9002839845076273135624) (lf 62127843418185) (lf 62127843418185)) (node (lf 206716105818216) (lf 1107976775717404704) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 10134659219) (lf 94568603549726) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 138003205947404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 972885281047347212) (lf 1810525) (lf 1810525)) (node (lf 3522869) (lf 828752496758816804) (lf 3522869) (lf 3522869))) (node (node (lf 10330428900450345598984) (lf 7527172396562072010796) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 532543) (lf 137999850012710) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 9003074035555431710734) (lf 16443613413) (lf 16443613413)) (node (lf 3195245) (lf 140748629082150) (lf 3195245) (lf 3195245))) (node (node (lf 1035927981531652258) (lf 7379562419573154644020) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874311) (lf 1130538762775740532) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449731119) (lf 9002749780780306956310) (lf 7449731119) (lf 7449731119)) (node (lf 11544059948) (lf 1153049061109858372) (lf 11544059948) (lf 11544059948))))) (node (node (node (node (lf 1597573) (lf 963870381587324982) (lf 127557845188688) (lf 1597573)) (node (lf 7046897673) (lf 7896071254737473241142) (lf 7046897673) (lf 7046897673)) (node (lf 972888033719779464) (lf 8781325793804024987656) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584161873) (lf 9076680872263355498518) (lf 7584161873) (lf 7584161873))) (node (node (lf 13624270987) (lf 7379481339386699038744) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 117661435084876) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 118756383260680) (lf 65426781003847) (lf 65426781003847)) (node (lf 3293443) (lf 118760543928352) (lf 3293443) (lf 3293443))) (node (node (lf 17044108140563) (lf 7527136360068471586846) (lf 17044108140563) (lf 17044108140563)) (node (lf 3825639449) (lf 1130504671472320532) (lf 3825639449) (lf 3825639449)) (node (lf 14967038111) (lf 891790796242812942) (lf 14967038111) (lf 14967038111)) (node (lf 3211591) (lf 9076689887159191650340) (lf 3211591) (lf 3211591))) (node (node (lf 12617678988) (lf 7084369475098456277038) (lf 12617678988) (lf 12617678988)) (node (lf 140750441922748) (lf 118760409694235) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577847527) (lf 140747420729364) (lf 16577847527) (lf 16577847527)) (node (lf 3408255) (lf 972886383511781432) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4630683653) (lf 918844288233209928) (lf 140753461166160) (lf 4630683653)) (node (lf 130303739125925) (lf 8855401025763917086774) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 140746615422984) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16309182643) (lf 140751985098774) (lf 16309182643) (lf 16309182643))) (node (node (lf 13758734477) (lf 7527136356769936703512) (lf 13758734477) (lf 13758734477)) (node (lf 134702591025301) (lf 131956428636256) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 9003074032256896827400) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293455) (lf 134154915053600) (lf 3293455) (lf 3293455))) (node (node (lf 118207768879239) (lf 1080950779504394270) (lf 118207768879239) (lf 118207768879239)) (node (lf 516123) (lf 107756703186971) (lf 516123) (lf 516123)) (node (lf 843811) (lf 9076536752677232869390) (lf 843811) (lf 843811)) (node (lf 3375445) (lf 8781695104366632828964) (lf 3375445) (lf 3375445))) (node (node (lf 53328528793625) (lf 900815588220796974) (lf 53328528793625) (lf 53328528793625)) (node (lf 97926681079912863791333380) (lf 140754334302278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131957033582792) (lf 1153030366190682132) (lf 131957033582792) (lf 131957033582792)) (node (lf 1080971123154092056) (lf 1098997068683182136) (lf 1080971123154092056) (lf 1080971123154092056)))) (node (node (node (lf 1543626759) (lf 639043) (lf 9076861061328427384936) (lf 1543626759)) (node (lf 96218744414351) (lf 963875879145553984) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197523471) (lf 972868788104249352) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986667575) (lf 1044925280483049504) (lf 7986667575) (lf 7986667575))) (node (node (lf 96217938911371) (lf 10201235480) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407757334) (lf 1130534357481406472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765570287955020955674) (lf 1107962482066194444) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3277089) (lf 140753998102560) (lf 3277089) (lf 3277089))) (node (node (lf 18143619768341) (lf 810742496564248620) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362575917) (lf 1130512369127571492) (lf 4362575917) (lf 4362575917)) (node (lf 8929278100447367282850) (lf 1153029266276384782) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375457) (lf 8707745999584586399782) (lf 3375457) (lf 3375457))) (node (node (lf 125906229502117) (lf 1080959575597416494) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 1130533264412213352) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057823917) (lf 1044917583901622294) (lf 132507057823917) (lf 132507057823917)) (node (lf 10940039198) (lf 118760409792580) (lf 10940039198) (lf 10940039198)))) (node (node (node (lf 7305658333200028598407) (lf 6641539518842936737816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 925743) (lf 13422411848) (lf 925743) (lf 925743)) (node (lf 12396716465226540220488) (lf 882780299124572168) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2056435) (lf 118759604289568) (lf 2056435) (lf 2056435))) (node (node (lf 14161207443) (lf 783713202218582046) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1130537656284774412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305037) (lf 1153030365653811212) (lf 15101305037) (lf 15101305037)) (node (lf 3440955) (lf 8781478931584518651940) (lf 3440955) (lf 3440955))) (node (node (lf 119307280507029) (lf 109962706092076) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228243487) (lf 1130534359494672422) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 6051207677487115059220) (lf 16443547813) (lf 16443547813)) (node (lf 3244399) (lf 140751985229862) (lf 3244399) (lf 3244399))) (node (node (lf 319525) (lf 900818886755680308) (lf 319525) (lf 319525)) (node (lf 44535120437257) (lf 6789068426640514777096) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957436268774) (lf 747680006884605974) (lf 131957436268774) (lf 131957436268774)) (node (lf 819750800632234030) (lf 1153052359644790852) (lf 819750800632234030) (lf 819750800632234030))))) (node (node (node (node (lf 1597575) (lf 13087719478) (lf 135254426697808) (lf 1597575)) (node (lf 11611234443) (lf 7896107283534492270646) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 738665108095631368) (lf 5302231115) (lf 5302231115)) (node (lf 141303419347177) (lf 8707754997987748134934) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1207006484530044938) (lf 7895990173451506008088) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 64324987297813) (lf 688206) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248672278) (lf 1098953083654373384) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3547567) (lf 1107994367903711264) (lf 3547567) (lf 3547567))) (node (node (lf 47830836371463) (lf 8855301933377975222302) (lf 47830836371463) (lf 47830836371463)) (node (lf 106115288719541) (lf 1130534358286712852) (lf 106115288719541) (lf 106115288719541)) (node (lf 12986944728738600452128) (lf 1107963581577822222) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3342663) (lf 1062939679261327396) (lf 3342663) (lf 3342663))) (node (node (lf 120958896734348) (lf 819750795330633774) (lf 120958896734348) (lf 120958896734348)) (node (lf 581699) (lf 1130534361507938372) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 7231952420594004721684) (lf 16577781927) (lf 16577781927)) (node (lf 3539327) (lf 9002902921859335503928) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11074084997) (lf 13422362691) (lf 1071984269159415912) (lf 11074084997)) (node (lf 130303739076749) (lf 7527172407557188288576) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 7305649318299359805448) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443654372) (lf 9003074039953478221846) (lf 16443654372) (lf 16443654372))) (node (node (lf 1171471) (lf 8855301930079440338968) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 1130493675550572552) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509721) (lf 1153052355618258952) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162391) (lf 1071984262045827104) (lf 3162391) (lf 3162391))) (node (node (lf 118209782145171) (lf 123155906297886) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548467) (lf 16844980256) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 8781397854696597929998) (lf 1990885) (lf 1990885)) (node (lf 3359063) (lf 9076861023945032040484) (lf 3359063) (lf 3359063))) (node (node (lf 1297089471455674392) (lf 109962840309806) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 1026932878649893058) (lf 130849266335771) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040960235) (lf 1071938082557263892) (lf 16040960235) (lf 16040960235)) (node (lf 783715955963707422) (lf 9003056044246666379320) (lf 783715955963707422) (lf 783715955963707422)))) (node (node (node (lf 4764917767) (lf 123151745450051) (lf 1153055660595642472) (lf 4764917767)) (node (lf 131404458746023) (lf 12885590080) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644899552838074382) (lf 1153012773199069192) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 135805928128694) (lf 140748494503968) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 9530605704) (lf 131951596797976) (lf 9530605704) (lf 9530605704)) (node (lf 105015777091735) (lf 1130481581190922252) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056413) (lf 972867688861040652) (lf 2056413) (lf 2056413)) (node (lf 3227943) (lf 972868789983297572) (lf 3227943) (lf 3227943))) (node (node (lf 31338296188951) (lf 819749695416352812) (lf 31338296188951) (lf 31338296188951)) (node (lf 1581245) (lf 1130533259848810532) (lf 1581245) (lf 1581245)) (node (lf 7315693637) (lf 1044913185855504398) (lf 7315693637) (lf 7315693637)) (node (lf 3490145) (lf 8560181054193896308774) (lf 3490145) (lf 3490145))) (node (node (lf 1026919682161262724) (lf 8855446057362144362542) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 963880284776317062) (lf 140754334580840) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8855504637150434525356) (lf 6125057705276382412822) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 819749701120606252) (lf 1107993268392165444) (lf 819749701120606252) (lf 819749701120606252)))) (node (node (node (lf 9740205143286557491204) (lf 711652309242986520) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7583834157) (lf 8265105225299742343240) (lf 7583834157) (lf 7583834157)) (node (lf 5839167571) (lf 8781532959386884407304) (lf 5839167571) (lf 5839167571)) (node (lf 210014103650366) (lf 1098979471933243424) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 46732801155093) (lf 7084360459103108497438) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772813337) (lf 1130494775464869902) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338135) (lf 1108004264985149452) (lf 6510338135) (lf 6510338135)) (node (lf 3408193) (lf 7305793448880598712356) (lf 3408193) (lf 3408193))) (node (node (lf 101715094446217) (lf 1080958476085739564) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575599) (lf 1130511270958104632) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 972859992816402452) (lf 7449944167) (lf 7449944167)) (node (lf 3482023) (lf 9076861025044543668262) (lf 3482023) (lf 3482023))) (node (node (lf 319497) (lf 918833285667848244) (lf 319497) (lf 319497)) (node (lf 12101532530700077006856) (lf 8559955857719852957704) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 131957436235950) (lf 7231952421693516349462) (lf 131957436235950) (lf 131957436235950)) (node (lf 11677491246) (lf 1062958370958999622) (lf 11677491246) (lf 11677491246)))))))
set_option maxRecDepth 524288 in
private def p28906 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c443aa86e50462463c14149159dde24540fe8edc922b46bc2ca81c903e207cc1c1803b1dde022c2da80dd0ad2394c6958f23071624546f382ed0cd23c9248ac115034606b448a90a1062a24028dac34104c946ce2da853f0cb546c61be82ef067e0e4a8d7c4131e3546b62ca91ab882246528d4c78d0d7d46961d280472349469e2de85cea2db164c1d3840722d9460e8c1871ca34b10fc1e1443d887a10e42764f2789123c8a175cf271e3d0ba617482eb06a11c5638a8f1ca34707240f947158e2a3c6a8d0c593080646562b585b48e2b465478682111dde1c548cfc1ff1db9467615b86448e2b01541cf81c90b2a43bc0f98de705ca3c948ba87150f1a1a8478d8055005645dc03f519b84a217c2874c2e503e505d60ba90e88bf718642c785faa333186486d5189874a4622793c61f1e4d465e1128350a32b164c1d3840707c1464e316865aa313012c8c451918b2a43ba8c7c38b1ca54636176918b895a197a015c02b00623c041d2856b231310341e251879e42187479351858e161c5a8c1c7550dc146060c28f1aa2ff138c220517d8a9a18028bdc5dd222f153431f44b9874e101488b44b7896e138425c50cd80ea43322bac62d0aea155a361c39d00be0fac24c91750d86049a8bcc575223145de0ae8e528e370e7c1e981250d871b0c38d51758b1612641e9517382f645c6032808a85ef167403483e285eb0bd41a282f6a2df15a42da46b38f021aca8b6c4ab07c545ae00a8011029145a6008814a87bb0e9c1ee46c38ef21b0a162c06f07c10b06162833f0581459e289852aa17301d485c51658266145c25a516389520f728b0c9f522bf0d541ab895aa2bb39dc0a8c1671b1d05360a8801b0299456e0e3804503b1191e18e83191149190e323853f0c85179601080ab211117862f2853d0bc1456631e8a5ea2af1a1c29751558af207822fcc5bf0bf1454e19e91518a2a06ca8a7c4f9227507d61c2838703e945361c182eea29703bc0a551498a7614f42fc51478ae242c2331c0ef0225197e32f85470cc5451627c852a8a630e9427b83c68a5f14c426c852e8df31e7c19d87070df1450e16987990de71e243795141874a15e41e3513f8cba196c17684b2a27b0b9c259513b8a2a14aa10fc1cb043e00a289cc58f0bed44de1bf8392a26b16341e8c39f07a13ee6826866d1f7144ce1cf806107a544c61448350a25f19a47d9512d8392166c2ab512b871e1a1a894c0f7094a121a893c59b00ce07c2892c08b00c60392891d1130e61448638a878d0d411e4e3c987950e6d447e5e1911d8cce2f1288dc3fb07de2b2a590cb8d05322c8239dc7890e7544661d2840f222f01041e251098aae19dc31984eca10315bc30d85db210210fc88485dc8f0f163c2d9469b8d361e1a88ac39d076d0f361cf83cca2271e3438a5111a22239a40fb8e56a223082c1008e4a9af3058c0ae81691af1443e13285faa21b12ec2655081a21e186c2b785dd0bb6186c34285270a4a1a1c1ae856f2222110c27585fd215a4204851821d221944462b7843b0c5e18fa887c61b0ade17742ed86870d0a0d7427b91090a5608e427285fd215a4204851910d8c820aac1a8510b873a15741fa83b6a2131a1c1ae85fd215a4204851821d0c820ad41205107883e13cc21a46db870a1b6a882c19106e604640d3510383220ddc06181a8a203193c33d50ff8ebe1d8438150fd89e2146a87dc7430d990e6e0e3803f0aee0ad40ef439987360cf41cc50f980960f0287bc5c508490f9603983e4a1eb147c879c67f0d8f41dc3ab44af8f121b1a1f2c3a7095e16741f250f18ad60efa877c1c905c607ca148c29106a143b614482f0a1d700840a550e981de053a873c40321c11aee3c786baa1cb15e402683c2a1c71d5438850e18b26437236cc0f106a11a6634c86d8a1bf0e9c1ef50dd874e0f8286cc5990b42099a866c3a721b11b2e86686caa10f179c135472fa10e1cba86dc5bf0bed43662d083e0a1af167c0f950d5839207d2869c0f5029143460778148a19f13e483650cd8f2a1d5a865c54d0c81432610e826aa18f1674862c3a707c9430e1d385a107c943060e485a103e942fe1af8396a17b1c34356c7810d591cb63ca872ca1771c3c35ec7790d791dc63c087708ddf13dc221469f8d3e1bba385c78f0e1542e62d081f28e7f1e5439f469d8d3a1cba3a3c7610e8d1d0e34d87428deb1d1c3b086f4a16f13ec85ac35f033941be27d906ea1670d7c1c950b18b7e1772317c6770c5e13b2857c21d04cd16c62c885b08b7314ec32e45b78b6e14ec2dc50ad8a8e15342fb50ab8a7614f42fb50a98a1a420a853c5970cb9429628685e90cf5428e1ae8392a1430c9483a509f839607341a85071a0e20e3284ec21d048d41c6838867ea137108c276509986ae25da374c7910dd1425e1d483ab09d9425623f849ea1270a24848c21d06c20d42847c0fb02d542361b1810f0335422e1b08246a11306740cc836302251b6e09881b08bff1e3436d45fd8bfa15142ff47058d3e1c123b2c5e90a1a194433d46938d261d9429c50878efe1e6a842c5110cfd420e2f4867ea1030dfc343507f81de00a283ec6fd20f71e5436550798f3a1b3e3b086cea0ef1e543c9507586b60e4a839c361048541c63c987950df941be05e906d86ca0672835c46b0a02147a291c4210881148629184d10a41) (ReplayFast.packedGroup 6 0xbb25acc07123211dde03a90c087bf0e94872402b99ba0f7c786802b00c23b740e4805b1a561ddc620806516b242e477782e303da035412e825721a60d44791c32d06b60cba78dc1c9029a03540f64cdd87be3c3401580611dba31043bb817919ba3bba6f3c12900510f7e3bb8c4100ca0e9c78d840909560f7a6cdc0cd005109260d080ca848b09141a0824898833c8c3bb8f1b1b36019c6f3805f18823c32791c7771e36366c033802b1883168420490dc8edf01a486242f780d20aae2cc90dc83e710241d384a905ed00ae78d802b0ede3c940f982011db907ce62082ab1dde1ddc01586671e4601940e482e303e6424e2a3853b0c7d1dbe1558eef0ede3102155c31d055533760158cdd1e3531061558de7235e366c3bb802b21723bbc3618c409e0315c48d248b38706424a371c0670392449c2cd825904be43a2155c2ab1e351b0e033871485570aac6cd42b78df61b8a155c7770556060401e8f0d0056019c4598de721723bbc38a86a51e4a103c3338f011e460adc1968113058e03ac36148b3805622cc7778cdd8cd63c942cf84ad19b943a60f98f2185b20d42155c2ab1b37366c76e4e538b2e196a6cdc20100551c6e020840f22e50aae78d877721d2019c786802b030a0aac1f383eb0116010478042ab8eee43a40c280670e2a3c940e48d9b00563c342c08b590cce3c8c8bc8f011166379c07684990e361b0c16381ed065a0cbc1ad82ab06fe0d447298257237922ce015877700ce1c5479286671e4606140e48f0d16b20b8c0f681f3065a0cbc2cd835b05560dfc790835104ae34ac22b8651116543d638c86b30195435e28190f485db072417690d6a1d33bbc85cc213005507d60e481f50359179627d85e48e2b072438a4f278b3a458a78fc7590e731e4439c4f1d80ea430a1dcc39d07713376176802b0cda19843168f22922b072448a4c419e4a199c7918957856e190a48ac2e32171225e04984ec8efb01bc862477798820854015476f85ce462a38ac59f21d10f86316815b8b3e196a092c5bf0bb500ae78e81250b260e9c01583e702b60f8462043b782fe0eda0adc1ff02b51c46039916c82b73c740928593074e00ac1f3815b1db91b7e2c986dd874e0f8603483e082b701d41f04125824a013c786839f1e3a1b74620806500ce018c6f38edd1a5607142c686df0b1e16447908f2504aa115c24c82cd02b51b7e36e8c411e3a00ac78683e70b6a159c78f85b7024a018c69580671dba01946f3804f230e1ae6127858d038a0e7c22b87110eee1df43c086fb0e321b7c35c83d503ce0484065471188ae16f430485f08dbb04940158f0d07da3c0478e83e70ad60f1600f801107891afe3c7876e82b7079c8c183d4824b3c340ad81251e351abe3c686ae85d71e043bb4125873e00ac1f38f1d0d7e06142db86a50116180c6cd804100763c0466e81250afa16542c785911dba3c8479281c504a2018432881e70dba1e3c3b782eb0dab08c42af8431234d049601583e71e3a16dc30185b50ab2159c78f82310862049438887550ee6173c2de91868d7f3c7462086bf0b2a467a35fcc411e3a00ac1f383ed232a3c02352c181076f00f404542838ad64622092c56b1e02156409280370775056e0ad83b68017002c091415b9e363bbc78e86a51bce0a0c78e859503923bbc01583e70d7e31042da81f103e645bc1c18f230daa022c01e8d9b0582049414e815b11511b567918de71a563bbc0c08e53035a366c16081a3024a0a7448346bf84223bba352d18d1e4a1a942b489148d4b3c742ca802b07ce16d2350c23101410a0e78e859503923bbc01583e7050616d40f8916f0ace095c7918f1f0d4a00f401d86a08d4b3c742b38f1f1e463bbc01583e7011603740c086a199ba09146cd82c10462049414e895685073bbc1088c4080570a0c0158069188201d48cf402b85063c7478686a10056019c76e806300ca013c78d8d2b1bce093c2c69181038a104c8dd81e7058e0b3479285910b6a14fc32e42a990f61afc44b402b9e3a0a0c0158edd03fe3102092c56b0ad23c9c780402b98821a84027807100da1a9478d80711bce45dc350802b00da34ac0388de70b2a3c34027801d073e2d6403f86a70df61c7c8ba85371e4a3c84172832d065e07bc1ad837f04b20d44154828d1b36198424a81248d4b3c346f38c411a561a9478d46bf870e06b2092c02f01da049403f46a582aa00ac0c18d9b01da01fc092849509323c94172865e8d431a8403383b68d43310478d8eef0d4201c41018edc8d433bbc1018edd1dde379c0b0802b009e01b46958e53034601fc35287810daa1c5234ac29d0912041229bc58708ae0f42092c6a10f1a1afc35386fb0e3e1a8c3c78695073e0f4c09283cf0a6e030400751c9870206b238ac38b03790a0e38a8c411e3a0a0c8e3c3a70b26102c1f051c5839242e28dec1a31a5546be6cd81571ca50a0e78e871518820a0c8d791bca387145c8e0c381036546f68de9181011600f478d819909f2133a8dfc3a5078946f601d9181011546ee1cf86e30df61c7c1e98495099546de1c2915085070a0c2ac91af236d46e606386b30e3146de2da8595076d463e2c885b2922b19a479146e586be065a141c283076f3b740fe8eee85073c3448a8cdd1dde46bc8d68f01006a16540e481f104960e7c2db85b50c06159c78f8431076e)) (q (ReplayFast.packedGroup 6 0xee243dd0c10e321cd42288de9099b16dc266860313ed0aa6015878d23a624043c691d31db643c409183031bca39440d182a90f2b29cc08e811b143a1e54491478d8f1a048c8c5478d805643c418191d7120a015c0919191222211440d1887b1dc21e3476f487b88a2015c6f142a990f60aa40d681e5070a22c24fbc51908f127be8d2808a878715ac1e149019e2644fc78c46d189c614b2181c1230996048c01586d1060634b2368c6d100821b06033808a8d7316442da4303805643c48eb8f1b0da215ac6f480e51e023c3c76f8f2b0d723cb42c785b48247048c3608181030a0c0c6858d131a4a02041c5890113ee34bc2ca916f03e2468c1608d3507060a7485989ee93ef084c69249019a4a07f469143038d8206140c091d7024643c401590f51202114418185951b3a45bc1608d771246068c6c38e5b13ee0a748d74d77858235dc4fb430380b600ac22883031db246bc6f14303860607f47254303924606b41c28381143a0c0c52049019bca36647288eed034646542ca8d9d22de0b0478a829d120143d60c2802b2252114487a80672206449c8d78922a24f440c49182132379440e0d68385070e07b287ac18523b5393e1af819a8d8334b436091d7024643c47278d9d00563c3c2288de91caa068c4914e4fa1e2048c8eb802b1e1e114402d8de91caa3b7c0d18de3a182093c87a46c19a5a1b048eb812321e200ac89386c31e1e11445398de909323cc2482cddf040237aa3cac38503591de614580f88d833ca41008ede82470554878802b0ef21b440c0818523ae45548c68de300ae1e540d191031c9e019c2ca8d9d234645bc16382c1120a114477f8d991e2a03b401b829d0912048c08286bb8d761b02482c3151209393e368818523ae463472784512329393e8aa8e4f22f716448d94e4fa206378c8c6879503460bd472791d90989440e77683e91dd5393e185890c93d313640cd47959c9e0fa47284779a1e200ac3ca8d0f0ef245ec6948d2d030206148bc91ad1a16349469a82c11a460a741649103210227a2881c58f23551de6034877923a11e56072803b0056475c3ca818123b93676033859503e91e56072803b23aa1e524f4c9e905ea16448d547958102477c8bc90f10056475c0c282c12302472c88181a31b3a06b41c3838503da1e526cecd9d07de46ea8f0c28f01f1477e8eb80e5007600ac8eed1d51e35476e3ca8ef304023b62536c48914d9378e6f283e91bc53786271852a8f1f1cd438646d18f1e01a43bc8f0307ea3ca226bc6d109ad35de6bb8de1053a37ba893d1271de1476628a81ae9e27114c2288f12a3af01a486f51d58ad646fa8e9c0690ef147466978d2d030a45e4692866d1a6936767888f391b3a114414e8904a39f108c04c51cd96ae13b28e5cdeb07de37928decdeb0346395a8ddc66d1e29392e6ef81a31c9546be6f081a31c99469601d80e4a33f10b488a4533a22a14cc1e851959db607f4776518d9a520fa469350f1a31a01948788015029e052c1c2803b007a06cc26c8198a25344a477651919e22080476d518d810a43c28aad1551e220fd477f50f180ca43c4045917302f23bc28c5c4cb1a5946261a0819aa30f16041e851819de60fbc776517b9a5e0fbc69451778b02185c1e89175a24611e28b6c6170c1e3cda878d17321e239528b1c42d221545561f783e91e091e362c086170f19450630b86151e69440e72b83ef1ca143c6032802b21be45cc88190f1224d44d687c85b6a1e3437c8789134a27f18742db513585f60e2c0fe8a411dbe16540f8912f86fe42ca894c2131e21449e1098f28a20f420469484531e25440e0158f1b0f1e46b40fe8edea203028c01450ada15a394a87cc683073143de27c8363033943c678784511a5943a627c8198a10311442278d329e373c3c1f78f288f2b084c0fe8ee08f23166c0f8478f9e1e0fa4781478d87a21c6439a84790f1314642664781858e05323bfc5a107c51de62c983e28ed7167c89f476980e23c6a35cc0590d711d9e02691408ec316fc84046d58c121b522bac3a50ae91d7e1cf91748eab199c897415182d205423a9c50922011c1e2319106835306440d441d38386074a1dac39d07690eee1ce83ba835706440d541a78322069a0d2c1910349079e0e281e687a70e7c1e943cf873e0f3a1eac39f07a91b4638386d08def1d8437b472b8ec21d7a37dc7610e551b263b086c88d4f1bec35346978eaa1a5a38ec7550e391ade3aa86b68e531dfc39447238efe1c8a375c7890dd51a463c886908e4f1e4439347498f2a1d22378c7950de11b5e3bc86d68e6b1e0439a46ab8f1e1aaa007c78d001d14e63b585388ea31da429c474f8ece14e226bc75309ad1d363a684d68e971d3c26b47498e92135a37bc75109ad1a463a584d686771bdc19d400f8d22003a34bc697001d43962b7917aa1a715342ee50c18b1a018422883d08a6f016c29b42c5874e0b1285cc1c722a9428e0e491269e4b0eac8944f0d80c244d2777c3a921ed3b7628791029a570e9487c4cdd86fe428a620c3a521e118e633b8638844f072c11341f1839207c20f7c1c903dd10961d4842483c3071c0f041df838e077a0edc1c703b507760e381dc83db07240f643c1874a0f021e3c3a5078d0f8e1d383e2852b073414a44878756121a0ecc1c703b10f0e1d283c2877f0e941df42ed80e2) (ReplayFast.packedGroup 6 0x34b601f806715f934a62b681dc9a4f11448bb400b80ae1abc8d4800b01893496270852a9a273fcc0e78d05048a1114116842d1111343e10581f7040e415c7bf8b591f8508ee11d81d895fb16542b68a73a34607c40ef88b303b927be2bc81de925f0d741c988b1868e091a3c8c57903b91d8601f81d88e3f01a48e346d7821e0d8c225c4fb0335111622284dd08951ad62ec86228ca709842cd90d48c6b03bc6cd914a856309843c841bd890a18d407c4123837a34b401581230e3e06f44f78d2914e61ad46878afd00ce0f9c2098d2f0b021b5c69286c31a6e126468991030cce34d469c82b10dc6420432988d1036e24ba36bc1bd0246104c1098d2e8d6b06f4091871f1a5a104c69782ed1a6e019c3358d2505c605d46bb46539a6642043059175079916ee1918392847308e42e180908aeb00d421683e08a671474348875887c311dc39987310e16444c299424980b614dc12991b883eb167c0f840cb844a155a064c0cb000e03220dec123005607d40de824907c2114402d83e71cae39540c286b484931c7c0de86c303ea016c015845102460f9c12484130aea1c641e883cf0ca63cc22bac0670b2a07c412586b30ae90926015871f037a1b0c0fa805b08a2019c09183e70b760614124859b2146468c12582e30dae0f441e785810ca63cea36bc05b08a21c643598a1d1bd61ad64fb9176849300ac02d84510d6a3d0429b82530e321acc1248a1d1be11ad602d84510b160f4438c86b30492440c1818ded04a6032c6f59177036e193c468424985c607b40a6824b049116ee01581bd03ea016c228871f02460f9c794858107a21c6435985750496094c8518f2c8aeb28740658de9034205e4171814c8607068c24c892e837b1c7c09181bd06060f862098e548607393472b866b0cda39741f08e5a837b00ac0fa84510e3e019c09183e7037a104c2ca841103e2468c125838306060bb4881857514f23c0c6f48f2b143a10ac30a86af0e6211da2bac02b08a209ac1a083931de237a41c581a312310c0e09183e703ea06f420984110056016c228830314f23c0c7988f2b0b1610ac30a862d07a10c0e091871f03ea06f420980670b2a468c0f8838300561144135834107263bc4798838b0c9e295a0dec02b03ea016c228871f00ce048c18185bb1de60e2c2ba8f3b0b3e0bb40f88deb237a092c0af80cb0d6a1b5c0de45758246103c782802b03ea016c22883e70b1619a41e88f391e7a1c6439a85750ec2450479a842b08ed15d601581f508a2016c09183e70b160f4438c86b31e6e22c412980cb0c9e46f40db85748b77048c38f806703ea0c0c207802b00b611441f3858107a21c6439a8d270c2e084c23b8efb1dd63bf421586671dea3be43b085ba9a4f114402d858107a21c64359859f05da07c412580cb042646ba2ddc45100b616041e887190d6645dc1098efb1dee094c06591af036e193c2bac17b11a10c0e02d802b08a20f240e483e7082a3bc4794866b0cda160430b8f311e5e0f442cf857506061c642dd8f2d05d6349a6c3d1850a6d349e12985f09a171b5c35a48b188a23cdc8b691750a6d1e362a285da83eb1c7c03381230f1a342c1d685a511622d5c72884151a4e06143618f170cce3c5478c8d8723460b8c6f281f51b321b8c158c2b107220cc26ccc1a300563c4c327892e9b0f048c3c68d0b11621c7c0158d270d863c5c3338f15075a169420a81851ca2019c2a3853b0b3646747898d991aee379488181a302ae21fa6bbc18500ce0b8c0f6814d065e3c8c1bf89e90365349e776866b0cda3c5c1f08f149a47171c048c091044d22c601586170e3e019c09183e7081216844588e551a463bc448a86c31bd247140f88f3105ba092c3338a1d1e5e3ccc357873108ee109c2158f2b0ec215bc1358225043a178a691c66b0cda3cc48c98f2e943b015c50e4d0b9a163c442098f0e9a1710242058f2893df1c7c03390c28e3f1c7c69181231a5a104c1008d2e8f030e041cb471f93de00ac53981230e3e1e046858ee08f03016c22883e70b02185c1e887190e6a11e428c84c91dbd1c7e01589ef00b61144539812307ce163486087190e3e1acc15b8d270826093c06587811caa068c6f44d2782460f9c4f7802b21821c7c15b87190d66163402d845114e6093c0658781040246f23c0c78101951ac62af808d006a08c404e90bd222901661278059011a00d421680c70d621abc3558731013a09f423b49ef824627bc0918d270826102c7874d31a1561e1a693c123232210241008f288f0306843c081e69a17104c76f4a798b1e4662539c089024528760d180ca93ef146426449ef9db6102476f478d93de10243c649ef9e1e101478149239e1a448c23a49018ace16ca462c92f023228b2461c341033922c622990c50b323cb243dc59921891e563198e528f1b103c77f42a989ee1102091c2a900ce048c4f74789891229e2316d12308ed133601a9162860718b472942a98606048c878802b0f1a474c1548d29099a4204691858d1a1e01740158d130f2a23141e981570e32342c696873505061e2469385b70c06186423d842b1a611e562c78499236634da266c2a90f1a474c6948d230606048c78687190e6a00ac2668d2c85530c0c09190f100560aa4228887b0f2a377a43dc2a90056048c87883030f1a21ec01584510f2b1e5446143b98ac6))) (q (q (ReplayFast.packedGroup 6 0x27e4288915485430a844fe43398b760ce41bf9215061609bc4cc52158b760ce41bf838f242a0d1415089fd242f043c8c58197057602b42bb81dca42b09bc4dd52138b3e07ba19cc5bb0726428417d89fd150a0a86512914106b20dcc143833903a20a8219cc3390dcd484624180f8a3ef14441bd865723ed48068789200a41f0d7c2dd520d80da07b2905c5a920b9482671c81a31ad542161bd9084867341dc19c520786b2074418a82a4a40b043c0cb520386fe42823c5d0f10f16480613e89768df3194414386f90cf947fe32791fd8ce2415c33e51f782421a0483c81aa8f17249c8fb878b150d47ee0e882a48f1713e4341878aa3f3194472451f7950a06dc4645087817e421a0edc57303b547d61be90b2a3e70a1c18082a0a3e30c941cc4f3f816a42da19cc5031e7d08ae19c822b054147be20f8436a3db132c8f5c5130a591e2e296852f0a26132a34fc69f0f1547a60f4914ca3cf190c82745d38bae174c2ab51e5810a03a28f1c36f232714248c951df8c9e47761b7867c8b770df42dd50f1a1e2249a8d5cf2d093d3d062818f40a1e343c48d58a46a3a70d940598197020e0434040821f23211e4e23f864f091e1e4c33e51d186f6464a057c4f70a55029605780a4a10741dc287c50f06f6420a8e5c2b105e946f62f5867e814b029401451bb89c6111a214c429091546e621184472367110c8d7c571237d46ae78b81b9150946a62888f40a34b107c219516d86c245b2054c4f90151467e2858121233b195484a40a9a19e066c02180a9020e00a28b1c36522c546662cd81eea32b13e40cd4f1786ca3c5a8c9c64f0cf946460598197048e0904086918d8ae6077a8c5c10f057d45de3cc869b0ce543c6878835d22ee02cc0cb817f01d145de288837b06ba0e4c1be9177144a27f432883010cfa1e6453e869b230318f4338517786ba45b608791638166065a8aac2870ca2079416886f30f323d0250fc64f0ca2287a8a0c63d14f944a66f08446a1eb018c06d50f1919206d40db90f121e93cc60318f30a24f1764890c0b7048d43c68788a849e2f13e478b50f5a1de13e452150f181663bca598cad902ba2cc2167c24f059d43be1b28f16a187145436d4f3b870e3cea860c37b0cfa42f683c81a8a103143420f845c8e5f17bc33f445d8cfe1cbc22e507f85860d2c12150759e5a1a02831c67120af1a6c3cc46fb8df61e72823c6f70f3940c61bf8396a02714341e5865708fe126a7f9c4f91c9d3f0e31e8aae9eff195c33e4f4186ea3cfe328867c9e7703548a84f378b2a07ba798c03f01153cb63a3879c9e370df485f4f199ace3ac40d18e2e9e2f02cc0ce4f1386fa0c7c83a4f0f862a27ea781c04903b13bf608a864905e53bee2b681da9de713e485a4eef89f20672775c07321bd3b861be83230729014e028805300aa37d276dc17322953b2e2b68e4b807e0772720c06b20fd37ae06d808f01d132e603782aa87730114074402f89120ee2007cdeb005e0ac40078f7e856301b4158400f801e07fc65c4deb801e039a469c04911a537a628b81b28017068c0054de383ba07c445991a29bbf01c48774dcd808e0f026cec37d214135c60498eee9a27089c1a84d0f8b8e089a682c579009a46fa253c4a7094213b25f2c0b703c128760268afc8e971ca43a548d38ada1d3615981de8acb159488a46b78aca467a354c28905e514de2c982c4819315ac20685b4805f418c0078cb9005e14dc82b86a90d6e341402280c88dc315b42da46b78a6e415c008800f197207fc10882091efe3f0c79f8b59009239046e681592062003c65c802d2026438420390468d531aa479f856d07ce003c65c81ff1efe1ace2ca85b48d53003c1048cb88ca70b7c1974537801e085465c40598b4207c2016c58700aa00b4227805907a100be0078cb9005e03261048f3e805f003c65c80c91f8600bc0ff8f7e8193003c1088cb8805f418c818800f19722f9410a90570ada2bf45ac81df009e01d40368e410566404c6b88dcd07e200bc0ac853700b3448403f400f97ca411c3a68fc3001e00ec02c841320ae082c1008f3f1efe08ec37180c884770abc11d40c9a08e0164204901307ce003c3a68fc3030a104c82b80dd1ae2016c2c0903108a20f4438c86b31a4e3b2c30b90630c46094c46981b701910166007803b208e1d347e18185011645cc027806900ce018c72090131efe35c48188ecb0b1a093c0fb820108a23cfc82b8a1d0ada1adc35985b503ba1b8438c858f046a079c1ea8269023a226a007d031208e1d347e18185001e01042079124801f34143298e411fe60e7401a842d1a1e344c6b8808d00ae003c034806720263dfc1f4845100b1003e3298e411a0a411c3a68fc3030a0edc0458dcd007e03b479f81c3045a003c354809c9a27411c3a68fc3030a194c7208063076e022c7658dcd007e055c6898f3e9a1f411c1f384090826404c82b805f0c2e08041f08f7f089e11440339063056235c2329cd050e9a3f0c82380650e363fcc68783e70812104c809903120ae10b426686170e1a1cd410084771efe113c22882e320c6194c6b84d0fa08e45cc01f8d0f1e7d1d363a68be5040e07f479f8d2d1efd1d3610990568e771cec3a64d9b8aee077a6ccc28907060bca6bbc4d9096934e629d90dc9a6f0d8484e4d35816e1112699c12d01f134be03281790115) (ReplayFast.packedGroup 6 0xbca98bc36f262d4c7637e931ba0ee464a98cc5930aad4c5e188838c812b096c04a514386ea195c8a18f7ea62b15cc9875313808a4c462b681dea61f00fc0ef4efda0f641dc77e834b210d4c361b4838ca10f0dec843527f86e649fa985c04d13dd4c262b48640a60f01146cd530589c6110a51ac65114694c0e1b790a8a60314441bd81a6a48b0dec92252f786c6485a15dd2f7007e0aea2b2c3e70ac9484e1c6907d24254bfe1ad913687af0f5c20d40ab844602ac8e752fd8ada15a416052fb8bce4be605f8268a17b42141bd851121794bde15d92e503b94bd632b8680a32f19e48cb514d84ae4532979c5670b664bc62a285dca5df179c8424141828204ec01452958cee4a52976c26b04ca343e2cd91a2812b025468752eb9e5a126a974c48309d905ae36684af02d54b9e28486571efe11fc08e91aa9dfb14441bd907b20ee3bf2972c2bb0aee0afa940c28925014b8e3ce86cf24cd127e26a849ea5c30e04850445d8a1a117245ec319063a22f211fc23f033d4b461b082a725a14b7e2a4854f0bed4b062c892c10cb94b76108821503fe3d2a96dc1fd18a105be0b786cca5b3137c93e52d79bbe4a5c0d64a358c9e28d296ac3eb190d4ade1bd92b6a5a7317c1008cb282df12bc0b752d1846e0d42967c1f7183d4b360d8806b03654b2e1b081110172065a964cac304262b4a963c63f05794b162c8865ca5870de48c952c18a7e16ca156c2ad06a14afe032814ea57b1bcc16a52b7843a099485780bf0bce4adc92252bb84d609942cd92b980ce468a95bd07921094ad608c82d2a42714448824777a4261ddc0f68071096d050e0a181aea5071764122472f8a1a1cba3cfd2830f3d3bf69388efd034d4a8e0e692a2a56707ac8575087a10a421c92252b188623e128ddc4d923754246277908c844319e411083509bcf04bc6f340d98516424206bc0d901ad4abe31f82bea55b042c0888028a557489c0d852a986960d0406540d781ae00a2953c10900514a9611292a0851b0a3431c46c98d921c0a951c28b005149b6033926ca543099c94b826aa53f10842118226a53b011c20e40cba13e032c1a8529b808a34a294cc06d0e294a5e03691a2a52b0a341a846618a7e14ec330529386a2427c110855683af075c1225291a47a4412947c047078d4a3631985568edf10743b78414a517019c0f65289812a089a943c2a706a14a161598244a5071c141c6512186ca4482940c38506a149fe090850b034d49f61b1819a8be717cc2fa855697cb010c5f251d3a2da474a2bac3e90ae9123e278848e84570d6411545e5802617928dec3792379488627f9094a317118c91041a58a160692860c51121811ade1b1918a805b0fc4016403380661ada938c51124e13dfe1ba8f7e8acb00e42b2402f806e00ba76dc0651db508ee022823a9e4f0e9c793475f80be1d7a93dc38122a149e622b86090b0e094c2de85f09f733ee4333866b1f6d0b5e2b982d68f2301343c8477f80ea1dfa85cc04d217149de1c09218a4eb13cc238851ea4e7094c842527186f619f27bfc5091efd49be281851c81530d94054526d80c609a2935c7570a3949a61b080b31166137c0cf52678a16046c0d352658a2a1a0c29652638a3a4986363867c89a3134c268836f0c9e46ac33e525f8366086292ec4fb03390cd624b869085af011411f81e085ab0b5c19a82d488b7141c23f845b0939496e2b9823d03b9496603280ef02e6053a92bc4a90cbd495600890dca4a701ac06d525180f2039a872c61f21c94936022924c8bf7159c2fd524f8b560862926c573047e0772925c4891395492620984b0a48f01c417181eca48b14440d452438022036a920c78f222948fe03680daa47b41f41c6405980ea016225ac7150969349e1f78d26a35314448d49079220920f6306883c8d57113c003c42d000d17ee30f85b2813b16fc2fd400787d200d423b85750e66001c355809ca477183c2278476a10716542d9506ba0d6420c3ab42498a9a178a046c08d08ae09221e9c05507a548e62df912ca46f0b9432e52358a8a178a358c4310d6148ce3b990e3222948c62829204a45f16540f8522d83ee00aa2eac36d0719069608d81a48ba317442ea8556a45719e42e284eca4530d0c0ce5227827a050c0145225844609aa911c3a507521102910c4f323dd487e2818f410d8e14720a2c3850a2e05140d8521d8a8e14ec322521b883a105c2c990c482630e1409881ac8e8b145c09981ae88b7116c34e8744a433145c09981b0a42b0e140a081aca40b06a4900c6cb0a3947467ec8c9907da3ff23d0c1b90f4146061f483f718c5455629d854521e3178c31150cb81363bba787c5c1084929ee6238f35040a3b8a136c56f21961772134c26d068e09a2511c363240927ee28591d093f311fc3a449bd8ada07824ccc4f905411e2e33e905706224602378c64f21290cee27c908c84330cec10c8a46867743c413d8976867302d40cc42a18a2612fc295421986be43c4493878b24020a8427c819b01f6043c19c82fb0646086434181830a5d08660c8897514f627ec511837b0a220d6431e92070ca20a1c37386eb067641dc378821904361a0416889bd0bce078c1bf8266867313e40cd810f21f20e4c2dd8f0f13f60d9c1bf8a230a2245544df42a186be25dc2dd833907320e5c17d832506ce0dfc1508a211376)) (q (ReplayFast.packedGroup 6 0x137c91453bb975a4ed65cd83e9177509561f3803f01160d0c1a693bb276a095498553bb87ce013c55e86a50686137c0cd53b587ce013c1a78343157a1e441ef91270b6e2eac9dd8bc8957b2e645d583e9177112a61a7834303b2077c2b98246809f0f9c02784a9157a4ed401f806901164f5c9e2818503e64f0a9ebc4a9157a15e425c4255a2f209529dac03f00d2022c98c8b9b0f2245b498544a9809e4c642548b9b1a734c640e3857926f62e360ff8b728953013c1fd84a9275e34e43358667171a4cfc5e14d3989ca0e9c0e384df0cf213ac2bc9109178912a633b8b99174212a45d14ba18cd6199c5bf933f17412fa65f5866717d12af602793d5158d14e63338ad8809f4ed402783f50a71160e1008ac08a73071c9bd820116dd09563528185057d013e9da83f907ce15dc2b9853b0aba0e741628d39009e01cc03a8069157a2b045688ad515b22aec2c193d715ae16f412a82b727c62b6a15bc1c50c560b3429c82b703cd4ed698c83e727b22b4c0348d3926324f6456983e700d200fc04583a70cf213ac33b84e50692137c1a681c726f644242ab8bdd0b322f248b9818516560bcc5c382cb27694c660e3856d26314fa686682f8a6f719e433b83a726f54f9e35f85cca7cb166c33c84510c02098455d53b98cee4ee20adc67702b54f8e33b84a8a7c30fac01753df8c2e2b32254c59d0952196a9eecbb30cce2ed299fc677056a4cfa9edc59917594f661fb8bbaa7af19e41a783490b3232e41328600a7ab0f9c68253d387ee2e9a256c4ad0cb54c6633c8677074e4c629e8c67909d6139426f8ba317260e9c88453cfa4be2ce29e6c66d17852e36333909317194f2e2189114a793193c4d048198c9e20629e3c34306920e4c34352c58cee4b129e2cb9907ea2ee29e1cba30cd62dfa9e0c4ab1dd54efe9df83ef07ea2e4a9dfcba707d62e529decbc50cd62e0a9d5d3ab17094eee1f78bb8a77315dc31f53b596e60d3c1a4826717b209449da53b788a626729dacb8706860d241c98b430716265a9d9c52b0d114ec629d865aa75f19e433b81c7074a15e42ab53ad88122f229d5c66b17a54906215855f248211ea66fc22f19bd4ea61f4842b0abe0f440009114a74f164c2da53a59e2e4262937c4f124dd4e8e2f590d6a74306c410c530d860e4c329cfc515070206c2983c2b5260d4e761c58e92a73702d422251338b1a44ca919c431006a48cc36a539980563eb49cbc29f1b414b1e96391dca72b17a446a52618a0649829c9c06703e14aae1c092aaa72304641b99200a71f13e40cf5321850e4c829c6c38d21fe14821eec59307b94e2e29090ff262d4e26036922ea5a30de4931423fa5a2137c11f4d2780b6349a933c1b524cd4d1e1b993468e5f0de439747938a121e4a37cc3750df146461b2919087c30fa41f0463580d618d23c5c36f0f154b6615992d9250d4e1e1b192ad25460b0a9c2c375132d4e0e10581f71ed143ce28190f30a394e060db87c6a6ff31e41fa8ca485170cf4179410982120a2a96dd2db1e8e07fc63052db84224b6a933c36d24cd4df603983e2a6f716842ab48e3887e238a9bcc2ed096108fe1b082b3047d4dde29d83e2a58f4b1c3ce5261a4c2147a667c431199d31560fb820918a94dd63b38418a6e70dbc86b537187f23f5a964d2c9042208545c3536f8756154c2a4865d09614db6956819aa6d70eac2a985490cba12ea9b4c4f309e2270a9b3c5730bc50a2e241828a99f708bc1168cfaa22f15bc88b85e2a6cb15a42b682bc9dbf3b7c1e0536389e2297a9b0c6551c694d7e27984f1108d498e28192629dbf0d8c0888047032d315e96e8c570402084c6274c57a5ba31640fe8c68849314fc1244c439dbe315c0fb8c429dbf08240ff8edea6bb13ec220535b8812039a058c0b1005134ce2b98e4a85170a2c69952358a7648d2949c361252512160958484a5634ac47d452a780864a9a9accffb202e0fcc64b507f86c241fa947c571077d238e2b8928e91c3238447152018a0a48040d35287855e4a1a9abc4ff0a393ca6794935703f6083c62b53579886081476f4f299e5232940fc8f70a6ab15b435c535389e624aa9a8c4f314a54d3e03480e6a58f1cac28f41cd839a4b1a9a6c5af078d497605a925ca58f15542a192c691c723cc13788e28d9714141b681a98a3e1b2c0d4528986c615349449294a69748f40d452e589e613c454948e184ea09ec47052058a0a0db490252afa5ca4aba9a4c4ff0935421e83b907b043a0e0c84353478a1604840d546458aa615043225213836a484a9a2c247009246329a1c79103b6456c2225341a2b63c0c0cb41a5834a046c0b7533f8aee1902996d32d14154cf62b981e0a64b4c9450540b9817204340cb528da12e4a34276533b83da4a2c0388186817713ec08680baa6730c8c1cc53378242450a955c51725554bd61ba92f49dfb0e0c77e40bb8176066299ac267069e13b2884c59d2211415e82b867aa64714ec99151218bb2448295ac28705fe4ad28bec54722f94b8e1bd92e323254cce009802102251e061af8780a6632a644c785cb156d4cbe2b985da85a70bfc169532d8c7a2ab2318c6310c81484e1bd9212a6570e0c857507186de41c2242c48501f14ca683d9077210d4c9e1aa9316a5eb142497a532585fa28ea991c53d0c01273e2f489cea64304748a1531f851e) (ReplayFast.packedGroup 6 0x85c5c188d3260e2c645e1848910cd085e00f834f069208440fe8acd16de0374135922e818f001c063861d178d031e33c9138800f1c74594804f0cf219dc0e38007042e15b42c78557002e34a423b85f7069e0d0c301861d048e14d421580c716220ac412a80dd15b914d630e8be688ef19e430c85da842f1c7410b842b085a11dc5eb924d15e111de003871d042e10ac21684770a6a493430d8afa8a6b1c7410b842b276e084c1008b8916ea1b0c1cd800f0cce2f8a23bcb2915722f5c3508476842f001c38e8b290792013c10b8ab90a6a2f5c23b80bf0c2a29bc20c80dd0bfe2bc229acb29042e2ae400383c9009e0d3c1a184770d42026c1238535007e42ac0ee4535a76e10643088a6e88ef19e41a783490bee17f42cd8264842f001c0278603042e11dc9268af10c5a1a8456f4477842e180c003871d009e1dec5eb8af1018e2c241588b7303fe037456940c78abe016c228847707c21ccc39880030d7e1c2c88986af2752031c29a826f0b9d1dee00382170c06013c350862d07a608541098abb16021b0c1cd8b0f0cce2c32350c2b10d42080410a80dd15811a861008ae68c5b114431691868953166c3004217842e1c74301877b006a026c003804f0c5217fc10a84cd0426080438686ad0e6a11dc23d85190d121a84158859b27ca2c0495c803f063e12a2350c6a116e917fe33b8bd71612157c9e582b10e122dcc8899133092a193c7298bdc842f001c30d8b290ae6001c10b8b7d03fe2df41008ad3009e08040fe8b8707361d345ed910d163617fc5ee477b80b611442ba43d39612080457f42178cee0ac491c884308a22c42003c71d165219e40e3877b14d6180c10b8be1249a15cc2f18af5045210b4003845116160f4c56b8a7517b2084c1008b8b16ee0e6c3618be894eb187c5f643d3879219dc27284e9042a08440ff8bd917162ddc5ac8595253212ec59785d317d6126442442178ef61c74027855f085629d456b805500624454384871322261a9c10b821103fe01fc5c58b7711a62d6458f8159165d085e56b8bd90b02085c10283d317162ddc3278f0d17d529d638e842b0b9229ac3bd8b290c46180c0278679069e19dc1a181c70ada3b2c5d1845114ea2c2a535c77b07921c74594804f0cf219dc27284e9038e2ae45f0842b14d62f642b68615109629bc2ab85910b2a2fac5bb81ff0c9e2b5c9248a9494d71c743bd8b2915722f8421583c9009e16943088a8b14de114420c8b0b007e29ac29d81dd069e0d0c53ac0dd048d29ae2d283c9009e2ca4537841909ca13a4109820117162ddc6ef86c309762cbc5f5849915291dee38e8b29089e1dec5358b7f15722f5c3058a8b16521c741e4877b089e29ac0278b7f15722f5c3058a75083210b45798ae10a760d3c1a48b0300ce07c406e826a95c31c742168b2915722bcc1098b890e9a4c1c58e8be309122a7255cc679265d29ae594871d07921dec227804f0cf219dc0e3860324f249342b985e304524f4c53585d31072210c20c842d04262ba43a6839b163a2bdc244885094d71c74227924d165219e42b985e304524f4c2a48a6b085a084c10a820115d22ae4573839b0b3e2bdc3338af894d71c74227924d165219e42b985e304524f4c2ae804f14d62b8488a870b27854f4e0038af095c315cc9268037006a2b849e9874d04262ba29e1c44f009e1ccc23b527996521c74311877b889e19e433b81c70ada1dec93c519b8c1e21523bdc56d089e19e42ca877b0bb62dfc581c34f0692099c5814b7f8856181c5454b0396ea183c12889d08ef716542b6804f0cf20d3c33b8349038e180c2d68ba3085610b43bd8b7504ce09444db477ba49a4f0a38ecb290cf22dfc5cd856d0e3a2e742ed861f17491c765bf8b9b172a19e438e86030c0e44e45cf471d972a4f5c5cf844f27ae2e7c2c38b0316fe2e6c2b68b951652013c33c8677038e2e8c8cd842f0ef62bac38e83d100aa4f529ebcb030b922dfc5cd856d0cf20d3c33b8343038e163c2ab801703ba091c1588b6b03fe4f5606e8ac6a3372dfc5cd856d038e4f542be858f0b2a2e7c5b585bd23354f5633c867724f321642ab4ba3951629ac42185ad0aad2c0e5bf8b9b172a013c5818451174649e438c4ba380b619dc1e883cf0afa162c24a865b174549e633c82eb24f22e7c2c785f70c3a2e925bfc213042a08045bf8ac716d6019c38a93d4a30f016c2289186a7ab2e845d153d38cf219dc0e3924d0ae62bc42ab85ad0bb54f1633c93c50bb54f2e01a93caa78b187c5e353c38c3e2bea58ec42b085a2c749268ae0a76f085456a5237a5da4a2a22ac4550e9117fe2ff8b9a9e1b19dc2cf92368bff00bc38485ff22264f0c2be859f0b2e2dcc5ec806122663c3424a93b70cbd4f0e33b865b0cba1254172913316e54ede16385ef03cd1d36024874ca21b2f7c3338bf084ab07fc5be404f87ce095488683df009e4ed69da83f107da2e529dacacd07d22b1a027c25507ce44341ef804f22372b2c9e98b92a21b0f9c6828b2989d6137c221924d08812af688d8acd07e62e9a12ac25500c6013c0328067003e0f9c33c834f0cee0d241a681c704ca4f549df8abd174e2c145b68b29175a093c2b686b90aae0be45da858f059a4edc5d84abd84aa020402793d5277e2af4032801f07ce19e433b84e509d2071c9da856d0aae14ec35c910ca453)))) (q (q (q (ReplayFast.packedGroup 6 0x245678f848c9097219c31e881287ab460c1ea47ad870e06ca3c3c4f7244512de42584b7074e2cf41f587ad168512de3c383a9075612dc292852709d912de1d387ad096d1e1e3c3871d1d75212e1d28b391d261ad474447ad87ce1e262a485410b691e1e1d383a51d260fa4750477b87f24b5238ecb3f0d6a3aba38ac089082d1c4e3338fd88d7f15242a9865a8d6b149c29290968d5f0dbc1c646a7885e3a32350c7ad08c61eba326c64d108611c442a464d88c611ac425462d89120eea308c03b25390b7616e8f208bff019c1db45cf86be40c22c1c623048a25d225bceb11d460fbc74b425581ba05e40c28089219a019c8818219076e1b0c25b82551d2e39546c78eb91baa34141cd84991d121e2475b453587be02dc3c844b58416081c73c43d3840e3e9a12ac20b1d6107161038fb2805b16a42d58a82800f001c0168bb8800f001c01681c51775001e003824b881a34120e2c1c5005a2e0c9dc93cc838b00b400393af26160ad40e2859f223e001c9d781c50b2a00b45dd41c5805a001c3c8834f068607145dd840d07be08a689385b6838b07140168007178a4c2c15a86671785071600393af0b2200b45b78201177501d620291d6805b001c2bc802d2232071433c83a50cee44b45e680070af200b425c911900ea113c5d5407580ea001c2bc802d097244643b393af038a167c33c83a50cee44b427284e90962185c3c885a50d6a2a84985822903d628bc32b8bd284534a2c4e882751e2629620e2c0070af200b488c807504022dc2063c20104262da203ac02d000e031c208840f179100b6003802d038a08a469c8007275e2eb42ca81ff16d9013e171920c805b001c9d7804f0b2a4b2400385790e9a071433c83a50cee013c89693af0b2a08a403a8bd717b22c6c5a1924d02c600b45784229842a071603a8ad5249a03a2027c007275e013c0e293df0c1e2b4c2c78ad6838b013c30b860f038a001c1e993ae809f013c00393af0452092c12a83d38b1e2e3212ac055000e4ebc2be804f03fe2dcc5bb844f07a21c6439a923b084e2dc420683de84970d3c1a48ac115a6163c1338ad7089e09444db85ad13a108a610a8582842f11442278b0a838b07fc5bb40c79a0a001a03ac0070ece1e4427584df0b9202f42234007838e001c10b937b0ab201d42d081c52632092c03c80c7009e08a45cd80310856445438986a7219a431420e84ab1656014403f815d1685085e1258007263208545c641c5800e4c641d3824b165219dc0e3821503fe2f5c5b98ab9042e16842e94007800e07145d68229842a092a0e2c24b000e2e4c01880c71652013c0e3856d07a62ebc2af842b222a1c343b881c50452080c5d884b50c061e1a101c607234d07160038b93018e0f4c5d7842b049600c4027855f222a1c242b6839d0cf219dc0e38efb1a52005c2ab8595038a2db45d98203056a2e02125c0c71652001c0278679069e19dc1a181c7049615b498c8b9315963b2c12a83d3175e091c21584b517622e8c06e8476896b19e433b858f0aae212c30e8bb687a7001c98c8b291572187c5db4255800e092c98c80c71652180c30a8ab9175d092e003824b1596001c5d683d304a911de2298b0487a7001c5d683d304262e021e9c00708ed09561008b6c8497071c12583d304aa2b542b9937b0b05095600381c704aa12d49dc83a70cf213ac27284df038e2f2c5e785730cce44245e944b5807e031c594804f09ca0d241a6840903e6156c25a9173274247142168b2514362cd41668b4c896b00fc02784e5069210248b993a1168a493457143d384960e9c0638b29009e19e41a786770692071c5eb8b9b15a649342b98af126f6155c2168b730b322f641338251275a26d2125c04f04960f4c25a8bd9179213941a484091972497c5a144b5809e13941a484b5173e2e642048cb9279d12d601f8349069a14d48e284b50ab701a420481f3011645cc0c282f2896b14d403485a1218a12d41098b84896b13942748915096914d6063842b074e2ca402786790cee071c29a85990aae15dc1008b7116f201a420486a514da2c5229cc185011514d61008b7687a7092c1d386790cee071c5698ad70b32155c2bb8ad90cce2b6c9f18ad08497031c29a8ac708562b4c30385e70b922ca41a783490496188c4e383d304ce4b240378715267e14e456d4535818e181c2f385c91652013c29a855b0c46173c215923314de10241e980dd15dd0f4e2f3834f069209ac02c89c704a60f4a2e7c6070bce0d3c1a485cf01ba09ac02c820116d5173e2e4834f0686091c575842f046225e229ac0c70c0e17245cd842b0bce2ca40278623275a29ba0e2c57d0b1e16442ca8bb1176a2db42de862b038a1a4a125c24b04a2016456044778d860e6c9ee4255973a15cc5d093d0818f001c5d393191776031c0038ba726322eec1d3867909d6139426f81c70aee442499f93bc842f19e49b340c79786199c5e293e31771001e00380c71776085c5e18215042608045668b8316de1b0c88e4217842a084c566839b1705031e0038b290ada4f142b680070e3a013c33c834f0cee0d240e38bbd018e2f042c385bd042e155c2c88595178a2dbc12a8aed04ce09440ff81fd159a2e0c06e839b11a62c1c5e18b1908ae492a12ac1c50abe0e7c9e5870922261a4c3269132842f005c6948007018e1c741a78343048e) (ReplayFast.packedGroup 6 0x19362a785410c9a3cfc2f18bcb0cca21bc79f87e88f0f001c5ad464d95d21994437864d0a9e15042f187870fd321643f587e90fda08bc401c00709ca137c12d83a707520eac5b0844f23991fb6003822f00551fae003825b074e0e94231802b17822e545d3845708622c1c3f2caed01ba1f8e1048acc8f0f096c311800716be2ef4415841304122b52326c54f0a82178c26f864d0fe62ef2332c25b0a9e15041d386bf0cca1a0c29385250fc617743c387f3212e2ebc5f08bbd089e466a3f1c35d0d7e199429285270d06153c2a087e320de176a3f1d097069e2c72332c4f90cc91f861f783fb18e91f6e12d83a72076419c227901488ef096c1d38e951a2e114c74e421788ee085c5e08457160d11de12d83a7176211dc5d347c7a76a446a3ddc0b7088519963dd8f3f1e2e153c2a085df0fe615242a990bf06920df484b85130cca206400747bb84b6153c2a08f1715d2178c312436798aa00aa12dc54f0a924b7c12d886f06ce1a0c5b447538f8e1eac08d864f1c910d9e3a9825b10de1afc1b388330f7621041b784bd10ce21ac284864f23261e643ce87430d9e42545848115023a1f6c40f85150f970e140d843678ea6096c43788330f7612dc0da83670fb51d4e12d886f0d7e12fc19d883310ce21ac409866f8c9e14243c544d1841207dc1058c5886cf096c437854f0a923cec3004335a12e0d0c1a7800704810a5676c81ff1875097e2168d0084b7096c2688ae90bce4d7c14a8b79066a0e1c12f8b2e866b1e849b990d706f61f1a14ac54f0a92180496f8ae926be096c26885030bce15041bf85cf0c362ca419a80d505290cd69af8b190a350a561af913706fe140c2a08027003e2cbc0d691c309b2053c7278f130a361d343ab802b20ee1d4c3f6425f89a2140c57485e70a361d5c19a90770a2e1e8458d425b89a22ba42f3854f0a92180412f80bf01aa098412d826306ce19bc14a90a116190a562a48541002e154c8c881df00561f8c859835f06460a5432e87e106a219445e2466f8a82005c59f8e6503ee07f40158b251ce90d9e281836f0cfe1e74367836726e6491427987ca86cf0dbc1c48b0f037242043e6425f8a92153c30084d115d2179c07280e7011219bc3f2836706fe097c2a08017074a02cc0ee935f0056200c3f581f71ea1200e28193730cfe06e43ce87d10e5643f23f2cae90a92153c30080e70cde02242688aef0fc91f8e40181d10fc51fae41488208fcb153c2a08017074a077401585e310463a1c753822f0fd21f941d787ea904708644ba818521662c32337c01f070e2cbc0988745035a1364976925923111346574854f0a9219bc300882b01aa2bfc2688ae90d4206ec53592df0a92153c337860101aa2ba41c3882b1bd214641d383a510451fb640681d10fd91346574866f0bce15242a792df0c020e1c06a882b1bd214641d383a5035a04542688a6b104742fc30e84c9082913461b790f309e61344424466f906e118c3e68823036e1eec2f390850f321a6c411883708da086496f83a7074a022438a84c10832169430e886b161a193c33791f1109520de574884e905720ac421846d107120ae2318467106d208e57485e710460dec9af90f290471f3423187ca866b179c3ab875920ee1cb433f867b066e0dbc411882b104a107c19a84589703136425d4b7f9e7a08047744b798a9e15243004b698b9e18023d6c0d50f592cbe06a81b2965710b42158cd28cdb2cac33690610cd23f02336c6670cda3f1a595cfc520d219ac82f4873a0661fce43987f30b96213a14ac0270aa616ec850829496530d940598197048a1d348594b25a50e077a58fce87199e3a9a40cc65110312c760038242963743cc842836f0f8d2c663ab9077210a1f6a58ac007069e0d0c1214b11a4ce41f42ea47a196221e843d54b1183764e02326c3a9074a110432647e1900207443f04b0f904606e43e54b0d8fb606e44194b0b87e631da584c7bb24ce21aa582c85302361eba581c4c91d752bae1f38aea960343fc1c64aff8112039a1e9c20b07a52bee3ab852095f3140428287cc872b0c7c1ca4a6b94d6208a57bc5410aa618fa539c00714e52bd61d38517026605149b54af181aa2bbe05980e495d7133c4ba40bd87520e942ec80bc95cf009c00b836515cd2ba61d483a509f602d42214ae781662b8e089819695c311948f74adf8b523ef256dc685072d2b461b78ad0867313ec19c4ad9859a3e82568c355263a4c5a563cee503fe312255cc28906421ada224cf41103d02f627d80bd08912a56363851a94d7118c4124715874e0e9438a46bf89f22a542978a6b0d061694295913b0a261afc3ea87c706de0c643d2c64f22ee464a35fca6b152a14bc30e913b0a56144c35f8abb15720e9c1d28a95082e1a0c013801f0112052c3da87a50f56193c08d8e348f4b06d478b827b0f492aee42c87db10d6193c7568ecf08a6430255cc97510812a5653585490a8216ca545ca8b08ae113c69e4a8b9eda114469f4a838c9e214a53ac00716be082c5eb4a6d8a2612c2535c975074e0e9420a8840945f0a1c99b4a1b8a2612ca4e8c387243120a641183af10511ed63da882b036a1f524bac3e70a9215041d3897513a216d480349d1874e25d41d28fcb07ea3fea4bac3e70a9215042da83a512e9271e1168cfc92eb25d47eb83eb202d25d61f783e91fc5)) (q (ReplayFast.packedGroup 6 0x154e39790791db9119e00f87f48753008c35084b710de0e9400f880b24de1d5c843827b0fb9007e00f84b710de1a841d2835507524e2a011c25b003e1a841b784b710de008c1d280170f921f44278926f24c61d5c324864520ee04e43e684670e5e1f042a987c306aa4e2a2a9c3211b31096e00f86a1096e21bc0118af9074a096c8ee879d0e560ea4290425b8c9e21aa00fc6a106de12dc43783a50e2a007c9318553240a02fc12d8a828c8b008c32887c48aa7008c32787d48a93126474b4541896e007c4374023802e12dc57a8023074a005c2a485410aa6196c344863f1dae3b5440c8ab9109512de1d2864d096e21021d2c0170a92154c35a86bf097e13e419d86450cb60e9486185151032425c4258bee874b1ad42a485530d7e005c25f865b0c9a0e9c10c83a510ba2ba4327884710a211841e59002874b1ad43268219002e0cec32286bf097e0e943a9880d15d218f4424885308c20ebc7ee47538ea61444350836d0d6a193410c8017067611fc32791930f161e643a1849b0796201a3a9c6b50d7e005c19d84bf0d421f443ea866f0f851c76327878a8d6b21bc35a802316191c5600b84c10e291ad600b8af50a062ba49af86a10d6a214c42484630a361d5c83b91dd0e5e1fe406a813110311ad635a850323be1a8235ac017074e0e943cc879d0d361cac35a808908321694350864f063219ca35ac50315d24d7c1d4851a8c9b193400b46a1804620ca33ec0d50261193626186be88ef193c22ac50908fe13c428d875720ee1cfc33e867b09360cdc22a425b84b611da2bacea90fda3a522a7c0d5070e43221d4cae910550cd61aa830f0719085e28b87ac803f2ba49af4017802e21045758017003e1afc292825b0d6a0d241a1864d1dde210419a80dd0366085a19ac3a7074a1f1a00fc6bf002e13e48f640178aea005c00f86bf0826096c313825b0d7e1ad41a4864d066a454410bc217106d0cd635f85250a4e104c12d854f0a820ea41d280dd0c460cd437785e28c9b1afc12d83a70e3a2cf43f58b488aeb008c3438575003e1afc3c4871c8aeb007c35f84bd0c9a009c41084f9106e1d4c84b401f8f4221bc00b801f10862ba43508575082640822bac25b0c4d007e437825b0a9215041d385b3003e3b447508ec50c1a208c757401f8a9215042d9802304b6007c0dd882d0f6a482a00fc25b0f6e1ebc2f4920a802f007c00b886f0aea1f6c3d547b5804620b42f488248f57008c57486a119463ec40b483190f551a8601186a1037629aa2bac017003e0e9c1d287b50fb63a4c7508c37105200c402a825b1da2180c757844f0aea0f841068cd90856397c9268ecc8fb7005c3d047b58046096c1d383a51ce239cc6118e831cfa00c402a868d0c06106473a861f089e39ec21583e0802f1afc25e801f10b2005c3f98753804615242a985150cb620e43ed864f0f69009e26f84e50a59005e2a085530c7e1afc01380170a4e1ad41a68343000e0af4089819a803f15241d3801f074a105c3a980e70f4212f43f180d50d6a07c441e880310b120f600383668fc715242a9865b04b6150400b8abb1e2e1ad40ee883710061f8c015480384b60e9c401883d089e0824565483d84122b5a41bc023107a20923d0c0230d111d4e1d283a7082e008c19788370ea612f443787a110873abc3c4c78910b11d4e011832f074a0e9c20b88370ea620e6013801f02963abc6ee8789160a1f323a9c027003e052c01185490aa61ed432d8753107220f63d781b50f9920e632787da906f05144fb882110dd20a62a48541074e0e942d984189047113c42a48218a2a1fce27c852c8c9b1a1c011c7f3004619342a7854101663cfc2ed864d0a82005c4978245064a077a3f9c64d00460d742a7854101663cfc2ed88b10c9a008c2a7854101663cfc8598ae70dca176c94247a98b92462a354c37d0d511b1618f90ec8ccb140c8de40bd86f24e8a011c0bd0c9a0d7412d85490b76008c1bf821d2541008e2a485530c9a0d7405e85bb0cba150400f801721aa008c1c09277214220640ef864510963e040fb8f428047193400f802301b62bba224c0b3048105b654a8f40817b1994437864d04b615241d38553074a02f405990b515ee2b9c78984d90cba2bac0b6936f103241247f3904d20a233fc2b19233001e187c80f8415105505b6332886f0c9a2b9c78980b3216a136437280fb017a4d7c1ae83a7004e007c264936b01d2140c08a814900f20e043f9839305f6112428d87570eb641dc257816d0f511126350816d0d8a41dc22446a9863e1aa240fd1db040e082c0fb8f4a8d8f1b1c87e464d9e7e19323f9c38104b6152406a826b239209a41a08ddf07251ea63d7872f0f511fa627d844288ef1fa423b8ea90fdb115c68c47e984b611dc22784511a391e2612d83a71d42113c768464d8cca21bc326882b0c9a15242a085b50a9e15043c487e90bbd1e263c4864d04b60e9c1d28fff205a3f6c81183eb0fd220f23c4c7890fd21fca3c4c7890c9b19343f686650d091fb62a785410c9a177c3f688729027157c919464d86be1fb41f387e90c9a104c2a785410bc6096c1d383a51fae3fec80c901b0abe48cc42c845719f203746ae464d8fda005c2a081dd005619342a4801f01ce31540f891a3226e095c16e47ed8cca21bc42c8463109d1fae22788588fd3096c2a7854121e1) (ReplayFast.packedGroup 6 0x98412ad1af0c45056e866834906860e4c34485a500ba01040338349069a095438d808b05e612fc0ad44b780820f020fac1f505e607b215ec2bd0486013c25b867709ca13a43b593aa896f433415ec04f018e090a14eca0312b6172c5064243809e090c003829d1586081c55f429d800e08241088b52848712dc027800706860d3412185410579090e233804f096e0d0c26f824300ca1d4c352819a8487090c2b58283808246fa121c4670692013c1a183930d0e1b7c12185910b2a0a72121c467009e0a0c1a4834307261a1c30f861d0dbe001c1a78243069a19141778067245e09ac06e844112b5191696292b9053912b61829212853b18741a780070686187c12186450c9a1c52141c34906860e4c003834f0cee1394274829726120a743a982830daa060434384ad0c3e4b14121876d0f0e01a403184bb0c9a048a3c3c6a505391db601e86628ea70d241a1839309ca137c9d9429d800e1d4c5a98b63053a2c4a3a9cb2105360a7c58b47118ace15ea36ac0670d491a4e2ca92b88af7187c2ee44b7809e001c5ae8207170d0956033834f069248da02ed3bf2775013e027805d1e0248a202ec04f096e010402e84eb09be1a4c36a857b01160954388457b80ba013c25b82b70af51b5602e804f096e15ec03382b784160ada349c05d009e12dc349806900ce1b540fb857a8d271a4c25b4711888e0f0236acb7316da0fbc5b746b58f7e09bc3de46938686137c1db819a8af7010400384eb09ca137c2748b5d0af647345ad93e322f22d943338b628af7001c01584e506920fbc69793a1166512de02e84b70d26082c25bc00716ba085455f4441800e110425b8b5e888308bc1168af2809f0174003844116ba013c2bd869384122b4a2bdc34f0686001c1208b5d0af60ade0fb8b72809f01742208b9b17760adc02783e907ee2eb456980690686437492e9234809f0174003844116ba13941a481f716e62d0c10c925f27421eb40274441800e156415b84410d260fd4003834f09d60d0c272834909be082c1008b510d6a2ccc221824104324e8491a82e325ad1ad600384e506922ccc06e925e8d270854003820b157d1626003820104162d422bdc01700760d3427481c90bfe019c69780f901491106003820b16a90ade02e8007056e2d541058b9a856f137c275844100ba001c53a82b70af616242ac80170b12184c00386790cee10ac1fa8a6f041620d43118b630aae165c3338b648b13005c003834f0686090c33c867716ba2eec117842b0c2a25bc4bc87e707d2188c9ed8556856f017453a84df09d6110415b863b000e0d3c1a1824300ba0bec272834916ba2eec117842b0c2a25bc4bc83e90c4619d45d685e719721e0c0d99077210a239215bc4df09d61104003834f0686090c15b83f50ab3082c01542b7800e082c015842b12de08c4572821504022afc5a8806700760954045405d802e119c0038679069e13ac33b834309ca0d2426f805d039216545ac85570b6e17ec8b7856b0c3a090c22082b70ab24e8459c8b45000e2ccc117896f041210ac2188acd01ba2bb22acc06d0ab216249da90cd1725156600b86770cf207242ab85591e1a1ad45de8bc3178a18ac5e080070056070c1ce85bd0b0a1a4c3b686d50fc91ad61f483f700da16248668aca8b130d0c26f83b701ba067a25bc23115c90ade02e84670b6e0d3c30e834904d648bc03380e680bb119c33c834f069212dc02e859319721874887405d80ba1b7c35a878680bb4f8c3888593000e0d3c1a191a10bf645bc2da82430ab219345b08b5116be2d945938b5516c609442c485bd00ba0e7415b464d89be13ac220834d06920be40fb8b6f16f62dd45b5822f085619444ae44b788ce001c1a78343096e191432685b70c3a187c12186bf0e2a0d241a681f716de2dec5bb8b75089e08bc4b883e90ca22dac4af871b05f11c56003834f0692099c5b0802b16a2113c12889d28d7f001c35a8b5103fe2afa35ac1f704122b02350c6a10bde17a44ed46a1939a17ac550464d96e2001c0fb8b5a8c8b2db400381f716ad12de00384e509d24b1435082e7096612dc5ab81f716d912de96282e70b2212dc064864503ee2dbc1f48b6a8c8b001c01583e916a912de00384e506924e8459981f71669119e5ea800716ce119c1048adc88cf19145ef84b708ce001c5b3818503ee2df432684ca8d4319dc2c8865a8c9b13942748b591e1a12ea322c00704162d9a233c00716ce119c5ef81fb0c89119e2338b230c9a2fcc0038b6706860d241a6859322de2fc4161829f0d422e942448bd50e2219449f489ea8d4303245ea464da7c62f52322d0cd16f912b633b8349069a0bc417785910959150633b85690c7d12de00384b716cd119e0038b6708ce12de1038b8e88cf001c5b3820903ee2b742ff8b7c875745044fe43a9861e2c42058c04d0f2234dc4f740a7802e029c05843a7802e02b488043a5874a373c61181591b110e966bc8bf702ae302a12dc01522d104e609c825b19f210ac677425b885e10c47eb4139a03233f42168fe48047007c61681ff1cd1007e10a82011841005e1d4802304b61a841b784b710de0e9400b8651003e045409c920109e2205200fc0170752007c1d583a70c92096c5c0908c87531a841b784b710de0e942a09262803f0ea4328801f10010ea601183a50752119c2a9801f100d))) (q (q (ReplayFast.packedGroup 6 0xbc7618b4d249a15cc01f8d3319ae077c539925b046e084c2d08e811d3e08fc16e808d2516097468f422d805e3b0c5a682150402082c1098c351cde3974740803f24b61b8a03fc02f1d86032474882150402082c1098c351cde3974740807f19ae1ac440985351a3d01fe03f8b4d04761b8c767822d1d3e102475c422d9d5a00bc76180c90aba3a42114c155099501fe03f8c35041b00bc114407f805e3b0c1ef80331cde019c0178ec3007e092c75c4051851e4842019c02f04023b0a017c0331cde1dc4028807f186a0324748856d007e1c7c74f8eb9082608b46ca820d030a0e6c04585b51da6018c2c7802f1a3e361c767420d80660834737422d806639bc469820d83fa3a02028c3e700a239742b6820d274e3a7a106c0c90afd01fe01981ff1cdd01463598033845a30d475680331d02083472e805100da0ee43d14051845a039a019c22d186a2d646ed805101923a441fb86ab0daa365401b807f0d461c2c0178ed30066335c98387f68067032474880331cba0ad432146ab845a30d436a8d9502ce05647408b591bb508b63d380e50f4e335c3658e5d00ce0ac47678ead045a0324748860f0d561fe23d3c03b0f4d1fe68e38e9e8f4f019c75c84130a721b2c72e82071d011b563d386d518691e9e3d388d30fef082472e47a78daa30d41088e808dab1b5475c477183ee3972359c1f71cdd17362bc874c8497084c3fb40c9819239742bc824b22323ae2125c24b186914d61588ece819303242e643df84163972125c0c90453085476140c98192103475c40c9819208a42b586b2845339bc0fb8e5d01ce03942088534819303240368e6f03ee39741258eb881931dc472e804d1d7210341ef87a721ce3a7c6949311019208a475640c98b1e0322114c3611cde3b3c3fc821d04511fe6128844f136e0fc40fe8c350fef14e4740477183ee39bc8d68209186917361058ec28aff3a441f48eac8abb10ac2de860b0afe157422785cd27524f9c38b45cd8b7a1c343b885cc8feb0c8c32f4787835e06b426c87868fdf0ad46cd414f802a00440a7475f8ebe461401747e3807e1b0216cc2e305b203e23efd30b088906f625f8181037a196a1e9c3d300551f76188857a8fb745b48c8423d800e08f21d4c35507511f5e28191de8093001c024462d806e18b23bdc3f50ef50bfe17f93208f4f001c50e47a3800e2bf2362c37d0d891b5620986d4869f0d1c1a746cb800e34b2049c43b01251ad62b6930e8cbb0c0483145f386c617ca320c1b90d9512a60dc920486e70dcc95a434f869e12a22c4c21d224115ee580851c8aa30c042a84555816e4a0a0e5c7ef038f072c0e3844986ca11222a8c2872285152e93992448a8707dc1058f7c852b0a540fb8209189d0ade1c182f880bb114402e421b8a2a06c20e6c4bd0a5d07263f18cd3046208bc6624025a48a4bec842401d8aaa0adc1be854b0cba150c10d837f0702007401281cd064a052435a81c9038e19442a887a7023237c40fb8dfa8aa3072413781e50f4604646fd41cd838e0adc19e81cd0435150e15b837d0fbe0df41bf826f0fed0d0e2f780c323ed086e15b87ef07020df41bf880f0fae206c3fe83590322144410d86f8856f150c2aa87db06860adc32087ef072e1f742a881c716c608bc5f1871104162f6a15bc7db06860e4c15b831f0fb615542a5865d0a8616cc0e481c70af62df40fb8b668af715442a181c90396071c30e857b04ce16245b08b5116ca094432887f68b1307240fb8b7b16ea194411787de856f1f6c0e481c70b120adc5ae47ed8fda2b1a3f9cef5045a33923f6c20903ee31720a8c15118ce05945fe415182a2058c6d147eb8fd605740b18d7e8fd72ff40ab8c128fcf05a40ae8e048fcb13dc89442d38cae0b4a0b5c50b023605aa3f1c231045a39623eec80f0c7a218a3edc35f213d0b4e14382d28fab164c3be47d1a47a069a3e6c28923d11efe00c80110f7d0afe1448321057d1f2608d92008f8f2a5439747c5870e03540d647c3891a03ec93e47c18c7a1e4a3dfc51509d203440d747b786be13e477787b703351ef627f8714889b113422786910f2e19ea3dbd39f0f4249ea364c1710d920e323dac51522a2005c0d8416b836a0db40b581a68f5f0dbc93147ab85c64a2a11ec237047a0d423d0c08f0086005a3c4c1b30f0f0cf40ce476b80de437a3a9c445217200aa38ac4f10a390ea60da83a88dbf11fc27f849c8c9b13dc2964645825604d405340938b82024c2124017802e390231ac017255517ce00b936c8ba7005c9c345d1802e4a4a2c1c0172545155e00b92a68a83005c9564141802e0502274c0171bcd035e00b80d68197005c06544a9802e4aa2233c017247102a600b80a88883005c2e9434d802e17ca179c017244d0af600b85d0814b005c0524243802e474a10fc0170c69056e00b821e818f005c2ab4029802e00a202ec3ef22ea461a024c04915f9013e0278243018e0bcc033805d02b6013c12182bd06920d340fa84a900ce07c48b9871b00760d3c1a180070482169427584df088648d453a84410c26160a12ac145099501760ad8467009e090c27485a5219a01749e3804104aa12a633c84a889d3090c8668abc82b7056c179c2430b4a013c964415b88ce013c15e824306860d240ad83930d12001c79d821904162cca0adc5a5219a017402093c702b6) (ReplayFast.packedGroup 6 0xe8c27889150e291b7e2598131037221a4351c7d907fb04cc90c8745068a0cf41fe86a3033602b426d80f90e510ff608681070e510dce1b986f307f918d628b839d073e470c1c086e5011e06c431a80471d1212ac742448d880234aa22dc3a30742064428281b70a650c1e241813d02161de209ac12b026a0e9a098c3070dbe200c002813125ca21b2098c005073a0e8c1cf845b01f6043408387d910da2194098848d103a1cdc39f865726911bee394878688b72194002886d073a1f64426845b013602b405184e90f8a1ffc37d885688b70e7c1d08199032e1a8c26c833d022a06cc05f885708c6116a37dc7070df61cba39dc70710ad1b7e79f86de8973067419e8729035a1e2409784b909d11ca60688728826304c42638729819a00a236fc819106119c60c88865001b0e741d183a109e20032183c3070f71131e068921486670e8c1d0851d0dbe1d5c1998748860f131c18386711032209a36fc3a3074215ec19b85328ce33cfc42284f30ce1134e32784d2898f0c1c002885e8973138c1ef44b3800a21b2183c00510da1254002839d073e0c1c25c8b971722131c20484b3158912e61838495000a0e7c39484c7175212e456784b38dbe12ca394c30709e214241cf87290dbe14741ce83a3073e1d5c3ac873f0e7212740ac848c8dbf13c41ce83a3073e05740b187410dbd1ca63948ba9081e2b22394c401080a2b3a183c4f1060d12e60349377097112ce002839d073e2d0459d84b3166d1a9e1c085f91c9d12ce20084c683cb079416a410381fe12ca002c005020613d43534721816a3bca081c10310d219c6183833710290016081885b000a200c3e740058daa001441344d3862e19c21fec79924e10c1e1d1839f07421424269410387fa135c08183fd0a260c1c27c8e4f0a5a03ec3418721107611bc4304721873a0e8c27a848d0e7a1ca43fe887082071a9c1fe8307084e0d7c081839d1e2e1aec34185e11fb621c42e587f08d7713e48f546a787fa135e79f884c87fb20c4002c3fd000912ce31e849087fb41bc27c87f106de0d5c40a886905421ee42f2831b067203ec92e80b5067a03a403c803d0d921dc40da87d8800b0014426412781761a9a081cd2b1b9a4e3a004c4b30b3a0b12002c009000a453a004c865060e20fc3ec810309ea0dbc1ce83a3073e0e840c885110e921a443dc87210e6e1e5c004848b091a49c41fe84d6820720644cc8868800b001409384bf0013040c3ec80091e7609c43ff4127903221a2081c1b50f7100160028103097e1f4c28a86db0cbe00bc40c8651102d040e002842707120c1c1ce839f09961f643dc831b028a2074328802f24ae3a147398edf0655003639d848c80133c5c3f840058a2206441b78427060e0e741d1839f07421f0c27c881b0e92200426b86fd0e6e1e5c93887b1091a03ec00284bf21d2066c6e683531d0a0e340fe877f1cc100160068009000a1ecc24a93270ca2040c35d81268f63203c3d847c3860e14440c8836f073a0e8c1cf83a10f86206c3a4880109ae1bf439087370f2e0cd49388809100a122c24683fd8cce05641fe47c38f86206e27a88648f87144443283a1074606443a4873709f20e743e147b390321eca407c4bf1032216a3fec307107e11bc1ce83a1086610d42e5809b219e1fc23e9c8190fa5117e25e9156860f215c3fe85150f5a203c1cf83a10a1a1ffc39785ef0f321e6c379869d08be02fc8a891d9070a045440e8651060e093c16a47fd8ffa1f6240cc36f1029204607d80ff24fa204240ac3a3073e193c8c9850925d52036348880c9027119422e480f90621ff436a87d88e831d0439c848c8e971d2c21a44d783220e8c1d084d6901b1e5c8c9452989ee14a226bc4d7034d1ff640188690a261ff2405c4f901911ff63fe914489a71a4426947fd897a130c3fe87b31007142c1d1839f0c9e200c24d48078c4e104c07347fd897a21a428587fd10071d0c3cc89fa8ffb0e8c1cf811b0939134e3a087fc89270d6c89844918922134c2494235846a4b622a5d07b20ee152a400c3a107461a423fec64f09351fe62f7845c8fef0c1c186830111490f7e1d388c301310ad615a83de8f7f041c1d347b78a2a05040d847b583fe0824773414f829e34ba3d3c63909b6139c22387668f4315bc2e080c6803b00743d047a3803a1efa322c01d0c891dc600e87b48dab00743db43a7803a0e9a053c01d014d005e00e80168c6b007431a45f3803a17ca2e9c01d0ba51ace00e928c8aaf00742ab4541803a15020a0c01d028113a600e84e881af007406b4441803a11021a6c01d06990bce00e82f2857b007415e40a5803a0292054c01d0151087e00e821e818f00740634029803a00a2358c1b72721077611e81dc8d5701343f746a789ee14ac27180b523661f92351c19703320cf42fcc4d90361160e1048c5e839707fc626401d803a072a2bfc1fd040e30e20e5c1cb04f620ba0e3c0b501d100760e3801c8abb29ec2ae8f7903f232aa2aec20f03f6316a29ac36324b90f7e5958cca856b2c7c59586a684973ddc79981f9195108ee328802e846f193c017422d9f1e3efc1fa8fac841b47149bc41d58c4e16fc31440c9897a459a019c1d50b0500be0178ec301923a4401983f51d5902364f481b080ff166c13085f88067083461a802f1d860f7c03f800f006639bc033822d1d9e)) (q (ReplayFast.packedGroup 6 0x45492280bf0bae1d6c25783e706fa1aa48598ea301ce0bec03c8409081e190c4508e951d0e3aac3af81708baf141427982530a3d075e2eb81d68f9314843ad84af11fa0e0428b92cd036204f408a90b3074e228417d908f0dc9094e2a5875684a31f2412982511a7920be7b481fd1f4d20ae75482511cc9206e2e5888e902f172c47747fb8a32206a3ecc5ad0c4d1f462f488f48f933db41278d628edb0d5c4bd409982b602620a7c179029d07762b981dc8d2b00dc34a42b98c2a20aa0a8c151105d0ab615c82ac89270df4249453980ce14e2169c37505a51a5e0dd83348c5b158c316458599ba08741bf835d10751136286844c87470db43e8417382e61db2169c11d05a50b3e0db87c880af0e8c16780570b0a06ec0dc887c8b0b015c5468057059e24ac4e485011dba41ec3ab8715152511ae2358a9a80af015c1d182cf08c613cc2c2864106da274c325d0f304a648c2320c463126517b623188d48b0b06ec0dc887e87670d5c22d42cf87460b3c40b81bb11990b3e1d1805708c6205c0dd82cf11350ec618783550af50e8e02b8a530267118c52d40c1818206dc48b84631231045e08b8a5108c6296208bc46b08e22922060c8b708c622e202bc7d907661a5c4239369114223f44e4836d0c82141428f87590eae41ec0d383a30a321a2409993730b0a045c02b872713b2192c4e985e7018217b43fd83b1234a172431243a393c60e8c4e94853861e0d54838484f81f605c403c80e28d2f26cc1d9c8470fb20ecc9a9854b15f50ece1d988470fb2140c9b9851f0bde1d5c2a589328767211c3ec83b309e6245c2a98a488767140c3ec851f0eae152c42743b187660ec434b48518c7a03fc903484f8fb2211c281851f0eae41dc397891886d709dc48f41a986ee06a2167c36b059d213618d938c90970d5c98648478fb2205e28c8689060e205a1ffc3af07fd0b3e0a28517060e0b3a259c2f303610b3e46a88b5115a0bf414384b30e5e02fc3cc81af0de6045416747d98fb206e40dd884710ea21fc280887d0d8e2202423c7d90376051418387f70656211a424c89b0e561eca423c643115a235c31e8fac868f029407243078a2e0c1c1a380ad01461ca417981ae868f145c18387f90df60bcc39483468fb31f640a28847036e246447989170a0213cc3e34847916e225445c87b710f11fe61b18111032d1f663ec8a1126a205b23ecc50309e62a5428187f90fb11fc62f58a58868f06cc1a387f10f1121167dc904080ef3ddc0fb8f3280b301643bb920d251607b4267801100e201da421d3830055210602083c68c4308540ff8f7c83df07bc8cc85950c4120fe309903285370a6c9cb483d8c7a24e2151c885121224e418b80ff0c7a0a8a41dd2d9048120e626c917e906f0e0493b8145065a0e4a2dcc53f0b7120d63068ea89067487c4ce4051827e0142418ceb10402399a417d15d18551e3629d878c905b20ac811860d205920ae3048613204920a627988cc904f36e464b81591c49209612385730481026601480a5013106a606181a89047285450883af141d207620a80410835206e2678ea290330dbc2bd41338a064b1a004c1330a2e00248b24817828a0cac3fb8e828c0b40ac3029032901f010402581888fff43347b3407780ee1ffc0f7853b078d06a628281a89013171404b84248fef203c3fb8808902b2014827480f8fee203a408c147027e00a2407c31b0622228a404c8af062e2792402d15913e9200e26d8d7690030a2417c433586de0cd23ffc0771e6e1062156c00705591f6633f87d90bde3d044cb47fda3a21dec5858fc88ff30de49c247f189ba026231cc4810c711f667a08a128f9f04dc3e747d3a43e286206bc517070e06cc0d8813d01ad1f3e09680288f870f6420b47b98c7a12e625c8f408f6f0ddc06184b28f67140423190fc8d8f118c363872e8b07160c77447b1803600440894787804203c468942b783d60ada33ac63d0ce9123e31e80ff091d1de63288a168ea3194451b474f8d0a42fa0b6c50302d90236094810701191d2695e87988e8314fc869473d898602ba36fc3af086902e61b280b88d2f1a5c36f473b8ca225822f8c38121650bae32893c8800b17c41758004852319dc148470781f200a2002c0050e9d1b7e00287508d2f001434b46a38ca228b2338c5a70ce50ad615a8b1e8cbb140446846359e26487c514423b847628e2182c305252114ce1af837f15b5135e1c287b7011e454225cc6510cb912ce2f784632101123639784631529116e18d857a874711ac2f49372874308741c188b3256e4a5458a81eb08810e7e34185ce8477197c11d439d8e5206ca199c0ad0e5104c619c80b509f602ec08384b8801b043c0848a23074e04dc0408188800b04c44348333000a12cc1d087b9001a06dc3ec88570a2e470c0a28f3f0f5a02fc40e884d0ffe0dd423187f8801b0ccc2598503001a1f6426b80050f7212cc279845a801b0e741cf8517070218d48e181b101f6219400e800d216e2cdc5a0848d16750cce00284b30a0620c43dc81bb0746213427983328747140c43284fb03762044383433386360cca002c005096604c443486a3074603ec28186708747140c1ce83a3074220c493b8e4f0dca1f6427784fb0136064442687490e4a1cea002c4b30712140c00283a307421b7c43284f10a661a245a74707873a) (ReplayFast.packedGroup 6 0x285a22dc503135a112652b823b89e612320b8c059036e009428c817107fe08ec224865f029a1324489864f023a38d2224c3ff06be14040db8f132682242447781d10c8200aa1ffc0d50f5a1f1426c81cf05d3393c167d25901cd08ee0db893c82e308ec0b882e909fe13cc32782cf25861e74395851b08c609bc4c042cf93a62764231845482e30b3c0db81710f321d0c27f8913023a195484a893882e33dfc0b842cf9e2606dc16787970e72242449c847f091d067e7a0819e847713cc28183ff0f3a1cac28d84631545073e263813b074e422406f803d033101660128519039e0a4402c80d50f5a1f1426c8e4f216a03bc1d3806501cd01661bf90b30a0213cc28180590a3a1d5c3ad90770d3613cc7bf822112260bec1af8f130c9e19cc01785a505ca192a02cc50300b21d64374823b0a023c4c4c58a0910a22aa20e7c519004a073c148c6891605073e0128291089213cc012845b0cbe073a22dc4f309fe14743ab907705d21e041af80250a323c4c26393410992395422d822f1d66187c91a81f10c95116e961894e8893140c02c875720ee0ffe4ee872f15450ba61c080b321de1b9426c91c10362033400b82dd807a03a2148c29109e6140c28e875720ee0884167d2c311f90a4628180590eae27742a5893c846f197c11b422186f60b3a0e7c503243e14743ab9077046e067e4d0872f145905c696188f080af0ddc1674025804a05c4466402580ae085c0b88449004a06ec51591a9125500962248171004a067c3b681cf08d62a320e7c45b0891067e1ff85190d1e015c1c1821d06ca02cc0cf81cf0522091c00382210b7e22cc31890af05d20b74841866c804b11240dd83ff02e2015c28c82850eda0c6c15686af26a6009437e445b86de06ec426444987fe05c402b8449036e085c48b444980ae085c1ff8171122e0ffc0b8844923522842224c0570a0a0ffc0b88519004a1d5c38a8a4a87ff05c44668057042e0ffc0db817112550ffe02b821707fe05c454692e512560dec879845324610ffe02b821702e223340b8874f02e22a34290844925ca0ffc3588a2a8893015c0b8837f0eae24ac83b907b00ae4ca49229085069602fc22b8e9501ca039c75180ad0ab50ffe0b6890a87670c5c1ac91fa82e305c428b87ad00ad0ab6281836f08b505c60b88885055a06e40b888c102e217b41d9817109e60ffc0b688b487ff0d7c7899341111e22b40e8802a87670ab40dc817100ae140446042ad80ae0ecc0b884f30bda141428c851f055a0dec930865111690ece02b81710a020ecc2f6835f06f613cc9308651116a3c4c9a088ad0c86235c0e883fe8767140444742a38bea1f62148c365016642742ed81cf86ca08740598824833f087422441718e4605c40cf81bb09e6073c231921f1219073e279816d122505c60b881bb039e1bb20b8c1cf02e213cc281851d0182146a142c38306ca0874059909d104a0a44220834d2565073e39187590dd2067c02b81bb09e6073c281836f076623ba0e7c38306ca08740598449213a073c003823d11660a14151472382e2067c4904541819e034c014419f89e614140db851d033e150439181b70a0a1d5c83d9105050228f2391c54102e206dc282875720f644140cf8a3d09e641ac509454182e206dc282805900ae14640db82ac899f0ebc8d242ad804a1d5a0cfc1710e45014693482ad0891009683b92710c9242142f3907b2602045492280bf004a0e0c77e81e92652489419883410a8201441d3819f09b6136440184bb099e1024071472389e61464344837b036e14649188ebb21e602fc26785e7100d1bb628180588c7300ec04545d786623a0c2c2c3130c8d05c60b8805706fe175a184cf13043a0c220b8c05702e213cc3fd850111de3c4c48489390c7a03fc90386ed0e561ecc4994501843a161418443ff8c7a396a0b8c1b700ae13cc1bd81710d6243cc91885e7017e09a48e2882b146105c602b837f036e14041bd850521660bec1af84f31e26190c9a0851d24c643cc91881710eae1d643ae86490bce02fc50393290e4e1c8c134834b044a07ac31c80c707fe27f42d780e5140a188c04d87a887ff11b403e85ab07fd05c61bd81b70a0a015c28c851d24c643cc91887570eb619242f380bf265212bc134834b044a07ac31c80c7106603fc92881709067261c0e88e551cb6133c33385af1cad20ae23185748b0b02cc2c245018a0a0dfc10e932909e649aa02cc4f30a39015e02c86a900ad016602c85011199016628080590e9f06dc49545018a02015c35488a100b206dc47e850180ae1aa43a780570a021aa61af86a88a03140402c81b709e61fee48987c98c8205b23dbc46302d9140602c81b7028a14023afc39106a11d3e44287b711a91aa618388368a0324cc2798501091919ee2818a950cf50c261af80b308924d1437241e586120792325d3412221016602c89c900b2192c0a28a2b25ca487a325ca8d0aa624aa02cc64b00b2118c4e9464b80b2118c27986a908c624cc1bc84f30c951aa60a2921f146119fe1be85d78a321d3a02cc7fb00ae01642eb87c880b314843ab907700ae1fec28c850306f219fc2f386a900b220aa354c5210eae41dc39785d7028a24ca2ebc5d709e6141428f875720ee41ec9229085017e1aa441984571d2a4d6c75146a989e6141428f875720ee49c4324907b2602))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1de632787788cf714d408b40b981721f5c4ca40b98fae02e4502813107fa17bc138809912b2255432784f30cf502e63eb880720de203204cd16321de02e408384dd01312036138895a900f280c02c88ac8faf1fe40d78535004a045c44f8899113a1f5c424879c900709c44be47fb8cbe1d44017467b88c619ea3fcc1af0ff11d4632787508ff314d408b87f88c6318c4968465d89fe19723fcc50306c6497497288cd0fbf123446a41afa11a288c05680a3035d1f6e9ab931b0ead1f6632b8f7f1e5a48822aac0b70bb21f7c2aa47c3816a03923e0c35f26811c1e042817f0e0d1ebe29e918e83b700ac0ed8752819f04ac98f40ab819e02aa0fdc1fb18923ce41028ee481f30cfc07c47a9802a00440a9479f98d639ec0b18da483f71e7c0fd820f18b91e7e7bd81f9195d1e2e03590eb24a51e069bf8c968ebb004c9214429810e020c01442ef88523cb497a41f583ea0bba3adc75b050209d44ef475b935e09dc532469f810213043e1418b8316061c04484c48bdb0dec2f645578d3e19d20d7c4e909b613640d881af068a0344394855701f110a6284842885770aec0c342d3819e48920b8c50905a6195c08e81708e9f1d3c0b4815f182d1d3e636815d1c111cb618e8ade8d8b0c7c14493650b66420c2c886c48e4716a43d246fb8bd6273a182c369036a0c1237bc31b02d509661a8825905f11bd68cf90fb268d002600487448ddb193c83192c28dbf07c417c445d8642117204cc0b30e521bec09780988d6308743ed46af821a066233fc0b3048603a2320c47f208e4bd2290c0bf0cc9143e040802888bb0a2497b4221883e17bc22e41e5844223740f286830d76148222ec4f50c9e11fc823868083cb237c11088dd0daa233446e8f171036079446a888511ae107c232850f06f613d43cb845d0e4e02fc32045218442237436a88cd11aa236c44288d70a3f107c286819106f61482110c8c111ba088478b827b1111088646e8f1711ba088433f8f3b0a3d1a4613d888c8cff19b445088850a22235427c867f11b6032446b821908c20ebc34888b50ca249c43c58797115a1c9c1b190cb0be91a4627c80c90d22152c76f80d3028e384c0d18d4e8d23235c4568643062218f41988fac8cff107c442851103220dbc29088d68cdb09c44474665883e17a440946478a0e27e2148c1910a1611fc148464195c2026c07245f589ea107c23086de8a4313d429045ed8bd6107c23285ec8967145c25945ed81861172110c8dd1e2e17b446e8221073e17d434184f90a5a144c32f802f0c6a09bc327888c8c6b193c44f46318c9e236a2fac6831e350e861b083a08bdb237478b88c10ab709ec447454b86c649f408583a70339148623f880c8a3f223c24fc2711141037e18380de892f1e7c8ee448f8c1e3afa23bd0dd058a4d3a238c41d0b26105a22ac3150c8d10de7c98ce9085a3ec2110c8dd1e2e223c13e88de83cb4e5446f4117a5ca045a05ecf7f023a02f208bc1e500b200940dd8117152d079611081e5086d11263cc87432129079602c8025152e294c01280590a06112478980df07fe11547bf811d0cae1e643798743212a07944e1445592ba09bc4cd444980b21d3a21bc22100b2009421b8a53004a3c4c11b44378c6a2932110c22100b210dc50181b700b20bfc4958a2b00b206cc4e48a9306f203fc3e04437804a2a5a110c02500b22a5c9ab875720ee3dfc5158059004a2a5c110892b26ae1d5c83b92c3036627221cac35b0729088e1118028885304748ce41718dea425206fc365016605c43fc819721de042c26c872901bd0a4621486f68477146458141a988c606a20cfc0d50f5a131c3e284d909c604ec1ef85f282e302cc1b292cb20da065c26384df0216056c940405980b200940dd83890a320a4208bc64f0f5d03061aa82ac817b195c8d5405980b213cc012850302e202f408b847114c6146c3ab875920ee1cb40608f7f1425045e51e8a611efe195c08e87990e86425452e40bd82e2140c02c84f3004a02f408b8a69033e146c3ab875920ee1cb40608a5a833f140c22481b3135902f628184f3033e11c405e82210a361d5c3ac90770e5a030448c40bd88e2140c279891d036e49d405e8757135a421c0e7c27d12d1067e48f822114c105c6281805909e600940e781b708aa05c411d847108d6067c28d87570eb241dc396873f0e4e19940608f7f133a257c3d687c50b96136408a90b5013610dc327849e833f009422a8059039e06dc0b8819f01aa1eb43e282e989b20ba20cfc23b08e2140c2798a95033d11ae1c080b321de1b9422dc4d921664b340ba81b08477140c2798a3d04763dfc32b811d0f321e743a1872b2442146c2318a9c82e3140c27980250a32116c23881710a361d5c83b86651efe14cc4784171804a13cc22d847102e1116e51e893b1efe195c08e87990e86488449b445580b219fa19bc46308ed073e02c8025039d08ee51e84f30f6e2a820e7c51909921a1475d41b381aa06b20b8c16d121d030620f85e9214a42a422c8497066e1a4202cc02500b205c40db845b0366030206fc1af24b2037a0d9c503036603540d684f314b6118c28d875720ee3dfc50c41b394b608ec4d941ad870a06cc0d684d9039d03060128059036e05c422d81b70c9e246406084551235116e48e84f308b603543d687c514ae13640e7846302da) (ReplayFast.packedGroup 6 0x47e79f8a028203064423f84ff0c7a0dec4fd864f0f261e5c3cc879d02021ce43a1872b09161bc424d90fd023e11341f0413393ce240c4ff80c3140102ee199896d02660ccc05d812f001a14649a883950c86201475b836309822484282851d0eb21c9c39c8a4708da08ca099c333001a0d8c1ca83df0982190c402813320390f7e0978333124214141ca84f3001a146410c846d0a361d6439387390467297c4fa83af0c7a190c24584d5086a10cc11986891ff242e47a24395866602ec52943878c7a0c542d58557240d0d8e19980bb025e294c4908a6314be064452d84f3083e1ecc3238756866f0d640e891f286670ccc13d80bb12f60cdc279836d03721414006915f0fb90cde006895a81c313c4070433384f604bc47742fd88c62812167c503103103861b681b9059d02ee92e83410672041c05d80b509f604bc07085410d6e03a404091b901b503868e7850f01c10b3e28287dc83b707440ed42bb850e0bf48a141af8aa228ca0cfc9c9033e28aa07cc4e101f104be1fe81310a0604a409781af25ca2a4c2468a9e835f27544e589c326d206ba097c3fd0a0604c409782bb152e1b1c137897c857704bc094808d0c7a0c54376412f82520ff44ee8129025e0cdc4e9412f825204c44e441298f5a1f1406a84d909c604bc09483a707be1abc01441af89fe118c3e389d8833f18f418086ec801b003427884f3033e14d408b88ca833f4244006c1af001a14d408b8885052e06bc02b8535004a1eb43e280d509b20d8c0cf82cf033506be0d7845d0dae003448987c91255094e3a48f7e821f045c442400d801a043c0dc81b71182043c006845d0a6a06e450c8a530f6e296a0c5c0ab1056034c05391e50051043e00681b703420a5c28c833300ae043c79f80250992094c419410f86fe0c7c1c38394818704843ec400d852e003404680c309fe043c409857b0a39043e02c9091021e0a5c00682bb06ee030c02c92010242117450c827112c5043e14b80592122003415d83770186125428c9201022a043c0c5457b8eae41dc96182ba83170c940c5409b94c6048450c400d801a1a5404d84ef84f623ba04dc00d0d2a01649018920801b016422e87d3001a09ec4b1400d86da016484684ef0a0a18c40068059211a13bc28e87630e0a212c4c5400d80b242342778a230136043c19c800d0212130417d851d0af61d641ab876d21321c9c4c385f513011f4e02c845d211a13bc90185050fa6298c28e875720f6215a3e9c059211a13bc084832124061f4a42bd27f143119f62788986870f4bfc34442238f8a04bc094867d01aa0e1c04282228d2b06bc02c421d8c5a42ec34a40518706087402848558cc21ae2428c4f111ad07a61c181e9100121360f58800909341ac52d4847814e111241dc5230bed150e2a18b7e906f10fc072462187e2401a11dd061201e126471d42378c424b4a02cc059092a08dc11d48039b2e059c61b4237846e14647898688846f016424a82368447088c97647bd9c4a12647fd467b8cf61824306903c8cf74114309903e80b314d4012880280af030c046805700b206a444284950a3213247898253829a197c45a812126c106a644281b91181016608b8f3f037606dc29a8059122d015e02b80c3100e02344428253035118c6090920083531ef446b40578cf6201c0618057092a235c278863080af030c403808d04ea24849b180568187030c0d4883722da20ca41bc33310673cfc401c11711b506a60618803035120ae07380e50102029a401c325021304240878a23014602b41d387cf0102061a2f5c0850a1d12a600e818c8353030c79f8024826f17bc2f589308187030c29a8807011a04dc254882b106606e427981a922da200a419d16d04e223a2415c4f300b2220c0dc81a911a112a60618a62826f030c29a8a96818720ac06188070a6a20cc012916d09e6009408781b90212288c1d38137095120ce41580c3100e14d4012916d004a043c0dc83770a0a04243b692e514460e9c2bd8137810204dc17d8186818720ac2828535011a030c1b18025021e065c04d8a5314be0034260821908da43f43ac87270bea296a061c535100e20ac9a883772462030c52d482b8a6a02340128363021e065c05988e0895314141bb84a90af6030c1ab8980904b4494074481b81ca43d4074481389e224e2406c4f1153d201e15d89948d6f0224074463588da05b2199d0a1068a0c941ad921685770ccc046863506b60c9447e908d1e7e043c372916d09de27244ec80a3015a42846ce834513461adc15d8f4102da18ec3e787970f3a277439c82908c6b023431a88fd037226ca31ac333011a18d440389b313ba0db484887da900f23cc47c836f0fb613c447b46358666023447e89b306da1414084810f144645b43fc80a3015a0e9c4a787cf01020d5c0c382fb0af50cce4ca808d066619ec43a85191e7e3c4c0128893113e18d4264814d0cbe048471a47f989e22762199c08d0a6a00941998117113e21d444c81b906da13cc3ed40b9a5de188a046c08d017206bc4ca4333912a01644d340b9811a02e419988910cf73cfc08b43339e2614d408b88991052226c3db88928173023405c89930cf62252046c7f910260e04859835f101a0234073833301d11fe640987f91e7e201a409c7f9017227d2406c17902fe1a9a3f8c81f0ec2315a3ebc5ef0fe1)) (q (ReplayFast.packedGroup 6 0x297c53387470112130c08f837b0a12125408a809b031a0c8417d880523fd0c16238876e84430034213850914ce147c49085151e7608844d981e506f217bc1778a19070a06c408a864f20ea4252110c00d14ce297c8618a191e7626cc1b88655092a142432f83050f321d0c52d822120262f442618a46860b00345338f3b1366430c50c92f50bde296a167c6770cf2031a156c33d1161092e03483e284831fcc117823119b508ce27c927c83b7270479d8928837713dc89d418b8706033c0c541b980de21ea0d6c549005d06a627b87ba81c338cc0d18d68818320f448440bb908a18ec3aa8fb9208502863c080a1202e0fdc7f140a187f64dc202cc36502b602941204057801a4c92012ca35001b003402b906f004a02ec02c81bb071206a446d888f042e127a04fc7d70495023619e81b080b3113402b80bb001a009492e80b507b20ce4531833d0bca0b742594057811a016422680570142027c06091610559027e2788a06811b113402b8059014227d202bc059013e015c0d680e1011a0d5402c830f10260b3a070c05700b21414046830f06aa1754381872b0e2a0c141b1808d0a0a01641878355013e0db411980bf016a175437e8701095e015c9948341109e112a046c44d011903062458058811b140c52f87150eae41dc83d805700b2027c046858912da028405a81ad124249148428a5b08a6076a046c0590142015c04681550a321a3410b83de811b24849b1839480b302ec02c88ad089a02ec281885111820d541b787dc80af0ddc0dc837701c2015c04689b30ff203021bbc0e101762282125c9b10bd226a2070c0e10372092a19ad0e10c45092e0708057011a0cd402b80e10a06023428e824b26c50cd63ab876320ee1c14397869714b506e679f809e81c3113405d800d20de19b4460405781c2015c28180bb10ea201c22688f3066a1c0c395871511ed015e0dc80e10176015c484844d06f2140c1bb84f1076224821bbc92d123617bc42941b981c202ec44240e181c206e43fc837b0a0a113440383b1136506e607080bb113a201c05d844d091a2252070c55306ee141405d80570952038440683b11409038605d84a90aa606e41aa80e1119d12a62a9844d14b512361aa80e0891741bc04f446d8d9e118e3ce919287b30f64460445d81e6044a226cf3f001910d62ca82f4886701940a54199a2b63c0c0cc43ffa43a45ba145c33f05150aee29d877c836f135422c40c3883e191c39284ce804b009406182bb036e02840068f3f07fe4b8c47f43ff804a030c15d81b701420dbc3ed84f125c6241a0dbc00d036e06ec79f853511fd0aee00680c305750f8667d875287bf190c264881487b306dc0dd89208497003492e835320de0c3c16787f904e219f2061c00d1e7e030c14b80250a321a2405d85d6818700340618f3f004a06ec0db800d035a2482061c00d1e7e00940dd829713660c5c40286ec804b003479f80bb0186016401288ac837302ec02c824b100e154c45340c3801a030c79f800d01760f6429a8877037222921ecc00d057702340d6c0d50f85043e05a87c300c603a2061c00d1e7e009614b84950176146434486430992413c31e88d6801b043c04f80bb0186140400688ad021e030c280800d0f8202ec04f80250a32190c26488d70c7a3cbc0e8888e8187027c05d88cd0176027c450809f01860aea087c1ad0176027c0878059115a02ec04f802511b62b44087c10f037206b605d809f1181043e0d6810f01760f7c1ec809f0186233415dc025013e19743ef41ad835a043e05d810e835b02ec1f087ad01aa1f1426c8115035a43bc00682bb004a027c45488ab0fb2228a1f0c0bb00ae027c12580250cba009404f851909921a24321904f100a236c38e88d687bf02ec01283fe857702ec04f8025116a230415d88da87b3027c450424b80ae023443b4137826e092c47d4395909229a21b1c38314650cce290874485fb13a492942918c2e3b12129c9bf0aa629da119c1b9269502ee33f80ba8367195c129416d8fd6363a099c3170ce904a61ad86c4817b142405e411f8a121bc208bc129036504068b6845c818720a40f240a182aa016202bc29700ad027e0aa811680070284001809e817704044c380bb0202483c061863d0972258a061c0bb0266040408f800d241e3cfc278895512a2030c0b6895908da08cc4a94133817604cc1af81010a3218f425c86851dc2258a125c1370fa106be0d7823119bd06be4e38f2a833f12a40c7412f81ce00740744101817604040978f3f046604cc972920f001a1f040d7819e846702242608aff01d2023c05687cf03121efc34f83d9078e16bc20d41af835e18f48a08635146506be25c8a2503a211b4015419f94561ee4549413381763cfc006920f25ca27b450182fd02d904be08080bb025e003428c835f0a661a1477087c102661464342819f011213043bb824a833f146434285b703a2397c9278f3c8267003413e8a0c820302ec0068101023e483c0cf813315521ee451c4133826628cc09081ae826714142798132833f281c50480c313d904ce31e89fb0f2e1e7439c872b0522146a08fc0bb025e0034907890912721ee44894101817604bc0068f3f023e180c907813312562a5c97281011525047e05d8f3f152e02ec79f800d023e067c13e8a90833f02ec28c835f1e7e1a142e78ee1033d) (ReplayFast.packedGroup 6 0x264342933907321fd401680248133180c06b80090d16026409884b90bc240cc234846f0919009601285b720c100260ed80092186005c05e8f3b0c061f5c2fe80a90b6e197c3bc905a801312fc00440d784e6035a004c00909b644ea06bc2ef036e0ccc57880d68667005c13f83d885df005c13c83d884e702f400b81db04e63c5c4b241db84f202f2086c7a30a2a13e43df810d0e521e22054c1db0f4602a20edc0bd002e169c13c827312c906fe30a90348377193c3514193808e03a205ec0170179047e78b8946817b02f479d89ab017a3cec13f8f17129102f605e8f3b1e2e09fc4a740bd817a14541c281b1028a3cec4d689a9022a0316327811f1e5a429205ec0bd1e76225430189971352027c17789ad0eca1e6434d845f134a0c343288670817b04c40628f3b0342076c05e83fd138902f62f48f3b2186266c05e92f50f321d0c80989b50986453a062c7a321863cec0628017132e09fc0548942818b3cec30185fd13a60dd406281bb0a4249ea062c41f0a1a17a42328375017a13d40aa81a1260609fc332879b017e1a743a2845900b60ccc3208193168e06fc68580c486671e8c79d80a9129506ee2f4846506ea02f479d81bb066626b20ddc41f0a1a13d45df8640817b3cec4e58f3b08da430c4cf8375017a275425f8745037602fc33289c288db11b479d89b888db430c79d85150c061cf426189c3133e14bc1ba868724f602fc33289ca8893142422491dc833f03740cf41a7823627ec796811e817b193c05e416f8a220dec0b781a688d70db4236926688b714ec9784351a1b620ea174c817125508e608d811d1221005e3548016844f00f401d86e4833b0acc0cc41758e9e39f20a0c79f028230bc0b28c008283059c0b48d90802f005c0a0819d23921a9c06887bf02e906760a080a3015a13a40ba82e9238105d623580d50be2034436a84c902e905061c0835f032e116c0ce401787020d7c00b8197033a136436d91c103620b7410f4017898e045c1c080ad074e02cc0518141002e0a3c113854d0a8a196c36f417587023cfc36a835f004a197c80f8175015a0e9c05180170472089c691800f0a7a151482483c721aa43147f38f75201210ac1f4844f095105d60cb819d02ea17e200bc38106be143c8e081b101ea005c1a884df1c9d143e1c0835f09b2139436c8e4e8a0f1a2432184c11da9141615e88468a0715ac2b8862889ff424c8b742b9857220b4307861720a513ee370862289e705e438341f1810207c2278c0b70bb21112141c4110505133e1fb84ce89ab0e0c32c884c801b003437d44d3801a1d6a0f2c00d03c90176006805c805b003401644cf801a4902260c00d265912e600693308967003445e44af801a349a254c00d1245127e006894c893b00344f04475801a11d224dc00d156d12460068a98891b0034544447b801a11ea23cc00d08f1122e0068a2088ff003451d447d801a24d2239c00d1559118e0068a7e88c30034558444d801a2aca0dfc00d037d070600681c08897003449243e1801a299a1efc00d149d0f660068a428793003453243b1801a282a1cac00d11b90de600688c686ef00344c74371801a23aa1b1c00d12d50d3e006898c85ff003423942f3801a2a92150c00d13bd09b600689ae84630034555422d801a24fa110c00d150906de00689ba81af00344b940bd8bd20f2c23480bc8187004400d8ae28137200c741404b8136012c52340bd8a0e1a043cc879b0e861a740db849a8137026c00989208137026c00683770192299a05cc34f04d5012e061800d07ce299c78b804b09f202d429a8a5b017229a423480bd235e09b422184e3084214b438888050b4e409a05ec00d016a299c29a8f1707c225b205cc33901f614d41f38a5f0096004c49080bd075a46bc8df856b100a124439b9077017102f60068a6709f249741a0833d0a6a27d405a804b07ce004c9cd844309c6108c295852d0c36190c30f8805017a043c3e180e90542036c133853911820c5c11640c394a60d8c00680131242299c27c8f1712da294c1f3804b0782297c1d780d714d2144427a8191172a030c2e4822f046200ac6768a5b083e08843a58a6308fa144c2768d712536188a061c00d14ce13e478b896d14a60f9c02583c114be0ebc06b8a6909ea004c49081911fb6296c06191a514c61c9428990770a5a445c30f8fdd0e2649c206bc60308de172c2f08fda817b291c53180131242142c52d83cb0c9e27ec3cc8743093611fc52f409b94c60dec04d84628097012c01e804301d1012e006804b14cd004e0068a67017a004c025c0ad21d1004e0068a6709f202f400980110be6453c28a804b007a043402186431dde0cf40d8811501ae297c531847f118227d4265880505fe0bcc20c42ff94b6298c28383c9093a1cfc3c184d285e7169409987830e7e047a06bc00d14ce051406484ab06561fdc4028a471f1e46047d640bd801a296c53384f9017a298c0a280d7054228644d988c1061a0dc4286865123fa0c1c40240bd801a0bcc533914f0a2a125452f847f017a45440d88177043d02f60068a6709f20cf41c2819d143202f446081070f460e9a179c00d14ce145427c90e90466066c26b89f5067a454c50c81b1011e13a417988c105fe298a1bbc00d09f2299a092c56702490d8e2308a5a81371d1c52f809b1182046c08f409b801a))) (q (q (ReplayFast.packedGroup 6 0x9a2006c071001a053c09e812d02e1052630b9058827b0b8c03891a3029e00345ac82e300e2078c1eb85a10b3e06fc0a4813d02e30e9c0744149822a0bec0a4821901ee12c427e851308960de424591050d9a1bcc23782d4829f0034171807102f2053c10684d90a2e4344727832e829f0b8c038800d0f5605e407b82170291003678e800c8213197c50f802e801b2d64006841b02120b8c0f1811505f605c40a7846282e30b8c32f810916b2003420d8a1f229e0864017414f8366122a006cb5905c601c40bc92b90f560534687814f0ed2153c79d8415001a126c3118837246904265ac82e307ce053c0df40df9f86283202bc10901be0e5402b83e122da0eca02bc10901be0e540b8844d07c2015c23f83fd045a14440c883b1050e0f841aa83690ca2477437c87970f321ba437982d1049a12743588377098208aa0b8c10907c213040db410988fe037c1ca8109076205c42268301145e0b920b8c0df072a05c43cc847f0ca249dc938822c82e3037c1ca847f02120ec433f83770dd6130419b4109864a480c970849d045a0bcc1a181090899037e1ac82db045a0e1c1f0817101be0ece13d837682e3113423f83b102e211ca1c3c35907c20b6c1168217028709d424e40d18a2e03440a1435985b60b9600b822c85b711fc08c830d0ca249c43cc86f30d360b541008672854b0d2c8a64227810213ca0dfd35908be118464441ab801e18240df419fa1b243720a3c14702ba05646c541479ba2058c6bd41338236047448641038a7e4ec204cc1470a0204cc79d8099033e142a04cc37f06be040c85982db232e04cc77980ad01460b9427c8ff3241e3cfc1cf8f130a26196404c84250bee4cd20cfc10306f60dfc85982e505f6483c79f81e502660e7c0cf8723152d067e32492710f3a1b3c1bd8511215a09a405f81ab0cca046c551414782663fcc07d837f21660bec280839f028e3cec0818649132225041ac81d124e21e5c3748fc30549051e7898147141a140413e895a828f0e7c09940cb859e032a09fc4c30d6e02240cf80e682673c4c1d881030c920dfc79f835f002e42fc90790b30a024d040f2822d05ca0b9c1bb81d1027e49c43cb87990dd21a6c099864b2182187497c413382661694482815709820eca099c13308e504fe1bb827d0935040e08184cd06460e5478983b106be005c2809341045a0ddc0e884f5089a0bcc09f84730c86130407f83871bde396c79783b3044205743738c4920ee00ac2049085089e3c5209fc35f06460b8c09f8147074e065c32184c10cc6089c3f644f586f60bec08d864f0f4a37c410082e31dcd040e7898f3b02060e7c50689411e7e0d7c28093411fe60dec54d899101f6190c557838703a218f427a8a871e5e1e4c25e8ab48613193c50441039e760c2428584cd02060c2417d880b04fa143a26ec4dd1411143e26e898a8a1709f44774103899a0c8c17d8f130a1616a430185b70c86040c4fe807d1e7e14047f985e1053a1ec41db8caa820716a479d850f020618f410c8ec0820716a417d850f0cea03fc31e87851b8e1ce43d883b70206409c1fb8cae8a1f140413e89868a1716a479d8885115a0dec46a90a90f321a6c33a88d685230a4475744df941a074447641cb8b0607dc0e5445d88ba13b226ec37b0e45134e0ec915b007e03a2266c38321651326103820b1f11131e263820704263cd2263cfbb04163bd225ac4b51cae084c72644c5885a13343c7847a8973164c8aa44a982c605746c24497980e055c60e448d94e2172c4bb42a185421814303860b20b111c67c28f9507da3192237c6510915031634484c123cd003600b83e1001a085c3e282f3089a0454062847288db16cc23885b688d71714223446187de329222fc3fb0c41116675286071d79112606081b51009107e20491d6813f04dc0da809e87b33ed40af8e308793136c6924399a35e1f921c9c0c9237d0bbe17787fd0ef61f821bacdd902b2364a1adcf8b1f5210b4672434f951e195c51343338b6e00b4762416d8fd605b461581591ba90c3e07c8aa685df1ff417783f707d2322a177cc7b07e23f32150d0650c26417213cc72923b109ce26e86d0846313746f0421b89ee4c1405741db843606d40ed823106b640c4139846113b63c5c137898884e7086c0da81db04620d6c818827309f2126a139d0ef23d60a84137834e84630f2435d8a608437086c111c1b50095086e0aa81a10d0a3c4c10d814d22d6144c27c8ff31de64514064801d22e6039a10dc1a103b61a147898a3d02322ad427c8a9b0192086476f85b7155e0ebc2d58e1483b7069c55741b786de1424327831923f903e624d80f91e2e06dc49b89851e7609c44eb41b7817a03543378a0c81f302f424d850b11be0cec506871d155d035619d853503c902f605e846b128102f61c48687104208c4327844925ce045451e83850436126a054c36f092d02662418112804b03fc31e830f036a0db41aa93270dfe1c0436486e90d360a941078132801b09e424e4009804a180c004800d044602140bd8181030a134c1c091c9072606c407c8728801b180c04c800d017a17f2006c0090152003405ec0d501cd02a600486030d16035c65f80a91fee0fdc81b40a98012180c34580e91e02419430a90368133002493b84c5004b180c004802524ee2744345800d0bfa412a012c6030012) (ReplayFast.packedGroup 6 0x6e408440a989f243bc4c480a91276005c530811704e2276a054caa709f243bc4c480c50152298414e8a3d013209bc4ed40a98a22068427c8357004a06d418d84ad141a02a483883a3147a49f41f28649022a03ec0f48372818b0ebc55a80d509b202b426c80b509f243bc10b8305018a039c26684cf89861f5420b44cd9412190c554863d099d0c1618280b5018a13e487780e7099a0422062c4f921de031487c84d4860b02242618304842f085c26c80b511c612141e386230c5206cc99144d989f243bc77984d5809609ec4c5426b882e05b410bc56b042d033e1a0833d257609ac72980ce899f039c24282ab099b01bc0dc84b907c50ebe27c90ef075e1a4445d44c5927a045c4ee44c1984a0fd461644a99fea10bc7f0449f8952127c1fb83f518d112a67c28c6500263e9a24fcc6107f63e2224bc3f71d15124e71383f71c29123e71c815d1d790f9627c854a83830f9478e82f08017068c00586d30381123624683e907e23212246cc9507ee3f52155c2ab2002327c1f68fdc82ef0fd40098c9e826b05dc09a90e886e3408c1fb8caa86b70fd40098c9a85570aac7e883f119010aae1fb8370823f0d6c155811e87330e64614448b89aa036a242cdcd096e03a20a8c0dd02a1089e1138eb088ff136426d847e88eb11d42428e8b07d23a62242c3f507de3a1223fd13d096111f6180815a88f73e9c7c283eb1f2911e6211881a88eb3a5474383eb1d4911ce65183ed200908861108ffc88e31e2c073446f89360ebc0f2849b117e13dc34380f923d623620a4c615029111b619e91b488d3113c2288d4888cb18541fe44638b0e113c307833288c31ef480f42998532370222fc43f0c3e028222cd0930175113685591be87cf320c1f48c9287333a940098e8686e332441f48c9e86c707cc1b1433387a20ccc38c43638efe0bd21a1d12307cd0cce39a841c86531e344804323a3ae1dac07341758e9e05d461881611bb1024694f8091088d0aa63c882a9249a1bba186c47d061a3c5c473430d861a09ec48d85cf04de23da186c47d0d0609ec48d426d8c0616dc20d822106863ff2113ce8907ea3a8a0bfc3ef07d63f720bcc399043500b601680c582fe13e40cd833f21d2061405183c9044d00b6016832306420614062402d830a0224016867f064a1d8432184c105de4104349817884873d7c0fb8f1082f33cbc0fb8f7280ef3d540fb8f04805b090c1368117009600b413d8370805b0224177826d06520ccc0bc8185005a3c643498ecb04d2187403b402d805a0c32199c0dd14450c362db868f1ada0ccc0d18e3a84db0c341b1826f04d90f9e1f3847488970f9c23d441d87ce11e21dac3e707690fe61f3911487a30f9c1e843cd87ce0f321e7c3e7079d0bfe1f382fe80270fe4009441b88d2004a1fbc3f700250fd61fa801287e70fcc00943f187e2004a1f7c3ef00250fb61f6801287d70fac00943e987d2004a1fdc3fb00250bbe2d5801285ab0b5480342d185de0b42115d0d904550d96254849686b30d6475a40c386ca030a0f3c58d03cd10661fa84c487fb00c4267410d82aa1612083c10702190a4e1498484824b186409242838ad60a0a12cc38304b106f60bd81bc87af0b3c2e843d5859e1aca0f3c06107aa079a1e5c4f921d200f484443738d421bdc09b430d84f609d424f42d59c5e126482141ad835a375214ec2c70cbe005c0aa814d023247e479f84f921de0b1c32f801702aa05347f986830bc20464328830d06e649c40078e0d0f320a7437982b305aa07dc6f843b1816a07921d7c72103c90ba61748940872714c41c94151803a05421d5c1091972189a1c3c02b041231921bcc065257e46dc0a543758a8209a21b6c06b02b504b60c4812c86d30dd461843599c620574653401b802a006c04540a5814a150407243438b4e004a168cfbd0c1e3e9a129c2d104a50cde04b80e4866b11b4050431f8b421654084417182e2004a187c13702361a82180c0210036036a050c0a1083a004a177c6170c1a3eaa172c5a9063a3f0216dc30f14b90b4630b8834855710bc95842879d4e185c75e4265993a3aa40b18dbe84a7123c752424d8ae24462115cf1d0efa0992110c3cb002508669048ebc842f0a0c0e383c6841b06d41b686c8837f369c73f816318dd06de15583348367022457f84c30d6e034c0d9921b11c6011c9a686228367187443d816c83230c7418c830b115d05c6238918118c20fc47c1407d80fa004a0b6c41b037e004a09ec503237d04a6039887a822f045c79d8056823f0d6c670842b19c5042620c82ef0025035e1d7801380263cfc0844013823e035c10c80170025035e06b8109823e291a06bc0d7150e088427c8683217e47ac1be810881af088406b801704323bcc09e804f0c06249c78b85e102da03548d48a250132124c18f81290b52348c22c872c82db190c1d58ec881af047c51f813d0c063c5c2f08a4101ae119475340d78c06047c06b8218827b3c5c246411f823e04f40b8836f124e23240a28a25060e0eac0b6411f8a2205c4110811f119213e478b9099095a29f4512831b004a0e8c05489fd022a19242a581e904a505c611089990279047e110811f043105b6186865123fa143453b414f809e22ca09eca810442193c2848319023e08649d280a8823f09ec79d8275023d035e06b8a44825b05b40f240718d26)) (q (ReplayFast.packedGroup 6 0x3fec1f5901683db0fa41fa9006803307b400c44c5898a006209ac135003102a6054801887cb0f9400c4553a1ee0062267c4cf00310096012801885530aa400c4551943600620d9c1b30031153e405801887970f2c00c437986f200620bcc179003114a629480188a93266400c413f827e00622a2d1eb003114e68a2801881ab035400c421b843600621c9c393003107360e6801884e709cc00c43c987920062118c231003108ce1198018835306a400c439f873e0062299c821003102be05780188193032400c4127824e00620dec1bd003114c63f280188a5f193400c4027804e0062296cff3003114ae9cf80188a4f49ec00c433b86760062292cef3003114868ab80188a3f476400c451da26a006228dd0f90031146687480188a2f453c00c45158a620062289d13b0031143e28980188a17149400c44bf897e006225ec4bd0031130e26180188a13145400c45078d060062281c52f00311406296801889fb14ac00c44f98a4e006227bc4f90031135e27b8018844f006411380af01123a5c751848507d23a22113c71f003202bc0448485044d11be03f846e85133c5c00c42378a8608dc01f918d0512077220fc41f096706e407341cf839e0062168c45506620b4224ec149107e40aa235c0190b3613dc233846b018d0b7600c881105b912463be8f1d04d1110e05a8434883732fc3078ca284ff113c2c38342818b35848118fff08ae44fc816407f8032079427b86031e7e01fc34391ea80ff00640f28f3f0c06455c00c81e5067202d4074803d0a6a3cfc78b807f09ee03149cd8443267a1084139871106620f4a03fc4910032079405a80e901ca14d479f8f1709ee180c8ab827f0836103c0cc833108aa4e6c168807f103d09fe445827f1171126e00c80e901ce05b405780a100de144c21f887b057112460f283b1092203940748063086a1a9419c44918032079421a83e1043511ce21b826886a3006427b858f06a110de2b39082886b006407484130822086a1efca6d00310ece1d983df19420fd465843df80260fdc81443b39fda320c1fd8fde8713064c084437780320074077880b06f10d8600c85130b3e168425d435da32a0062179ce131c360fac713422d80d221ea0ebc35318cd01465988b4a803301440eb849d0032126c046822d06ba12442f682f286bb3cfc028429582ae36f2142cf1d021109be2e1826683af173c00c8684832f0a54108857e818703a405b929a8167493494d862880af311c0ff8ee28033006402b4059865a44ba00cc0510132127400c826f06ed006606183610cfe0e240468f1309661a2492e828501662bbc96583df10360c040eb819700320f1c02c82b3086d030e028835d013219fc04680b315de065c061933301b50126036804887130e2402841738c52039c0b980e8872b02d46e6410184c60392028c05700960bcc21a808d045a04041ca81b50aa6127402883b28203040402b4435811a08b40258507036a0e5413a849d0d620eca151d28b05464ae21f0d1d5032701040c943d99852057c632411d823a046c48943538fce39dc0b08dd486870d0c1e84307816a179440d42dd8906286a0d7c1af027225ea13cc5b50d7210d2135c59308ed0836246847283db104c29740cd992a401424683fb201e064c8ea4025897a180c01284c303ca130c24a860324ba14d40668f3f016a0ce4087835301d203ec8a5833100f2103c20981ed11ae012c33788ac83db190c08681ed01823e3c7d68fbf0832339a0f6c643041a046c4028e0a834306e425c877c831303a405680e703121efc037826a82e7238c0d04143a73a3e4a098c0e911c60282088c78f07f1041e1ec8eb4811b050c04680cd816a4974098833901d20cf42f2803d0ee1023606681430a2a13e408390e9033602b405184e90119033606681428217491c3e581ec819b0334119810b02220c1c394827906f2039a066c1430a2a13e40b98eef21d21e2419e80cd05ba1dc20b9c14309f20f8406e915323b205cc0cd43e1828602b400b84d7064e045c1f084f903320794073920d021a0a521d7c14118d600740ae8e06842f085c1d744f598c2058c6cf44f38662127a1f0cf170287045c00b814307c11366471810889ab0374222880884bf3fa412f9022899b133426a900b07d2408a26ac3f507d63ffa266cfe91f9e0fbc7ed43a387463a1a239c4731fc1131693d868687db3f5c64b83ed1ff50ebe1d78fda895b007407342658c1209921d7cfff07da326a1d1cc2907da3a521bdce291d4e057464d4373858a039a182c22f12fd0bae61283f11d09090e1bd87a4842f085c1f483f118f9085e7e783f7191901de03b83e90485073e27c90ef131609f401240a98152009427c90ef039d031620784ca8153009427c90ef04fe262a012c025015203140aa84f921de0c1410b865f00961a0c1cf9265029a392439d826f05d5085e10b802506e50c1627c821724fa43dc051810b07ca044401280a9018a045413c830506e73c4c025430582aa0c1487c86830a5e0acc265842901ce01b40e54305923a046450b4217804a02a4062821700950a7606e8d4a842f055487c868303d30d7c1cb837d0659009627c90ef018a07a410b827b12b2260c4a58025022e23a210bc4f921de09c44c541e9818a0c6c27c90ef24fa0f9407d898b06ae09c426289dd041a034c92841a18c4e) (ReplayFast.packedGroup 6 0x12f40dc85e701d2023c05f81490c86015c402831b1586009c639850909f2187491584ed021210e42124057986606fc0b28c04806b130c1984027900a03040da90bc8007000c25e84c3028203a407381490086087c0138cbb0902390a013c141004e000c02b8686804f130c3d8800301d20e9c0ca80e72666009c2838034804f0a2401386250a66036c04a82630db105060a4852d0006130c19881408293130c1b840358662115426180e901ce39ec1d783708007130c209840f0006102432182190106021c25e81df2046402c6b5805b08a2097c30180350291097e81180df066618a42be858b0b1a141c0078f790662040c53984c683bf082c091828909a500d628584f903bd000e06e864306e60dec8118fe904be340401a856307f21c343568735089609f4001437b842608041bd80df0572185c1588f6a86f7188c31482b10a0e0cc47a64373a05e41547f88d03052b185c20c41df83be190c10cd02f202241542578d6e83bf13140ef803d051206640608123041608620efc4c508de037c06081df029a086430b829483bf037c15c8281100a0264851914903be048c10581f71ef1015e32184c308de12f407480e706e6005c25180df01820dec0a08057042a0f9a1bdc0e701d213e428580430cc6073c05a837b02362cb422e860f101238f2251cec902c605746e58e3f0086198a247c05508c50f9e2478ebd003a058c6e2405781ce03a42619313065a02649c4805686e7190c65b80df1936185c3078cab1a6232d21b8c02508dd0d6e0ff8e6a842f0dc41ad83e1042d0dc61ad8371191a326c1f78caa86e30dc41fd83f120150dc681183f31ffd0d6e1b983e706b60dc21b9c59306e512060ae8ecc87cf0f9c24090cd094607fc7bc44a3878a43341f384811fd23d5c9d3856d03f23c1a240c3e718fa32ac1e2c56b078a43821f3c3e718fa34142d290cd0ab90f9e1f383fb1a0a083c01543e787f63f6a14acea7052a38a21e1c3c307de0fd46d443c39b660fa46d643bf87de3f4a1cec0dd0a310de61f383f707e23f4a19bc4cb09ee15120d7c5b7060a42ac0848485016e03340d78ca307e640aa182cd050ada0422150cc8d045e30fa0dbd00f07f632520d7c2a107de06bc82c83051e7906be1f7844f20b905e60d783bf016a06dc0d7804102f1093e1988801065d079e22781e683db141c28141e383ee30fa0dbc0e9035e064c0db833702da02d41e141b789ae37320d7c1af0b6e07b405081b7035e078c6ae901701ba32e4281821b203600cc306848083c702840db81af049e0374281821b03c5093e6b383f51aa1078e0198557090106de0db81ed073a0c8c287837903c602fc0db81ed0b3209a412781af015e1e3433d89e2873b06dc1ce86dd03d9120609c8a9a8867080480b43d582ca3a8a1cec0bf01cd0de61bc87ff06f20e741fa83d5219a3dc21eac0bf06f21c7c073439d86f243347a9437983da06de2db81af836e08c4281861f26ba0de40f281af04d60fb21bcc02d07da0d1e2a483dc836f07b40db833789fa143c19141b78a0602840f6806909ae00cc0db41af84624d741e481550e3e0cdc0d78f3101c90cde0aa8337068b0a24765433781ba00ec045917100ce154409181f71ece3d4c1f48f5c835b06b435042d382f6129407b837884531e3486d42239d1e3a1422b8d1483e3060428c41bd8512088a0cdce1907d238b209dc45509e5033e0b28bfa812f0de43948432807b3b6c92c803d00c70e1409d839c8067018c0f285490646166c03181e50b0a4a3c30f8109045202042a4850b09f200cc08185a10cb606f42a682490bd60d1c04b83d4806702040c081850a92186c30f84f9066e00cc98a82890a32066c40f923501ba0e9c06781f08067021404082c11a66496c22092af057e168c1a2803305a64cea19bc289049108a628584f90ade18fc19b862e80c71614283859b09f2142c30f861b251e08a403185c902120a2488b817f100a0f942a98067249a01de42182ef00ed05fe0bf848107ea0fa480644819fa20fbc7f540638b9204240aa804f00c61594051c02101460f2a031c475036a0424031806701a209a419b84ed094612042d1844111c11596084804f066e4ba42b280288b93013c19b84a68b8b0c8c08442298452166a1f5c3eb1b75170e1f78e148b73304460683f5182905de6578177190116c60b18157183105fe813817f20010cde04983371e1d16ae31e80d71fb9169e71381571b75166e947859b0c3e07b423b85a1851248d22cdd28f0f1a12c423b81ec8b0b0a242f0458382ca36e22bfc38b1f050fae6d883eb1b5515ee3da84d1189512de80b82011ecd12c630f85b68783187c2d843bf98820efc25b83c10a7649540b643ed87da12c463c83e91911088e11182e889630fb41f883f71f950a6e28784fd0792105428a85b909610a6614d82988acb00f401d85188aaf185c30a903c835f09140d7445988961e3c2b2405780ae08240fb8c5a8393091415a81c912f5089e26b909a824f1adc04780e6805b15fc0408089024e089c28790df005a021428e83c30af6155c22c457f844e022409380810a1e437c25b81ec88b33a2474b83e91d45089e04482270afe00b423b859d08b115fe38f8227844e02bc0168089090a07b42bd851d0aad15ee7cb8fa507d23e1a2abc38b009507b60f68fd71f960fbc7f141ed83da)))) (q (q (q (ReplayFast.packedGroup 6 0xd400585bb06fa026419f8091007202040bd81f4812316ec25f84c3090a064c8df8103051605ec32280e88017130c0058485038e0196261807f0909002e04682c7000a00d425f84c302aa00e40c0817b06c611d41ce82ef1f1238546a9838b03460dac0054039897e130c084877f25b5001600284c3007212140c284bf0b6e1712002c4c3030a00e424284bf00920cec002404981ce04240b98cb90066188a002c4c3007212140c284bf07ba0194002848c802b130c24280e7097e16dc084806f07c61e342ce80150ea20eca01cc183067100d61d680392736024426184bf00720c8c1fa83e9075a013c0aa8035099a042474c8185010206040bd80850c2a3e641e18e1d15360e2c076851b043a081c0fe831502fe3c447af89f1212615dc6f140358122130c25f832307ee0fa406b80e90092060c5fc8035075a01149aa87ef26260de4155832109120d3a01ac0490306130c1f48039097e0c8c04880d707ee0eb4150897b006a13fc83f40498122130c1f484bf0646035c1fb8c630092081c61f40498122130c1f48039097e0c8c06680d70c2a2a6c28d83f7184e318c1c58a4d01d2039c047804501d6061c60780ff10460b240248c5281ff130c1f48039097e0c8c04880d701ce03a404780cd0c2a2a6c28d83f7184e318c1c58a4d008a03ac182827881d7292c05f806b09d200a448b812b0dea208a06bc18502f6035c700820703fa37943658df481af130c0c2851d030212fc075856925fa035c07f84c3030a05ec0c084bf020b45ec145835c81ff279c4118a27062218f47cf40d7858e1a4c33080d681d7130c0c2817b0b6a1ae413c85951456035e06b82cb05923d8a06bcad91e9103362618155042e3a6c0c2818102f63e6c6da8e1f0a3a0e2c076821d06164044411856904f1024626184bf00720c8c1fa83e9085610b406b82171d36402c67a817b01ba387c2db851f1ab2068c1864039898612fc191809101d200e421384c307ee0fa41d68155019a0aac07f8bf9006e18b4244870f0d7a03ac0be8c0f01da041414b829f05ae30fa075cbf901ce03a42138155030e318c035821d01d6029a07fc4c301220eb406682ab07ee0fa40c18c63075a04242b380ff078219a41bc40ff875a1232066c09109860eb4084803901d202dc872848c812300e403fc18106710196019848c8073130c01984bf00720c8c1fa83e9201d00e626185670b4216d201ac4bf0986171426183e9097e00141ee80cc802f005c1f483f718c5005e63083f11f05001600180e70a6e000c1f080e7227e085c00a801707d20fc463f85bd089e161c01a8c3d038615842db83ff0a0e0aac402820703ee09d46308c51000a4a643158378806b4c4c074401787c203a400b8c7504124c4c77f401787c203a489f82170abe0fdc2158c8f0b6e190c155801709f60a8461f820300721dcc3ba90e30d320eec31e81d2802f1654629931303c500560018015006a0ae40738cb90212000c01a82b90c06064c2264015802e00540018035099a0bdc15c40358c06000c2db401785060ae40018041237e180c85540158c2a000c32180170572184c0488ea5002a06140bd80091c4e03040d1882f0562357a00ac6131d4a01fc00a80650f62169a00ac035002a03e601d83ca806b000c04540178c0616da001c4c3097a000c0138413006a190c00b861301231854813401780fe024407c801701820c4c2d4863d04862aa2048c07f0122127207cc2811009024618e86030d0e005c26e80c0806b009c2078413000612f42618149006a18a427c85070122281c50481a7011a242205ecf8f1f5a3efc7cf8419095e0a74673409188aa0cc432180910c7a3e3c7d6842b08b20a240cc8ef88123190c048880515520ea4046893881233e3c7d6855f0856112c3c783b4806b05245068317098612f4013814900ae037c321840f0106021c0018035065a0244144837d217e2abc28580bd05d2069c0e740bd80c614aa048c09906fa135c2228d3526ba148c41c80a70a5e0244275828f0ebd00d67c78fad006a10ac77c8a9b1a6a134a02bc45505b602340258a0d01fe015c0b581ce80af03e449d40278986009c2378003097a03a407380bd00ae010c10f84f7039e0a2405a819902ce18540dcc2090055059e046864301be0ba408d82091bdd015e261802708de12f402b80030c2a02f4261802708de000c1328d310c2636ec0b18ea4817b130c013846f000612f405e80570a5a0cc430a80ce817b039c07484c3004e11bc00184bd0086087c27b81cf051202d404680bd0c86037c174811b183102f630a8acd0c12328c05e8c9c819f31940678c288283039c0748289016a26f40f082bb26e902f6285880908b9015e0e7852d017a012a013c4c3004e039c02b840d0c52188c28382b106624b7202bc14901ce03a40138603000612f4261805707fa050428d84551ce2057427a8dff0086087a0a0c331065a141c78d405781ce03a402b833108aa025473a8043043e05747014095812a36840b48d8c812b058c0b38e74804f130c01380578a0e07a428d403588561162013c14901ce03a425e84c3006a009c021821f039e190c22a808d181631bc08d80c0804f03a405680350292009c08683a4804f00d407480e7011e0524035802901ee190c02b88050636308c01381b50c46030498981172712065a013c03501ce) (ReplayFast.packedGroup 6 0x241918475026a073c00284bf009216dc1918017071601cc00a826d1232048413b827d062a284c4d48967029e27ca039c0150092296453082130441002600a8049005a022400484bf030a16dc1918a6900ca11d41c58016802b01cc024833b0a5a0d7c79f81810b760052039c02d0a7204fc0b6807300de039a039c1a700e6203c0a9920f238a0c942a490c521be21ec29d921d034e054c192930b241e152432f813f0092060a039d20f02a647140d383252616152432f8509027e01243d480731dd604a4862853b243a060e1e386b7093610fc0c141538a12483c09f8549031e0634077815300e605b20c1c7510305069e050813f8a0601242db81a7210604fc85083352616310a09fc38f027d069e02481a70b6e15ac20b41a7868e100c2a484cf01cd060e0d580df0fd905f632786a0826704cc4624025836e060c02484f702fa151401284ca82fb060c2998049034e05f41af839706fa053432f81bb039e04cc72441a7834e060c29984f70a8a073c8f1879d0d9e499c49941a7830614cc27b89190a8a073c0d38a54836f140c0c1c1b70a0e012446a8a5b036a24cc08b8182836f06dc0df818393a60a240c141bf836e0dbc02488d50636045c49991a90a2228c41c181bf071a41c437e85e720f6491405f90c904f626020dfc35506ae28141d08980836f141c52d41b38a1e14e2057c413015d06be02481af0b5e0d3420984710092163c0d781250c3a16bc06385c71b0a1d3483980110826187469481cb0562039a0d8c01103de0a2469481ca835f132c0bc4035848a090401a419b895a08ca0b9c507039a05ca0ccc4bd0006096c11e933c831713446224189815a012422a840f0826180c09340ad811a02b4024845501d2062430180bc8183087c28c40bd8c860304001824d0812112420980bc8183190c06088051f6d030632181b501823eda056c049031207940128555268601240f2855508aa3bc42ad80ac831301241984187a46a092432d417f88a6350a0b3c44f08ae3512093ccc91cf239d420c8e70815b22940e888868093012404684c30d6e2bfc2818549015a02d40d940ad898600b4093875d05fa062203fc5070c4d01260248178807300e41d14049898601fc2428049030a060400284bf015a037419d864302fe1ad40c3812302ce0c220bfc51b064605fa0c3c6b522f6048c1038fae82ff190c23a801702fe0e2c40240ad83e2012203fc07f0093071c26184bf090a01241ee80ad030e0aaa056c33b0c76130c24284bf00920f740748005041a187c10b8289015a26f4015822f130e25ec2d5895a830f0cec321418384e226020bec4f70a0e151206bc39901ae13020b5c49f02c2057c26083d8823308e451b81191275050e71683f51c7504d61798143026a38420b3c2992731018e1c28063036105560cd8e2282870fd41f48e1c827b0e040a641358b860bca095c04f094d047e70b842b1c55041660b81631b0103e60ab8c0281d71e342d940cf812a033a023c0eb0e3603a402391bf0a7e3c946e680f9009e10f42858f01008e04f40d740f989564df429d80ec81d703ac0bd801b01f245c2081c255065d03fe1e183ea81d74f0408440138b72124c00983fb1c25035e1cc83fb092d033606b81b7019a0fc465940d7a05640141f98ca2819b0fbc0db4017802e11ea048ce611cca0fa4731408581ce0394034863881030cc4086801680730bac1f483f7184d00d608f897a802f035c1f483f51f31002e22281c8800b130c25f8035000a002c01c83e107ba020428d8017030205ec3498855010a1de4048913f0285024618c8dff1f063e347a38275059a12640f3408587c23e44042838b005d021628d80850b2207f47ac40858b6a45bc2b692fd0121005e00280810a36130c25f803907ba0f84005803505d6005c1c587790cbe0de2040c4c30b6e00e626180390302020419c8484810312fc2618323000a020428d800b006a12fc2618475019a197c3bc83bf1fd9020601c8181000a00d425f84c30102021406e8445014a133430a8a9b085e33c41f78cea814b130c25f8322810b130c25f8035000a002c01c818101020c8c26686150cbe1d446aa8fed00ba3f4a040c39d01ca493426481228073130c25f85c509860e54074400b807200140058035097e130c07580ed01fe02040c0817b010a0d8c06b810309b6135c27c91e10c52189c0ea85eb0bc6029422084670b2e0bd2081c4c3097e03b407f817b010a0604040810309c2142c8f086290c4e17ac05284671ca60bd2052d17d01560294124410381da013c28081030066188c082812b052604d444b85ea826b18dc319917d05160962095c34d1ca6428c17a410581ca135415884ed0f2a0bd2081c4f11c96040c3f484e7084647842f5410381ba081c09140ff897e130c2e240ed832646fa075c0390016001425f84c301d603a407381030b8a12142b886452396188a075c53d0a7600e40058005006a130c25f818102f6092c07584850ae2188c3008103031503ae23a80cd01ae03ac1f7866b02063f4a075c0eb0aee132478240eb8a7e146c7f580eb0ae6188c729828b057e2012075c2071e09035e7c483ef1f0503362bf838b07de3e2201cc005097e130c01c818102f60412048c8051e12081c7c74039898612fc1ee83e1000a00d400b813504f20c1410882071879002e26185b7000a)) (q (ReplayFast.packedGroup 6 0xccc2138229093903662be858d1bbe3df2055c05500ba12f404380090182039202ec07b00aa103c209801900be02ac06e827302921fa4080805d01b23364231815702be3424090812919d1036609982730fd2017414a8e9302ae057c0908f9301b2082c785413384e61fa402e805f1d8a118c0ab815f20ba37247e08129856203642a1405d8c52127454d8129085a01747f7412999e610ac68341219b5e372414a8cc0820305248158eaf0242055c6e1820b00560acc00180d98ae61d32055c01900f6015425e84130292147c055812901b204cc2288101004a0c0c0d189310c2e4182094d02b04023dba06cc0d9025204ce6b682011a8104a6228802502660b8408081a3126208dc24e4101895e3b12055c055082612f403d80190292147c20480d90d8602aa06cc1010242114401280d90236068c1488aa082433abc0af8fb0820335340af8d2081b300941728930815700640e7823b093240ec2578d7480f70154204840f097a104c8028bb71faa403c14a861719ee03740a48ea11ab608047b2807b0032147c0ab815f034636dc7d186c3202a02ac31381950dc502ae327893a80f701542048413201e103c7ea9005052a33dc06e82011eca3a840a48617097a021c004837705a6025c1768db7202a05947d182d905461d4202ec445153612a420c8431206501560048336803338b400c8e1900aa01742b5807b1c460fc471b9119183901ee02e805500320f1470c405d80aa006470c8e3b07f60fbc60e8e231c6e45e40f98e470cce392202ac0191c320484281403180b6017200cc07b0062006460e84651c8604fc018812900f6006460e80d900aa07fc0808e2280f700c41d683f702aa1c7c60e405580aa02ac0944031828601ec01841439c760a54661407b8c2e38ea02ec451068500c601881431c760374688805d1c4610242814031828638ec60e807b0062109c0a7d10b0f1e112a094c50300f60eb409481430e3e0552094c4090826388c71d84af0c2e344420c80dd198501ee60e83f7001207942328e430a0612f409484071c4601ec231813f94f23912094cc1d075a38ec0848205020104862078ddd0292103471d8401183a0d940b48e0f0242135c1de8501025204f626c80e8825346ec1078df305662f92090c767041e37ca080cf1d1bf9036628784bd0a51033630986151d49032e24c81ce818f098491f404b83da012c14484ee81770e1c05d8eed0412318a05dc44f1dee082463640418082071a057c367015e0fc41fb81ff1e9d02be0578c3f03ee314a057c44f07d231fa055c42704fd01060468040814702d4051881a814f351c7d98f9700ba3e9202bc2d100ad024623c87e88103441c0fb8a8b1a76114c7b040738aea088c04883e903ee3942020c04100120c1a033c64f1f41010602080a7001202ba020c081015616243c8804100e6207c0338065081e0ef41a686230c7e0af42cf80ba8157020400480ab008202d441240ab8102103c0538520800b02ac2148081077a103c020800500e6135c06c810107060a3c00380cd0b2e031c86d80cb0842111c06e846d02461b0c10581c4819b0204055842907060a3c0028041081e0ef406c8117019a0be476d83388203020405584290106343c053807302421e4400380b702010486004881f0a6a0c9a06cc48305ba429c1ef40cd816a11aa003c007261603643c840a786fe0204002800900e6135c08b8099073e0a243c880a7081e0ef42a78231019a053432f844701ba048c10582d5039d029e02091bf014e0192066d1470bba116c95240b981ba1492053d0ab24d90206002800900e6020420a80a7016a497429a8f3f27360a240728f2303121fc422d9296814f02040558429010e0e0c14780a703ba4e6a053c099001201cc053881f015f14d419840a7816a07ac04c84d7088a1fa415e84e30d0e1402040c005001201cc00d8179008e029428780af0fc6019c05386a5088a1fa427384bb06c21b0c28287a125720f4c160846f01320202057c00902f20294287800500e6011c00d8077007e01941ba85e705120aa49a18e4b09ce12ec32490a721561f3401282fb05de19cc286905680e70a0c0668073015e09a43498595070602e2057c4d701ba11143f484e3015e12c428040cd89ae159c41c844501ba03340338269024244fc28041218b5e0d42066c03b015e0192039c34d06a100160028073038d001600280b50fd208c420480e881170b7c09e832e809f193c6384005a19a09ac002804f18ae001402783b920de001404581d9056614b2045c005009e001c135808b219a00240bc8047014a143c250822718ae04ec19781450241013e034803f00c9001613580cd02f2013c25093c11e4e001428790cd103e0cbc198824f028a0d241138121810a01f6162806f0915013e13580cd02f212849e08f27000a143c866852b0a5e207c1c78507072211dc027808508de0f6c849822700fa036c0cf809906960cb416183b70af607ec26886671889033686691d71e52029600284ca811701cc86684d7001205e435f808b087203a2045c4a7099501ce0348072811314b42e9833080e7101402080658012022a00ac41b02320052024c4ab029900b620b83ec802b197c3a88c1a80130014281801500921a1a002c01500921a1c0528005098603341f0820c800b05ec024802d030a02242db8065097e) (ReplayFast.packedGroup 6 0x4b0414d404d804e38947d28027007a00ec64b8ea300c6160a009c027009a3894013803d00263a8c0af8fa4809b004c01e802700aa018c0268fa480c7145c0088083001206cc8a5404d87aa36e2016cecb0f2200b2009c0130022009c031816d0106013428481170216210a026c02700ca0f241ef80130056018c02680690bfa4e0c00684610d42406a034c02700c601941e483df0022009c0b68083004e002401a8099029a11840e7401380ca0044013806302da0084041881d082a0134985839b0af21e4415385150a2601a4009912b03b901a605b884080274c2c15387910af20abc05882ad0f4e091c2fe83d702b6168c180801280cb009c031816d0d8612da031c04d004e005c02a80631a62406c22b80b91ab9018e02a8021009a1a1a02ec0990d0d0156013803b192d0136013803b192e011e0088083004e0f940f6800908aa0cc47d2403d804e0044004846f03ca07b406a8455066239d401cc0b50159009e01c803b007a328c00b803b004e00f4608804d008e31945668011097a002428584f901ce30a4074815717f6010c03180550006117421d84d90ace0a242e0861f0bbd015678980a9023600d414480d311c1013617d83d90071011e00884bd1822197c0658ca0807b00f4008808307ca0044209800900060cb4026403d807a00442098009008e000c198804da62a0f4a023c011008b020c1f2403d80220084789850700060a2479f85e0804f004425e8027008a0084043850b007a011c73a804d00c647d4008802109f200e404182890a960ce405e80030c061782026c011097a0024046814c808f00440138045097a0084285803d073a00240088027008a12f401c8083008e47d41f2810c808f0644293814c808b00e409780ce804f004425e8009004e104c5ac808b06ce03a401fc0772625009e00884bd0012009c0418087012e03bc2968034804f042401380e8807701e401f8055009a03a401d8045004e0422022c07901d200245ac8047008a34a49898235071e194a023c07906cd00ee023803f0076374c0b18d7d00ba234c0dc405d80760854713404d8076389401f800d00f205b4016805d06ce15ac0088009009a145428980c90299017603c82e705be00342b5836726160134355879100ba03dc03b92d906da038a02ec28d00820f1a02ac5030a66015401f803b00ca01a4039805d00120cbc198807905be0d9c03bc235253501ce00884bd00f2017407385cf00121e2a034c03b007e01545ac801880cb01e4074405d83fe37da02ac2152055009e00888e30336009a01fc079001201540f2803f00aa01e401c816c80ab00ec02e816900aa374a02ec03b1c06015603c80e701d2007404a403b8076011c0ae81611ce9011e01c800903ca01e40b6803f8412030c015403b80f2082401583b9002200fc25e8209005601e401c815d02b200ea01fc2090056045403c800902da234c41380c303c900ee0088d8d0566050201cc1490021005e00b8c870012039c74a80e9076205740b18e1b003a36c200bc0111ff6104c7fe80171f2a08041058f5b00561b0c1cd90030cce400201ac00900370f94198401780223fec01081491d2a142c25e816502be36c401e8e1a8027039405a80e7272614ec4204011802600441a280130b6e005c008803901ba0084012800900761b0430e805500e6004c2db8017002200e406e803f01aa002400d80210c3e0a24012803b0d8218741ba80350a0e1694023802b04a223840da8945045e0312023c0130b6e005c008803901ba0084012800900761b0430e8080807f0084283861d00120cc422a803080730044004801b079500d60bc80130b6e004401085070c3e029402a8009028a0344081819100ca00fc01d80348023005c00985b700aa004430e820c8023015400b820d002616dc00b8055007213fc15580e701d200940048507008e02d40f28033002201b41448d29015d011e0bc80130b6e141c052805500120514081819102e100ce1f28448802f09ac009c0090026006c00b81e50012043c1d383ca802f05e400980550012005c0198474802f05e4009804700aa002400b80330269005e0bc8009002e00ce042806901ba1a9428c401782ae057c0bc802109f2015407f80170bfe0a240ce8076802705e402380550012004c073810901ae32e4019846f02ba05ac0ab805d05de32645ff8cad12ae183c0bb80df1e260acc8e2818a80bb01540bc804700260024237816b014a042407480e7011e04ec197814500f900ce02a810901ce32e40748179014a0eac31184f9006610ec0954055890a03b429f8040806b111401a4031804a00c47ca81671f5500c6234817f1f390086281800900aa021c25e805d004200c46b280dd018100c602e8055001202fc072837700aa103c0108fe11b8602fc209902b00ba01ec25e8087010600240a482d3012e3abc0b28fb100621c249f09039073600de10581228063016c2c0911304020f447b7845705b2343c81b402180ba01ec02a840f0826002405580dd02920ddc06c8021095e355a010c07b00aa104c02e80ab01ba0524004837701b2160401080311a1a185c01b814e80430154043841300f6017405580dd029200241bb84bd012e008406c8083084e10ac2578d211a1a35cc0b2924d1a9a0a2488b808881b335b47628dc900b611440b28463004a3f0482e80d90062))) (q (q (ReplayFast.packedGroup 6 0x3a46148c31185a49343ea8c1f184e118c030805f040e30846048b591845007e003800b000229e401b8c2c800f00042d2801f027a001c01bc0210c36007486d4007803e008c0088087006e150401f803d0082082c728800704ba08047314041803e003430b800b011a0044004844f08c60094498805f08de084c0b7403d802200dc01e803e806f006c00080e5249a00da01fc011003e169420a8149001a185c00d800b011a02fc06e8043007e113c0128aa11262084c0d2403f9d1e0a5466a401f803600ec00f402d80ea00b201dc22d0965007e2d280010022007c20084050261007e00d8f1d003e00b6011801b1e3a09a424880010022102406e821b0f1a0a240d04023800200440118021007e187c2b3918f0012020c917802d0036023401d8edb029a052c14782f1067a0d7201dc009000200440118021007e187c237840b0ace463c209803b005a006c0d68106807f0044011802d00360234004803f008a101400680410f16011c7398dcf00be118a023c0110046011420782131d61011600080230076094c008802d0106008400d808d0012010406e878b024e02440228f1d0efa431c17a878d0a0e0642022c009011a008c02080dd060200440438021082a13e48444043999a3a6414a8e848083000401680e5249a12d201fc001004600ec129801b1d523afc01f8e8f0832335406e8d1d095e080474e8f1d1cd900fe0088023000200ec01ec40f1d6900ee01d8020805b0004008802d007a141c1c78023010e00742fd9393222234cc11f918c807b002c0108c368077186c2fe402f811a37ac073402d8022002419880450047002c000808d01ce03a4047924d247e4b3c610401d8a8e01043c6401b8a9e0042005c0110a9e008c005807901ce00043ea801b01a60274144810f039e061c017801d1d3a12646ec401d804601e407387d5005a0094006801d089e07fc731402d804601e4073801b01a6007400587d500a600b4011807901ce000400d80d3013a00740ff8e6c805b0024237800d011a004418784631ba1006e011807900020074016801b01ce0234074808f01b600ec07488e30ace024c2df803c80770e0c2b3932b04ce089405a85de803701e4073808d01d2023c06d838300020074011803b0016002430c826700360a92016c00100f20074074802d249a065a01ec5db03521772016c001004601e4073801d011a03a404780db005a00ee2b385cf073e0a241bf90b104de1c42016c00900530f94195402380f2008c00ec07901d20004008801d005212f44718284805303a4008816d0142184478e85710725007600e8437000100762ca80010ace0b3c03c80e901ce023c046923f04ba095c063806d00160044012861f0a060524203800d003a010c01481950db1007603c8369089e051a005c07901d2039c000808d0022002400e800b097a0524471814d005a0c7c1718f1d0212240430f809a805b01e400080e9016a03a400588e3002212f4073808f011a494c00e802d083e0494084402d811a00240a6838304ce0d041ae400b8022153c07380e900d60044471921a80030004016800b18563acc2328e89032603a4073808f011a00241048e550af20e4c01d806b24a605340a58383000d00ee005800101d208c401d812d016e0aa201dc001005a002c6158eb308ca3a242bc80e900120ec43a68352805b0004751400b80023a8c00080110016102c0d98f1d1061002e005803b007a00b422984511d3a3a6c30a80010a0617f402e87fa805b00f4004803b08de0234016893125c62a8201ec03b0016004400084951d2e114402d83cf0e321cd420e802d805a00f201dc00b004a11440008e968017002c0008d1a8017002400080dd0a62079405f801100f20234005803d008e00fc15a8405001a00ec0258213009a160402a844f083a1cc488983cd034a24c202acec7085e3352026ce9b085e3332025c00d05620804025403b800202fc046803a8097331c2178e6a807f0374005803d000214c405f808d007d011e01e80010a6202fc0468cd11d4a3af4217803f953600ee311804b0bce42f2016cd310075002e008840b0822037404380830002023400586b5005a34dc23e908a800300040088045000500f606682868003004400080e70006008c03683e4800300442098407081a003401f8001007a1194763848f1d3500f600680111d0a123c7474001801a00446178c27184a00f4618860708c6157c22782ff0002044201fc0110826039c074808f080e00342068149011a031c023803f185e3094610855f0c2a112c22c8733183e1c2c1fc83b501fa2fd446981fd184500fe008841301ce03a4047808d018e101c006840d06b6119401f40478022101c0068413081a00f41ad800d085600fe0ff8e60807b30bc2158c248077183c30a8ec68057003c30a8e2a804f197c54d81190ea2047c00740178bc2000a009c0e702a203a2006c011004e004c20a800d007a3a8c80b815f02ae3e946dc85cd0ab1004e01383c9001a04542a8803d0076325c751815f02ae3e946dc88d30056073c23086c303ee3d9a006c027009a3894013800d1ece10cc0138009002200ec64b8087008e015404b80ef1b72004c00b800d1ece01842c683d10e2e1c2c208808b007e03749168fd7073600b435a823f203a04e4316403f81ca00fc91640558792004406483df08fe) (ReplayFast.packedGroup 5 0x23400580db00de0034929923f089e005c6fa81ff181d005e08d88e0802b4a2432d88008027023400580010012027c1448307000e039c074808f011a002c9298001037a178465a815d1c79003e00380e701d2023c046800b247e0a2494d81968017004c0078383003a004425e80150012001c07380d3011a052c14781c100320f94004800f070600540088013097a001c07380d3011a052c14781990292002c0868003003a101c2b381970176009484140158022004c0a484bd003a003c1c1800b000e039c0698001054a00540ba8267001a00640f58017004a113c00f810d1c02057463140178022240400b4013800e039c06983e5003a002c00380e90012115400983b0803f001c07380d307c90076005800701ce034c01a4019800e039c0698011027a005e1f28002802b0e0c86290c704560d2c15b400f80120054007800b000e039c06980190052005a00cc00907ca1fda00bc00908de001c000808d0022004c25e8407029a00340ba801702ba123c70040179816183c08c40138026075a00ac00f0016001c073808d00220024012832f0322071c0f284f7019202a40a687d50cbe05d4006844f00cd003e005800701ce034c07480110012003c3118627002a07940a4845e802b04f4074809301ce00040468011001204c401984bd0a1613e402480a90efa151c84980510b6213b408e848701e6360a007c0110a9e0234004814d08de001c000800f002a057400c400f8d0e002e003809901ce034c00484f70a960162003c007002e149406e800b013201c2005c011000e104c29c84e5011a13dc06480170a5a3b6c0418525074e0d7c2a5841104620a24005802125e64d74004846f08160034917801d2362041c32f80270c0e05f4007401d81e20e3c19687870f5e0be200dc01108860ca200bc00b0d0e0082005c011000e102c01080830002141c1f2800a800f004404180210002005c00d90c5000e141c27b82890a9600e425c4007800e005c00884090a41001e003801b8022005c20481b2802f00442a78017000f004403f80830002023427b82890a4a152c3e08f3f0a5a001c32180dd0bc23b6c09182b909be037c070400b8022002400540178012005c2378011010613dc2a58056802f00440418001001213dc2a5800b815a115419880dd0061001e00882890a963cfc00b4001811a004400480010036008c003801f0016020c04380371d4a3afc0168e99089e118c030802500be39a400e8dd725720b8c25a814b01ea0e0c0ee402d8016007c00d802c806f00440058021003e008c00085670c3e00dc06e843501d500de010861f08e5002e00f80070036002c000801101ce)) (q (ReplayFast.packedGroup 4 0x4427b80c9007600340e782890c32103400183e50466034c03580fb22fa394c00982f5002e06ba009c009065e064408e8e07009e11946ff400f8022001c1cf8507004205cc85f802f013a0df40d8400b827a18a2003c013000e039c074808f011a002c06d806f001e05b4008813d0006052415c8623000202d40ed81368027001c07380e9011e023400580db00de003c0b68011027a000c0a482b90c46494c91f80010e9e00641598289016a076c174855c801f001c073808d001603a40479253247e036c00080110012003c009801500360d6400c84bd11a6073c3d88f13023a007200dc013000e039c046800b0eba0c04004852d022602340058013002a007c008800109ee03241878f3f026e001c07380e9011e494c78981db0036197c0be802a803f004c00a808d0512004400380e701d2023c00580db00de0034929923f004a141c0e680b3217e073c1be811d003a113c6fa81f71bc900766f68c1703f237e200cc10502ba03e200ac011001211bc0a481ec8027001c07380e9011e023400580db0012004c08781e480270044009800701d2003c144929b00120cbc19885ad004a039c047808d0016036c0379253247e000427b80c9015200541708019003a007c6f681f71bf1007e0ae84991979007600b8e208033001c07380e9011e) (ReplayFast.packedGroup 3 0x110012001c000846f03ca0524281861b016a14c2000c00700220004002800307ca020c07380d30bf9001600280010b09000e0008007001217f4001912f01320cb2001c0110006000429040058002001c0088289011a002405a853501d2028c00587410009002e00880030a6100060008011001e002c05a85350159002e00780110c0613dc064800700760004004800b0c36187400680830a9602b4198810d00060374053400d800e004427b80c90076039c0b681090712000c1e383e50a7614f406986008017001c00884f7019200ec010800b000e0084073808d01d2023c0638503001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28906 : (runProg 6 (evenMask 217) (s28906,get4 s28906 0) p28906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h60 h62 h63 h64 h72 h78 h80 h88 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s28906 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4424,(R Z7773 u104 104),(R u1 Z3 1)⟩,⟨(R u24 (R u20 Z996 20) 24),Z5619,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1846,Z6759,Z1846,Z1846⟩,⟨(R (R Z2839 u103 103) u127 127),Z7344,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u72 Z172 72),(R Z4930 u106 106),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u24 (R u20 Z1219 20) 24),(R (R Z5777 u62 62) u126 126),(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨(R u109 Z2121 109),Z6845,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7442 u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z479,Z5237,Z479,Z479⟩,⟨(R u60 Z1417 60),Z6128,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2384 45),Z7022,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3616,(R Z7523 u104 104),Z3616,Z3616⟩⟩,⟨⟨Z606,(R (R (R Z5486 u62 62) u103 103) u126 126),Z606,Z606⟩,⟨(R u93 Z1582 93),Z6500,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2578 49),Z7184,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3854,Z7630,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4516,(R (R (R Z7802 u44 44) u64 64) u104 104),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),Z5667,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),(R Z6780 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2888 u88 88),Z7366,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4977 u62 62) u126 126),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1329,(R Z5824 u103 103),Z1329,Z1329⟩,⟨Z2217,(R Z6861 u104 104),Z2217,Z2217⟩,⟨Z3351,(R (R Z7460 u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z531,(R (R Z5266 u62 62) u126 126),Z531,Z531⟩,⟨Z1442,Z6224,Z1442,Z1442⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z7081 u64 64) u80 80),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3652,(R Z7542 u104 104),Z3652,Z3652⟩⟩,⟨⟨Z724,Z5526,Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6560,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2617 113),(R Z7240 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z4056,Z7703,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4584 u62 62) u126 126),(R Z7820 u44 44),(R u65 Z65 65)⟩,⟨(R Z1142 u88 88),(R Z5709 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1971 u104 104),(R Z6798 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7390,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z315,(R (R Z5010 u62 62) u126 126),Z315,Z315⟩,⟨Z1357,Z5980,Z1357,Z1357⟩,⟨Z2277,(R Z6916 u64 64),Z2277,Z2277⟩,⟨Z3424,(R Z7476 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z555,(R (R Z5308 u62 62) u126 126),Z555,Z555⟩,⟨(R u93 Z1486 93),(R (R Z6321 u44 44) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2509 113),(R Z7106 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3718,Z7562,Z3718,Z3718⟩⟩,⟨⟨(R Z802 u8 8),(R Z5551 u103 103),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1760 u106 106),(R Z6616 u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2713 113),(R Z7269 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z4200,(R Z7722 u64 64),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4659 u106 106),(R Z7842 u64 64),(R u1 Z104 1)⟩,⟨Z1193,Z5739,Z1193,Z1193⟩,⟨Z2031,Z6829,Z2031,Z2031⟩,⟨(R Z3049 u124 124),(R Z7413 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z5208,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1393,Z6036,Z1393,Z1393⟩,⟨(R u109 Z2318 109),Z6982,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3505,Z7495,Z3505,Z3505⟩⟩,⟨⟨Z573,Z5448,Z573,Z573⟩,⟨(R u93 Z1531 93),Z6388,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2529 49),(R Z7147 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3763,Z7601,Z3763,Z3763⟩⟩,⟨⟨Z934,(R (R Z5579 u62 62) u126 126),Z934,Z934⟩,⟨(R Z1814 u103 103),Z6676,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2784 u126 126),Z7309,(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨Z4324,(R (R Z7747 u64 64) u104 104),Z4324,Z4324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4443 u106 106),(R Z7780 u44 44),(R u1 Z11 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R (R Z5641 u62 62) u126 126),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1853,(R Z6764 u80 80),Z1853,Z1853⟩,⟨(R u24 Z2844 24),Z7349,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u72 Z185 72),Z4957,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u93 Z1281 93),(R Z5791 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,(R Z6849 u44 44),Z2156,Z2156⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7446 u44 44) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z488,(R (R Z5245 u62 62) u126 126),Z488,Z488⟩,⟨(R u20 Z1421 20),Z6148,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7033 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3632,Z7528,Z3632,Z3632⟩⟩,⟨⟨(R Z613 u80 80),Z5495,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1606,Z6516,Z1606,Z1606⟩,⟨(R u49 Z2588 49),(R Z7191 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3861,Z7691,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4528 u106 106),(R Z7806 u104 104),(R u65 Z34 65)⟩,⟨Z1095,Z5674,Z1095,Z1095⟩,⟨Z1925,(R (R Z6785 u80 80) u104 104),Z1925,Z1925⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7372 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4984 u106 106),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1336,(R (R (R Z5841 u62 62) u106 106) u126 126),Z1336,Z1336⟩,⟨Z2223,(R (R Z6868 u44 44) u64 64),Z2223,Z2223⟩,⟨Z3372,(R (R Z7464 u80 80) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z539,(R Z5277 u103 103),Z539,Z539⟩,⟨(R (R Z1461 u84 84) u124 124),Z6260,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R Z2482 u104 104),Z7086,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3675,(R Z7546 u44 44),Z3675,Z3675⟩⟩,⟨⟨Z748,(R Z5534 u103 103),Z748,Z748⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6573 u44 44),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7248,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,⟨Z4068,(R Z7707 u104 104),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4600,(R Z7828 u44 44),(R u65 Z69 65)⟩,⟨(R Z1147 u88 88),(R Z5717 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1975,Z6803,Z1975,Z1975⟩,⟨Z2999,(R Z7397 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z5019 u62 62) u126 126),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1368,Z5993,Z1368,Z1368⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6935 u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3437,(R Z7480 u80 80),Z3437,Z3437⟩⟩,⟨⟨Z559,(R Z5424 u106 106),Z559,Z559⟩,⟨(R u93 Z1492 93),(R Z6336 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2513 113),Z7124,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3733,Z7579,Z3733,Z3733⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5557 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,(R Z6632 u44 44),Z1765,Z1765⟩,⟨Z2734,(R Z7282 u64 64),Z2734,Z2734⟩,⟨Z4216,(R Z7733 u104 104),Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4687 u62 62) u126 126),(R Z7852 u64 64),(R u65 Z118 65)⟩,⟨(R Z1197 u88 88),(R (R Z5748 u62 62) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2036,Z6833,Z2036,Z2036⟩,⟨(R u60 Z3056 60),(R Z7417 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z5216,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1401,Z6060,Z1401,Z1401⟩,⟨(R u109 Z2323 109),(R Z6991 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3564,(R Z7500 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z582,Z5458,Z582,Z582⟩,⟨(R u29 Z1554 29),Z6408,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2550 113),(R Z7155 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3773,(R Z7606 u104 104),Z3773,Z3773⟩⟩,⟨⟨Z979,(R Z5590 u103 103),Z979,Z979⟩,⟨Z1819,Z6692,Z1819,Z1819⟩,⟨(R u63 Z2795 63),(R Z7313 u44 44),(R u63 Z2795 63),(R u63 Z2795 63)⟩,⟨Z4336,Z7754,Z4336,Z4336⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4463 u62 62) u126 126),Z7788,(R u65 Z19 65)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z5654,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1860,(R Z6771 u104 104),Z1860,Z1860⟩,⟨Z2852,Z7353,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z226 65),Z4966,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),(R Z5798 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2160 u44 44),Z6853,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3317,(R Z7451 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z502 78),Z5254,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u60 Z1426 60),(R Z6168 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7067 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3639,Z7533,Z3639,Z3639⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5504 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1645,Z6533,Z1645,Z1645⟩,⟨(R u113 Z2603 113),(R Z7197 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3875,Z7695,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4547 u62 62) u126 126),(R Z7810 u104 104),(R u1 Z39 1)⟩,⟨(R u24 Z1111 24),(R (R (R Z5685 u62 62) u103 103) u126 126),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1943,(R Z6789 u80 80),Z1943,Z1943⟩,⟨(R u113 Z2928 113),(R Z7379 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4992,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1346,Z5853,Z1346,Z1346⟩,⟨Z2236,Z6872,Z2236,Z2236⟩,⟨Z3384,(R (R Z7468 u44 44) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z544,(R Z5288 u103 103),Z544,Z544⟩,⟨(R (R Z1465 u84 84) u124 124),Z6284,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7090,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3689,(R Z7550 u44 44),Z3689,Z3689⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5538,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1729,Z6588,Z1729,Z1729⟩,⟨(R Z2675 u124 124),(R Z7257 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨(R Z4095 u106 106),(R (R Z7711 u64 64) u104 104),(R Z4095 u106 106),(R Z4095 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4624 u103 103) u106 106),(R (R Z7832 u44 44) u64 64),(R u1 Z90 1)⟩,⟨(R u24 Z1155 24),Z5721,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1984,Z6808,Z1984,Z1984⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7402 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u72 Z331 72),(R Z5030 u103 103),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1382,(R Z6004 u44 44),Z1382,Z1382⟩,⟨(R u45 Z2297 45),(R Z6940 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3467,(R (R Z7485 u64 64) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z563,Z5431,Z563,Z563⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6352,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2517 113),(R Z7130 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3739,(R Z7589 u104 104),Z3739,Z3739⟩⟩,⟨⟨(R u20 Z894 20),(R Z5562 u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1788,(R Z6645 u44 44),Z1788,Z1788⟩,⟨Z2763,(R Z7298 u80 80),Z2763,Z2763⟩,⟨(R Z4228 u106 106),Z7738,(R Z4228 u106 106),(R Z4228 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4715 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1203 24),(R (R Z5759 u62 62) u126 126),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2044,Z6837,Z2044,Z2044⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7434 u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z5223,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,Z6080,Z1408,Z1408⟩,⟨(R u45 Z2330 45),Z6995,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3572,(R Z7515 u44 44),Z3572,Z3572⟩⟩,⟨⟨(R Z591 u44 44),(R Z5465 u103 103),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u29 Z1564 29),(R Z6424 u44 44),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2554 113),Z7165,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3813,(R Z7612 u44 44),Z3813,Z3813⟩⟩,⟨⟨(R Z985 u84 84),Z5599,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1825,(R Z6708 u64 64),Z1825,Z1825⟩,⟨Z2810,Z7318,Z2810,Z2810⟩,⟨(R (R Z4363 u62 62) u126 126),Z7760,(R (R Z4363 u62 62) u126 126),(R (R Z4363 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4492,(R (R Z7798 u44 44) u104 104),(R u65 Z24 65)⟩,⟨Z1042,(R (R Z5661 u62 62) u126 126),Z1042,Z1042⟩,⟨(R Z1867 u104 104),Z6776,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2867,(R Z7361 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z244 u77 77),Z4970,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1321,(R (R Z5809 u62 62) u126 126),Z1321,Z1321⟩,⟨Z2209,(R Z6857 u104 104),Z2209,Z2209⟩,⟨Z3328,(R Z7455 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z518,(R Z5260 u103 103),Z518,Z518⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z6204 u104 104),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2435,(R (R Z7074 u80 80) u104 104),Z2435,Z2435⟩,⟨Z3645,(R Z7538 u64 64),Z3645,Z3645⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z5522,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6544 u44 44),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),Z7206,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3883,Z7699,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4560 u103 103),(R (R Z7816 u64 64) u104 104),(R u1 Z45 1)⟩,⟨Z1131,(R (R Z5696 u62 62) u126 126),Z1131,Z1131⟩,⟨Z1957,Z6793,Z1957,Z1957⟩,⟨Z2942,Z7383,Z2942,Z2942⟩⟩,⟨⟨(R u78 Z290 78),(R Z5004 u103 103),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1350,Z5956,Z1350,Z1350⟩,⟨Z2240,Z6876,Z2240,Z2240⟩,⟨Z3390,(R (R Z7472 u44 44) u80 80),Z3390,Z3390⟩⟩,⟨⟨Z548,(R (R (R Z5296 u62 62) u106 106) u126 126),Z548,Z548⟩,⟨(R u29 Z1477 29),(R Z6312 u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2505 49),(R Z7094 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3708,Z7554,Z3708,Z3708⟩⟩,⟨⟨Z787,(R Z5544 u106 106),Z787,Z787⟩,⟨Z1736,(R (R Z6604 u44 44) u104 104),Z1736,Z1736⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z7265 u44 44) u104 104),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨(R (R Z4115 u62 62) u126 126),(R Z7716 u44 44),(R (R Z4115 u62 62) u126 126),(R (R Z4115 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4644 u62 62) u103 103) u126 126),(R Z7836 u64 64),(R u1 Z100 1)⟩,⟨Z1187,(R Z5728 u103 103),Z1187,Z1187⟩,⟨Z1998,Z6812,Z1998,Z1998⟩,⟨Z3045,(R Z7406 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z343,Z5043,Z343,Z343⟩,⟨Z1388,Z6020,Z1388,Z1388⟩,⟨(R u109 Z2313 109),(R (R Z6945 u64 64) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3496,Z7490,Z3496,Z3496⟩⟩,⟨⟨Z567,Z5437,Z567,Z567⟩,⟨(R u29 Z1505 29),(R Z6372 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2522,Z7140,Z2522,Z2522⟩,⟨Z3759,Z7595,Z3759,Z3759⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5570 u62 62) u106 106) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1800,Z6660,Z1800,Z1800⟩,⟨Z2776,(R Z7303 u80 80),Z2776,Z2776⟩,⟨(R (R Z4247 u62 62) u126 126),(R Z7742 u104 104),(R (R Z4247 u62 62) u126 126),(R (R Z4247 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z4926,Z141,Z141⟩,⟨(R u24 Z1210 24),(R Z5768 u106 106),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2055 u8 8),(R Z6841 u44 44),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7438 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z455 u77 77),Z5229,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1412,Z6096,Z1412,Z1412⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7009 u44 44) u104 104),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3596,Z7519,Z3596,Z3596⟩⟩,⟨⟨Z599,Z5477,Z599,Z599⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6440,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2558 113),Z7177,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3823,Z7618,Z3823,Z3823⟩⟩,⟨⟨(R u20 Z992 20),Z5612,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1834,Z6755,Z1834,Z1834⟩,⟨(R Z2835 u127 127),Z7328,(R Z2835 u127 127),(R Z2835 u127 127)⟩,⟨Z4400,(R Z7767 u64 64),Z4400,Z4400⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4428,(R Z7774 u104 104),(R u1 Z4 1)⟩,⟨(R u20 Z997 20),(R (R Z5623 u62 62) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1847,Z6760,Z1847,Z1847⟩,⟨Z2840,(R Z7345 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z174 72),Z4931,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5779,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u109 Z2122 109),Z6846,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3310,(R (R Z7443 u64 64) u80 80),Z3310,Z3310⟩⟩,⟨⟨(R Z480 u14 14),Z5238,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u20 Z1418 20),Z6132,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7028,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3618,(R Z7524 u44 44),Z3618,Z3618⟩⟩,⟨⟨Z607,(R Z5488 u106 106),Z607,Z607⟩,⟨(R u93 Z1590 93),(R Z6504 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2579 49),Z7185,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3858,Z7688,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4520,(R Z7803 u104 104),(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),Z5668,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),(R Z6782 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7369 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z4979,(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1331,(R (R (R Z5826 u62 62) u103 103) u126 126),Z1331,Z1331⟩,⟨Z2218,(R (R Z6862 u64 64) u104 104),Z2218,Z2218⟩,⟨Z3352,(R (R (R Z7461 u44 44) u80 80) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z533,(R Z5269 u103 103),Z533,Z533⟩,⟨Z1445,(R Z6232 u64 64),Z1445,Z1445⟩,⟨(R (R Z2461 u44 44) u64 64),Z7082,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3656,(R Z7543 u104 104),Z3656,Z3656⟩⟩,⟨⟨Z729,(R (R Z5530 u62 62) u126 126),Z729,Z729⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6564,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2626,(R Z7241 u44 44),Z2626,Z2626⟩,⟨Z4062,(R Z7704 u64 64),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4592 u103 103),(R Z7821 u44 44),(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),Z5712,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1972 u104 104),(R Z6799 u44 44),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z7391 u64 64),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z320,(R Z5013 u103 103),Z320,Z320⟩,⟨Z1358,Z5988,Z1358,Z1358⟩,⟨Z2286,(R Z6931 u64 64),Z2286,Z2286⟩,⟨Z3427,(R Z7477 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z556,Z5419,Z556,Z556⟩,⟨(R u93 Z1488 93),(R Z6328 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2510 113),Z7119,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3719,Z7564,Z3719,Z3719⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5552 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,(R Z6620 u104 104),Z1761,Z1761⟩,⟨(R u113 Z2714 113),(R (R Z7271 u64 64) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z4204,Z7725,Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4666 u62 62) u106 106) u126 126),Z7844,(R u65 Z115 65)⟩,⟨Z1194,(R (R Z5741 u62 62) u126 126),Z1194,Z1194⟩,⟨Z2032,Z6830,Z2032,Z2032⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7414 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z5211,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1394,(R Z6044 u80 80),Z1394,Z1394⟩,⟨(R u109 Z2319 109),(R Z6984 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3506,Z7496,Z3506,Z3506⟩⟩,⟨⟨Z576,(R (R Z5452 u62 62) u126 126),Z576,Z576⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6392,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2530 49),(R Z7148 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3764,Z7603,Z3764,Z3764⟩⟩,⟨⟨Z936,(R (R Z5582 u62 62) u126 126),Z936,Z936⟩,⟨Z1815,Z6680,Z1815,Z1815⟩,⟨(R Z2785 u126 126),Z7310,(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z4328,(R Z7748 u44 44),Z4328,Z4328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4444 u106 106),Z7782,(R u1 Z12 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R (R Z5645 u62 62) u126 126),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1854,Z6768,Z1854,Z1854⟩,⟨Z2846,Z7350,Z2846,Z2846⟩⟩,⟨⟨(R Z191 u84 84),(R Z4958 u103 103),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1286 93),(R Z5792 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2157 u44 44),Z6850,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z7447 u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R u78 Z491 78),Z5249,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6156,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2395 45),Z7039,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3633,(R Z7530 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5497 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u24 Z1623 24),Z6520,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2589 49),(R Z7193 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3864,Z7692,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z35,Z4532,(R (R Z7807 u64 64) u104 104),Z35⟩,⟨(R u24 Z1096 24),(R (R Z5678 u62 62) u126 126),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1936,(R (R Z6786 u44 44) u80 80),Z1936,Z1936⟩,⟨(R u49 Z2895 49),(R Z7375 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 Z282 78),Z4985,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1337,(R Z5843 u106 106),Z1337,Z1337⟩,⟨Z2224,Z6869,Z2224,Z2224⟩,⟨Z3373,(R (R Z7465 u80 80) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z541,(R (R Z5283 u62 62) u126 126),Z541,Z541⟩,⟨(R Z1462 u124 124),Z6272,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7087 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3677,(R Z7547 u44 44),Z3677,Z3677⟩⟩,⟨⟨Z750,(R Z5535 u106 106),Z750,Z750⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6576 u44 44),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z7249 u104 104),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,⟨Z4080,(R Z7708 u104 104),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4608,(R (R Z7829 u44 44) u64 64),(R u65 Z70 65)⟩,⟨Z1148,(R Z5718 u106 106),Z1148,Z1148⟩,⟨(R Z1976 u104 104),Z6804,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7398 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z325 u8 8),(R Z5022 u106 106),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1370,Z5996,Z1370,Z1370⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6936 u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3460,(R Z7481 u80 80),Z3460,Z3460⟩⟩,⟨⟨Z560,Z5425,Z560,Z560⟩,⟨(R u93 Z1493 93),(R Z6340 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2514 113),Z7125,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3735,Z7582,Z3735,Z3735⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5559 u103 103) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1770,(R Z6636 u44 44),Z1770,Z1770⟩,⟨Z2750,Z7284,Z2750,Z2750⟩,⟨Z4220,(R Z7734 u44 44),Z4220,Z4220⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4688 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1198 u88 88),(R Z5753 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2038,Z6834,Z2038,Z2038⟩,⟨(R u60 Z3061 60),(R Z7418 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z406,Z5217,Z406,Z406⟩,⟨Z1404,Z6064,Z1404,Z1404⟩,⟨(R u109 Z2325 109),Z6992,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3566,Z7512,Z3566,Z3566⟩⟩,⟨⟨(R Z588 u44 44),Z5459,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u29 Z1555 29),Z6412,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2551 113),Z7158,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3774,(R Z7607 u104 104),Z3774,Z3774⟩⟩,⟨⟨Z980,(R Z5591 u106 106),Z980,Z980⟩,⟨Z1821,Z6696,Z1821,Z1821⟩,⟨(R u63 Z2796 63),Z7314,(R u63 Z2796 63),(R u63 Z2796 63)⟩,⟨(R Z4344 u106 106),Z7756,(R Z4344 u106 106),(R Z4344 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4464 u62 62) u126 126),Z7789,(R u65 Z20 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),(R Z5655 u103 103),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1864,(R Z6772 u44 44),Z1864,Z1864⟩,⟨(R u24 Z2853 24),(R Z7354 u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u65 Z227 65),Z4967,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),(R (R (R Z5800 u62 62) u106 106) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2162 u44 44),Z6854,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3318,(R (R Z7452 u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z5256 u62 62) u126 126),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u20 Z1427 20),Z6180,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2409 109),(R Z7068 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3641,Z7535,Z3641,Z3641⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5510,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6536,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),(R Z7198 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3880,(R Z7696 u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4548 u62 62) u126 126),(R (R Z7811 u64 64) u104 104),(R u1 Z41 1)⟩,⟨Z1114,(R (R (R Z5691 u62 62) u106 106) u126 126),Z1114,Z1114⟩,⟨Z1945,(R Z6790 u80 80),Z1945,Z1945⟩,⟨(R u113 Z2933 113),(R Z7380 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z4994 u103 103),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1347,(R (R Z5855 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2237,(R Z6873 u64 64),Z2237,Z2237⟩,⟨Z3385,(R (R Z7469 u44 44) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z545,(R (R (R Z5290 u62 62) u103 103) u126 126),Z545,Z545⟩,⟨(R u29 Z1471 29),(R Z6296 u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2490 49),Z7091,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3690,(R (R Z7551 u44 44) u64 64),Z3690,Z3690⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z5540 u62 62) u126 126),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1730,Z6592,Z1730,Z1730⟩,⟨(R (R Z2676 u84 84) u124 124),Z7259,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z4099,(R Z7712 u44 44),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4628 u103 103),Z7833,(R u1 Z91 1)⟩,⟨(R u24 Z1158 24),(R (R Z5723 u62 62) u126 126),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1987,Z6809,Z1987,Z1987⟩,⟨(R u60 Z3007 60),(R (R Z7403 u80 80) u104 104),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u72 Z332 72),(R Z5032 u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1383,Z6008,Z1383,Z1383⟩,⟨(R u45 Z2298 45),(R Z6941 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3469,(R Z7486 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z564,Z5433,Z564,Z564⟩,⟨Z1500,Z6360,Z1500,Z1500⟩,⟨(R u113 Z2518 113),Z7131,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3741,(R Z7590 u44 44),Z3741,Z3741⟩⟩,⟨⟨Z908,(R (R (R Z5564 u62 62) u103 103) u126 126),Z908,Z908⟩,⟨Z1789,(R Z6648 u44 44),Z1789,Z1789⟩,⟨Z2764,(R (R Z7299 u80 80) u104 104),Z2764,Z2764⟩,⟨Z4231,Z7739,Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4716 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1205 24),(R Z5762 u103 103),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2051,(R Z6838 u64 64),Z2051,Z2051⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7435 u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z5224,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,Z6084,Z1409,Z1409⟩,⟨(R u45 Z2331 45),(R Z7000 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3575,Z7516,Z3575,Z3575⟩⟩,⟨⟨Z593,Z5468,Z593,Z593⟩,⟨(R u29 Z1565 29),Z6428,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2555 113),(R Z7166 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3816,(R Z7615 u44 44),Z3816,Z3816⟩⟩,⟨⟨(R Z986 u84 84),(R Z5600 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1828,(R Z6712 u64 64),Z1828,Z1828⟩,⟨Z2817,(R Z7319 u64 64),Z2817,Z2817⟩,⟨(R (R Z4364 u62 62) u126 126),Z7761,(R (R Z4364 u62 62) u126 126),(R (R Z4364 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4506 u62 62) u126 126),(R (R Z7799 u44 44) u104 104),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z5663,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1869 u104 104),Z6777,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2868,(R Z7362 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z247,(R Z4971 u103 103),Z247,Z247⟩,⟨Z1322,(R (R Z5812 u62 62) u126 126),Z1322,Z1322⟩,⟨(R Z2210 u44 44),(R Z6858 u104 104),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3333,(R Z7456 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z519,(R Z5261 u106 106),Z519,Z519⟩,⟨(R u60 Z1432 60),Z6212,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7075 u44 44) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3647,(R (R Z7539 u44 44) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z5523,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6548,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),(R Z7207 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3884,Z7700,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4563 u106 106),(R (R Z7817 u64 64) u104 104),(R u65 Z62 65)⟩,⟨Z1138,(R (R Z5700 u62 62) u126 126),Z1138,Z1138⟩,⟨Z1960,Z6795,Z1960,Z1960⟩,⟨Z2946,(R Z7387 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z291 78),Z5006,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1354,Z5960,Z1354,Z1354⟩,⟨Z2241,(R Z6877 u64 64),Z2241,Z2241⟩,⟨Z3413,(R (R (R Z7473 u44 44) u64 64) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z550,Z5299,Z550,Z550⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6313 u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2506 113),Z7098,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3710,Z7555,Z3710,Z3710⟩⟩,⟨⟨Z796,Z5546,Z796,Z796⟩,⟨Z1737,(R Z6608 u104 104),Z1737,Z1737⟩,⟨Z2681,(R Z7266 u104 104),Z2681,Z2681⟩,⟨(R (R Z4116 u62 62) u126 126),Z7718,(R (R Z4116 u62 62) u126 126),(R (R Z4116 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4651 u106 106),Z7838,(R u1 Z101 1)⟩,⟨Z1190,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1190,Z1190⟩,⟨Z1999,Z6813,Z1999,Z1999⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7408 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z5045 u62 62) u126 126),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1390,Z6024,Z1390,Z1390⟩,⟨(R u109 Z2314 109),Z6948,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3498,Z7492,Z3498,Z3498⟩⟩,⟨⟨Z568,(R (R Z5441 u62 62) u126 126),Z568,Z568⟩,⟨(R u93 Z1527 93),(R Z6376 u44 44),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2523 49),(R Z7144 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3760,(R Z7597 u104 104),Z3760,Z3760⟩⟩,⟨⟨(R Z931 u84 84),Z5573,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1811,Z6664,Z1811,Z1811⟩,⟨(R Z2781 u126 126),(R Z7305 u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨(R (R Z4248 u62 62) u126 126),(R Z7743 u104 104),(R (R Z4248 u62 62) u126 126),(R (R Z4248 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4927,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R Z5770 u106 106),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R Z2056 u8 8),Z6842,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7439 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z459,Z5231,Z459,Z459⟩,⟨Z1413,(R Z6100 u64 64),Z1413,Z1413⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7011 u104 104),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3613,Z7520,Z3613,Z3613⟩⟩,⟨⟨Z600,(R (R Z5479 u62 62) u126 126),Z600,Z600⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6444,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2574,Z7179,Z2574,Z2574⟩,⟨Z3824,Z7620,Z3824,Z3824⟩⟩,⟨⟨(R u20 Z993 20),Z5613,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1837,(R Z6756 u104 104),Z1837,Z1837⟩,⟨(R Z2836 u103 103),Z7330,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨(R (R Z4413 u62 62) u126 126),(R (R Z7769 u44 44) u104 104),(R (R Z4413 u62 62) u126 126),(R (R Z4413 u62 62) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4431,(R (R Z7775 u64 64) u104 104),(R u1 Z7 1)⟩,⟨(R u20 Z999 20),(R (R (R Z5630 u62 62) u103 103) u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1848,Z6761,Z1848,Z1848⟩,⟨Z2841,(R Z7346 u44 44),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z178 72),(R (R Z4935 u62 62) u126 126),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1254,(R (R Z5781 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u109 Z2128 109),(R Z6847 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z7444 u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z483,(R Z5239 u103 103),Z483,Z483⟩,⟨Z1419,Z6136,Z1419,Z1419⟩,⟨(R u45 Z2386 45),Z7029,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3619,Z7525,Z3619,Z3619⟩⟩,⟨⟨Z611,(R Z5490 u106 106),Z611,Z611⟩,⟨(R u93 Z1591 93),(R Z6508 u44 44),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2586 49),(R Z7187 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3859,(R Z7689 u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4524 u103 103),(R Z7804 u104 104),(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),(R (R Z5670 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1920 u103 103),(R Z6783 u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7370 u44 44) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z276 72),Z4980,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1333,(R (R (R Z5830 u62 62) u103 103) u126 126),Z1333,Z1333⟩,⟨Z2219,(R Z6863 u44 44),Z2219,Z2219⟩,⟨Z3353,(R (R Z7462 u80 80) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z534,Z5272,Z534,Z534⟩,⟨Z1451,(R Z6236 u80 80),Z1451,Z1451⟩,⟨Z2467,Z7084,Z2467,Z2467⟩,⟨Z3671,(R Z7544 u104 104),Z3671,Z3671⟩⟩,⟨⟨Z746,Z5532,Z746,Z746⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6568 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2628,Z7243,Z2628,Z2628⟩,⟨Z4064,(R (R Z7705 u44 44) u104 104),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4595 u106 106),(R Z7823 u44 44),(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),Z5713,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1973 u104 104),Z6800,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7394 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z321 u8 8),Z5015,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1359,Z5989,Z1359,Z1359⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6932 u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3432,(R (R Z7478 u64 64) u80 80),Z3432,Z3432⟩⟩,⟨⟨Z557,Z5420,Z557,Z557⟩,⟨(R u93 Z1489 93),(R Z6332 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),(R Z7120 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3721,(R Z7565 u64 64),Z3721,Z3721⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5553,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1762 u106 106),(R Z6624 u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2719 113),Z7278,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z4208,(R Z7731 u64 64),Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4667 u62 62) u106 106) u126 126),(R Z7845 u64 64),(R u65 Z116 65)⟩,⟨(R Z1195 u88 88),Z5743,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2033,(R Z6831 u104 104),Z2033,Z2033⟩,⟨(R Z3051 u127 127),(R (R Z7415 u80 80) u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z5213,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1395,Z6048,Z1395,Z1395⟩,⟨(R u109 Z2320 109),Z6987,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3550,Z7498,Z3550,Z3550⟩⟩,⟨⟨Z577,Z5454,Z577,Z577⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6396,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2532 49),(R (R Z7151 u64 64) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3765,(R Z7604 u64 64),Z3765,Z3765⟩⟩,⟨⟨(R u20 Z941 20),Z5587,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1817 u103 103),Z6684,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2786 u126 126),Z7311,(R Z2786 u126 126),(R Z2786 u126 126)⟩,⟨Z4332,(R Z7749 u44 44),Z4332,Z4332⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4448,Z7784,(R u1 Z16 1)⟩,⟨(R u20 Z1003 20),(R (R Z5648 u62 62) u126 126),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1858,Z6769,Z1858,Z1858⟩,⟨(R u24 Z2847 24),Z7351,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u1 Z195 1),Z4960,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),(R (R (R Z5794 u62 62) u103 103) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2158 u44 44),Z6851,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7448 u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u78 Z496 78),(R Z5250 u103 103),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u60 Z1423 60),Z6160,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z7052 u64 64),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3635,(R Z7531 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R Z616 u80 80),Z5499,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1629 u64 64),Z6524,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2591 49),(R (R Z7194 u80 80) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3866,Z7693,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4540,(R Z7808 u104 104),(R u1 Z36 1)⟩,⟨(R u24 Z1107 24),(R Z5681 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1937,(R Z6787 u80 80),Z1937,Z1937⟩,⟨(R u113 Z2921 113),(R (R Z7376 u64 64) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R (R Z4989 u62 62) u126 126),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1341,(R (R (R Z5845 u62 62) u106 106) u126 126),Z1341,Z1341⟩,⟨Z2225,Z6870,Z2225,Z2225⟩,⟨Z3375,(R (R Z7466 u80 80) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z542,(R (R Z5285 u103 103) u106 106),Z542,Z542⟩,⟨(R (R Z1463 u84 84) u124 124),Z6276,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7088 u44 44),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3680,(R Z7548 u44 44),Z3680,Z3680⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5536,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1712,Z6580,Z1712,Z1712⟩,⟨Z2660,Z7251,Z2660,Z2660⟩,⟨Z4088,(R Z7709 u104 104),Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4615 u62 62) u126 126),(R Z7830 u44 44),(R u65 Z71 65)⟩,⟨(R u24 Z1149 24),Z5719,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1978,(R Z6805 u64 64),Z1978,Z1978⟩,⟨(R u60 Z3002 60),(R Z7400 u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z5027 u62 62) u126 126),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1380,(R Z6000 u104 104),Z1380,Z1380⟩,⟨(R Z2293 u124 124),(R Z6937 u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3463,(R (R Z7482 u64 64) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z561,Z5426,Z561,Z561⟩,⟨(R u93 Z1495 93),(R Z6344 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),(R Z7127 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3737,Z7583,Z3737,Z3737⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5560 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1786,(R Z6640 u44 44),Z1786,Z1786⟩,⟨(R Z2755 u62 62),Z7285,(R Z2755 u62 62),(R Z2755 u62 62)⟩,⟨(R Z4224 u103 103),Z7735,(R Z4224 u103 103),(R Z4224 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4703 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1199 u88 88),(R Z5754 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2041,Z6835,Z2041,Z2041⟩,⟨(R u60 Z3067 60),(R Z7419 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u1 Z408 1),Z5218,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1406,(R Z6072 u104 104),Z1406,Z1406⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6993 u104 104),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3569,Z7513,Z3569,Z3569⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z5462 u62 62) u126 126),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u29 Z1556 29),Z6416,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2552 113),(R Z7162 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3810,(R Z7608 u104 104),Z3810,Z3810⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z5596 u62 62) u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1822,(R Z6700 u64 64),Z1822,Z1822⟩,⟨(R u63 Z2801 63),Z7316,(R u63 Z2801 63),(R u63 Z2801 63)⟩,⟨Z4348,Z7757,Z4348,Z4348⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4488 u106 106),(R Z7796 u64 64),(R u65 Z21 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R Z5656 u106 106),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R Z1865 u104 104),Z6773,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u24 Z2856 24),Z7356,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u65 Z232 65),Z4968,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,Z5803,Z1304,Z1304⟩,⟨Z2189,(R Z6855 u64 64),Z2189,Z2189⟩,⟨Z3319,(R (R Z7453 u80 80) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z512,Z5258,Z512,Z512⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6184,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2412 109),(R Z7072 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3642,Z7536,Z3642,Z3642⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z5519 u62 62) u126 126),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R Z1655 u80 80),(R Z6540 u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2605 113),(R Z7200 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3881,(R Z7697 u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4554,(R Z7813 u104 104),(R u1 Z42 1)⟩,⟨Z1127,Z5693,Z1127,Z1127⟩,⟨Z1946,(R Z6791 u80 80),Z1946,Z1946⟩,⟨(R u113 Z2934 113),(R Z7381 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R (R Z5000 u62 62) u126 126),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1348,(R (R Z5858 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2238,Z6874,Z2238,Z2238⟩,⟨Z3386,(R (R Z7470 u44 44) u80 80),Z3386,Z3386⟩⟩,⟨⟨Z546,(R Z5293 u106 106),Z546,Z546⟩,⟨(R u29 Z1473 29),(R Z6300 u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2495 49),Z7092,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3691,Z7552,Z3691,Z3691⟩⟩,⟨⟨Z783,Z5542,Z783,Z783⟩,⟨Z1733,Z6596,Z1733,Z1733⟩,⟨(R (R Z2678 u84 84) u124 124),Z7260,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z4100,(R Z7714 u44 44),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4636 u103 103),Z7834,(R u1 Z92 1)⟩,⟨Z1167,(R (R Z5725 u103 103) u106 106),Z1167,Z1167⟩,⟨Z1989,(R Z6810 u104 104),Z1989,Z1989⟩,⟨(R u60 Z3009 60),(R (R Z7404 u44 44) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u72 Z334 72),(R (R (R Z5034 u62 62) u103 103) u126 126),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1384,Z6012,Z1384,Z1384⟩,⟨(R u45 Z2306 45),(R Z6942 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3471,(R (R Z7487 u64 64) u80 80),Z3471,Z3471⟩⟩,⟨⟨Z565,Z5434,Z565,Z565⟩,⟨(R u29 Z1501 29),Z6364,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2519 113),Z7135,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3756,Z7591,Z3756,Z3756⟩⟩,⟨⟨Z926,(R Z5566 u106 106),Z926,Z926⟩,⟨Z1791,(R (R Z6652 u44 44) u64 64),Z1791,Z1791⟩,⟨Z2772,(R (R Z7300 u44 44) u80 80),Z2772,Z2772⟩,⟨Z4232,(R Z7740 u64 64),Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4923,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R Z5764 u103 103),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R Z2052 u8 8),Z6839,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7436 u80 80) u104 104),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5227 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,Z6088,Z1410,Z1410⟩,⟨(R u45 Z2334 45),Z7004,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3578,Z7517,Z3578,Z3578⟩⟩,⟨⟨Z594,Z5469,Z594,Z594⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6432,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2556 113),(R Z7172 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3817,(R Z7616 u44 44),Z3817,Z3817⟩⟩,⟨⟨Z988,(R (R Z5606 u62 62) u126 126),Z988,Z988⟩,⟨Z1830,(R Z6749 u80 80),Z1830,Z1830⟩,⟨Z2820,Z7323,Z2820,Z2820⟩,⟨Z4372,(R Z7762 u64 64),Z4372,Z4372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4507 u62 62) u126 126),(R (R Z7800 u44 44) u104 104),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),(R Z5664 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1870 u104 104),(R Z6778 u64 64),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2871,Z7364,Z2871,Z2871⟩⟩,⟨⟨(R Z270 u8 8),(R Z4972 u106 106),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1323,(R (R Z5819 u103 103) u106 106),Z1323,Z1323⟩,⟨(R Z2211 u44 44),(R Z6859 u104 104),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3335,(R Z7457 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z522,Z5262,Z522,Z522⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6216,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z7078 u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3649,(R Z7540 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z5524 u103 103),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6552,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2615 113),Z7209,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3885,Z7701,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4576,(R Z7818 u44 44),(R u65 Z63 65)⟩,⟨Z1139,(R (R Z5703 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1968,Z6796,Z1968,Z1968⟩,⟨(R u60 Z2962 60),Z7388,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u78 Z293 78),Z5007,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1355,Z5968,Z1355,Z1355⟩,⟨Z2273,Z6879,Z2273,Z2273⟩,⟨Z3417,(R Z7474 u80 80),Z3417,Z3417⟩⟩,⟨⟨Z551,(R (R Z5301 u62 62) u126 126),Z551,Z551⟩,⟨(R u93 Z1484 93),(R Z6316 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2507 113),(R Z7099 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3712,(R Z7556 u64 64),Z3712,Z3712⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z5547,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1750,(R Z6612 u104 104),Z1750,Z1750⟩,⟨(R u49 Z2682 49),(R Z7267 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z4194,Z7719,Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4652 u106 106),(R Z7839 u64 64),(R u1 Z102 1)⟩,⟨Z1191,(R Z5734 u106 106),Z1191,Z1191⟩,⟨Z2001,Z6815,Z2001,Z2001⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7409 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z5049 u62 62) u126 126),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1391,(R Z6028 u64 64),Z1391,Z1391⟩,⟨(R u109 Z2315 109),(R Z6951 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3500,(R Z7493 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z570,Z5445,Z570,Z570⟩,⟨(R u93 Z1528 93),Z6380,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2525 49),(R (R Z7145 u44 44) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3761,(R Z7598 u44 44),Z3761,Z3761⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5575 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1812 u103 103),Z6668,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2782 u126 126),(R (R Z7306 u64 64) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z4320,(R Z7745 u104 104),Z4320,Z4320⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4928,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u24 (R u20 Z1214 20) 24),(R (R (R Z5772 u62 62) u106 106) u126 126),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2083,Z6843,Z2083,Z2083⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7440 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z474,(R (R Z5233 u62 62) u126 126),Z474,Z474⟩,⟨Z1414,Z6116,Z1414,Z1414⟩,⟨Z2382,(R Z7017 u44 44),Z2382,Z2382⟩,⟨Z3614,(R Z7521 u64 64),Z3614,Z3614⟩⟩,⟨⟨Z601,(R Z5482 u103 103),Z601,Z601⟩,⟨(R u93 Z1580 93),(R Z6448 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2575,(R Z7180 u104 104),Z2575,Z2575⟩,⟨Z3825,(R Z7622 u64 64),Z3825,Z3825⟩⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R (R Z5615 u62 62) u126 126),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨(R Z1842 u44 44),(R Z6757 u44 44),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7331 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,⟨(R (R Z4414 u62 62) u126 126),(R Z7770 u104 104),(R (R Z4414 u62 62) u126 126),(R (R Z4414 u62 62) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4440 u103 103),(R Z7776 u44 44),(R u1 Z8 1)⟩,⟨(R u24 (R u20 Z1000 20) 24),(R (R (R Z5636 u62 62) u106 106) u126 126),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1852,(R Z6763 u64 64),Z1852,Z1852⟩,⟨Z2843,Z7348,Z2843,Z2843⟩⟩,⟨⟨(R u72 Z180 72),Z4955,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 Z1255 29),(R (R Z5784 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2133 u106 106),(R Z6848 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7445 u80 80) u104 104),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u78 Z486 78),(R Z5240 u106 106),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u60 Z1420 60),(R Z6140 u104 104),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2393 45),(R Z7030 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3620,Z7526,Z3620,Z3620⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z5492 u62 62) u106 106) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1593 93),Z6512,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),(R Z7188 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3860,(R Z7690 u44 44),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4527 u106 106),(R Z7805 u104 104),(R u65 Z32 65)⟩,⟨Z1091,(R Z5673 u106 106),Z1091,Z1091⟩,⟨Z1924,(R Z6784 u80 80),Z1924,Z1924⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7371 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4983 u103 103),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1335,(R Z5839 u106 106),Z1335,Z1335⟩,⟨Z2220,(R Z6865 u44 44),Z2220,Z2220⟩,⟨Z3359,(R (R Z7463 u80 80) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z536,(R (R Z5275 u62 62) u126 126),Z536,Z536⟩,⟨(R Z1460 u84 84),Z6240,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2473,Z7085,Z2473,Z2473⟩,⟨Z3672,(R (R Z7545 u64 64) u104 104),Z3672,Z3672⟩⟩,⟨⟨Z747,Z5533,Z747,Z747⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6572 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 Z2645 60),Z7245,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z4066,(R Z7706 u104 104),Z4066,Z4066⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4596 u106 106),(R Z7825 u44 44),(R u65 Z68 65)⟩,⟨(R Z1145 u88 88),(R (R Z5715 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1974 u104 104),Z6801,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7396 u64 64),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z323 u8 8),Z5016,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1360,Z5992,Z1360,Z1360⟩,⟨(R Z2290 u106 106),(R Z6933 u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3434,(R Z7479 u80 80),Z3434,Z3434⟩⟩,⟨⟨Z558,Z5421,Z558,Z558⟩,⟨(R u93 Z1490 93),(R Z6333 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),(R Z7121 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3722,Z7578,Z3722,Z3722⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5555,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1763 u106 106),(R (R Z6628 u64 64) u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2720 113),Z7280,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z4212,(R Z7732 u64 64),Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4668 u62 62) u106 106) u126 126),(R Z7851 u64 64),(R u65 Z117 65)⟩,⟨(R Z1196 u88 88),(R (R Z5745 u62 62) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2035,(R Z6832 u44 44),Z2035,Z2035⟩,⟨(R u60 Z3054 60),(R (R Z7416 u44 44) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R Z5215 u106 106),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1396,Z6052,Z1396,Z1396⟩,⟨(R u109 Z2322 109),Z6989,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3563,Z7499,Z3563,Z3563⟩⟩,⟨⟨Z579,(R Z5456 u103 103),Z579,Z579⟩,⟨Z1553,(R Z6400 u64 64),Z1553,Z1553⟩,⟨(R u113 Z2549 113),(R Z7152 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3769,(R (R Z7605 u44 44) u104 104),Z3769,Z3769⟩⟩,⟨⟨Z962,Z5589,Z962,Z962⟩,⟨Z1818,(R Z6688 u64 64),Z1818,Z1818⟩,⟨Z2787,(R Z7312 u104 104),Z2787,Z2787⟩,⟨Z4334,(R Z7752 u44 44),Z4334,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4462 u62 62) u126 126),(R Z7786 u64 64),(R u1 Z18 1)⟩,⟨(R u20 Z1005 20),Z5653,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1859,Z6770,Z1859,Z1859⟩,⟨(R u24 Z2850 24),(R Z7352 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4964 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R Z5796 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2159 u44 44),Z6852,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7449 u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z497 78),Z5252,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1425,Z6164,Z1425,Z1425⟩,⟨(R u45 Z2397 45),Z7054,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3637,(R Z7532 u44 44),Z3637,Z3637⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z5501 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1639,(R Z6532 u64 64),Z1639,Z1639⟩,⟨(R u113 Z2602 113),(R (R Z7195 u44 44) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3868,Z7694,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4546 u62 62) u126 126),(R Z7809 u104 104),(R u1 Z37 1)⟩,⟨(R u24 Z1108 24),(R Z5683 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1940,(R Z6788 u80 80),Z1940,Z1940⟩,⟨(R u113 Z2927 113),(R Z7377 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4991,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1344,(R (R (R Z5848 u62 62) u106 106) u126 126),Z1344,Z1344⟩,⟨Z2235,Z6871,Z2235,Z2235⟩,⟨Z3382,(R (R (R Z7467 u64 64) u80 80) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z543,(R Z5286 u103 103),Z543,Z543⟩,⟨(R (R Z1464 u84 84) u124 124),Z6280,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R (R Z2486 u80 80) u104 104),Z7089,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3684,(R Z7549 u44 44),Z3684,Z3684⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5537,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1723,Z6584,Z1723,Z1723⟩,⟨Z2666,(R Z7256 u64 64),Z2666,Z2666⟩,⟨(R Z4092 u103 103),(R Z7710 u104 104),(R Z4092 u103 103),(R Z4092 u103 103)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4616 u62 62) u126 126),(R (R Z7831 u44 44) u64 64),Z88⟩,⟨(R u24 Z1154 24),Z5720,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1983,Z6807,Z1983,Z1983⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7401 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z5029 u103 103) u106 106),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1381,(R Z6001 u44 44),Z1381,Z1381⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6938 u80 80) u104 104),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3465,(R Z7484 u80 80),Z3465,Z3465⟩⟩,⟨⟨Z562,(R (R Z5429 u62 62) u126 126),Z562,Z562⟩,⟨(R u93 Z1497 93),(R (R Z6345 u64 64) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2516 113),(R Z7129 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3738,Z7588,Z3738,Z3738⟩⟩,⟨⟨Z883,(R Z5561 u103 103),Z883,Z883⟩,⟨Z1787,(R Z6644 u44 44),Z1787,Z1787⟩,⟨Z2757,(R Z7296 u80 80),Z2757,Z2757⟩,⟨(R Z4227 u106 106),Z7736,(R Z4227 u106 106),(R Z4227 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4704 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5757,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2042,Z6836,Z2042,Z2042⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7421 u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5220 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R Z6076 u44 44),Z1407,Z1407⟩,⟨Z2329,(R Z6994 u44 44),Z2329,Z2329⟩,⟨Z3570,(R Z7514 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R Z590 u44 44),Z5464,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6420 u104 104),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2553 113),Z7164,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3811,(R (R Z7611 u64 64) u104 104),Z3811,Z3811⟩⟩,⟨⟨(R Z984 u84 84),Z5598,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1824,Z6704,Z1824,Z1824⟩,⟨(R u63 Z2807 63),Z7317,(R u63 Z2807 63),(R u63 Z2807 63)⟩,⟨(R (R Z4362 u62 62) u126 126),(R Z7758 u64 64),(R (R Z4362 u62 62) u126 126),(R (R Z4362 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4491,(R (R Z7797 u44 44) u104 104),(R u65 Z23 65)⟩,⟨(R u20 Z1009 20),Z5657,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1866 u104 104),Z6775,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u24 Z2859 24),Z7360,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u65 Z233 65),Z4969,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,(R (R Z5805 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2203,(R (R Z6856 u44 44) u104 104),Z2203,Z2203⟩,⟨Z3325,(R (R Z7454 u44 44) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z513,Z5259,Z513,Z513⟩,⟨(R u60 Z1429 60),Z6192,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2421 109),(R Z7073 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3644,Z7537,Z3644,Z3644⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z5521,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6541 u44 44),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),(R (R Z7201 u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3882,(R Z7698 u44 44),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4556,(R (R Z7814 u64 64) u104 104),(R u1 Z44 1)⟩,⟨Z1128,Z5694,Z1128,Z1128⟩,⟨Z1948,(R (R Z6792 u64 64) u80 80),Z1948,Z1948⟩,⟨(R u113 Z2939 113),(R (R Z7382 u44 44) u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u72 Z289 72),Z5003,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1349,(R (R Z5864 u62 62) u126 126),Z1349,Z1349⟩,⟨Z2239,Z6875,Z2239,Z2239⟩,⟨Z3388,(R (R Z7471 u44 44) u80 80),Z3388,Z3388⟩⟩,⟨⟨Z547,(R Z5294 u106 106),Z547,Z547⟩,⟨(R u29 Z1475 29),(R Z6309 u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2498 49),Z7093,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3707,Z7553,Z3707,Z3707⟩⟩,⟨⟨Z784,(R Z5543 u103 103),Z784,Z784⟩,⟨Z1735,(R Z6600 u64 64),Z1735,Z1735⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7264 u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z4108,(R Z7715 u44 44),Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4643 u62 62) u103 103) u126 126),Z7835,(R u1 Z99 1)⟩,⟨Z1186,(R Z5726 u103 103),Z1186,Z1186⟩,⟨Z1996,(R Z6811 u44 44),Z1996,Z1996⟩,⟨(R u63 Z3018 63),(R Z7405 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z340,(R (R (R Z5040 u62 62) u106 106) u126 126),Z340,Z340⟩,⟨Z1385,Z6016,Z1385,Z1385⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6944 u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3472,(R (R Z7488 u64 64) u80 80),Z3472,Z3472⟩⟩,⟨⟨Z566,(R Z5436 u106 106),Z566,Z566⟩,⟨(R u29 Z1502 29),Z6368,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2521 113),(R Z7136 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3758,Z7592,Z3758,Z3758⟩⟩,⟨⟨Z927,(R Z5568 u106 106),Z927,Z927⟩,⟨Z1799,Z6656,Z1799,Z1799⟩,⟨Z2773,(R Z7301 u80 80),Z2773,Z2773⟩,⟨(R (R Z4246 u62 62) u126 126),(R (R Z7741 u44 44) u104 104),(R (R Z4246 u62 62) u126 126),(R (R Z4246 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨Z139,Z4924,Z139,Z139⟩,⟨(R u24 (R u20 Z1208 20) 24),(R (R (R Z5766 u62 62) u103 103) u126 126),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨(R Z2053 u8 8),(R Z6840 u104 104),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7437 u44 44) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5228 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,Z6092,Z1411,Z1411⟩,⟨(R u109 Z2357 109),(R Z7008 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3593,Z7518,Z3593,Z3593⟩⟩,⟨⟨Z595,(R (R Z5471 u62 62) u126 126),Z595,Z595⟩,⟨(R u29 Z1567 29),Z6436,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2557 113),Z7174,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3821,(R (R Z7617 u44 44) u64 64),Z3821,Z3821⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z5609 u103 103),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1831,Z6753,Z1831,Z1831⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7324 u104 104),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,⟨Z4374,(R Z7765 u64 64),Z4374,Z4374⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4508 u62 62) u126 126),(R (R Z7801 u44 44) u104 104),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),Z5666,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1873 45),(R Z6779 u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2877,Z7365,Z2877,Z2877⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z4973,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1327,(R (R (R (R Z5821 u62 62) u103 103) u106 106) u126 126),Z1327,Z1327⟩,⟨(R Z2212 u44 44),(R Z6860 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3339,(R Z7459 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z530,Z5264,Z530,Z530⟩,⟨Z1440,Z6220,Z1440,Z1440⟩,⟨(R Z2459 u64 64),(R Z7080 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3651,(R Z7541 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z5525 u106 106),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6556,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2616 113),Z7238,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3886,Z7702,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4583 u62 62) u126 126),(R Z7819 u44 44),(R u65 Z64 65)⟩,⟨Z1140,Z5708,Z1140,Z1140⟩,⟨Z1969,Z6797,Z1969,Z1969⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7389,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z300,Z5008,Z300,Z300⟩,⟨Z1356,Z5976,Z1356,Z1356⟩,⟨Z2275,(R Z6880 u64 64),Z2275,Z2275⟩,⟨Z3422,(R Z7475 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z554,(R (R Z5305 u62 62) u126 126),Z554,Z554⟩,⟨(R u93 Z1485 93),(R (R Z6320 u80 80) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),Z7103,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3716,Z7559,Z3716,Z3716⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R (R Z5549 u62 62) u126 126),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R Z1759 u106 106),(R Z6613 u104 104),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2708 113),(R Z7268 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z4198,Z7720,Z4198,Z4198⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4655 u106 106),(R Z7841 u64 64),(R u1 Z103 1)⟩,⟨Z1192,(R (R (R Z5736 u62 62) u106 106) u126 126),Z1192,Z1192⟩,⟨Z2003,(R Z6817 u64 64),Z2003,Z2003⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7410 u64 64) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R (R Z5052 u62 62) u126 126),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1392,Z6032,Z1392,Z1392⟩,⟨(R u109 Z2316 109),(R Z6952 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3501,(R Z7494 u44 44),Z3501,Z3501⟩⟩,⟨⟨Z571,(R Z5446 u103 103),Z571,Z571⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6384,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2528 49),(R Z7146 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3762,Z7599,Z3762,Z3762⟩⟩,⟨⟨(R Z933 u84 84),Z5577,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1813 u103 103),(R Z6672 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2783,Z7307,Z2783,Z2783⟩,⟨Z4322,(R Z7746 u104 104),Z4322,Z4322⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4929 u103 103),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u24 Z1216 24),Z5774,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u45 Z2084 45),Z6844,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7441 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z475,Z5236,Z475,Z475⟩,⟨Z1416,Z6120,Z1416,Z1416⟩,⟨(R u45 Z2383 45),(R Z7020 u44 44),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3615,Z7522,Z3615,Z3615⟩⟩,⟨⟨Z605,(R Z5484 u103 103),Z605,Z605⟩,⟨(R u93 Z1581 93),Z6496,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2576 49),(R Z7181 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3830,Z7625,Z3830,Z3830⟩⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R Z5618 u106 106),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨(R Z1844 u44 44),Z6758,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7343,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,⟨(R (R Z4415 u62 62) u126 126),(R Z7771 u104 104),(R (R Z4415 u62 62) u126 126),(R (R Z4415 u62 62) u126 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28906 ok28906)
